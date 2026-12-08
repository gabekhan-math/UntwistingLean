import UntwistingLean.FlowCells
import UntwistingLean.DeficitBound

/-!
# Cells for the rarity of deficits, second part: the cells and the per-time bound

A `PatchFamily` is a patch choice at every time of `[t₀, t₁]`, with common level-0 scales. At level
`n` the time axis is cut into slabs of length `δ_n = w_n² T_n/8` and, in each slab, the curve is cut
into arclength cells of length `σ_n = w_n/8`, measured at the slab's start time `τ_k`. In each cell
that contains a deficit of own level `n`, one deficit is chosen as the centre of a window; by
`deficit_transfer` every deficit of the cell is a `deficitAt` of that window.
-/

open Set Metric Real MeasureTheory

namespace Untwisting

/-- `∫ g((r - b)/a) dr = a ∫ g`. -/
lemma lintegral_affine {g : ℝ → ENNReal} (hg : Measurable g) {a b : ℝ} (ha : 0 < a) :
    ∫⁻ r, g ((r - b) / a) = ENNReal.ofReal a * ∫⁻ s, g s := by
  rw [lintegral_sub_right_eq_self (fun r => g (r / a)) b]
  have hm : Measurable fun r : ℝ => a⁻¹ * r := measurable_const_mul _
  have e : (fun r => g (r / a)) = fun r => g (a⁻¹ * r) := funext fun r => by rw [div_eq_inv_mul]
  rw [e, ← lintegral_map hg hm, Real.map_volume_mul_left (inv_ne_zero ha.ne'), inv_inv,
    abs_of_pos ha, lintegral_smul_measure]
  rfl

/-- A patch choice at every time of `[t₀, t₁]`, with common level-0 scales. -/
structure PatchFamily (Φ : OmegaFlow) (Γ t₀ t₁ : ℝ) where
  pc : (r : ℝ) → r ∈ Icc t₀ t₁ → PatchChoice Φ Γ r
  (eps0 w0 T0 : ℝ)
  heps : ∀ r hr, (pc r hr).eps0 = eps0
  hw : ∀ r hr, (pc r hr).w0 = w0
  hT : ∀ r hr, (pc r hr).T0 = T0

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ t₀ t₁ : ℝ} (F : PatchFamily Φ Γ t₀ t₁)

/-- The level-`n` time radius. -/
noncomputable def TL (n : ℕ) : ℝ := if n = 0 then F.T0 else 1 / (300 * Real.log Γ)
/-- The level-`n` length. -/
noncomputable def wL (n : ℕ) : ℝ := F.w0 / (4 * Γ) ^ n
/-- The level-`n` amplitude. -/
noncomputable def epsL (n : ℕ) : ℝ := (3 * (1 / Γ) ^ 3) ^ n * F.eps0
/-- The level-`n` slab length. -/
noncomputable def δL (n : ℕ) : ℝ := F.wL n ^ 2 * F.TL n / 8
/-- The level-`n` cell length. -/
noncomputable def σL (n : ℕ) : ℝ := F.wL n / 8

include F in
lemma t₀_nonneg (h : t₀ ≤ t₁) : 0 ≤ t₀ := (PatchChoice.r_mem (F.pc t₀ ⟨le_rfl, h⟩)).1

variable (E : Expo) (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)

/-- The own-level patch of `x` at time `r` has the level scales. -/
lemma own_scales {r : ℝ} (hr : r ∈ Icc t₀ t₁) (x : ℝ) :
    ((F.pc r hr).own E hM hL x).ε = F.epsL (FlowPatch.ownLevel E ((F.pc r hr).pat x) hM hL) ∧
    ((F.pc r hr).own E hM hL x).w = F.wL (FlowPatch.ownLevel E ((F.pc r hr).pat x) hM hL) ∧
    ((F.pc r hr).own E hM hL x).T = F.TL (FlowPatch.ownLevel E ((F.pc r hr).pat x) hM hL) := by
  obtain ⟨h1, h2⟩ := (F.pc r hr).own_scales E hM hL x
  refine ⟨by rw [h1, F.heps]; rfl, by rw [h2, F.hw]; rfl, ?_⟩
  -- the time radius along the chain
  set n := FlowPatch.ownLevel E ((F.pc r hr).pat x) hM hL
  have hflat := (FlowPatch.ownLevel_spec E ((F.pc r hr).pat x) hM hL).2
  show (FlowPatch.chain E hM hL ((F.pc r hr).pat x) n).T = F.TL n
  unfold TL
  cases hn : n with
  | zero =>
    simp only [FlowPatch.chain, ite_true]
    rw [(F.pc r hr).hT x, F.hT]
  | succ k =>
    have := (FlowPatch.chain_succ_flat E ((F.pc r hr).pat x) hM hL (hflat k (by omega))).2.2
    rw [this]; simp

variable (hΓ : 1e27 ≤ Γ) {N C : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C)
  (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)

/-- The charging system at time `r` (super-flat threshold `Γ^{-N}`). -/
noncomputable abbrev sys {r : ℝ} (hr : r ∈ Icc t₀ t₁) : ChargingSystem Φ r (Γ ^ (-N)) :=
  (F.pc r hr).system E hM hL hΓ (θ := Γ ^ (-N)) hN hC hL0

/-- The deficits of own level `n` at time `r`, in one period. -/
def DS (n : ℕ) {r : ℝ} (hr : r ∈ Icc t₀ t₁) : Set ℝ :=
  {q | q ∈ (F.sys E hM hL hΓ hN hC hL0 hr).Q ∩ Ioc 0 1 ∧
    FlowPatch.ownLevel E ((F.pc r hr).pat q) hM hL = n ∧
    ((F.pc r hr).own E hM hL q).IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ)}

/-- The slab of a time. -/
noncomputable def kOf (n : ℕ) (r : ℝ) : ℕ := ⌊(r - t₀) / F.δL n⌋₊
/-- The start of slab `k`. -/
noncomputable def τ (n k : ℕ) : ℝ := t₀ + k * F.δL n
/-- The arclength cell of a point at the start of its slab. -/
noncomputable def iOf (n : ℕ) (r q : ℝ) : ℕ :=
  ⌊(Φ.S q (F.τ n (F.kOf n r)) - Φ.S 0 (F.τ n (F.kOf n r))) / F.σL n⌋₊

/-- The deficits of own level `n` in cell `(i, k)`. -/
def cell (n i k : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ hr : p.1 ∈ Icc t₀ t₁, F.kOf n p.1 = k ∧ p.2 ∈ F.DS E hM hL hΓ hN hC hL0 n hr ∧
    F.iOf n p.1 p.2 = i}

/-- The window of cell `(i, k)`: the own-level window of a chosen deficit of the cell. -/
noncomputable def cellWin (n i k : ℕ) (h : (F.cell E hM hL hΓ hN hC hL0 n i k).Nonempty) :
    NormWindow Γ :=
  ((F.pc h.some.1 h.some_mem.choose).own E hM hL h.some.2).window

/-- The contribution of cell `(i, k)` at time `r`. -/
noncomputable def cval (n i k : ℕ) (r : ℝ) : ENNReal := by
  classical
  exact if h : (F.cell E hM hL hΓ hN hC hL0 n i k).Nonempty then
    ENNReal.ofReal (F.epsL n / F.wL n) *
      (F.cellWin E hM hL hΓ hN hC hL0 n i k h).defMaj (E.P1 + 1) C (Γ ^ (-N))
        ((r - h.some.1) / F.wL n ^ 2)
  else 0

omit hΓ hN hC hL0 in
include F in
lemma pos_facts (h01 : t₀ ≤ t₁) (hΓ1 : 1 ≤ Γ) (hlog : 0 < Real.log Γ) (n : ℕ) :
    0 < F.wL n ∧ 0 < F.TL n ∧ 0 < F.δL n ∧ 0 < F.σL n ∧ 0 < F.epsL n := by
  have ht : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, h01⟩
  have hw0 : 0 < F.w0 := by
    rw [← F.hw t₀ ht, ← (F.pc t₀ ht).hw 0]; exact ((F.pc t₀ ht).pat 0).hw
  have he0 : 0 < F.eps0 := by
    rw [← F.heps t₀ ht, ← (F.pc t₀ ht).heps 0]; exact ((F.pc t₀ ht).pat 0).hε
  have hT0 : 0 < F.T0 := by
    rw [← F.hT t₀ ht, ← (F.pc t₀ ht).hT 0]; exact ((F.pc t₀ ht).pat 0).T_pos
  have hΓ0 : 0 < Γ := by linarith
  have hwL : 0 < F.wL n := by unfold wL; positivity
  have hTL : 0 < F.TL n := by unfold TL; split_ifs <;> positivity
  refine ⟨hwL, hTL, by unfold δL; positivity, by unfold σL; positivity, by unfold epsL; positivity⟩

/-- Floor facts for slabs. -/
lemma slab_mem {n : ℕ} {r : ℝ} (hδ : 0 < F.δL n) (hr : t₀ ≤ r) :
    F.τ n (F.kOf n r) ≤ r ∧ r < F.τ n (F.kOf n r) + F.δL n := by
  have hx : 0 ≤ (r - t₀) / F.δL n := div_nonneg (by linarith) hδ.le
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((r - t₀) / F.δL n)
  unfold τ kOf
  constructor
  · rw [le_div_iff₀ hδ] at h1; linarith
  · rw [div_lt_iff₀ hδ] at h2; push_cast at h2 ⊢; nlinarith

set_option maxHeartbeats 4000000 in
/-- **The deficits at one time, by cells.** The real local weighted dissipation of the deficits of
own level `n` at time `r` is at most the sum over the arclength cells of the current slab of the
cell contributions (`(ε/w)` times the cell window's deficit majorant). -/
theorem deficits_time (h01 : t₀ ≤ t₁) (n : ℕ) {r : ℝ} (hr : r ∈ Icc t₀ t₁)
    (hPC : 4 * (E.P1 + 1) + 7 ≤ C) (hNC : 2 * C + 2 ≤ N) :
    ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), ENNReal.ofReal (((F.pc r hr).own E hM hL q).Iloc N)
      ≤ ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i (F.kOf n r) r := by
  classical
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  have hΓ0 : (0 : ℝ) < Γ := by linarith
  have hlog : 0 < Real.log Γ := Real.log_pos (by linarith)
  obtain ⟨hwL, hTL, hδ, hσ, heL⟩ := F.pos_facts h01 hΓ1 hlog n
  set k := F.kOf n r
  set f : ℝ → ENNReal := fun q => ENNReal.ofReal (((F.pc r hr).own E hM hL q).Iloc N)
  -- split by cells
  have hsplit : ∀ q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr),
      f q = ∑' i : ℕ, if F.iOf n r q = i then f q else 0 := fun q => by
    rw [tsum_eq_single (F.iOf n r q) fun i hi => if_neg (Ne.symm hi), if_pos rfl]
  calc ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), f q
      = ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), ∑' i : ℕ, if F.iOf n r q = i then f q else 0 :=
        tsum_congr hsplit
    _ = ∑' i : ℕ, ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), if F.iOf n r q = i then f q else 0 :=
        ENNReal.tsum_comm
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      by_cases hne : (F.cell E hM hL hΓ hN hC hL0 n i k).Nonempty
      swap
      · -- an empty cell: no deficit of the slab lies in it
        refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun q => ?_) zero_le
        rw [if_neg]
        intro hqi
        exact hne ⟨(r, q), hr, rfl, q.2, hqi⟩
      -- the chosen deficit `(r₀, y₀)` of the cell
      set p₀ := hne.some
      have hp₀ := hne.some_mem
      obtain ⟨hr₀, hk₀, hy₀, hi₀⟩ := hp₀
      set r₀ := p₀.1
      set y₀ := p₀.2
      set P₀ := (F.pc r₀ hr₀).own E hM hL y₀
      obtain ⟨hε₀, hw₀, hT₀⟩ := F.own_scales E hM hL hr₀ y₀
      rw [hy₀.2.1] at hε₀ hw₀ hT₀
      have hwin : F.cellWin E hM hL hΓ hN hC hL0 n i k hne = P₀.window := rfl
      unfold cval
      rw [dif_pos hne, hwin]
      -- slab and cell facts
      have hτ := F.slab_mem hδ hr.1
      have hτ₀ := F.slab_mem hδ hr₀.1
      rw [hk₀] at hτ₀
      set τk := F.τ n k
      have hτ0 : 0 ≤ τk := by
        have := F.t₀_nonneg h01; unfold τk τ; have := hδ.le; positivity
      have hω₀ : r₀ < Φ.ω := (PatchChoice.r_mem (F.pc r₀ hr₀)).2
      have hω : r < Φ.ω := (PatchChoice.r_mem (F.pc r hr)).2
      have hτω : τk ∈ Ico 0 Φ.ω := ⟨hτ0, lt_of_le_of_lt hτ₀.1 hω₀⟩
      have hcellpos : ∀ x : ℝ, x ∈ Ioc (0 : ℝ) 1 →
          0 ≤ (Φ.S x τk - Φ.S 0 τk) / F.σL n := fun x hx => by
        have := (Φ.strictMono_S hτω).monotone hx.1.le
        exact div_nonneg (by linarith) hσ.le
      have hcell : ∀ x : ℝ, x ∈ Ioc (0 : ℝ) 1 → ⌊(Φ.S x τk - Φ.S 0 τk) / F.σL n⌋₊ = i →
          i * F.σL n ≤ Φ.S x τk - Φ.S 0 τk ∧ Φ.S x τk - Φ.S 0 τk < (i + 1) * F.σL n := by
        intro x hx hxi
        have h1 := Nat.floor_le (hcellpos x hx)
        have h2 := Nat.lt_floor_add_one ((Φ.S x τk - Φ.S 0 τk) / F.σL n)
        rw [hxi, le_div_iff₀ hσ] at h1
        rw [hxi, div_lt_iff₀ hσ] at h2
        exact ⟨h1, h2⟩
      have hy₀c := hcell y₀ hy₀.1.2 (by rw [← hi₀]; unfold iOf; rw [hk₀])
      -- the cell sum as a subtype sum
      set g : ℝ → ENNReal := fun qh => {qh | P₀.window.deficitAt (E.P1 + 1) C (Γ ^ (-N))
          ((r - r₀) / F.wL n ^ 2) qh}.indicator
        (fun qh => ENNReal.ofReal (P₀.window.IIval (Γ ^ (-N)) ((r - r₀) / F.wL n ^ 2) qh)) qh
      set φ : ↥(F.DS E hM hL hΓ hN hC hL0 n hr) → ℝ := fun q => (Φ.S q r₀ - Φ.S y₀ r₀) / F.wL n
      have hterm : ∀ q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr),
          (if F.iOf n r q = i then f q else 0) ≤ ENNReal.ofReal (F.epsL n / F.wL n) * g (φ q) := by
        intro q
        split_ifs with hqi
        swap; · exact zero_le
        have hqc := hcell q q.2.1.2 (by rw [← hqi]; rfl)
        -- distances
        have hdτ : |Φ.S q τk - Φ.S y₀ τk| < F.σL n := by
          rw [abs_lt]; constructor <;> nlinarith [hqc.1, hqc.2, hy₀c.1, hy₀c.2]
        have hd₀ : |Φ.S q r₀ - Φ.S y₀ r₀| ≤ P₀.w / 8 := by
          have := Φ.abs_S_diff_anti (x := y₀) (y := q) hτ0 hτ₀.1 hω₀
          rw [hw₀]; unfold σL at hdτ; linarith
        have hdt : |r - r₀| ≤ P₀.w ^ 2 * P₀.T / 8 := by
          rw [hw₀, hT₀, abs_le]; unfold δL at hτ hτ₀
          constructor <;> linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]
        have hlev : FlowPatch.ownLevel E ((F.pc r hr).pat q) hM hL
            = FlowPatch.ownLevel E ((F.pc r₀ hr₀).pat y₀) hM hL := by rw [q.2.2.1, hy₀.2.1]
        obtain ⟨hdA, hIIeq⟩ := deficit_transfer E hM hL hΓ (F.pc r₀ hr₀) (F.pc r hr)
          (by rw [F.heps, F.heps]) (by rw [F.hw, F.hw]) hN hC y₀ q hL0 q.2.1.1 hlev q.2.2.2 hdt hd₀
        rw [hw₀] at hdA hIIeq
        rw [hε₀] at hIIeq
        have hgq : g (φ q) = ENNReal.ofReal (P₀.window.IIval (Γ ^ (-N)) ((r - r₀) / F.wL n ^ 2) (φ q)) :=
          indicator_of_mem hdA _
        rw [hgq, hIIeq, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        show ((F.pc r hr).own E hM hL q).Iloc N = _
        field_simp
      have hinj : Function.Injective φ := fun q q' h => by
        simp only [φ] at h
        have h' : Φ.S q r₀ = Φ.S q' r₀ := by
          have := (div_left_inj' hwL.ne').1 h; linarith
        exact Subtype.ext ((Φ.strictMono_S (PatchChoice.r_mem (F.pc r₀ hr₀))).injective h')
      calc ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), (if F.iOf n r q = i then f q else 0)
          ≤ ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), ENNReal.ofReal (F.epsL n / F.wL n) * g (φ q) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (F.epsL n / F.wL n) * ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), g (φ q) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (F.epsL n / F.wL n) * ∑' qh : ℝ, g qh :=
            mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hinj g)
        _ = ENNReal.ofReal (F.epsL n / F.wL n) * ∑' qh : {qh : ℝ // P₀.window.deficitAt (E.P1 + 1) C
              (Γ ^ (-N)) ((r - r₀) / F.wL n ^ 2) qh},
              ENNReal.ofReal (P₀.window.IIval (Γ ^ (-N)) ((r - r₀) / F.wL n ^ 2) qh) := by
            congr 1
            exact (tsum_subtype {qh | P₀.window.deficitAt (E.P1 + 1) C (Γ ^ (-N))
              ((r - r₀) / F.wL n ^ 2) qh} _).symm
        _ ≤ _ := by
            refine mul_le_mul' le_rfl ?_
            exact P₀.window.deficit_pointwise (by linarith [FlowPatch.P1_ge E]) hPC hNC hΓ
              (Real.rpow_pos_of_pos hΓ0 _) le_rfl _

end PatchFamily

/-- The explicit window deficit bound, as a function of the window's time radius `T`. -/
noncomputable def explT (Γ P C θ T : ℝ) : ℝ :=
  (1 + 192 * Γ ^ P)
    * ((T / min (Γ ^ (-C) / (4 * (2304 / T))) (Γ ^ (-C) * (Γ ^ (-C) / (4 * (2304 / T)))
        / (2 * (2304 / T))) + 2) * (1 / (4 * (Γ ^ (-C) / (4 * (2304 / T)))) + 1))
    * Γ ^ (-C) * √θ * (8 * (6 * log (2 / (NormWindow.lamR * θ)) + 6.75 + 6 * log 2))
    * (7 * Real.logb 2 (8 * 9 / θ ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3)

lemma defMaj_explT {Γ : ℝ} (w : NormWindow Γ) {P C N θ : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C)
    (hN : 2 * C + 6 ≤ N) (hΓ : 1e27 ≤ Γ) (hθ0 : 0 < θ) (hθN : θ ≤ Γ ^ (-N)) :
    ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), w.defMaj P C θ t ≤ ENNReal.ofReal (explT Γ P C θ w.T) := by
  have h := w.defMaj_explicit hP hC hN hΓ hθ0 hθN
  unfold NormWindow.Ru' NormWindow.Ru NormWindow.holoM at h
  exact h

lemma OmegaFlow.L_le {Φ : OmegaFlow} {t₀ τ : ℝ} (h0 : 0 ≤ t₀) (hτ : t₀ ≤ τ) (hω : τ < Φ.ω) :
    Φ.L τ ≤ Φ.L t₀ := by
  have hr0 : t₀ ∈ Ico 0 Φ.ω := ⟨h0, lt_of_le_of_lt hτ hω⟩
  have hr : τ ∈ Ico 0 Φ.ω := ⟨h0.trans hτ, hω⟩
  have h := Φ.S_diff_anti (x := 0) (y := 1) zero_le_one h0 hτ hω
  have e1 := Φ.hSper 0 τ hr 1
  have e0 := Φ.hSper 0 t₀ hr0 1
  simp only [zero_add, Int.cast_one, one_mul] at e1 e0
  linarith

lemma tsum_ite_le_nat (K : ℕ) (c : ENNReal) :
    ∑' k : ℕ, (if k ≤ K then c else 0) = (K + 1 : ℕ) * c := by
  rw [tsum_eq_sum (s := Finset.range (K + 1)) fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk; exact if_neg (by omega)]
  rw [Finset.sum_congr rfl (g := fun _ => c) fun k hk => by
    simp only [Finset.mem_range] at hk; exact if_pos (by omega)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ t₀ t₁ : ℝ} (F : PatchFamily Φ Γ t₀ t₁) (E : Expo) (hM : 6 ≤ Γ)
  (hL : 15 ≤ Real.log Γ) (hΓ : 1e27 ≤ Γ) {N C : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C)
  (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)

/-- **The time majorant of the deficits at level `n`** (measurable). -/
noncomputable def Maj (n : ℕ) (r : ℝ) : ENNReal :=
  ∑' k : ℕ, (Ico (F.τ n k) (F.τ n k + F.δL n)).indicator
    (fun r => ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i k r) r

lemma measurable_cval (n i k : ℕ) : Measurable (F.cval E hM hL hΓ hN hC hL0 n i k) := by
  classical
  unfold cval
  split_ifs with h
  · refine Measurable.const_mul ?_ _
    exact (NormWindow.measurable_defMaj _ _ _ _).comp
      ((measurable_id.sub_const _).div_const _)
  · exact measurable_const

lemma measurable_Maj (n : ℕ) : Measurable (F.Maj E hM hL hΓ hN hC hL0 n) := by
  unfold Maj
  refine Measurable.tsum fun k => Measurable.indicator ?_ measurableSet_Ico
  exact Measurable.tsum fun i => F.measurable_cval E hM hL hΓ hN hC hL0 n i k

lemma Maj_ge (h01 : t₀ ≤ t₁) (n : ℕ) {r : ℝ} (hr : r ∈ Icc t₀ t₁) :
    ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i (F.kOf n r) r ≤ F.Maj E hM hL hΓ hN hC hL0 n r := by
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  have hlog : 0 < Real.log Γ := Real.log_pos (by linarith)
  obtain ⟨-, -, hδ, -, -⟩ := F.pos_facts h01 hΓ1 hlog n
  have hm := F.slab_mem hδ hr.1
  unfold Maj
  have hmem : r ∈ Ico (F.τ n (F.kOf n r)) (F.τ n (F.kOf n r) + F.δL n) := ⟨hm.1, hm.2⟩
  calc ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i (F.kOf n r) r
      = (Ico (F.τ n (F.kOf n r)) (F.τ n (F.kOf n r) + F.δL n)).indicator
          (fun r => ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i (F.kOf n r) r) r := by
        rw [indicator_of_mem hmem]
    _ ≤ _ := ENNReal.le_tsum (f := fun k => (Ico (F.τ n k) (F.τ n k + F.δL n)).indicator
          (fun r => ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i k r) r) (F.kOf n r)

set_option maxHeartbeats 4000000 in
/-- **The time integral of the level-`n` majorant**: at most (number of slabs) × (number of cells)
× `ε_n w_n` × the explicit window bound at time radius `T_n`. -/
theorem Maj_integral (h01 : t₀ ≤ t₁) (n : ℕ) (hPC : 4 * (E.P1 + 1) + 7 ≤ C) (hNC : 2 * C + 6 ≤ N) :
    ∫⁻ r, F.Maj E hM hL hΓ hN hC hL0 n r
      ≤ ENNReal.ofReal (((t₁ - t₀) / F.δL n + 1) * (Φ.L t₀ / F.σL n + 1)
          * (F.epsL n * F.wL n * explT Γ (E.P1 + 1) C (Γ ^ (-N)) (F.TL n))) := by
  classical
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  have hΓ0 : (0 : ℝ) < Γ := by linarith
  have hlog : 0 < Real.log Γ := Real.log_pos (by linarith)
  obtain ⟨hwL, hTL, hδ, hσ, heL⟩ := F.pos_facts h01 hΓ1 hlog n
  have ht0 := F.t₀_nonneg h01
  have hP0 : 0 ≤ E.P1 + 1 := by linarith [FlowPatch.P1_ge E]
  have hθ0 : 0 < Γ ^ (-N) := Real.rpow_pos_of_pos hΓ0 _
  set X := F.epsL n * F.wL n * explT Γ (E.P1 + 1) C (Γ ^ (-N)) (F.TL n)
  set K := ⌊(t₁ - t₀) / F.δL n⌋₊
  set I := ⌊Φ.L t₀ / F.σL n⌋₊
  have hL0' : 0 ≤ Φ.L t₀ := by
    have hr : t₀ ∈ Ico 0 Φ.ω := PatchChoice.r_mem (F.pc t₀ ⟨le_rfl, h01⟩)
    have h1 := Φ.hSper 0 t₀ hr 1
    simp only [zero_add, Int.cast_one, one_mul] at h1
    have := (Φ.strictMono_S hr).monotone (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  have hX : 0 ≤ X := by
    have hθ1 : Γ ^ (-N) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by
      have := FlowPatch.P1_ge E; have := E.hN1; linarith)
    have hl := RecData.lamR_pos
    have hl1 : NormWindow.lamR ≤ 1 := by rw [NormWindow.lamR]; norm_num
    have hlog1 : 0 ≤ log (2 / (NormWindow.lamR * Γ ^ (-N))) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; nlinarith)
    have hlog2 : 0 ≤ Real.logb 2 (8 * 9 / (Γ ^ (-N)) ^ 2) := Real.logb_nonneg (by norm_num) (by
      rw [le_div_iff₀ (by positivity)]; nlinarith [pow_le_one₀ hθ0.le hθ1 (n := 2)])
    have hlog3 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hs2 : 1 / √2 < 1 := by
      rw [div_lt_one (by positivity)]
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs3 : 0 < 1 - 1 / √2 := by linarith
    have hC0 := Real.rpow_pos_of_pos hΓ0 (-C)
    have hP := Real.rpow_pos_of_pos hΓ0 (E.P1 + 1)
    simp only [X, explT]
    positivity
  -- each cell contributes at most `X`, and only cells with `k ≤ K`, `i ≤ I` contribute
  have hcell : ∀ i k : ℕ, ∫⁻ r in Ico (F.τ n k) (F.τ n k + F.δL n), F.cval E hM hL hΓ hN hC hL0 n i k r
      ≤ if k ≤ K ∧ i ≤ I then ENNReal.ofReal X else 0 := by
    intro i k
    by_cases hne : (F.cell E hM hL hΓ hN hC hL0 n i k).Nonempty
    swap
    · have : ∀ r, F.cval E hM hL hΓ hN hC hL0 n i k r = 0 := fun r => by
        unfold cval; rw [dif_neg hne]
      simp only [this, lintegral_zero]; exact zero_le
    obtain ⟨hr₀, hk₀, hy₀, hi₀⟩ := hne.some_mem
    set r₀ := hne.some.1
    set y₀ := hne.some.2
    set W := F.cellWin E hM hL hΓ hN hC hL0 n i k hne
    obtain ⟨-, hw₀, hT₀⟩ := F.own_scales E hM hL hr₀ y₀
    rw [hy₀.2.1] at hw₀ hT₀
    have hWT : W.T = F.TL n := hT₀
    have hτ₀ := F.slab_mem hδ hr₀.1
    rw [hk₀] at hτ₀
    have hkK : k ≤ K := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hδ]
      have := hτ₀.1; have := hr₀.2; unfold τ at *; linarith
    have hω₀ : r₀ < Φ.ω := (PatchChoice.r_mem (F.pc r₀ hr₀)).2
    have hkδ : (0 : ℝ) ≤ k * F.δL n := by have := hδ.le; positivity
    have hτ0 : 0 ≤ F.τ n k := by unfold τ; linarith
    have hτω : F.τ n k ∈ Ico 0 Φ.ω := ⟨hτ0, lt_of_le_of_lt hτ₀.1 hω₀⟩
    have hiI : i ≤ I := by
      refine Nat.le_floor ?_
      have hx : 0 ≤ (Φ.S y₀ (F.τ n k) - Φ.S 0 (F.τ n k)) / F.σL n := by
        have := (Φ.strictMono_S hτω).monotone hy₀.1.2.1.le
        exact div_nonneg (by linarith) hσ.le
      have h1 := Nat.floor_le hx
      have hi' : ⌊(Φ.S y₀ (F.τ n k) - Φ.S 0 (F.τ n k)) / F.σL n⌋₊ = i := by
        rw [← hi₀]; unfold iOf; rw [hk₀]
      rw [hi'] at h1
      have hS1 : Φ.S y₀ (F.τ n k) ≤ Φ.S 1 (F.τ n k) := (Φ.strictMono_S hτω).monotone hy₀.1.2.2
      have hL1 := Φ.hSper 0 (F.τ n k) hτω 1
      simp only [zero_add, Int.cast_one, one_mul] at hL1
      have hLL := OmegaFlow.L_le (Φ := Φ) ht0 (by unfold τ; linarith) hτω.2
      calc (i : ℝ) ≤ (Φ.S y₀ (F.τ n k) - Φ.S 0 (F.τ n k)) / F.σL n := h1
        _ ≤ Φ.L t₀ / F.σL n := div_le_div_of_nonneg_right (by linarith) hσ.le
    rw [if_pos ⟨hkK, hiI⟩]
    have hslab : ∀ r ∈ Ico (F.τ n k) (F.τ n k + F.δL n),
        F.cval E hM hL hΓ hN hC hL0 n i k r = ENNReal.ofReal (F.epsL n / F.wL n)
          * (Icc (-(W.T / 8)) (W.T / 8)).indicator (W.defMaj (E.P1 + 1) C (Γ ^ (-N)))
            ((r - r₀) / F.wL n ^ 2) := fun r hr => by
      unfold cval
      rw [dif_pos hne]
      congr 1
      rw [indicator_of_mem]
      rw [hWT, mem_Icc, le_div_iff₀ (pow_pos hwL 2), div_le_iff₀ (pow_pos hwL 2)]
      unfold δL at hτ₀ hr
      constructor <;> nlinarith [hr.1, hr.2, hτ₀.1, hτ₀.2]
    have hgm : Measurable ((Icc (-(W.T / 8)) (W.T / 8)).indicator (W.defMaj (E.P1 + 1) C (Γ ^ (-N)))) :=
      (NormWindow.measurable_defMaj _ _ _ _).indicator measurableSet_Icc
    calc ∫⁻ r in Ico (F.τ n k) (F.τ n k + F.δL n), F.cval E hM hL hΓ hN hC hL0 n i k r
        = ∫⁻ r in Ico (F.τ n k) (F.τ n k + F.δL n), ENNReal.ofReal (F.epsL n / F.wL n)
          * (Icc (-(W.T / 8)) (W.T / 8)).indicator (W.defMaj (E.P1 + 1) C (Γ ^ (-N)))
            ((r - r₀) / F.wL n ^ 2) := setLIntegral_congr_fun measurableSet_Ico hslab
      _ ≤ ∫⁻ r, ENNReal.ofReal (F.epsL n / F.wL n)
          * (Icc (-(W.T / 8)) (W.T / 8)).indicator (W.defMaj (E.P1 + 1) C (Γ ^ (-N)))
            ((r - r₀) / F.wL n ^ 2) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (F.epsL n / F.wL n) * (ENNReal.ofReal (F.wL n ^ 2)
          * ∫⁻ s, (Icc (-(W.T / 8)) (W.T / 8)).indicator (W.defMaj (E.P1 + 1) C (Γ ^ (-N))) s) := by
        rw [lintegral_const_mul _ (f := fun r => (Icc (-(W.T / 8)) (W.T / 8)).indicator
            (W.defMaj (E.P1 + 1) C (Γ ^ (-N))) ((r - r₀) / F.wL n ^ 2))
            (hgm.comp ((measurable_id.sub_const _).div_const _)),
          lintegral_affine hgm (pow_pos hwL 2)]
      _ ≤ ENNReal.ofReal (F.epsL n / F.wL n) * (ENNReal.ofReal (F.wL n ^ 2)
          * ENNReal.ofReal (explT Γ (E.P1 + 1) C (Γ ^ (-N)) (F.TL n))) := by
        rw [lintegral_indicator measurableSet_Icc, ← hWT]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (defMaj_explT W hP0 hPC hNC hΓ hθ0 le_rfl))
      _ = ENNReal.ofReal X := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [X]; field_simp
  -- sum over the cells
  have hK1 : ((K + 1 : ℕ) : ℝ) ≤ (t₁ - t₀) / F.δL n + 1 := by
    push_cast; have := Nat.floor_le (div_nonneg (by linarith) hδ.le : 0 ≤ (t₁ - t₀) / F.δL n)
    linarith
  have hI1 : ((I + 1 : ℕ) : ℝ) ≤ Φ.L t₀ / F.σL n + 1 := by
    push_cast; have := Nat.floor_le (div_nonneg hL0' hσ.le)
    linarith
  have hA : 0 ≤ (t₁ - t₀) / F.δL n + 1 := by
    have := div_nonneg (by linarith : (0 : ℝ) ≤ t₁ - t₀) hδ.le; linarith
  have hB : 0 ≤ Φ.L t₀ / F.σL n + 1 := by have := div_nonneg hL0' hσ.le; linarith
  calc ∫⁻ r, F.Maj E hM hL hΓ hN hC hL0 n r
      = ∑' k : ℕ, ∫⁻ r, (Ico (F.τ n k) (F.τ n k + F.δL n)).indicator
          (fun r => ∑' i : ℕ, F.cval E hM hL hΓ hN hC hL0 n i k r) r := by
        unfold Maj
        exact lintegral_tsum fun k => ((Measurable.tsum fun i =>
          F.measurable_cval E hM hL hΓ hN hC hL0 n i k).indicator measurableSet_Ico).aemeasurable
    _ = ∑' k : ℕ, ∑' i : ℕ, ∫⁻ r in Ico (F.τ n k) (F.τ n k + F.δL n),
          F.cval E hM hL hΓ hN hC hL0 n i k r := by
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator measurableSet_Ico]
        exact lintegral_tsum fun i => (F.measurable_cval E hM hL hΓ hN hC hL0 n i k).aemeasurable
    _ ≤ ∑' k : ℕ, ∑' i : ℕ, (if k ≤ K then (if i ≤ I then ENNReal.ofReal X else 0) else 0) := by
        refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun i => ?_
        refine (hcell i k).trans (le_of_eq ?_)
        by_cases hk : k ≤ K <;> by_cases hi : i ≤ I <;> simp [hk, hi]
    _ = ∑' k : ℕ, (if k ≤ K then ((I + 1 : ℕ) : ENNReal) * ENNReal.ofReal X else 0) := by
        refine tsum_congr fun k => ?_
        by_cases hk : k ≤ K
        · simp only [if_pos hk]; exact tsum_ite_le_nat I _
        · simp [hk]
    _ = ((K + 1 : ℕ) : ENNReal) * (((I + 1 : ℕ) : ENNReal) * ENNReal.ofReal X) := tsum_ite_le_nat K _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hK1 hI1 (by positivity) hA) hX

end PatchFamily

/-- **The trichotomy at every level** (`thm:windows` (d), from `finite_window`): for `Γ` large,
every flow patch is moderate, regular or flat at its centre. -/
theorem trichotomy_all (E : Expo) : ∃ Γ0 : ℝ, ∀ {Φ : OmegaFlow} {Γ : ℝ}, Γ0 ≤ Γ →
    ∀ P : FlowPatch Φ Γ, FlowPatch.IsModerate E P ∨ FlowPatch.IsRegular E P ∨ FlowPatch.IsFlat E P := by
  obtain ⟨Γ0, hfin⟩ := finite_window (by linarith [E.hP3]) E.h23 E.h12 E.hN
  exact ⟨Γ0, fun hΓ P => FlowPatch.trichotomy E P hfin hΓ⟩

end Untwisting
