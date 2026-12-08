import UntwistingLean.FlowOneMin
import UntwistingLean.FlowShift
import UntwistingLean.ChargedNumerics
import UntwistingLean.Charging

/-!
# A charged minimum in its own window (Step 3 on the flow, part (D)/(E))

Let `P` be a flow patch centred at `(q, r)` (`q = y(x_c)`, `r = t_c`), let `q` be a local minimum of
`κ(·, r)`, and suppose the centre is *regular* at the patch's level. Recentre the window at its
centre (`cD`). Then (`centre_*`) the recentred point is `(q, r)`, its normal form holds, and its
normalised slope is `b̂ = (w/ε)|ψ_s| = |ac 0 1| ≥ Γ^{-P₁}`; with the numerics of
`ChargedNumerics.lean`, `charged_entry` gives the charging arc `[a, b]` (material), the Dirichlet
arc `[aD, bD]` strictly inside it, the monotonicity of `κ` on the arc, and the one-minimum estimate
`∫_{[a,b]} Fsf ≤ ∫_{[aD,bD]} Gd + c`, with the explicit charge `c` of `one_min`.
-/

open Set Metric Real MeasureTheory

namespace Untwisting

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

lemma h00 : |(0 : ℝ)| ≤ P.window.T / 4 ∧ |(0 : ℝ)| ≤ 1 / 4 := by
  have := P.window.T_pos
  rw [abs_zero]; exact ⟨by positivity, by norm_num⟩

/-- The recentring of the window at its centre. -/
noncomputable def cD : RecData P.window := P.window.recAt P.h00

lemma cD_spec : P.cD.σ0 = 0 ∧ P.cD.q = 0 ∧ P.cD.c0 = P.window.cn 0 0 := P.window.recAt_spec P.h00

lemma xr_cD : P.xr P.cD 0 = P.y P.xc := by
  rw [P.xr_zero, P.cD_spec.2.1, mul_zero, add_zero]

lemma tr_cD : P.tr P.cD = P.tc := by
  simp only [tr, P.cD_spec.1, mul_zero, add_zero]

lemma hc_cD : P.cD.c0 = -Complex.I * (‖P.window.ψ ((P.cD.q : ℂ), (P.cD.σ0 : ℂ))‖ : ℂ)
    / P.window.ψ ((P.cD.q : ℂ), (P.cD.σ0 : ℂ)) := by
  rw [P.cD_spec.2.2, P.cD_spec.1, P.cD_spec.2.1]; rfl

/-- The normalised slope at the centre is the window's first Taylor coefficient. -/
lemma ac1_eq : ‖P.window.ac 0 1‖ = P.w / P.ε * Φ.slope (P.y P.xc) P.tc := by
  have hmem : ((0 : ℂ), (0 : ℂ)) ∈ Upoly P.window.T :=
    ⟨mem_ball_self one_pos, mem_ball_self P.window.T_pos⟩
  have e1 : P.window.ac 0 1 = pξ P.window.ψ (0, 0) := by
    rw [NormWindow.ac, iteratedDeriv_one]
    exact deriv_slice_ξ P.window.aψ hmem
  have e2 := P.pxi_at P.cD
  rw [P.cD_spec.2.1, P.cD_spec.1, Complex.ofReal_zero, P.xr_cD, P.tr_cD, div_self
    (Φ.hν _ _ P.tc_mem).ne', mul_one] at e2
  rw [e1, e2]

lemma k_eq : ‖P.window.ψ (0, 0)‖ = Φ.κ (P.y P.xc) P.tc / P.ε := window_center_norm P

lemma hcrit_cD (hmin : IsLocalMin (fun x => Φ.κ x P.tc) (P.y P.xc)) :
    Φ.κs (P.xr P.cD 0) (P.tr P.cD) = 0 := by
  rw [P.xr_cD, P.tr_cD]
  have hd := Φ.hxκ (P.y P.xc) P.tc P.tc_mem
  have h0 := hmin.hasDerivAt_eq_zero hd
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (Φ.hν _ _ P.tc_mem).ne'
  · exact h

variable (D : RecData P.window)

/-- The recentred coordinate is strictly increasing in the material coordinate. -/
lemma xr_lt {s₁ s₂ : ℝ} (h1 : |s₁| < NormWindow.lamR) (h2 : |s₂| < NormWindow.lamR) (h : s₁ < s₂) :
    P.xr D s₁ < P.xr D s₂ := by
  have hm := Φ.strictMono_S (P.tr_mem D)
  refine hm.lt_iff_lt.1 ?_
  show Φ.S (P.xr D s₁) (P.tr D) < Φ.S (P.xr D s₂) (P.tr D)
  rw [P.S_rec D h1, P.S_rec D h2]
  have := P.hw
  nlinarith

lemma xr_le {s₁ s₂ : ℝ} (h1 : |s₁| < NormWindow.lamR) (h2 : |s₂| < NormWindow.lamR) (h : s₁ ≤ s₂) :
    P.xr D s₁ ≤ P.xr D s₂ := by
  rcases h.lt_or_eq with h | h
  · exact (P.xr_lt D h1 h2 h).le
  · rw [h]

/-- Monotonicity in the recentred coordinate transfers to the material coordinate. -/
lemma mono_material {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < NormWindow.lamR)
    (h : StrictMonoOn (fun s => Φ.κ (P.xr D s) (P.tr D)) (Icc 0 ρ)) :
    StrictMonoOn (fun x => Φ.κ x (P.tr D)) (Icc (P.xr D 0) (P.xr D ρ)) := by
  have hw := P.hw
  have hm := Φ.strictMono_S (P.tr_mem D)
  have hρa : |ρ| < NormWindow.lamR := by rwa [abs_of_nonneg hρ0]
  have hSρ := P.S_rec D hρa
  intro x1 hx1 x2 hx2 h12
  have hS : ∀ x ∈ Icc (P.xr D 0) (P.xr D ρ),
      0 ≤ Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D) ∧
        Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D) ≤ P.w * ρ := fun x hx => by
    have a1 : Φ.S (P.xr D 0) (P.tr D) ≤ Φ.S x (P.tr D) := hm.monotone hx.1
    have a2 : Φ.S x (P.tr D) ≤ Φ.S (P.xr D ρ) (P.tr D) := hm.monotone hx.2
    constructor <;> linarith
  have hlt : ∀ x ∈ Icc (P.xr D 0) (P.xr D ρ),
      |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| < P.w * NormWindow.lamR := fun x hx => by
    obtain ⟨a1, a2⟩ := hS x hx
    rw [abs_of_nonneg a1]; nlinarith
  set s1 := (Φ.S x1 (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w
  set s2 := (Φ.S x2 (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w
  have e1 : P.xr D s1 = x1 := P.xr_S D (hlt x1 hx1)
  have e2 : P.xr D s2 = x2 := P.xr_S D (hlt x2 hx2)
  have hs1 : s1 ∈ Icc 0 ρ := ⟨div_nonneg (hS x1 hx1).1 hw.le,
    by rw [div_le_iff₀ hw]; linarith [(hS x1 hx1).2]⟩
  have hs2 : s2 ∈ Icc 0 ρ := ⟨div_nonneg (hS x2 hx2).1 hw.le,
    by rw [div_le_iff₀ hw]; linarith [(hS x2 hx2).2]⟩
  have hs12 : s1 < s2 := by
    have : Φ.S x1 (P.tr D) < Φ.S x2 (P.tr D) := hm h12
    exact div_lt_div_of_pos_right (by linarith) hw
  have := h hs1 hs2 hs12
  simp only [e1, e2] at this
  exact this

lemma anti_material {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < NormWindow.lamR)
    (h : StrictAntiOn (fun s => Φ.κ (P.xr D s) (P.tr D)) (Icc (-ρ) 0)) :
    StrictAntiOn (fun x => Φ.κ x (P.tr D)) (Icc (P.xr D (-ρ)) (P.xr D 0)) := by
  have hw := P.hw
  have hm := Φ.strictMono_S (P.tr_mem D)
  have hρa : |-ρ| < NormWindow.lamR := by rwa [abs_neg, abs_of_nonneg hρ0]
  have hSρ := P.S_rec D hρa
  intro x1 hx1 x2 hx2 h12
  have hS : ∀ x ∈ Icc (P.xr D (-ρ)) (P.xr D 0),
      -(P.w * ρ) ≤ Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D) ∧
        Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D) ≤ 0 := fun x hx => by
    have a1 : Φ.S (P.xr D (-ρ)) (P.tr D) ≤ Φ.S x (P.tr D) := hm.monotone hx.1
    have a2 : Φ.S x (P.tr D) ≤ Φ.S (P.xr D 0) (P.tr D) := hm.monotone hx.2
    constructor <;> linarith
  have hlt : ∀ x ∈ Icc (P.xr D (-ρ)) (P.xr D 0),
      |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| < P.w * NormWindow.lamR := fun x hx => by
    obtain ⟨a1, a2⟩ := hS x hx
    rw [abs_of_nonpos a2]; nlinarith
  set s1 := (Φ.S x1 (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w
  set s2 := (Φ.S x2 (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w
  have e1 : P.xr D s1 = x1 := P.xr_S D (hlt x1 hx1)
  have e2 : P.xr D s2 = x2 := P.xr_S D (hlt x2 hx2)
  have hs1 : s1 ∈ Icc (-ρ) 0 := ⟨by rw [le_div_iff₀ hw]; linarith [(hS x1 hx1).1],
    div_nonpos_of_nonpos_of_nonneg (hS x1 hx1).2 hw.le⟩
  have hs2 : s2 ∈ Icc (-ρ) 0 := ⟨by rw [le_div_iff₀ hw]; linarith [(hS x2 hx2).1],
    div_nonpos_of_nonpos_of_nonneg (hS x2 hx2).2 hw.le⟩
  have hs12 : s1 < s2 := by
    have : Φ.S x1 (P.tr D) < Φ.S x2 (P.tr D) := hm h12
    exact div_lt_div_of_pos_right (by linarith) hw
  have := h hs1 hs2 hs12
  simp only [e1, e2] at this
  exact this

omit D

/-- The normalised slope at the centre. -/
noncomputable def bh : ℝ := P.w / P.ε * Φ.slope (P.y P.xc) P.tc
/-- The normalised gap at the centre. -/
noncomputable def kk : ℝ := Φ.κ (P.y P.xc) P.tc / P.ε
/-- The radius of the charging arc, in recentred units. -/
noncomputable def ρA : ℝ := NormWindow.lamR * (NormWindow.lamR ^ 2 * P.bh / (4 * 48))
/-- The radius of the Dirichlet arc, in recentred units. -/
noncomputable def RD (C : ℝ) : ℝ :=
  NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR * P.kk) * Γ ^ (-C)))
/-- The radius of the window's weighted-dissipation range, in recentred units. -/
noncomputable def RI (N : ℝ) : ℝ :=
  max (log (1 / (NormWindow.lamR * P.kk)) * P.kk / P.bh) (2 * Γ ^ (-N) / P.bh)

/-- The real local weighted dissipation (scale `(ε, w)`) of the centre. -/
noncomputable def Iloc (N : ℝ) : ℝ :=
  Φ.locInt (fun x => Φ.iiN P.ε P.w x P.tc) (P.y P.xc) P.tc (P.w * P.RI N)
/-- The real local Dirichlet term of the centre. -/
noncomputable def Dloc (C : ℝ) : ℝ :=
  Φ.locInt (fun x => Φ.dirN x P.tc) (P.y P.xc) P.tc (P.w * P.RD C)

/-- The centre is a *deficit*: it is super-flat at the patch's level (`κ̂ < Γ^{-N}`) and its local
weighted dissipation exceeds its local Dirichlet term by more than `L |ψ_s|`. -/
def IsDeficit (N C L : ℝ) : Prop :=
  P.kk < Γ ^ (-N) ∧ L * Φ.slope (P.y P.xc) P.tc < P.Iloc N - P.Dloc C

/-- The charge of the centre. -/
noncomputable def charge (N C L : ℝ) : ENNReal := by
  classical
  exact ENNReal.ofReal (Φ.slope (P.y P.xc) P.tc
      * (L + 40 * (log 8 + 3 * log (1 / Γ ^ (-N)) + max (log (1 / (P.ε ^ 2 * P.w))) 0)))
    + if P.IsDeficit N C L then ENNReal.ofReal (P.Iloc N) else 0

lemma P1_ge (E : Expo) : 3 ≤ E.P1 := by
  have := E.hP3; have := E.h23; have := E.h12; linarith

set_option maxHeartbeats 1000000 in
/-- **A charged minimum in its own window**: charging arc, Dirichlet arc inside it, monotonicity,
and the one-minimum estimate, all in material coordinates at the centre time. -/
theorem charged_entry (E : Expo) (hΓ : 1e27 ≤ Γ) (hreg : IsRegular E P)
    (hmin : IsLocalMin (fun x => Φ.κ x P.tc) (P.y P.xc)) {N C L θ : ℝ} (hN : E.N0 ≤ N)
    (hC : 0 ≤ C) (hL : 0 ≤ L) :
    P.xr P.cD (-P.ρA) < P.y P.xc ∧ P.y P.xc < P.xr P.cD P.ρA ∧
      P.xr P.cD (-P.ρA) < P.xr P.cD (-P.RD C) ∧ P.xr P.cD (P.RD C) < P.xr P.cD P.ρA ∧
      StrictMonoOn (fun x => Φ.κ x P.tc) (Icc (P.y P.xc) (P.xr P.cD P.ρA)) ∧
      StrictAntiOn (fun x => Φ.κ x P.tc) (Icc (P.xr P.cD (-P.ρA)) (P.y P.xc)) ∧
      ∫⁻ x in Icc (P.xr P.cD (-P.ρA)) (P.xr P.cD P.ρA), Φ.Fsf θ P.tc x
        ≤ (∫⁻ x in Icc (P.xr P.cD (-P.RD C)) (P.xr P.cD (P.RD C)), Φ.Gd P.tc x) + P.charge N C L := by
  set D := P.cD with hDdef
  have hx0 := P.xr_cD
  have htr := P.tr_cD
  have hε := P.hε
  have hw := P.hw
  have hl := RecData.lamR_pos
  have hlv : NormWindow.lamR = 1 / 32 := rfl
  have hΓ0 : 0 < Γ := by linarith
  -- the numerics
  have hk0 : 0 < P.kk := by have := Φ.hκ (P.y P.xc) P.tc P.tc_mem; unfold kk; positivity
  have hk : P.kk < Γ ^ (-E.N0) := by rw [kk, ← P.k_eq]; exact hreg.1
  have hb : Γ ^ (-E.P1) ≤ P.bh := by rw [bh, ← P.ac1_eq]; exact hreg.2
  have hP1 := P1_ge E
  have hN0 := E.hN1
  have small := cn_small hΓ hk0 hk hb hP1 hN0
  have range := cn_range (N := N) hΓ hk0 hk hb hP1 hN0 hN
  have dir := cn_dir hΓ hk0 hk hb hP1 hN0 hC
  have hc := P.hc_cD
  have hcrit := P.hcrit_cD hmin
  have hsmall' : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      < (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48) := by
    rw [hx0, htr]; exact small
  have hb6 := P.slope'_le D hc hcrit
  rw [hx0, htr] at hb6
  have hbh0 : 0 < P.bh := by have := Φ.slope_pos (x := P.y P.xc) P.tc_mem; unfold bh; positivity
  have hρ0 : 0 ≤ P.ρA := by unfold ρA; positivity
  have hρl : P.ρA < NormWindow.lamR := by
    unfold ρA
    calc NormWindow.lamR * (NormWindow.lamR ^ 2 * P.bh / (4 * 48)) < NormWindow.lamR * 1 :=
          mul_lt_mul_of_pos_left (by rw [div_lt_one (by norm_num)]; unfold bh; linarith) hl
      _ = _ := mul_one _
  have hRD0 : 0 ≤ P.RD C := by unfold RD; positivity
  have hRDρ : P.RD C < P.ρA := dir
  have hRDl : P.RD C < NormWindow.lamR := lt_trans hRDρ hρl
  have habs : ∀ s, 0 ≤ s → s < NormWindow.lamR → |s| < NormWindow.lamR ∧ |-s| < NormWindow.lamR :=
    fun s h0 h1 => ⟨by rwa [abs_of_nonneg h0], by rwa [abs_neg, abs_of_nonneg h0]⟩
  have h0l : |(0 : ℝ)| < NormWindow.lamR := by rw [abs_zero]; exact hl
  -- monotonicity in the recentred coordinate
  obtain ⟨hmo, han⟩ := P.real_monotone D hc hcrit hsmall'
  have eρ : NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
      / (4 * 48)) = P.ρA := by rw [hx0, htr]; rfl
  have hmo' : StrictMonoOn (fun s => Φ.κ (P.xr D s) (P.tr D)) (Icc 0 P.ρA) := by
    intro s1 hs1 s2 hs2 h12
    have a1 : s1 / NormWindow.lamR ∈ Icc 0 (NormWindow.lamR ^ 2
        * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48)) := by
      refine ⟨div_nonneg hs1.1 hl.le, ?_⟩
      rw [div_le_iff₀ hl, mul_comm, eρ]; exact hs1.2
    have a2 : s2 / NormWindow.lamR ∈ Icc 0 (NormWindow.lamR ^ 2
        * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48)) := by
      refine ⟨div_nonneg hs2.1 hl.le, ?_⟩
      rw [div_le_iff₀ hl, mul_comm, eρ]; exact hs2.2
    have := hmo a1 a2 (div_lt_div_of_pos_right h12 hl)
    simpa [RecData.mul_div_lam] using this
  have han' : StrictAntiOn (fun s => Φ.κ (P.xr D s) (P.tr D)) (Icc (-P.ρA) 0) := by
    intro s1 hs1 s2 hs2 h12
    have a1 : s1 / NormWindow.lamR ∈ Icc (-(NormWindow.lamR ^ 2
        * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48))) 0 := by
      refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hs1.2 hl.le⟩
      rw [le_div_iff₀ hl, neg_mul, mul_comm, eρ]; exact hs1.1
    have a2 : s2 / NormWindow.lamR ∈ Icc (-(NormWindow.lamR ^ 2
        * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48))) 0 := by
      refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hs2.2 hl.le⟩
      rw [le_div_iff₀ hl, neg_mul, mul_comm, eρ]; exact hs2.1
    have := han a1 a2 (div_lt_div_of_pos_right h12 hl)
    simpa [RecData.mul_div_lam] using this
  have hM := P.mono_material D hρ0 hρl hmo'
  have hA := P.anti_material D hρ0 hρl han'
  rw [hx0, htr] at hM hA
  -- the one-minimum estimate
  have hη : 0 < Γ ^ (-N) := Real.rpow_pos_of_pos hΓ0 _
  have hη1 : Γ ^ (-N) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
    have := P1_ge E; have := E.hN1; linarith)
  have hRη : 2 * Γ ^ (-N) / (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) ≤ P.RI N := by
    rw [hx0, htr]; exact le_max_right _ _
  have h1 := P.one_min D hc hcrit (θ := θ) hη hη1 hsmall' hRη range hRD0 hRDl hL
  rw [eρ, P.ball_eq D hρ0 hρl] at h1
  unfold OmegaFlow.locE at h1
  rw [P.ball_eq D hRD0 hRDl] at h1
  rw [hx0, htr] at h1
  refine ⟨?_, ?_, ?_, ?_, hM, hA, ?_⟩
  · rw [← hx0]; exact P.xr_lt D (habs _ hρ0 hρl).2 h0l (by linarith)
  · rw [← hx0]; exact P.xr_lt D h0l (habs _ hρ0 hρl).1 (by linarith)
  · exact P.xr_lt D (habs _ hρ0 hρl).2 (habs _ hRD0 hRDl).2 (by linarith)
  · exact P.xr_lt D (habs _ hRD0 hRDl).1 (habs _ hρ0 hρl).1 hRDρ
  · by_cases hfar : Γ ^ (-N) ≤ P.kk
    · -- the whole arc is above the normalised threshold: no window integral
      have hfloor : ∀ s, |s| ≤ NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε
          * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48)) → P.ε * Γ ^ (-N) ≤ Φ.κ (P.xr D s) (P.tr D) := by
        intro s hs
        rw [eρ] at hs
        have hsl : |s| < NormWindow.lamR := lt_of_le_of_lt hs hρl
        have hq : P.ε * Γ ^ (-N) ≤ Φ.κ (P.y P.xc) P.tc := by
          have : Γ ^ (-N) ≤ Φ.κ (P.y P.xc) P.tc / P.ε := hfar
          rw [le_div_iff₀ hε] at this; linarith
        rw [htr]
        rcases le_total 0 s with h0 | h0
        · have hmem : P.xr D s ∈ Icc (P.y P.xc) (P.xr D P.ρA) := by
            rw [← hx0]
            exact ⟨P.xr_le D h0l hsl h0, P.xr_le D hsl (habs _ hρ0 hρl).1 (abs_le.1 hs).2⟩
          have := hM.monotoneOn ⟨le_rfl, hmem.1.trans hmem.2⟩ hmem hmem.1
          linarith
        · have hmem : P.xr D s ∈ Icc (P.xr D (-P.ρA)) (P.y P.xc) := by
            rw [← hx0]
            exact ⟨P.xr_le D (habs _ hρ0 hρl).2 hsl (abs_le.1 hs).1, P.xr_le D hsl h0l h0⟩
          have := hA.antitoneOn hmem ⟨hmem.1.trans hmem.2, le_rfl⟩ hmem.2
          linarith
      have hf := P.one_min_far D hc hcrit (θ := θ) hη hη1 hsmall'.le (by rw [eρ]; exact hρl) hfloor
      rw [eρ, P.ball_eq D hρ0 hρl, hx0, htr] at hf
      refine hf.trans (le_trans ?_ le_add_self)
      unfold charge
      refine le_trans ?_ le_self_add
      refine ENNReal.ofReal_le_ofReal ?_
      have hsl := Φ.slope_pos (x := P.y P.xc) P.tc_mem
      have hK0 : 0 ≤ log 8 + 3 * log (1 / Γ ^ (-N)) + max (log (1 / (P.ε ^ 2 * P.w))) 0 := by
        have : 0 ≤ log (1 / Γ ^ (-N)) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
        have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
        have := le_max_right (log (1 / (P.ε ^ 2 * P.w))) 0
        linarith
      nlinarith
    · push Not at hfar
      calc ∫⁻ x in Icc (P.xr D (-P.ρA)) (P.xr D P.ρA), Φ.Fsf θ P.tc x
          ≤ _ := h1
        _ = _ := by
            simp only [charge, IsDeficit, Iloc, Dloc, OmegaFlow.Gd, hfar, true_and]
            rw [add_assoc]

/-- The radius of the doubled core, in recentred units. -/
noncomputable def Rc : ℝ := 2 * P.kk / P.bh

set_option maxHeartbeats 1000000 in
/-- **The doubled core of a charged minimum** lies strictly inside its charging arc and dissipates
at least `1.5 |ψ_s|` (`lem:slopes` (i), one minimum). -/
theorem charged_core (E : Expo) (hΓ : 1e27 ≤ Γ) (hreg : IsRegular E P)
    (hmin : IsLocalMin (fun x => Φ.κ x P.tc) (P.y P.xc)) :
    P.xr P.cD (-P.ρA) < P.xr P.cD (-P.Rc) ∧ P.xr P.cD P.Rc < P.xr P.cD P.ρA ∧
      ENNReal.ofReal (1.5 * Φ.slope (P.y P.xc) P.tc)
        ≤ ∫⁻ x in Icc (P.xr P.cD (-P.Rc)) (P.xr P.cD P.Rc),
            ENNReal.ofReal (Φ.dissN x P.tc * Φ.ν x P.tc) := by
  set D := P.cD with hDdef
  have hx0 := P.xr_cD
  have htr := P.tr_cD
  have hε := P.hε
  have hw := P.hw
  have hl := RecData.lamR_pos
  have hk0 : 0 < P.kk := by have := Φ.hκ (P.y P.xc) P.tc P.tc_mem; unfold kk; positivity
  have hk : P.kk < Γ ^ (-E.N0) := by rw [kk, ← P.k_eq]; exact hreg.1
  have hb : Γ ^ (-E.P1) ≤ P.bh := by rw [bh, ← P.ac1_eq]; exact hreg.2
  have hP1 := P1_ge E
  have hN0 := E.hN1
  have hbh0 : 0 < P.bh := by have := Φ.slope_pos (x := P.y P.xc) P.tc_mem; unfold bh; positivity
  have hin := cn_core_in hΓ hk0 hk hb hP1 hN0
  have hc := P.hc_cD
  have hcrit := P.hcrit_cD hmin
  obtain ⟨hd3, hd4⟩ := cn_core hΓ hk0 hk hb hP1 hN0
  have hρl : P.ρA < NormWindow.lamR := by
    have hb6 := P.slope'_le D hc hcrit
    rw [hx0, htr] at hb6
    unfold ρA
    calc NormWindow.lamR * (NormWindow.lamR ^ 2 * P.bh / (4 * 48)) < NormWindow.lamR * 1 :=
          mul_lt_mul_of_pos_left (by rw [div_lt_one (by norm_num)]; unfold bh; linarith) hl
      _ = _ := mul_one _
  have hRc0 : 0 ≤ P.Rc := by unfold Rc; positivity
  have hRcρ : P.Rc < P.ρA := hin
  have hRcl : P.Rc < NormWindow.lamR := lt_trans hRcρ hρl
  have hρ0 : 0 ≤ P.ρA := le_trans hRc0 hRcρ.le
  have habs : ∀ s, 0 ≤ s → s < NormWindow.lamR → |s| < NormWindow.lamR ∧ |-s| < NormWindow.lamR :=
    fun s h0 h1 => ⟨by rwa [abs_of_nonneg h0], by rwa [abs_neg, abs_of_nonneg h0]⟩
  refine ⟨P.xr_lt D (habs _ hρ0 hρl).2 (habs _ hRc0 hRcl).2 (by linarith),
    P.xr_lt D (habs _ hRc0 hRcl).1 (habs _ hρ0 hρl).1 hRcρ, ?_⟩
  have h1 := P.real_core D hc hcrit (by rw [hx0, htr]; exact hd3) (by rw [hx0, htr]; exact hd4)
  rw [hx0, htr] at h1
  have er : 2 * Φ.κ (P.y P.xc) P.tc / Φ.slope (P.y P.xc) P.tc = P.w * P.Rc := by
    unfold Rc kk bh; field_simp
  rw [er] at h1
  have he := P.locE_eq D (Φ.continuous_dissN (P.tr_mem D)) (P.dissN_nonneg D) hRc0 hRcl
  rw [hx0, htr] at he
  unfold OmegaFlow.locE at he
  rw [← hx0, ← htr, P.ball_eq D hRc0 hRcl, hx0, htr] at he
  rw [he]
  exact ENNReal.ofReal_le_ofReal h1

variable (D : RecData P.window) in
/-- The arclength of `[x(-c), x(c)]` is `2wc`. -/
lemma arc_length {c : ℝ} (hc0 : 0 ≤ c) (hc : c < NormWindow.lamR) :
    ∫⁻ x in Icc (P.xr D (-c)) (P.xr D c), ENNReal.ofReal (Φ.ν x (P.tr D))
      = ENNReal.ofReal (2 * (P.w * c)) := by
  have h := P.locE_eq D (f := fun _ => 1) continuous_const (fun _ => zero_le_one) hc0 hc
  unfold OmegaFlow.locE at h
  rw [P.ball_eq D hc0 hc] at h
  simp only [one_mul] at h
  rw [h, P.locInt_rec D continuous_const hc0 hc]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1; ring

lemma ρA_bounds (E : Expo) (hreg : IsRegular E P)
    (hmin : IsLocalMin (fun x => Φ.κ x P.tc) (P.y P.xc)) :
    0 < P.ρA ∧ P.ρA < NormWindow.lamR := by
  have hl := RecData.lamR_pos
  have hc := P.hc_cD
  have hcrit := P.hcrit_cD hmin
  have hb6 := P.slope'_le P.cD hc hcrit
  rw [P.xr_cD, P.tr_cD] at hb6
  have hbh0 : 0 < P.bh := by
    have := Φ.slope_pos (x := P.y P.xc) P.tc_mem; have := P.hε; have := P.hw; unfold bh; positivity
  refine ⟨by unfold ρA; positivity, ?_⟩
  unfold ρA
  calc NormWindow.lamR * (NormWindow.lamR ^ 2 * P.bh / (4 * 48)) < NormWindow.lamR * 1 :=
        mul_lt_mul_of_pos_left (by rw [div_lt_one (by norm_num)]; unfold bh; linarith) hl
    _ = _ := mul_one _

/-- The slope in terms of the arc radius: `|ψ_s| = (192 ε/(λ³ w²)) · (w ρ_A)`. -/
lemma slope_eq_ρA : Φ.slope (P.y P.xc) P.tc
    = 192 * P.ε / (NormWindow.lamR ^ 3 * P.w ^ 2) * (P.w * P.ρA) := by
  have := P.hε; have := P.hw; have := RecData.lamR_pos
  unfold ρA bh; field_simp; ring

end FlowPatch

end Untwisting
