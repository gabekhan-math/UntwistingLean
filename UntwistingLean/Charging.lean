import UntwistingLean.FlowOneMin
import UntwistingLean.DisjointArcs

/-!
# The covering at one time (Part 2 of `sec:proof`, abstract form)

A *charging system* at time `r` is a 1-periodic set `Q` of points, each with a material interval
`[a q, b q]` (its charging arc) on which `κ(·, r)` strictly increases away from `q`, a sub-interval
`[aD q, bD q]` strictly inside it (its Dirichlet arc), and a charge `c q` such that the weighted
dissipation at super-flat points of the arc is at most the Dirichlet energy of the Dirichlet arc
plus `c q`.

Then (`part2_time`) the weighted dissipation at super-flat points over one period is at most the
Dirichlet energy over one period, plus the charges of the points of `Q` in `(0, 1]`, plus the
weighted dissipation at the *leftover* points (super-flat points in no charging arc).

The arcs are pairwise disjoint (`arcs_disjoint`, the general form of `lem:disjointarcs`), so `Q` is
countable; the periodic sums are unfolded with `lintegral_unfold`.
-/

open Set MeasureTheory Real Filter Topology

namespace Untwisting

/-- `∫_ℝ h = ∑_n ∫_{(0,1]} h(x + n)`. -/
lemma lintegral_unfold (h : ℝ → ENNReal) :
    ∫⁻ x, h x = ∑' n : ℤ, ∫⁻ x in Ioc 0 1, h (x + n) := by
  rw [← setLIntegral_univ, ← iUnion_Ioc_add_intCast (0 : ℝ),
    lintegral_iUnion (fun n => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_intCast (0 : ℝ))]
  refine tsum_congr fun n => ?_
  have hpre : (fun x : ℝ => x + n) ⁻¹' Ioc (0 + (n : ℝ)) (0 + n + 1) = Ioc 0 1 := by
    ext x; simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← hpre]
  exact ((measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) h _).symm

lemma toIocDiv_zero_of_mem {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : toIocDiv one_pos 0 q = 0 := by
  have h1 := toIocMod_add_toIocDiv_zsmul one_pos (0 : ℝ) q
  have h2 : toIocMod one_pos (0 : ℝ) q = q := (toIocMod_eq_self one_pos).2 (by simpa using hq)
  rw [h2, zsmul_one] at h1
  exact_mod_cast (show ((toIocDiv one_pos 0 q : ℤ) : ℝ) = 0 by linarith)

/-- Integer translates of a periodic set, split into a fundamental domain and `ℤ`. -/
noncomputable def periodEquiv (Q : Set ℝ) (hQ : ∀ q ∈ Q, ∀ n : ℤ, q + n ∈ Q) :
    ↥(Q ∩ Ioc 0 1) × ℤ ≃ ↥Q where
  toFun p := ⟨p.1.1 + p.2, hQ _ p.1.2.1 p.2⟩
  invFun q := (⟨q.1 + ((-toIocDiv one_pos 0 q.1 : ℤ) : ℝ), hQ _ q.2 _, by
      have h1 := toIocMod_add_toIocDiv_zsmul one_pos (0 : ℝ) q.1
      have h2 := toIocMod_mem_Ioc one_pos (0 : ℝ) q.1
      rw [zsmul_one] at h1
      have : q.1 + ((-toIocDiv one_pos 0 q.1 : ℤ) : ℝ) = toIocMod one_pos 0 q.1 := by
        push_cast; linarith
      rw [this]; simpa using h2⟩, toIocDiv one_pos 0 q.1)
  left_inv p := by
    obtain ⟨⟨q0, hq0Q, hq0⟩, n⟩ := p
    have h0 := toIocDiv_zero_of_mem hq0
    have hd : toIocDiv one_pos 0 (q0 + n) = n := by
      have := toIocDiv_add_zsmul one_pos (0 : ℝ) q0 n
      rw [zsmul_one, h0, zero_add] at this
      exact this
    refine Prod.ext (Subtype.ext ?_) hd
    show q0 + n + ((-toIocDiv one_pos 0 (q0 + n) : ℤ) : ℝ) = q0
    rw [hd]; push_cast; ring
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    simp only [Subtype.mk.injEq]
    push_cast; ring

/-- **Unfolding a periodic family**: if `H (q + n) (x + n) = H q x`, then summing the integrals over
one period over all of `Q` is summing the integrals over `ℝ` over the points of `Q` in `(0, 1]`. -/
lemma unfold_periodic {Q : Set ℝ} (hQ : ∀ q ∈ Q, ∀ n : ℤ, q + n ∈ Q) {H : ℝ → ℝ → ENNReal}
    (hH : ∀ q ∈ Q, ∀ x : ℝ, ∀ n : ℤ, H (q + n) (x + n) = H q x) :
    ∑' q : ↥Q, ∫⁻ x in Ioc 0 1, H q x = ∑' q : ↥(Q ∩ Ioc 0 1), ∫⁻ x, H q x := by
  have e : ∀ q : ↥(Q ∩ Ioc 0 1), ∫⁻ x, H q x = ∑' n : ℤ, ∫⁻ x in Ioc 0 1, H (q + -n) x := fun q => by
    rw [lintegral_unfold]
    refine tsum_congr fun n => setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have hq' : (q : ℝ) + ((-n : ℤ) : ℝ) ∈ Q := hQ _ q.2.1 (-n)
    have := hH _ hq' x n
    push_cast at this
    push_cast at this
    rw [show q + -(n : ℝ) + n = q by ring] at this
    exact this
  simp_rw [e]
  rw [← tsum_prod, ← (periodEquiv Q hQ).tsum_eq]
  rw [← (Equiv.prodCongr (Equiv.refl _) (Equiv.neg ℤ)).tsum_eq]
  refine tsum_congr fun p => ?_
  simp [periodEquiv]

/-- One side of `lem:disjointarcs` with general endpoints. -/
lemma arcs_disjoint {κ : ℝ → ℝ} {q q' b a' : ℝ} (hqq : q < q')
    (hmono : StrictMonoOn κ (Icc q b)) (hanti' : StrictAntiOn κ (Icc a' q'))
    (hmin : IsLocalMin κ q) (hmin' : IsLocalMin κ q') : b ≤ a' := by
  rcases le_or_gt b q with hb | hb
  · -- a degenerate arc
    rcases le_or_gt q a' with ha | ha
    · linarith
    · have := left_end_ge (ℓ' := q' - a') hqq (by simpa using hanti') hmin
      linarith
  rcases le_or_gt q' a' with ha' | ha'
  · have := right_end_le (ℓ := b - q) hqq (by simpa using hmono) hmin'
    linarith
  have h1 := right_end_le (ℓ := b - q) hqq (by simpa using hmono) hmin'
  have h2 := left_end_ge (ℓ' := q' - a') hqq (by simpa using hanti') hmin
  simp only [add_sub_cancel, sub_sub_cancel] at h1 h2
  by_contra hlt
  push Not at hlt
  set y1 := a' + (b - a') / 3
  set y2 := a' + 2 * (b - a') / 3
  have hy1 : y1 ∈ Icc q b ∧ y1 ∈ Icc a' q' := ⟨⟨by simp only [y1]; linarith, by simp only [y1]; linarith⟩,
    ⟨by simp only [y1]; linarith, by simp only [y1]; linarith⟩⟩
  have hy2 : y2 ∈ Icc q b ∧ y2 ∈ Icc a' q' := ⟨⟨by simp only [y2]; linarith, by simp only [y2]; linarith⟩,
    ⟨by simp only [y2]; linarith, by simp only [y2]; linarith⟩⟩
  have h12 : y1 < y2 := by simp only [y1, y2]; linarith
  have := hmono hy1.1 hy2.1 h12
  have := hanti' hy1.2 hy2.2 h12
  linarith

/-- Strict monotonicity on both sides makes a strict local minimum. -/
lemma isLocalMin_of_arcs {κ : ℝ → ℝ} {a q b : ℝ} (ha : a < q) (hb : q < b)
    (hmono : StrictMonoOn κ (Icc q b)) (hanti : StrictAntiOn κ (Icc a q)) : IsLocalMin κ q := by
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  rcases le_total q y with h | h
  · exact hmono.monotoneOn ⟨le_rfl, hb.le⟩ ⟨h, hy.2.le⟩ h
  · exact hanti.antitoneOn ⟨hy.1.le, h⟩ ⟨ha.le, le_rfl⟩ h

/-- The super-flat weighted-dissipation integrand. -/
noncomputable def OmegaFlow.Fsf (Φ : OmegaFlow) (θ r x : ℝ) : ENNReal :=
  ENNReal.ofReal ((if Φ.κ x r < θ then Φ.IIden x r else 0) * Φ.ν x r)

/-- The Dirichlet integrand. -/
noncomputable def OmegaFlow.Gd (Φ : OmegaFlow) (r x : ℝ) : ENNReal :=
  ENNReal.ofReal (Φ.dirN x r * Φ.ν x r)

lemma OmegaFlow.continuous_IIden (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Continuous fun x => Φ.IIden x r := by
  have hκ := Φ.slice_cont Φ.hcκ hr
  have hτ := Φ.slice_cont Φ.hcτ hr
  unfold OmegaFlow.IIden
  refine (hκ.mul (hτ.pow 2)).mul (Continuous.max ?_ continuous_const)
  refine (Continuous.log (hτ.div (hκ.pow 2) fun x => pow_ne_zero _ (Φ.hκ x r hr).ne') fun x => ?_).sub
    continuous_const
  show Φ.τ x r / Φ.κ x r ^ 2 ≠ 0
  exact div_ne_zero (Φ.hτ x r hr).ne' (pow_ne_zero _ (Φ.hκ x r hr).ne')

lemma OmegaFlow.measurable_Fsf (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (θ : ℝ) :
    Measurable (Φ.Fsf θ r) := by
  unfold OmegaFlow.Fsf
  refine Measurable.ennreal_ofReal (Measurable.mul ?_ (Φ.slice_cont Φ.hcν hr).measurable)
  exact Measurable.ite (measurableSet_lt (Φ.slice_cont Φ.hcκ hr).measurable measurable_const)
    (Φ.continuous_IIden hr).measurable measurable_const

lemma OmegaFlow.measurable_Gd (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Measurable (Φ.Gd r) :=
  ((Φ.continuous_dirN hr).mul (Φ.slice_cont Φ.hcν hr)).measurable.ennreal_ofReal

lemma OmegaFlow.τs_per (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x : ℝ) (n : ℤ) :
    Φ.τs (x + n) r = Φ.τs x r := by
  have hp : Function.Periodic (fun x => Φ.τs x r) 1 := fun x => Φ.hpτs x r hr
  have := (hp.int_mul n) x
  simpa using this

lemma OmegaFlow.Fsf_per (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (θ x : ℝ) (n : ℤ) :
    Φ.Fsf θ r (x + n) = Φ.Fsf θ r x := by
  obtain ⟨h1, h2, h3⟩ := Φ.hper x r hr n
  simp only [OmegaFlow.Fsf, OmegaFlow.IIden, h1, h2, h3]

lemma OmegaFlow.Gd_per (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x : ℝ) (n : ℤ) :
    Φ.Gd r (x + n) = Φ.Gd r x := by
  obtain ⟨h1, h2, h3⟩ := Φ.hper x r hr n
  simp only [OmegaFlow.Gd, OmegaFlow.dirN, h1, h2, h3, Φ.τs_per hr]

/-- A charging system at time `r` with super-flat threshold `θ`. -/
structure ChargingSystem (Φ : OmegaFlow) (r θ : ℝ) where
  Q : Set ℝ
  (a b aD bD : ℝ → ℝ)
  c : ℝ → ENNReal
  hab : ∀ q ∈ Q, a q < q ∧ q < b q
  hD : ∀ q ∈ Q, a q < aD q ∧ bD q < b q
  mono : ∀ q ∈ Q, StrictMonoOn (fun x => Φ.κ x r) (Icc q (b q))
  anti : ∀ q ∈ Q, StrictAntiOn (fun x => Φ.κ x r) (Icc (a q) q)
  per : ∀ q ∈ Q, ∀ n : ℤ, q + n ∈ Q ∧ a (q + n) = a q + n ∧ b (q + n) = b q + n ∧
    aD (q + n) = aD q + n ∧ bD (q + n) = bD q + n
  charge : ∀ q ∈ Q, ∫⁻ x in Icc (a q) (b q), Φ.Fsf θ r x ≤ (∫⁻ x in Icc (aD q) (bD q), Φ.Gd r x) + c q

namespace ChargingSystem
variable {Φ : OmegaFlow} {r θ : ℝ} (S : ChargingSystem Φ r θ)

lemma isLocalMin {q : ℝ} (hq : q ∈ S.Q) : IsLocalMin (fun x => Φ.κ x r) q :=
  isLocalMin_of_arcs (S.hab q hq).1 (S.hab q hq).2 (S.mono q hq) (S.anti q hq)

/-- Distinct arcs meet at most at an endpoint. -/
lemma sep {q q' : ℝ} (hq : q ∈ S.Q) (hq' : q' ∈ S.Q) (hlt : q < q') : S.b q ≤ S.a q' :=
  arcs_disjoint hlt (S.mono q hq) (S.anti q' hq') (S.isLocalMin hq) (S.isLocalMin hq')

lemma pairwiseDisjoint_Ioo : S.Q.PairwiseDisjoint fun q => Ioo (S.a q) (S.b q) := by
  intro q hq q' hq' hne
  simp only [Function.onFun]
  rcases hne.lt_or_gt with h | h
  · have := S.sep hq hq' h
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  · have := S.sep hq' hq h
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]

lemma countable : S.Q.Countable :=
  S.pairwiseDisjoint_Ioo.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    fun q hq => nonempty_Ioo.2 (lt_trans (S.hab q hq).1 (S.hab q hq).2)

/-- The Dirichlet arcs are pairwise disjoint. -/
lemma dir_disjoint {q q' : ℝ} (hq : q ∈ S.Q) (hq' : q' ∈ S.Q) (hne : q ≠ q') :
    Disjoint (Icc (S.aD q) (S.bD q)) (Icc (S.aD q') (S.bD q')) := by
  rcases hne.lt_or_gt with h | h
  · have := S.sep hq hq' h
    have := (S.hD q hq).2; have := (S.hD q' hq').1
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  · have := S.sep hq' hq h
    have := (S.hD q hq).1; have := (S.hD q' hq').2
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]

lemma indicator_per {f : ℝ → ENNReal} (hf : ∀ x : ℝ, ∀ n : ℤ, f (x + n) = f x) {u v : ℝ → ℝ}
    {q : ℝ} {n : ℤ} (hu : u (q + n) = u q + n) (hv : v (q + n) = v q + n) (x : ℝ) :
    (Icc (u (q + n)) (v (q + n))).indicator f (x + n) = (Icc (u q) (v q)).indicator f x := by
  have hmem : x + n ∈ Icc (u (q + n)) (v (q + n)) ↔ x ∈ Icc (u q) (v q) := by
    rw [hu, hv]; simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases hx : x ∈ Icc (u q) (v q)
  · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hf]
  · rw [indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx]

/-- **Part 2 of `sec:proof` at one time.** The weighted dissipation at super-flat points over one
period is at most the Dirichlet energy over one period, plus the charges of the minima in `(0, 1]`,
plus the weighted dissipation at leftover points. -/
theorem part2_time (hr : r ∈ Ico 0 Φ.ω) :
    ∫⁻ x in Ioc 0 1, Φ.Fsf θ r x
      ≤ (∫⁻ x in Ioc 0 1, Φ.Gd r x) + (∑' q : ↥(S.Q ∩ Ioc 0 1), S.c q)
        + ∫⁻ x in Ioc 0 1, (⋃ q ∈ S.Q, Icc (S.a q) (S.b q))ᶜ.indicator (Φ.Fsf θ r) x := by
  have hQc := S.countable
  have : Countable ↥S.Q := hQc.to_subtype
  set U := ⋃ q ∈ S.Q, Icc (S.a q) (S.b q) with hU
  have hUm : MeasurableSet U := MeasurableSet.biUnion hQc fun _ _ => measurableSet_Icc
  have hFm := Φ.measurable_Fsf hr θ
  have hGm := Φ.measurable_Gd hr
  have hQper : ∀ q ∈ S.Q, ∀ n : ℤ, q + n ∈ S.Q := fun q hq n => (S.per q hq n).1
  -- split off the leftover points
  have hsplit : ∫⁻ x in Ioc 0 1, Φ.Fsf θ r x
      = (∫⁻ x in Ioc 0 1, U.indicator (Φ.Fsf θ r) x) + ∫⁻ x in Ioc 0 1, Uᶜ.indicator (Φ.Fsf θ r) x := by
    rw [← lintegral_add_left (μ := volume.restrict (Ioc 0 1)) (hFm.indicator hUm)]
    refine lintegral_congr fun x => ?_
    exact (indicator_self_add_compl_apply U (Φ.Fsf θ r) x).symm
  rw [hsplit]
  refine add_le_add ?_ le_rfl
  -- the covered points
  have hcov : ∀ x, U.indicator (Φ.Fsf θ r) x
      ≤ ∑' q : ↥S.Q, (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
      rw [indicator_of_mem hx]
      calc Φ.Fsf θ r x = (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x := (indicator_of_mem hxq _).symm
        _ ≤ _ := ENNReal.le_tsum (f := fun q : ↥S.Q => (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x)
            ⟨q, hq⟩
    · rw [indicator_of_notMem hx]; exact zero_le
  calc ∫⁻ x in Ioc 0 1, U.indicator (Φ.Fsf θ r) x
      ≤ ∫⁻ x in Ioc 0 1, ∑' q : ↥S.Q, (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x :=
        lintegral_mono hcov
    _ = ∑' q : ↥S.Q, ∫⁻ x in Ioc 0 1, (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x :=
        lintegral_tsum fun q => (hFm.indicator measurableSet_Icc).aemeasurable
    _ = ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x, (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x :=
        unfold_periodic (H := fun q x => (Icc (S.a q) (S.b q)).indicator (Φ.Fsf θ r) x) hQper
          fun q hq x n => indicator_per (Φ.Fsf_per hr θ) (S.per q hq n).2.1 (S.per q hq n).2.2.1 x
    _ = ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (S.a q) (S.b q), Φ.Fsf θ r x :=
        tsum_congr fun q => lintegral_indicator measurableSet_Icc _
    _ ≤ ∑' q : ↥(S.Q ∩ Ioc 0 1), ((∫⁻ x in Icc (S.aD q) (S.bD q), Φ.Gd r x) + S.c q) :=
        ENNReal.tsum_le_tsum fun q => S.charge q q.2.1
    _ = (∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (S.aD q) (S.bD q), Φ.Gd r x)
          + ∑' q : ↥(S.Q ∩ Ioc 0 1), S.c q := ENNReal.tsum_add
    _ ≤ (∫⁻ x in Ioc 0 1, Φ.Gd r x) + ∑' q : ↥(S.Q ∩ Ioc 0 1), S.c q := by
        refine add_le_add ?_ le_rfl
        -- unfold the Dirichlet arcs back over one period; they are disjoint
        calc ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (S.aD q) (S.bD q), Φ.Gd r x
            = ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x, (Icc (S.aD q) (S.bD q)).indicator (Φ.Gd r) x :=
              tsum_congr fun q => (lintegral_indicator measurableSet_Icc _).symm
          _ = ∑' q : ↥S.Q, ∫⁻ x in Ioc 0 1, (Icc (S.aD q) (S.bD q)).indicator (Φ.Gd r) x :=
              (unfold_periodic (H := fun q x => (Icc (S.aD q) (S.bD q)).indicator (Φ.Gd r) x) hQper
                fun q hq x n => indicator_per (Φ.Gd_per hr) (S.per q hq n).2.2.2.1
                  (S.per q hq n).2.2.2.2 x).symm
          _ = ∫⁻ x in Ioc 0 1, ∑' q : ↥S.Q, (Icc (S.aD q) (S.bD q)).indicator (Φ.Gd r) x :=
              (lintegral_tsum fun q => (hGm.indicator measurableSet_Icc).aemeasurable).symm
          _ ≤ ∫⁻ x in Ioc 0 1, Φ.Gd r x := by
              refine lintegral_mono fun x => ?_
              by_cases hx : ∃ q : ↥S.Q, x ∈ Icc (S.aD q) (S.bD q)
              · obtain ⟨q0, hq0⟩ := hx
                rw [tsum_eq_single q0 fun q hq => indicator_of_notMem (fun hxq =>
                  Set.disjoint_left.1 (S.dir_disjoint q.2 q0.2 (fun h => hq (Subtype.ext h))) hxq hq0) _]
                rw [indicator_of_mem hq0]
              · push Not at hx
                rw [ENNReal.tsum_eq_zero.2 fun q => indicator_of_notMem (hx q) _]
                exact zero_le

/-- **Intervals strictly inside the charging arcs, summed over one period**: for a periodic family
of intervals `[u q, v q] ⊂ (a q, b q)` and a periodic measurable `H ≥ 0`, the integrals of `H` over
the intervals of the points of `Q` in `(0, 1]` add up to at most the integral over one period. -/
theorem sum_inner_le (hr : r ∈ Ico 0 Φ.ω) {u v : ℝ → ℝ}
    (huv : ∀ q ∈ S.Q, S.a q < u q ∧ v q < S.b q)
    (hper : ∀ q ∈ S.Q, ∀ n : ℤ, u (q + n) = u q + n ∧ v (q + n) = v q + n)
    {H : ℝ → ENNReal} (hH : Measurable H) (hHper : ∀ x : ℝ, ∀ n : ℤ, H (x + n) = H x) :
    ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (u q) (v q), H x ≤ ∫⁻ x in Ioc 0 1, H x := by
  have hQc := S.countable
  have : Countable ↥S.Q := hQc.to_subtype
  have hQper : ∀ q ∈ S.Q, ∀ n : ℤ, q + n ∈ S.Q := fun q hq n => (S.per q hq n).1
  have hdis : ∀ q ∈ S.Q, ∀ q' ∈ S.Q, q ≠ q' → Disjoint (Icc (u q) (v q)) (Icc (u q') (v q')) := by
    intro q hq q' hq' hne
    rcases hne.lt_or_gt with h | h
    · have := S.sep hq hq' h
      have := (huv q hq).2; have := (huv q' hq').1
      exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
    · have := S.sep hq' hq h
      have := (huv q hq).1; have := (huv q' hq').2
      exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]
  calc ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (u q) (v q), H x
      = ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x, (Icc (u q) (v q)).indicator H x :=
        tsum_congr fun q => (lintegral_indicator measurableSet_Icc _).symm
    _ = ∑' q : ↥S.Q, ∫⁻ x in Ioc 0 1, (Icc (u q) (v q)).indicator H x :=
        (unfold_periodic (H := fun q x => (Icc (u q) (v q)).indicator H x) hQper
          fun q hq x n => indicator_per hHper (hper q hq n).1 (hper q hq n).2 x).symm
    _ = ∫⁻ x in Ioc 0 1, ∑' q : ↥S.Q, (Icc (u q) (v q)).indicator H x :=
        (lintegral_tsum fun q => (hH.indicator measurableSet_Icc).aemeasurable).symm
    _ ≤ ∫⁻ x in Ioc 0 1, H x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ∃ q : ↥S.Q, x ∈ Icc (u q) (v q)
        · obtain ⟨q0, hq0⟩ := hx
          rw [tsum_eq_single q0 fun q hq => indicator_of_notMem (fun hxq =>
            Set.disjoint_left.1 (hdis q q.2 q0 q0.2 (fun h => hq (Subtype.ext h))) hxq hq0) _]
          rw [indicator_of_mem hq0]
        · push Not at hx
          rw [ENNReal.tsum_eq_zero.2 fun q => indicator_of_notMem (hx q) _]
          exact zero_le

end ChargingSystem

end Untwisting
