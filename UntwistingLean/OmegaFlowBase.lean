import Mathlib
import UntwistingLean.FlowFacts
import UntwistingLean.TopLevel
import UntwistingLean.WeakFenchel
import UntwistingLean.ArcEstimate

/-!
# A twisted flow up to its singular time: the structure and basic facts

`OmegaFlow` is a closed twisted curve shortening flow on `[0, ω)` (time derivatives on `(0, ω)`),
in the material-coordinate model of `IntervalFlowE`, whose curvature is unbounded on `[0, ω)`
(`ω` is the singular time). Its fields are the evolution equations of the scalar quantities, with
the evolution of `κ_s` (from (F2) and `[∂_t, ∂_s] = κ² ∂_s`), periodicity, positivity, the unit
tangent with `|T_x| = ν κ` and the closing condition `∫ ν T = 0`. Nothing else is assumed:
`prop:arc` is proved in `ArcFlow.lean` and the weak Fenchel bound `K ≥ 1` in `OmegaFlow.lean`.

* `S_sub_eq`, `St_sub_eq`: `S(x) - S(q) = ∫_q^x ν` and, at interior times,
  `S_t(x) - S_t(q) = -∫_q^x κ² ν` (differentiating under the integral with (F1));
* `F4`: `(S(x) - S(q)) (S_t(x) - S_t(q)) ≤ 0` (at `r = 0` by continuity), and `F3`: distances
  in arclength do not increase (`(S(x) - S(y))²` has non-positive time derivative).
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

/-- A closed twisted curve shortening flow on `[0, ω)` with singular time `ω`. -/
structure OmegaFlow where
  ω : ℝ
  hω : 0 < ω
  (S St ν κ κs κss κsss τ τs τss : ℝ → ℝ → ℝ)
  L : ℝ → ℝ
  hcS : ContinuousOn (Function.uncurry S) (univ ×ˢ Ico 0 ω)
  hcSt : ContinuousOn (Function.uncurry St) (univ ×ˢ Ico 0 ω)
  hcν : ContinuousOn (Function.uncurry ν) (univ ×ˢ Ico 0 ω)
  hcκ : ContinuousOn (Function.uncurry κ) (univ ×ˢ Ico 0 ω)
  hcκs : ContinuousOn (Function.uncurry κs) (univ ×ˢ Ico 0 ω)
  hcκss : ContinuousOn (Function.uncurry κss) (univ ×ˢ Ico 0 ω)
  hcτ : ContinuousOn (Function.uncurry τ) (univ ×ˢ Ico 0 ω)
  hcτs : ContinuousOn (Function.uncurry τs) (univ ×ˢ Ico 0 ω)
  hcτss : ContinuousOn (Function.uncurry τss) (univ ×ˢ Ico 0 ω)
  hν : ∀ x, ∀ r ∈ Ico 0 ω, 0 < ν x r
  hκ : ∀ x, ∀ r ∈ Ico 0 ω, 0 < κ x r
  hτ : ∀ x, ∀ r ∈ Ico 0 ω, 0 < τ x r
  hper : ∀ x, ∀ r ∈ Ico 0 ω, ∀ n : ℤ,
    κ (x + n) r = κ x r ∧ ν (x + n) r = ν x r ∧ τ (x + n) r = τ x r
  hpκs : ∀ x, ∀ r ∈ Ico 0 ω, κs (x + 1) r = κs x r
  hpτs : ∀ x, ∀ r ∈ Ico 0 ω, τs (x + 1) r = τs x r
  hSper : ∀ x, ∀ r ∈ Ico 0 ω, ∀ n : ℤ, S (x + n) r = S x r + n * L r
  hxS : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => S x r) (ν x r) x
  htS : ∀ x, ∀ r ∈ Ioo 0 ω, HasDerivAt (fun r => S x r) (St x r) r
  hxκ : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x
  hxκs : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x
  hxκss : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => κss x r) (ν x r * κsss x r) x
  hxτ : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => τ x r) (ν x r * τs x r) x
  hxτs : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => τs x r) (ν x r * τss x r) x
  hF1 : ∀ x, ∀ r ∈ Ioo 0 ω, HasDerivAt (fun r => ν x r) (-κ x r ^ 2 * ν x r) r
  hF2κ : ∀ x, ∀ r ∈ Ioo 0 ω,
    HasDerivAt (fun r => κ x r) (κss x r + κ x r ^ 3 - κ x r * τ x r ^ 2) r
  /-- the evolution of `κ_s` (from (F2) and `[∂_t, ∂_s] = κ² ∂_s`) -/
  hκst : ∀ x, ∀ r ∈ Ioo 0 ω, HasDerivAt (fun r => κs x r)
    (κsss x r + 4 * κ x r ^ 2 * κs x r - κs x r * τ x r ^ 2 - 2 * κ x r * τ x r * τs x r) r
  hF2τ : ∀ x, ∀ r ∈ Ioo 0 ω, HasDerivAt (fun r => τ x r) (τss x r + 2 * (κs x r / κ x r) * τs x r
    + (2 * κ x r ^ 2 + 2 * (κss x r / κ x r - (κs x r / κ x r) ^ 2)) * τ x r) r
  /-- the unit tangent and its derivative in the material coordinate (`T_x = ν κ N`) -/
  (Tg Tgs : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
  hTg : ∀ x, ∀ r ∈ Ico 0 ω, ‖Tg x r‖ = 1
  hTgx : ∀ x, ∀ r ∈ Ico 0 ω, HasDerivAt (fun x => Tg x r) (Tgs x r) x
  hTgs : ∀ x, ∀ r ∈ Ico 0 ω, ‖Tgs x r‖ = ν x r * κ x r
  hcTgs : ∀ r ∈ Ico 0 ω, Continuous fun x => Tgs x r
  /-- the curve closes up: `γ(x + 1) - γ(x) = ∫ ν T = 0` -/
  hclosed : ∀ r ∈ Ico 0 ω, ∫ x in (0 : ℝ)..1, ν x r • Tg x r = 0
  /-- `ω` is the singular time: the curvature is unbounded on `[0, ω)` -/
  hsing : ∀ C : ℝ, ∃ x, ∃ r ∈ Ico 0 ω, C ≤ κ x r

namespace OmegaFlow

variable (Φ : OmegaFlow)

/-- Arclength differences: `S(x) - S(q) = ∫_q^x ν`. -/
lemma S_sub_eq {x q r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Φ.S x r - Φ.S q r = ∫ y in q..x, Φ.ν y r := by
  have cν : Continuous fun y => Φ.ν y r :=
    Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun y => ⟨mem_univ _, hr⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Φ.hxS y r hr)
    (cν.intervalIntegrable _ _)).symm

/-- The velocity identity at interior times: `S_t(x) - S_t(q) = -∫_q^x κ² ν`. -/
lemma St_sub_eq {x q r : ℝ} (hr : r ∈ Ioo 0 Φ.ω) :
    Φ.St x r - Φ.St q r = -∫ y in q..x, Φ.κ y r ^ 2 * Φ.ν y r := by
  set T := (r + Φ.ω) / 2
  have hT0 : 0 ≤ T := by simp only [T]; linarith [hr.1, hr.2]
  have hrT : r ∈ Ioo 0 T := ⟨hr.1, by simp only [T]; linarith [hr.2]⟩
  have hTω : T < Φ.ω := by simp only [T]; linarith [hr.2]
  have hI : Icc 0 T ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right hTω
  have cl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 Φ.ω) →
      Continuous fun p : ℝ × ℝ => f p.1 (clampT T p.2) := fun hf =>
    hf.comp_continuous (continuous_fst.prodMk ((continuous_clampT _).comp continuous_snd))
      fun p => ⟨mem_univ _, hI (clampT_mem hT0 _)⟩
  have cν := cl Φ.hcν
  have cκ := cl Φ.hcκ
  have hd : ∀ y, ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => Φ.ν y (clampT T s))
      (-Φ.κ y (clampT T s) ^ 2 * Φ.ν y (clampT T s)) s := by
    intro y s hs
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    rw [clampT_of_mem hs']
    refine (Φ.hF1 y s ⟨hs.1, hs.2.trans hTω⟩).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with s' hs''
    show Φ.ν y (clampT T s') = Φ.ν y s'
    rw [clampT_of_mem hs'']
  have c' : Continuous fun p : ℝ × ℝ => -Φ.κ p.1 (clampT T p.2) ^ 2 * Φ.ν p.1 (clampT T p.2) :=
    (cκ.pow 2).neg.mul cν
  have h := hasDerivAt_param (g := fun y s => Φ.ν y (clampT T s))
    (g' := fun y s => -Φ.κ y (clampT T s) ^ 2 * Φ.ν y (clampT T s)) cν c'
    isOpen_Ioo hrT hd q x
  have hev : (fun s => ∫ y in q..x, Φ.ν y (clampT T s)) =ᶠ[𝓝 r]
      fun s => Φ.S x s - Φ.S q s := by
    filter_upwards [Icc_mem_nhds hrT.1 hrT.2] with s hs
    simp only [clampT_of_mem hs]
    exact (Φ.S_sub_eq (hI hs)).symm
  have h2 := h.congr_of_eventuallyEq hev.symm
  have h3 := (Φ.htS x r hr).sub (Φ.htS q r hr)
  rw [h3.unique h2]
  simp only [clampT_of_mem (Ioo_subset_Icc_self hrT)]
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext y
  ring

lemma cS (z : ℝ) : ContinuousOn (fun s => Φ.S z s) (Ico 0 Φ.ω) :=
  Φ.hcS.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs => ⟨mem_univ _, hs⟩

lemma cSt (z : ℝ) : ContinuousOn (fun s => Φ.St z s) (Ico 0 Φ.ω) :=
  Φ.hcSt.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs => ⟨mem_univ _, hs⟩

/-- (F4): the tangential motion does not stretch arclength differences. -/
lemma F4 (q x : ℝ) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    (Φ.S x r - Φ.S q r) * (Φ.St x r - Φ.St q r) ≤ 0 := by
  have hint : ∀ s ∈ Ioo 0 Φ.ω, (Φ.S x s - Φ.S q s) * (Φ.St x s - Φ.St q s) ≤ 0 := by
    intro s hs
    have hs' : s ∈ Ico 0 Φ.ω := Ioo_subset_Ico_self hs
    rw [Φ.S_sub_eq hs', Φ.St_sub_eq hs]
    have key : 0 ≤ (∫ y in q..x, Φ.ν y s) * ∫ y in q..x, Φ.κ y s ^ 2 * Φ.ν y s := by
      rcases le_total q x with hqx | hxq
      · exact mul_nonneg (intervalIntegral.integral_nonneg hqx fun y _ => (Φ.hν y s hs').le)
          (intervalIntegral.integral_nonneg hqx fun y _ =>
            mul_nonneg (sq_nonneg _) (Φ.hν y s hs').le)
      · rw [intervalIntegral.integral_symm x q, intervalIntegral.integral_symm x q, neg_mul_neg]
        exact mul_nonneg (intervalIntegral.integral_nonneg hxq fun y _ => (Φ.hν y s hs').le)
          (intervalIntegral.integral_nonneg hxq fun y _ =>
            mul_nonneg (sq_nonneg _) (Φ.hν y s hs').le)
    rw [mul_neg]
    linarith
  rcases eq_or_lt_of_le hr.1 with h0 | hpos
  · subst h0
    have hf : ContinuousWithinAt (fun s => (Φ.S x s - Φ.S q s) * (Φ.St x s - Φ.St q s))
        (Ico 0 Φ.ω) 0 := (((Φ.cS x).sub (Φ.cS q)).mul ((Φ.cSt x).sub (Φ.cSt q))) 0 hr
    have hlim := (hf.mono Ioo_subset_Ico_self).tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT Φ.hω] at hlim
    exact le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT Φ.hω] with s hs using hint s hs)
  · exact hint r ⟨hpos, hr.2⟩

/-- (F3): arclength distances do not increase in time. -/
lemma F3 {r t' : ℝ} (hr : r ∈ Ico 0 Φ.ω) (ht' : t' ∈ Ico 0 Φ.ω) (hrt : r ≤ t') (x y : ℝ) :
    |Φ.S x t' - Φ.S y t'| ≤ |Φ.S x r - Φ.S y r| := by
  have hsub : Icc r t' ⊆ Ico 0 Φ.ω := fun s hs => ⟨hr.1.trans hs.1, lt_of_le_of_lt hs.2 ht'.2⟩
  have hanti : AntitoneOn (fun s => (Φ.S x s - Φ.S y s) ^ 2) (Icc r t') := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r t')
      ((((Φ.cS x).sub (Φ.cS y)).pow 2).mono hsub)
      (f' := fun s => 2 * ((Φ.S x s - Φ.S y s) * (Φ.St x s - Φ.St y s))) (fun s hs => ?_)
      (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have hs0 : s ∈ Ioo 0 Φ.ω := ⟨lt_of_le_of_lt hr.1 hs.1, lt_trans hs.2 ht'.2⟩
      have := ((Φ.htS x s hs0).sub (Φ.htS y s hs0)).pow 2
      refine (this.congr_deriv ?_).hasDerivWithinAt
      norm_num
      ring
    · rw [interior_Icc] at hs
      have := Φ.F4 y x ⟨hr.1.trans hs.1.le, lt_trans hs.2 ht'.2⟩
      show 2 * ((Φ.S x s - Φ.S y s) * (Φ.St x s - Φ.St y s)) ≤ 0
      linarith
  have h : (Φ.S x t' - Φ.S y t') ^ 2 ≤ (Φ.S x r - Φ.S y r) ^ 2 :=
    hanti ⟨le_rfl, hrt⟩ ⟨hrt, le_rfl⟩ hrt
  exact sq_le_sq.mp h

end OmegaFlow

end Untwisting
