import Mathlib
import UntwistingLean.PersistDiffusion
import UntwistingLean.PosPartDeriv

/-!
# Persistence of total curvature (`lem:persist`)

Material coordinate `x`, arclength density `ν > 0`, signed arclength `S` from the material point
`q` (`S_x = ν`), and (F4) `S · S_t ≤ 0` (material points move towards `q`). The window weight is
`φ = (1 - S²/R²)⁺`, and `Π(t) = ∫ φ κ ds = ∫_c^d (1 - S²/R²)⁺ κ ν dx` over a fixed interval
`[c, d]` that contains the window (`S(c) < -R`, `S(d) > R`). With (F1)–(F2) in the form
`(κν)_t = (κ_ss - κτ²) ν`:
`Π(r₂) ≥ Π(r₁) - (2/R²) ∫_{r₁}^{r₂} K - Θ`, with `Θ = ∫_{r₁}^{r₂} ∫_{|S|<R} κτ² ds dt`.

The hypothesis `hK` says that the window carries at most the total curvature `K(t)`. This holds
because the window has arclength `2R < L(t)`, so it lies inside one period.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace Untwisting

variable {S St ν κ κs κss τ : ℝ → ℝ → ℝ} {c d R : ℝ}

/-- At a fixed time, the window `{|S| < R}` inside `[c, d]` is an interval `(a, b)` with
`S(a) = -R`, `S(b) = R`. -/
lemma window_interval {f f' : ℝ → ℝ} (hcd : c ≤ d) (hR : 0 < R)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, 0 < f' x) (hc : f c < -R) (hd : R < f d) :
    ∃ a b, c < a ∧ a < b ∧ b < d ∧ f a = -R ∧ f b = R ∧
      Ioc c d ∩ {x | 0 < 1 - f x ^ 2 / R ^ 2} = Ioo a b := by
  have hmono : StrictMono f := strictMono_of_deriv_pos (fun x => by rw [(hf x).deriv]; exact hf' x)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo hcd hcont.continuousOn ⟨hc, by linarith⟩
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo hcd hcont.continuousOn ⟨by linarith, hd⟩
  have hab : a < b := hmono.lt_iff_lt.mp (by rw [hfa, hfb]; linarith)
  refine ⟨a, b, ha.1, hab, hb.2, hfa, hfb, ?_⟩
  have key : ∀ x, 0 < 1 - f x ^ 2 / R ^ 2 ↔ -R < f x ∧ f x < R := by
    intro x
    have hR2 : 0 < R ^ 2 := by positivity
    rw [sub_pos, div_lt_one hR2]
    constructor
    · intro h
      have : |f x| < R := (pow_lt_pow_iff_left₀ (abs_nonneg _) hR.le two_ne_zero).mp (by rwa [sq_abs])
      exact abs_lt.mp this
    · rintro ⟨h1, h2⟩; nlinarith
  ext x
  simp only [mem_inter_iff, mem_Ioc, mem_setOf_eq, mem_Ioo, key]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨hmono.lt_iff_lt.mp (by rw [hfa]; exact h1), hmono.lt_iff_lt.mp (by rw [hfb]; exact h2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by linarith [ha.1], by linarith [hb.2]⟩, ?_, ?_⟩
    · rw [← hfa]; exact hmono h1
    · rw [← hfb]; exact hmono h2

theorem persist {r₁ r₂ : ℝ} {K : ℝ → ℝ} (hr : r₁ ≤ r₂) (hcd : c ≤ d) (hR : 0 < R)
    (hν : ∀ x t, 0 < ν x t) (hκ : ∀ x t, 0 < κ x t)
    (hcS : Continuous (Function.uncurry S)) (hcSt : Continuous (Function.uncurry St))
    (hcν : Continuous (Function.uncurry ν)) (hcκ : Continuous (Function.uncurry κ))
    (hcκs : Continuous (Function.uncurry κs)) (hcκss : Continuous (Function.uncurry κss))
    (hcτ : Continuous (Function.uncurry τ)) (hcK : Continuous K)
    (hxS : ∀ x t, HasDerivAt (fun x => S x t) (ν x t) x)
    (htS : ∀ x, ∀ t ∈ Ioo r₁ r₂, HasDerivAt (fun t => S x t) (St x t) t)
    (hF4 : ∀ x t, S x t * St x t ≤ 0)
    (hxκ : ∀ x t, HasDerivAt (fun x => κ x t) (ν x t * κs x t) x)
    (hxκs : ∀ x t, HasDerivAt (fun x => κs x t) (ν x t * κss x t) x)
    (hF12 : ∀ x, ∀ t ∈ Ioo r₁ r₂, HasDerivAt (fun t => κ x t * ν x t)
      ((κss x t - κ x t * τ x t ^ 2) * ν x t) t)
    (hwin : ∀ t ∈ Icc r₁ r₂, S c t < -R ∧ R < S d t)
    (hK : ∀ t ∈ Icc r₁ r₂, ∫ x in c..d, {x | 0 < 1 - S x t ^ 2 / R ^ 2}.indicator
      (fun x => κ x t * ν x t) x ≤ K t) :
    (∫ x in c..d, max (1 - S x r₁ ^ 2 / R ^ 2) 0 * (κ x r₁ * ν x r₁))
      - 2 / R ^ 2 * (∫ t in r₁..r₂, K t)
      - (∫ t in r₁..r₂, ∫ x in c..d, {x | 0 < 1 - S x t ^ 2 / R ^ 2}.indicator
          (fun x => κ x t * τ x t ^ 2 * ν x t) x)
      ≤ ∫ x in c..d, max (1 - S x r₂ ^ 2 / R ^ 2) 0 * (κ x r₂ * ν x r₂) := by
  have hR2 : 0 < R ^ 2 := by positivity
  -- the weight `φ = 1 - S²/R²` and its time derivative `φ_t = -2 S S_t / R² ≥ 0`
  set φ : ℝ → ℝ → ℝ := fun x t => 1 - S x t ^ 2 / R ^ 2 with hφdef
  set φt : ℝ → ℝ → ℝ := fun x t => -(2 * S x t * St x t) / R ^ 2 with hφtdef
  have hφ : ∀ x, ∀ t ∈ Ioo r₁ r₂, HasDerivAt (fun t => φ x t) (φt x t) t := by
    intro x t ht
    refine ((((htS x t ht).pow 2).div_const (R ^ 2)).const_sub 1).congr_deriv ?_
    simp only [φt]; push_cast; ring
  have hφt0 : ∀ x t, 0 ≤ φt x t := fun x t => by
    simp only [φt]; exact div_nonneg (by nlinarith [hF4 x t]) hR2.le
  have hcφ : Continuous (Function.uncurry φ) := continuous_const.sub ((hcS.pow 2).div_const _)
  have hcφt : Continuous (Function.uncurry φt) :=
    ((continuous_const.mul hcS).mul hcSt).neg.div_const _
  set g : ℝ → ℝ → ℝ := fun x t => κ x t * ν x t
  set gt : ℝ → ℝ → ℝ := fun x t => (κss x t - κ x t * τ x t ^ 2) * ν x t
  have hcg : Continuous (Function.uncurry g) := hcκ.mul hcν
  have hcgt : Continuous (Function.uncurry gt) := (hcκss.sub (hcκ.mul (hcτ.pow 2))).mul hcν
  -- the zero set of `φ` at a fixed time has at most two points
  have hZ : ∀ t, volume {x | φ x t = 0} = 0 := by
    intro t
    have hmono : StrictMono (fun x => S x t) :=
      strictMono_of_deriv_pos (fun x => by rw [(hxS x t).deriv]; exact hν x t)
    have hsub : {x | φ x t = 0} ⊆ (fun x => S x t) ⁻¹' {R, -R} := by
      intro x hx
      simp only [φ, mem_setOf_eq, sub_eq_zero, eq_div_iff hR2.ne', one_mul] at hx
      have : (S x t - R) * (S x t + R) = 0 := by nlinarith
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    refine measure_mono_null hsub ?_
    exact ((Set.toFinite _).preimage hmono.injective.injOn).measure_zero _
  -- the derivative of `Π`
  set Pi_ : ℝ → ℝ := fun t => ∫ x in c..d, max (φ x t) 0 * g x t
  set Pid : ℝ → ℝ := fun t => ∫ x in c..d, {x | 0 < φ x t}.indicator
    (fun x => φt x t * g x t + φ x t * gt x t) x
  have hPi : ∀ t ∈ Ioo r₁ r₂, HasDerivAt Pi_ (Pid t) t := fun t ht =>
    hasDerivAt_integral_posPart isOpen_Ioo ht hφ hF12 hcφ hcg hcφt hcgt (hZ t)
  have hcPi : Continuous Pi_ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x => max (φ x t) 0 * g x t)
      (((hcφ.comp continuous_swap).max continuous_const).mul (hcg.comp continuous_swap)) _ _
  -- the lower bound for `Π'` at each time
  set D : ℝ → ℝ := fun t => ∫ x in c..d, {x | 0 < φ x t}.indicator
    (fun x => κ x t * τ x t ^ 2 * ν x t) x
  have hrate : ∀ t ∈ Icc r₁ r₂, -(2 / R ^ 2 * K t) - D t ≤ Pid t := by
    intro t ht
    obtain ⟨a, b, hca, hab, hbd, hSa, hSb, hwinab⟩ :=
      window_interval hcd hR (hxS · t) (hν · t) (hwin t ht).1 (hwin t ht).2
    -- every window integral becomes an integral over `[a, b]`
    have ec : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (fun x => f x t) :=
      fun hf => hf.comp (continuous_id.prodMk continuous_const)
    have hmw : MeasurableSet {x | 0 < φ x t} := measurableSet_lt measurable_const (ec hcφ).measurable
    have hconv : ∀ {f : ℝ → ℝ}, Continuous f →
        ∫ x in c..d, {x | 0 < φ x t}.indicator f x = ∫ x in a..b, f x := by
      intro f hf
      rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_indicator hmw,
        Measure.restrict_restrict hmw, inter_comm, hwinab,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hcont1 : Continuous (fun x => φt x t * g x t + φ x t * gt x t) :=
      ((ec hcφt).mul (ec hcg)).add ((ec hcφ).mul (ec hcgt))
    have hcont2 : Continuous (fun x => κ x t * τ x t ^ 2 * ν x t) :=
      ((ec hcκ).mul ((ec hcτ).pow 2)).mul (ec hcν)
    have hcont3 : Continuous (fun x => κ x t * ν x t) := (ec hcκ).mul (ec hcν)
    simp only [Pid, D]
    rw [hconv hcont1, hconv hcont2]
    have hKab : ∫ x in a..b, κ x t * ν x t ≤ K t := by
      rw [← hconv hcont3]; exact hK t ht
    -- split `φ_t g + φ g_t = φ_t g + φ κ_ss ν - φ κ τ² ν`
    have hsplit : ∀ x, φt x t * g x t + φ x t * gt x t
        = φt x t * g x t + (1 - S x t ^ 2 / R ^ 2) * (ν x t * κss x t)
          - φ x t * (κ x t * τ x t ^ 2 * ν x t) := by
      intro x; simp only [g, gt, φ]; ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable (fun x => φt x t * g x t) volume a b :=
      ((ec hcφt).mul (ec hcg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => (1 - S x t ^ 2 / R ^ 2) * (ν x t * κss x t)) volume a b :=
      ((continuous_const.sub (((ec hcS).pow 2).div_const _)).mul ((ec hcν).mul (ec hcκss))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x => φ x t * (κ x t * τ x t ^ 2 * ν x t)) volume a b :=
      ((ec hcφ).mul hcont2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    -- the three terms
    have hdrift : 0 ≤ ∫ x in a..b, φt x t * g x t :=
      intervalIntegral.integral_nonneg hab.le (fun x _ =>
        mul_nonneg (hφt0 x t) (mul_pos (hκ x t) (hν x t)).le)
    have hdiff := persist_diffusion (S := fun x => S x t) (ν := fun x => ν x t)
      (κ := fun x => κ x t) (κs := fun x => κs x t) (κss := fun x => κss x t) hab.le hR hSa hSb
      (fun x _ => hxS x t) (fun x _ => hxκ x t) (fun x _ => hxκs x t)
      (ec hcν).continuousOn (ec hcκ).continuousOn (ec hcκs).continuousOn (ec hcκss).continuousOn
      (hκ a t).le (hκ b t).le
    have hdiss : ∫ x in a..b, φ x t * (κ x t * τ x t ^ 2 * ν x t)
        ≤ ∫ x in a..b, κ x t * τ x t ^ 2 * ν x t := by
      apply intervalIntegral.integral_mono_on hab.le hi3 (hcont2.intervalIntegrable _ _)
      intro x hx
      have hpos : 0 ≤ κ x t * τ x t ^ 2 * ν x t :=
        mul_nonneg (mul_nonneg (hκ x t).le (sq_nonneg _)) (hν x t).le
      have : φ x t ≤ 1 := by simp only [φ]; have := sq_nonneg (S x t); have : 0 ≤ S x t ^ 2 / R ^ 2 := by positivity
                             linarith
      nlinarith
    have hKb := mul_le_mul_of_nonneg_left hKab (by positivity : (0 : ℝ) ≤ 2 / R ^ 2)
    linarith
  -- integrate in time (applied to `-Π`)
  have hDint : IntervalIntegrable D volume r₁ r₂ := by
    have hc : Continuous (fun p : ℝ × ℝ => κ p.1 p.2 * τ p.1 p.2 ^ 2 * ν p.1 p.2) :=
      (hcκ.mul (hcτ.pow 2)).mul hcν
    obtain ⟨M, hM⟩ := ((isCompact_uIcc (a := c) (b := d)).prod
      (isCompact_uIcc (a := r₁) (b := r₂))).exists_bound_of_continuousOn hc.continuousOn
    -- measurability of `D`, as a parametric integral of a jointly measurable function
    set F : ℝ × ℝ → ℝ := fun p => {q : ℝ × ℝ | 0 < φ q.2 q.1}.indicator
      (fun q => κ q.2 q.1 * τ q.2 q.1 ^ 2 * ν q.2 q.1) p
    have hF : StronglyMeasurable F := by
      apply StronglyMeasurable.indicator
      · exact (((hcκ.comp continuous_swap).mul ((hcτ.comp continuous_swap).pow 2)).mul
          (hcν.comp continuous_swap)).stronglyMeasurable
      · exact measurableSet_lt measurable_const (hcφ.comp continuous_swap).measurable
    have hDeq : D = fun t => ∫ x, F (t, x) ∂(volume.restrict (Ioc c d)) := by
      funext t
      simp only [D, F, intervalIntegral.integral_of_le hcd, Set.indicator_apply, mem_setOf_eq]
    have hmeas : AEStronglyMeasurable D volume := by
      rw [hDeq]; exact (hF.integral_prod_right').aestronglyMeasurable
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := M * |d - c|)
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne hmeas ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun t ht => ?_
    simp only [D]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    by_cases hxw : x ∈ {x | 0 < φ x t}
    · rw [Set.indicator_of_mem hxw]
      exact hM (x, t) ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc ht⟩
    · rw [Set.indicator_of_notMem hxw, norm_zero]
      exact (norm_nonneg _).trans (hM (x, t) ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc ht⟩)
  have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hr
    (g := fun t => -Pi_ t) (g' := fun t => -Pid t) (φ := fun t => 2 / R ^ 2 * K t + D t)
    hcPi.neg.continuousOn
    (fun t ht => (hPi t ht).neg.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr).mp
      (((hcK.const_mul (2 / R ^ 2)).intervalIntegrable r₁ r₂).add hDint))
    (fun t ht => by linarith [hrate t (Ioo_subset_Icc_self ht)])
  rw [intervalIntegral.integral_add ((hcK.const_mul _).intervalIntegrable _ _) hDint,
    intervalIntegral.integral_const_mul] at hmain
  simp only [Pi_, φ, g] at hmain
  simp only [D, φ] at hmain
  linarith

end Untwisting
