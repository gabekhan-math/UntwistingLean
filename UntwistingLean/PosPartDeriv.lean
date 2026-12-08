import Mathlib

/-!
# Differentiating `∫ max(φ, 0) g` under the integral

If `φ, g` are `C¹` in `t` with jointly continuous derivatives, and `{x | φ(x, t₀) = 0}` is null,
then `t ↦ ∫_c^d max(φ(x,t), 0) g(x,t) dx` has derivative
`∫_c^d 1_{φ(x,t₀) > 0} (φ_t g + φ g_t)(x, t₀) dx` at `t₀`.

This is the precise form of "the window's endpoints move, but the integrand vanishes there, so
their motion contributes nothing" in the proof of `lem:persist`. Here the window is `{φ > 0}`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace Untwisting

theorem hasDerivAt_integral_posPart {φ g φt gt : ℝ → ℝ → ℝ} {c d t₀ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hφ : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => φ x t) (φt x t) t)
    (hg : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => g x t) (gt x t) t)
    (hcφ : Continuous (Function.uncurry φ)) (hcg : Continuous (Function.uncurry g))
    (hcφt : Continuous (Function.uncurry φt)) (hcgt : Continuous (Function.uncurry gt))
    (hZ : volume {x | φ x t₀ = 0} = 0) :
    HasDerivAt (fun t => ∫ x in c..d, max (φ x t) 0 * g x t)
      (∫ x in c..d, {x | 0 < φ x t₀}.indicator (fun x => φt x t₀ * g x t₀ + φ x t₀ * gt x t₀) x)
      t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  set s := Icc (t₀ - ε / 2) (t₀ + ε / 2)
  have hsU : s ⊆ U := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  set K := uIcc c d ×ˢ s
  have hK : IsCompact K := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn hcφ.continuousOn
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hcg.continuousOn
  obtain ⟨Mφt, hMφt⟩ := hK.exists_bound_of_continuousOn hcφt.continuousOn
  obtain ⟨Mgt, hMgt⟩ := hK.exists_bound_of_continuousOn hcgt.continuousOn
  set B := Mφt * Mg + Mφ * Mgt
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hMφ (c, t₀) ⟨left_mem_uIcc, by constructor <;> linarith [hε]⟩)
    have h2 := (norm_nonneg _).trans (hMg (c, t₀) ⟨left_mem_uIcc, by constructor <;> linarith [hε]⟩)
    have h3 := (norm_nonneg _).trans (hMφt (c, t₀) ⟨left_mem_uIcc, by constructor <;> linarith [hε]⟩)
    have h4 := (norm_nonneg _).trans (hMgt (c, t₀) ⟨left_mem_uIcc, by constructor <;> linarith [hε]⟩)
    positivity
  have hcF : ∀ t, Continuous (fun x => max (φ x t) 0 * g x t) := fun t =>
    ((hcφ.comp (continuous_id.prodMk continuous_const)).max continuous_const).mul
      (hcg.comp (continuous_id.prodMk continuous_const))
  -- Lipschitz in `t` on `s`, uniformly for `x ∈ [c, d]`
  have hlip : ∀ x ∈ uIcc c d, LipschitzOnWith (Real.nnabs B) (fun t => max (φ x t) 0 * g x t) s := by
    intro x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro t₁ ht₁ t₂ ht₂
    rw [Real.coe_nnabs, abs_of_nonneg hB0, Real.dist_eq, Real.dist_eq]
    have mvt : ∀ {f f' : ℝ → ℝ → ℝ} {M : ℝ}, (∀ x, ∀ t ∈ U, HasDerivAt (fun t => f x t) (f' x t) t) →
        (∀ p ∈ K, ‖f' p.1 p.2‖ ≤ M) → |f x t₁ - f x t₂| ≤ M * |t₁ - t₂| := by
      intro f f' M hf hM
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun t => f x t)
        (f' := fun t => f' x t) (C := M) (s := s) (fun t ht => (hf x t (hsU ht)).hasDerivWithinAt)
        (fun t ht => hM (x, t) ⟨hx, ht⟩) (convex_Icc _ _) ht₂ ht₁
      simpa [Real.norm_eq_abs] using this
    have hdφ := mvt hφ hMφt
    have hdg := mvt hg hMgt
    have hg1 : |g x t₁| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg (x, t₁) ⟨hx, ht₁⟩
    have hφ2 : |φ x t₂| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ (x, t₂) ⟨hx, ht₂⟩
    have hmax : |max (φ x t₁) 0 - max (φ x t₂) 0| ≤ |φ x t₁ - φ x t₂| := abs_max_sub_max_le_abs _ _ _
    have hmax2 : |max (φ x t₂) 0| ≤ Mφ := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _ |>.trans hφ2) ((abs_nonneg _).trans hφ2)
    calc |max (φ x t₁) 0 * g x t₁ - max (φ x t₂) 0 * g x t₂|
        = |(max (φ x t₁) 0 - max (φ x t₂) 0) * g x t₁ + max (φ x t₂) 0 * (g x t₁ - g x t₂)| := by
          ring_nf
      _ ≤ |max (φ x t₁) 0 - max (φ x t₂) 0| * |g x t₁| + |max (φ x t₂) 0| * |g x t₁ - g x t₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (Mφt * |t₁ - t₂|) * Mg + Mφ * (Mgt * |t₁ - t₂|) := by
          have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans hmax2
          have h1 : 0 ≤ Mφt * |t₁ - t₂| := (abs_nonneg _).trans (hmax.trans hdφ)
          exact add_le_add (mul_le_mul (hmax.trans hdφ) hg1 (abs_nonneg _) h1)
            (mul_le_mul hmax2 hdg (abs_nonneg _) hMφ0)
      _ = B * |t₁ - t₂| := by simp only [B]; ring
  -- the derivative at `t₀`, away from the null set `{φ = 0}`
  have hdiff : ∀ x, φ x t₀ ≠ 0 → HasDerivAt (fun t => max (φ x t) 0 * g x t)
      ({x | 0 < φ x t₀}.indicator (fun x => φt x t₀ * g x t₀ + φ x t₀ * gt x t₀) x) t₀ := by
    intro x hx0
    have hcont : ContinuousAt (fun t => φ x t) t₀ := (hφ x t₀ ht₀).continuousAt
    rcases hx0.lt_or_gt with hneg | hpos
    · have hev : (fun t => max (φ x t) 0 * g x t) =ᶠ[𝓝 t₀] fun _ => 0 := by
        filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with t ht
        rw [max_eq_right ht.le, zero_mul]
      rw [indicator_of_notMem (by simp only [mem_setOf_eq, not_lt]; exact hneg.le)]
      exact (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun t => max (φ x t) 0 * g x t) =ᶠ[𝓝 t₀] fun t => φ x t * g x t := by
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with t ht
        rw [max_eq_left ht.le]
      rw [indicator_of_mem (show x ∈ {x | 0 < φ x t₀} from hpos)]
      exact ((hφ x t₀ ht₀).mul (hg x t₀ ht₀)).congr_of_eventuallyEq hev
  have hmeasF' : AEStronglyMeasurable
      ({x | 0 < φ x t₀}.indicator (fun x => φt x t₀ * g x t₀ + φ x t₀ * gt x t₀))
      (volume.restrict (Set.uIoc c d)) := by
    have hc : Continuous (fun x => φt x t₀ * g x t₀ + φ x t₀ * gt x t₀) :=
      ((hcφt.comp (continuous_id.prodMk continuous_const)).mul
        (hcg.comp (continuous_id.prodMk continuous_const))).add
      ((hcφ.comp (continuous_id.prodMk continuous_const)).mul
        (hcgt.comp (continuous_id.prodMk continuous_const)))
    exact (hc.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const (hcφ.comp (continuous_id.prodMk continuous_const)).measurable))
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), φ x t₀ ≠ 0 := by
    rw [ae_iff]; simpa using hZ
  have := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (a := c) (b := d)
    (F := fun t x => max (φ x t) 0 * g x t) (x₀ := t₀) (s := s) (bound := fun _ => B)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
    ((hcF t₀).intervalIntegrable _ _) hmeasF'
    (Eventually.of_forall fun x hx => hlip x (uIoc_subset_uIcc hx))
    intervalIntegrable_const
    (hnull.mono fun x hx _ => hdiff x hx)
  exact this.2

end Untwisting
