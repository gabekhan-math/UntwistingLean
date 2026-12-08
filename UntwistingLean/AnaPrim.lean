import Mathlib

/-!
# Smoothness of parametric integrals (stage (d), part 1)

* `contDiff_integral01`: if `H : ℝ × (ℝ × ℝ) → F` is smooth, then `p ↦ ∫₀¹ H(s, p) ds` is `Cⁿ`
  for every `n` (differentiation under the integral sign, by induction on `n`);
* `sm_prim`: `(ξ, t) ↦ ∫₀^ξ g(u, t) du` is smooth for smooth `g` (via `u = ξ s`).
-/

open scoped ContDiff
open Set Filter Topology MeasureTheory Metric

namespace Untwisting
namespace Ana

/-- The partial derivative of `H` in the parameter `p`. -/
noncomputable def d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : ℝ × (ℝ × ℝ) → F) (q : ℝ × (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] F :=
  (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))

lemma d2_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ × (ℝ × ℝ) → F} (hH : ContDiff ℝ ∞ H) (s : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p => H (s, p)) (d2 H (s, p)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (s, p)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_prodMk_right s p
  exact ((hH.differentiable (by simp)) (s, p)).hasFDerivAt.comp p h1

lemma contDiff_d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ × (ℝ × ℝ) → F} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (d2 H) :=
  (hH.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem contDiff_integral01 (n : ℕ) : ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (H : ℝ × (ℝ × ℝ) → F), ContDiff ℝ ∞ H →
    ContDiff ℝ n (fun p => ∫ s in (0 : ℝ)..1, H (s, p)) := by
  induction n with
  | zero =>
    intro F _ _ _ H hH
    refine contDiff_zero.2 ?_
    have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => H (s, p)) :=
      hH.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const
  | succ n ih =>
    intro F _ _ _ H hH
    have hd := contDiff_d2 hH
    push_cast
    rw [contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun p => ∫ s in (0 : ℝ)..1, d2 H (s, p), ih (d2 H) hd, fun p => ?_⟩
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall p 1) :=
      isCompact_Icc.prod (isCompact_closedBall p 1)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F := fun x t => H (t, x)) (F' := fun x t => d2 H (t, x)) (x₀ := p)
      (s := ball p 1) (bound := fun _ => C) (ball_mem_nhds p one_pos) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := volume)) ?_
    · exact Eventually.of_forall fun x =>
        (hH.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact (hH.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · exact (hd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht x hx => hC (t, x) ⟨?_, ball_subset_closedBall hx⟩
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    · exact Eventually.of_forall fun t _ x _ => d2_hasFDerivAt hH t x

theorem sm_integral01 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : ℝ × (ℝ × ℝ) → F} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, H (s, p)) :=
  contDiff_infty.2 fun n => contDiff_integral01 n H hH

/-- **The spatial primitive is smooth.** -/
theorem sm_prim {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∫ u in (0 : ℝ)..q.1, g (u, q.2)) := by
  set H : ℝ × (ℝ × ℝ) → ℝ := fun r => r.2.1 * g (r.2.1 * r.1, r.2.2) with hHdef
  have hH : ContDiff ℝ ∞ H :=
    contDiff_snd.fst.mul (hg.comp ((contDiff_snd.fst.mul contDiff_fst).prodMk contDiff_snd.snd))
  have e : (fun q : ℝ × ℝ => ∫ u in (0 : ℝ)..q.1, g (u, q.2))
      = fun q => ∫ s in (0 : ℝ)..1, H (s, q) := by
    funext q
    simp only [hHdef]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_mul_left (f := fun u => g (u, q.2)) q.1]
    simp
  rw [e]
  exact sm_integral01 hH

end Ana
end Untwisting
