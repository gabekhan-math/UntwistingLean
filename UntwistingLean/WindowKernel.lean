import Mathlib

/-!
# The window kernel

For `0 < a < b`: `∫_ℝ (e^{-a s²} - e^{-b s²}) / s² ds = 2√π (√b - √a)`.

With `a = 1/(4e²h)` and `b = 1/(4h)` this is `∫ k s⁻² ds = (1 - e⁻¹) √(π/h)` for the window
kernel `k(s) = e^{-s²/4e²h} - e^{-s²/4h}` of `lem:modelwindow`.

Proof: `(e^{-a s²} - e^{-b s²})/s² = ∫_a^b e^{-c s²} dc` for `s ≠ 0`; swap the integrals
(Fubini), and use the Gaussian integral `∫ e^{-c s²} ds = √(π/c)`.
-/

open MeasureTheory Real Set intervalIntegral

namespace Untwisting

lemma kernel_eq_integral {a b s : ℝ} (hs : s ≠ 0) :
    (exp (-a * s ^ 2) - exp (-b * s ^ 2)) / s ^ 2 = ∫ c in a..b, exp (-c * s ^ 2) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hd : ∀ c ∈ uIcc a b, HasDerivAt (fun c => -exp (-c * s ^ 2) / s ^ 2) (exp (-c * s ^ 2)) c := by
    intro c _
    have := (((hasDerivAt_id c).neg.mul_const (s ^ 2)).exp).neg.div_const (s ^ 2)
    convert this using 1
    · funext c; simp
    · field_simp; simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp
  ring

/-- `∫_ℝ (e^{-a s²} - e^{-b s²}) / s² ds = 2√π (√b - √a)` for `0 < a ≤ b`. -/
theorem integral_kernel_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s, (exp (-a * s ^ 2) - exp (-b * s ^ 2)) / s ^ 2 = 2 * √π * (√b - √a) := by
  -- replace the integrand, a.e., by an integral over `c ∈ (a, b]`
  set f : ℝ → ℝ → ℝ := fun s c => exp (-(max c a) * s ^ 2)
  have hae : (fun s => (exp (-a * s ^ 2) - exp (-b * s ^ 2)) / s ^ 2)
      =ᵐ[volume] fun s => ∫ c in Ioc a b, f s c := by
    have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with s hs
    rw [kernel_eq_integral hs, intervalIntegral.integral_of_le hab]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro c hc
    simp only [f, max_eq_left hc.1.le]
  rw [integral_congr_ae hae]
  -- Fubini
  have hint : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioc a b))) := by
    have hg : Integrable (fun z : ℝ × ℝ => exp (-a * z.1 ^ 2) * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc a b))) :=
      (integrable_exp_neg_mul_sq ha).mul_prod (integrable_const 1)
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
    · simp only [Function.uncurry, f, mul_one, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      have := le_max_right z.2 a
      nlinarith [sq_nonneg z.1]
  rw [integral_integral_swap hint]
  -- the inner Gaussian integrals
  have hin : ∀ c ∈ Ioc a b, ∫ s, f s c = √(π / c) := by
    intro c hc
    simp only [f, max_eq_left hc.1.le]
    exact integral_gaussian c
  rw [setIntegral_congr_fun measurableSet_Ioc hin, ← intervalIntegral.integral_of_le hab]
  -- `∫_a^b √(π/c) dc = 2√π (√b - √a)`
  have hd : ∀ c ∈ uIcc a b, HasDerivAt (fun c => 2 * √π * √c) (√(π / c)) c := by
    intro c hc
    rw [uIcc_of_le hab] at hc
    have hc0 : 0 < c := ha.trans_le hc.1
    have := ((hasDerivAt_sqrt hc0.ne').const_mul (2 * √π))
    convert this using 1
    rw [sqrt_div' _ hc0.le]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div continuousOn_id
      (fun c (hc : c ∈ Icc a b) => (ha.trans_le hc.1).ne')).sqrt

end Untwisting
