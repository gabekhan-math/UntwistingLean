import Mathlib
import UntwistingLean.WindowCore

/-!
# The gap at the true minimum (`lem:lin` (a))

At a critical point `y*` of `κ² = |ψ|²` (`Re(ψ̄ψ') = 0`) with `ψ'(y*) ≠ 0`, the gap is
`g = |ψ(y*)| = |ζ(y*)| / |ψ'(y*)|`. Write `ψ(0) = X₀ + iY₀`, `ψ'(0) = X₁ + iY₁` and `m = -Y₀ ≥ 0`
(the out-of-plane height at the material point, which the Duhamel formula predicts; no sign is
needed). Then
`ζ(0) - m|ψ'(y*)| = X₀Y₁ + Y₀(|ψ'(y*)| - X₁)`, so
`|g - m| ≤ (|ζ(y*) - ζ(0)| + |X₀||Y₁| + |Y₀| ||ψ'(y*)| - X₁|) / |ψ'(y*)|` (`gap_at_min`; needs
`ζ(0) ≥ 0`, true in a twisted window).
With `|ψ''| ≤ A` and `|ψ| ≤ K` between `0` and `y*` (`gap_at_min_taylor`):
`|g - m| ≤ (A K |y*| + |X₀||Y₁| + m (A|y*| + |Y₁|)) / |ψ'(y*)|`. In the paper,
`|X₀|, |Y₁| ≤ pp h`, `|y*|, K ≤ pp(d + h)` and `|ψ'(y*)| ≥ b/2`, which gives
`|g - m| ≤ pp(d² + dh + h²)`.
-/

open Set Real

namespace Untwisting

/-- At a critical point of `|ψ|²`, `|ψ| |ψ'| = |ζ|`. -/
lemma norm_mul_norm_eq_abs_zeta {z w : ℂ} (hc : (star z * w).re = 0) :
    ‖z‖ * ‖w‖ = |(star z * w).im| := by
  have h1 : ‖star z * w‖ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_star]
  have h2 : ‖star z * w‖ ^ 2 = (star z * w).re ^ 2 + (star z * w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hc] at h2
  rw [← h1, ← Real.sqrt_sq (norm_nonneg _), h2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- `lem:lin` (a), the exact algebra. -/
theorem gap_at_min {z₀ w₀ z w : ℂ} (hc : (star z * w).re = 0) (hw : w ≠ 0)
    (hζ0 : 0 ≤ (star z₀ * w₀).im) :
    |‖z‖ - -z₀.im| ≤ (|(star z * w).im - (star z₀ * w₀).im| + |z₀.re| * |w₀.im|
      + |z₀.im| * |‖w‖ - w₀.re|) / ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set m := -z₀.im
  have hg : ‖z‖ = |(star z * w).im| / ‖w‖ := by
    rw [← norm_mul_norm_eq_abs_zeta hc, mul_div_assoc, div_self hw'.ne', mul_one]
  have hζ0' : (star z₀ * w₀).im = z₀.re * w₀.im - z₀.im * w₀.re := by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hg, le_div_iff₀ hw']
  have e : (|(star z * w).im| / ‖w‖ - m) * ‖w‖ = |(star z * w).im| - m * ‖w‖ := by
    field_simp
  rw [show |(|(star z * w).im| / ‖w‖ - m)| * ‖w‖ = |(|(star z * w).im| / ‖w‖ - m) * ‖w‖| by
    rw [abs_mul, abs_of_pos hw'], e]
  -- `ζ(0) - m |w| = X₀ Y₁ + Y₀ (|w| - X₁)`
  have key : (star z₀ * w₀).im - m * ‖w‖ = z₀.re * w₀.im + z₀.im * (‖w‖ - w₀.re) := by
    rw [hζ0']; simp only [m]; ring
  have t1 : |(|(star z * w).im| - (star z₀ * w₀).im)| ≤ |(star z * w).im - (star z₀ * w₀).im| := by
    rw [abs_le]
    cases abs_cases (star z * w).im <;> cases abs_cases ((star z * w).im - (star z₀ * w₀).im)
      <;> constructor <;> linarith
  have t2 : |z₀.re * w₀.im + z₀.im * (‖w‖ - w₀.re)|
      ≤ |z₀.re| * |w₀.im| + |z₀.im| * |‖w‖ - w₀.re| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  calc |(|(star z * w).im| - m * ‖w‖)|
      = |(|(star z * w).im| - (star z₀ * w₀).im) + ((star z₀ * w₀).im - m * ‖w‖)| := by ring_nf
    _ ≤ |(|(star z * w).im| - (star z₀ * w₀).im)| + |(star z₀ * w₀).im - m * ‖w‖| := abs_add_le _ _
    _ ≤ _ := by rw [key]; linarith

/-- `lem:lin` (a) with Taylor bounds between `0` and the minimum `y*`. -/
theorem gap_at_min_taylor {ψ ψ' ψ'' : ℝ → ℂ} {A K ys : ℝ}
    (h1 : ∀ t ∈ uIcc 0 ys, HasDerivAt ψ (ψ' t) t) (h2 : ∀ t ∈ uIcc 0 ys, HasDerivAt ψ' (ψ'' t) t)
    (hA : ∀ t ∈ uIcc 0 ys, ‖ψ'' t‖ ≤ A) (hK : ∀ t ∈ uIcc 0 ys, ‖ψ t‖ ≤ K)
    (hc : (star (ψ ys) * ψ' ys).re = 0) (hw : ψ' ys ≠ 0)
    (hζ0 : 0 ≤ (star (ψ 0) * ψ' 0).im) (hX1 : 0 ≤ (ψ' 0).re) :
    |‖ψ ys‖ - -(ψ 0).im| ≤ (A * K * |ys| + |(ψ 0).re| * |(ψ' 0).im|
      + |(ψ 0).im| * (A * |ys| + |(ψ' 0).im|)) / ‖ψ' ys‖ := by
  have hw' : 0 < ‖ψ' ys‖ := norm_pos_iff.2 hw
  have h0 : (0 : ℝ) ∈ uIcc 0 ys := left_mem_uIcc
  have hys : ys ∈ uIcc 0 ys := right_mem_uIcc
  -- `|ζ(y*) - ζ(0)| ≤ A K |y*|`
  have hζ : |(star (ψ ys) * ψ' ys).im - (star (ψ 0) * ψ' 0).im| ≤ K * A * |ys| := by
    have hd : ∀ t ∈ uIcc 0 ys, HasDerivWithinAt (fun t => (star (ψ t) * ψ' t).im)
        ((star (ψ t) * ψ'' t).im) (uIcc 0 ys) t := fun t ht =>
      (hasDerivAt_zeta (h1 t ht) (h2 t ht)).hasDerivWithinAt
    have hb : ∀ t ∈ uIcc 0 ys, ‖(star (ψ t) * ψ'' t).im‖ ≤ K * A := fun t ht => by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (hK t ht) (hA t ht) (norm_nonneg _) ((norm_nonneg _).trans (hK t ht))
    have := convex_uIcc 0 ys |>.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hys
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
  -- `‖ψ'(y*) - ψ'(0)‖ ≤ A |y*|`
  have hψ' : ‖ψ' ys - ψ' 0‖ ≤ A * |ys| := by
    have := convex_uIcc 0 ys |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h2 t ht).hasDerivWithinAt) hA h0 hys
    rwa [Real.norm_eq_abs, sub_zero] at this
  -- `| |ψ'(y*)| - X₁ | ≤ A|y*| + |Y₁|`
  have hX : |‖ψ' ys‖ - (ψ' 0).re| ≤ A * |ys| + |(ψ' 0).im| := by
    have t1 : ‖ψ' ys‖ ≤ ‖ψ' ys - ψ' 0‖ + ‖ψ' 0‖ := by
      calc ‖ψ' ys‖ = ‖(ψ' ys - ψ' 0) + ψ' 0‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have t2 : ‖ψ' 0‖ ≤ ‖ψ' ys‖ + ‖ψ' ys - ψ' 0‖ := by
      calc ‖ψ' 0‖ = ‖ψ' ys - (ψ' ys - ψ' 0)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have t3 : ‖ψ' 0‖ ≤ |(ψ' 0).re| + |(ψ' 0).im| := Complex.norm_le_abs_re_add_abs_im _
    have t4 : (ψ' 0).re ≤ ‖ψ' 0‖ := Complex.re_le_norm _
    rw [abs_of_nonneg hX1] at t3
    rw [abs_le]; constructor <;> linarith
  refine (gap_at_min hc hw hζ0).trans ?_
  apply div_le_div_of_nonneg_right _ hw'.le
  have := mul_le_mul_of_nonneg_left hX (abs_nonneg (ψ 0).im)
  nlinarith

end Untwisting
