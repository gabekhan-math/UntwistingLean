import Mathlib

/-!
# Numerical constants in the untwisting paper

Each statement is a numerical claim made in `untwisting-v5.tex`, cited by its `\label`.
-/

namespace Untwisting

/-- `cor:survive`: a bump keeps at least `1/2017` of total curvature at the later time,
since `(1 - 1344⁻²)/1344 - 1/4032 ≥ 1/2017`. -/
theorem survive_const : (1 - 1 / (1344 : ℝ) ^ 2) / 1344 - 1 / 4032 ≥ 1 / 2017 := by
  norm_num

/-- `cor:survive`: with `A_* = √(8064 K₀)` the leakage of the persistence window is
`2K₀ / A_*² = 1/4032`. -/
theorem leakage_const (K₀ : ℝ) (hK : 0 < K₀) :
    2 * K₀ / (Real.sqrt (8064 * K₀)) ^ 2 = 1 / 4032 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- `lem:record`: an arc of length `1/(42√m)` on which `κ ≥ √m/2` has total curvature
at least `1/84`. -/
theorem plateau_const (m : ℝ) (hm : 0 < m) :
    (1 / 2) * Real.sqrt m * (1 / (42 * Real.sqrt m)) = 1 / 84 := by
  have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  field_simp
  ring

/-- Step 7 of `prop:crossing`: with `r = 2^{-1/2}`, `(1+r)/(1-r)³ < 68`. -/
theorem crossing_sum_const :
    (1 + (Real.sqrt 2)⁻¹) / (1 - (Real.sqrt 2)⁻¹) ^ 3 < 68 := by
  have h1 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr1 : (Real.sqrt 2)⁻¹ < 0.707109 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [show (0.707109 : ℝ)⁻¹ < 1.41421 by norm_num]
  have hr0 : (0.7 : ℝ) < (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith [show (1.42 : ℝ) < (0.7 : ℝ)⁻¹ by norm_num]
  set r := (Real.sqrt 2)⁻¹
  have hpos : 0 < (1 - r) ^ 3 := by
    have : 0 < 1 - r := by linarith
    positivity
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr0),
    mul_pos (mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hr0)) (sub_pos.mpr hr0),
    sq_nonneg (r - 0.7)]

/-- `lem:static`(iv): the constant `0.975² / 1.011³ ≥ 0.919`. -/
theorem core_ratio_const : (0.975 : ℝ) ^ 2 / 1.011 ^ 3 ≥ 0.919 := by
  norm_num

/-- `lem:static`(iv): `0.919 · 4/√5 ≥ 1.64`. -/
theorem core_dissipation_const : 0.919 * (4 / Real.sqrt 5) ≥ (1.64 : ℝ) := by
  have h : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5 : 0 < Real.sqrt 5 := by positivity
  rw [ge_iff_le, mul_div_assoc', le_div_iff₀ h5]
  nlinarith

end Untwisting
