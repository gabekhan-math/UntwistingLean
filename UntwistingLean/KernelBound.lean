import Mathlib

/-!
# A lower bound for the window kernel

`lem:modelwindow` uses that the window kernel `k(s) = e^{-s²/4e²h} - e^{-s²/4h}` is bounded below on the
window `√h ≤ |s| ≤ e√h`. In the variable `u = s²/h ∈ [1, e²]` this reads
`e^{-u/(4e²)} - e^{-u/4} ≥ 0.17`. (The paper uses the sharper `0.1879`, from monotonicity; `0.17`
is enough.)
-/

open Real

namespace Untwisting

lemma exp_two_bounds : 7.38 < exp 2 ∧ exp 2 < 7.39 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [e]
  constructor <;> nlinarith

/-- `e^{-y} ≤ 1/(1 + y + y²/2)` for `y ≥ 0`. -/
lemma exp_neg_le_inv_quadratic {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact quadratic_le_exp_of_nonneg hy

lemma kernel_min {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ exp 2) :
    17 / 100 ≤ exp (-(u / (4 * exp 2))) - exp (-(u / 4)) := by
  obtain ⟨he1, he2⟩ := exp_two_bounds
  set x := u / (4 * exp 2) with hx
  set y := u / 4 - x with hy
  have hsplit : exp (-(u / 4)) = exp (-x) * exp (-y) := by
    rw [← exp_add]; congr 1; rw [hy]; ring
  rw [hsplit]
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 4 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  -- `y = u β` with `β = 1/4 - 1/(4e²) ≥ 0.2161`
  have hβ : (0.2161 : ℝ) ≤ 1 / 4 - 1 / (4 * exp 2) := by
    have : 1 / (4 * exp 2) ≤ 1 / (4 * 7.38) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [show (1 : ℝ) / (4 * 7.38) < 0.0339 by norm_num]
  have hyu : y = u * (1 / 4 - 1 / (4 * exp 2)) := by rw [hy, hx]; ring
  have hy0 : 0 ≤ y := by rw [hyu]; nlinarith
  have hex : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hey := exp_neg_le_inv_quadratic hy0
  -- `1 - e^{-y} ≥ Q/(1+Q)` with `Q = y + y²/2`
  set Q := y + y ^ 2 / 2
  have hQ0 : 0 ≤ Q := by positivity
  have hQ : 1 - Q / (1 + Q) = 1 / (1 + y + y ^ 2 / 2) := by
    rw [show 1 + y + y ^ 2 / 2 = 1 + Q by simp only [Q]; ring]
    field_simp; ring
  have hfac : exp (-x) - exp (-x) * exp (-y) = exp (-x) * (1 - exp (-y)) := by ring
  rw [hfac]
  have h1y : Q / (1 + Q) ≤ 1 - exp (-y) := by linarith
  have hratio : ∀ q₀ : ℝ, 0 ≤ q₀ → q₀ ≤ Q → q₀ / (1 + q₀) ≤ Q / (1 + Q) := by
    intro q₀ hq₀ hq
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  rcases le_total u 2 with hu | hu
  · -- `u ≤ 2`: `x ≤ 0.0678`, `y ≥ 0.2161`
    have hx2 : x ≤ 0.0678 := by
      rw [hx, div_le_iff₀ (by positivity)]; nlinarith
    have hyl : (0.2161 : ℝ) ≤ y := by rw [hyu]; nlinarith
    have hQl : (0.2161 + 0.2161 ^ 2 / 2 : ℝ) ≤ Q := by simp only [Q]; nlinarith
    have := hratio _ (by norm_num) hQl
    have hprod : (1 - 0.0678) * ((0.2161 + 0.2161 ^ 2 / 2) / (1 + (0.2161 + 0.2161 ^ 2 / 2)))
        ≤ exp (-x) * (1 - exp (-y)) := by
      apply mul_le_mul (by linarith) (this.trans h1y) (by norm_num) (exp_pos _).le
    linarith [show (17 / 100 : ℝ) ≤ (1 - 0.0678) *
      ((0.2161 + 0.2161 ^ 2 / 2) / (1 + (0.2161 + 0.2161 ^ 2 / 2))) by norm_num]
  · -- `u ≥ 2`: `x ≤ 1/4`, `y ≥ 0.4322`
    have hyl : (0.4322 : ℝ) ≤ y := by rw [hyu]; nlinarith
    have hQl : (0.4322 + 0.4322 ^ 2 / 2 : ℝ) ≤ Q := by simp only [Q]; nlinarith
    have := hratio _ (by norm_num) hQl
    have hprod : (1 - 1 / 4) * ((0.4322 + 0.4322 ^ 2 / 2) / (1 + (0.4322 + 0.4322 ^ 2 / 2)))
        ≤ exp (-x) * (1 - exp (-y)) := by
      apply mul_le_mul (by linarith) (this.trans h1y) (by norm_num) (exp_pos _).le
    linarith [show (17 / 100 : ℝ) ≤ (1 - 1 / 4) *
      ((0.4322 + 0.4322 ^ 2 / 2) / (1 + (0.4322 + 0.4322 ^ 2 / 2))) by norm_num]

end Untwisting
