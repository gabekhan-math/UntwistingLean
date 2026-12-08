import Mathlib

/-!
# `d ≤ 10⁻⁵` gives `L ≥ 11` and `L³ d ≤ 0.016`, where `L = log(1/d)`

These are the numerical facts that the proof of `lem:corebound` uses. The second needs
`(log x)³/x` to be decreasing for `x ≥ e³`, together with `log 10 ≤ 2.31`.
-/

open Real Set

namespace Untwisting

lemma log_ten_bounds : 2.2 ≤ log 10 ∧ log 10 ≤ 2.31 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have e2 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    -- `e^{2.2} = e² e^{0.2} ≤ 7.39 · 1.25`
    have h3 : exp (0.2 : ℝ) ≤ 1.25 := by
      have := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have : exp (2.2 : ℝ) = exp 2 * exp 0.2 := by rw [← exp_add]; norm_num
    rw [this, e2]
    have : exp 1 ^ 2 ≤ (2.7183 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos 1).le (by linarith) 2
    nlinarith [exp_pos (0.2 : ℝ)]
  · rw [log_le_iff_le_exp (by norm_num)]
    have h3 : (1.358 : ℝ) ≤ exp 0.31 := by
      have := Real.quadratic_le_exp_of_nonneg (x := (0.31 : ℝ)) (by norm_num)
      norm_num at this ⊢; linarith
    have : exp (2.31 : ℝ) = exp 2 * exp 0.31 := by rw [← exp_add]; norm_num
    rw [this, e2]
    have : (2.718 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith

/-- `(log x)³ / x` is decreasing on `[e³, ∞)`. -/
lemma log_cube_div_antitone : AntitoneOn (fun x => log x ^ 3 / x) (Ici (exp 3)) := by
  have hpos : ∀ x ∈ Ici (exp 3), 0 < x := fun x hx => (exp_pos 3).trans_le hx
  have hd : ∀ x ∈ Ici (exp 3), HasDerivAt (fun x => log x ^ 3 / x)
      ((3 * log x ^ 2 * x⁻¹ * x - log x ^ 3 * 1) / x ^ 2) x := by
    intro x hx
    have := (((hasDerivAt_log (hpos x hx).ne').pow 3).div (hasDerivAt_id x) (hpos x hx).ne')
    refine this.congr_deriv ?_
    simp only [id, Pi.pow_apply]; push_cast; ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    have hx0 := hpos x hx'
    have hl : 3 ≤ log x := by rw [← log_exp 3]; exact log_le_log (exp_pos 3) hx'
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one, mul_one]
    nlinarith [sq_nonneg (log x)]

theorem small_d_bounds {d : ℝ} (hd : 0 < d) (hd5 : d ≤ 1 / 100000) :
    11 ≤ log (1 / d) ∧ log (1 / d) ^ 3 * d ≤ 0.016 := by
  obtain ⟨h10l, h10u⟩ := log_ten_bounds
  have hx : (100000 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have hl5 : log 100000 = 5 * log 10 := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, log_pow]; norm_num
  constructor
  · calc (11 : ℝ) ≤ 5 * log 10 := by linarith
      _ = log 100000 := hl5.symm
      _ ≤ log (1 / d) := log_le_log (by norm_num) hx
  · have he3 : exp 3 ≤ 100000 := by
      have h1 := Real.exp_one_lt_d9
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      have : exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos 1).le (by linarith) 3
      linarith [show (2.7183 : ℝ) ^ 3 ≤ 100000 by norm_num]
    have hmono := log_cube_div_antitone he3 (he3.trans hx) hx
    simp only at hmono
    have e : log (1 / d) ^ 3 / (1 / d) = log (1 / d) ^ 3 * d := by field_simp
    rw [e] at hmono
    refine hmono.trans ?_
    rw [hl5, div_le_iff₀ (by norm_num)]
    have : (5 * log 10) ^ 3 ≤ (5 * 2.31) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith [show ((5 : ℝ) * 2.31) ^ 3 ≤ 0.016 * 100000 by norm_num]

end Untwisting
