import Mathlib

/-!
# Descent in space (`lem:space`)

If `f` is holomorphic on the unit disc with `|f| ≤ 3`, and its Taylor coefficients at `0` satisfy
`|f^{(j)}(0)|/j! ≤ M^{-J}` for `j ≤ J` (`M ≥ 6`), then `|f| ≤ 3 M^{-J}` on the disc of radius
`1/(2M)`. The head (orders `≤ J`) contributes at most `2M^{-J}`; Cauchy's bound on the radius `1/2`
gives `|a_j| ≤ 3·2^j`, so the tail contributes at most `3M^{-J-1}/(1 - 1/M) ≤ M^{-J}`.
-/

open Metric Complex Nat

namespace Untwisting

theorem space_descent {f : ℂ → ℂ} {M : ℝ} {J : ℕ} (hM : 6 ≤ M)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 3)
    (ha : ∀ j ≤ J, ‖iteratedDeriv j f 0‖ / j ! ≤ (1 / M) ^ J) {z : ℂ} (hz : ‖z‖ ≤ 1 / (2 * M)) :
    ‖f z‖ ≤ 3 * (1 / M) ^ J := by
  have hM0 : 0 < M := by linarith
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, _root_.dist_zero_right]
    calc ‖z‖ ≤ 1 / (2 * M) := hz
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  -- Taylor expansion
  have hT := Complex.hasSum_taylorSeries_on_ball hf hzb
  simp only [sub_zero] at hT
  set a : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ • z ^ n • iteratedDeriv n f 0
  -- Cauchy: `|f^{(n)}(0)| ≤ n! 3 2^n`
  have hC : ∀ n, ‖iteratedDeriv n f 0‖ ≤ n ! * 3 / (1 / 2) ^ n := by
    intro n
    have hd : DiffContOnCl ℂ f (ball (0 : ℂ) (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hf.mono (closedBall_subset_ball (by norm_num))
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hd
      (fun w hw => hb w (sphere_subset_ball (by norm_num) hw))
  have hzn : ∀ n, ‖z‖ ^ n ≤ (1 / (2 * M)) ^ n := fun n => pow_le_pow_left₀ (norm_nonneg _) hz n
  have hterm : ∀ n, ‖a n‖ ≤ 3 * (1 / M) ^ n := by
    intro n
    simp only [a, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc (n ! : ℝ)⁻¹ * (‖z‖ ^ n * ‖iteratedDeriv n f 0‖)
        ≤ (n ! : ℝ)⁻¹ * ((1 / (2 * M)) ^ n * (n ! * 3 / (1 / 2) ^ n)) := by
          gcongr; exact hC n
      _ = 3 * (1 / M) ^ n := by field_simp; ring
  have hsumm : Summable fun n => ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm
      ((summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hM0]; linarith)).mul_left 3)
  rw [← hT.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsumm).trans ?_
  rw [← hsumm.sum_add_tsum_nat_add (J + 1)]
  -- the head
  have hhead : ∑ i ∈ Finset.range (J + 1), ‖a i‖ ≤ 2 * (1 / M) ^ J := by
    calc ∑ i ∈ Finset.range (J + 1), ‖a i‖ ≤ ∑ i ∈ Finset.range (J + 1), (1 / M) ^ J * (1 / 2) ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiJ : i ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          simp only [a, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
          have hfac : (0 : ℝ) < i ! := by exact_mod_cast Nat.factorial_pos i
          have h1 := ha i hiJ
          have h2 : ‖z‖ ^ i ≤ (1 / 2) ^ i := (hzn i).trans (pow_le_pow_left₀ (by positivity)
            (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) i)
          calc (i ! : ℝ)⁻¹ * (‖z‖ ^ i * ‖iteratedDeriv i f 0‖)
              = ‖z‖ ^ i * (‖iteratedDeriv i f 0‖ / i !) := by field_simp
            _ ≤ (1 / 2) ^ i * (1 / M) ^ J := by gcongr
            _ = _ := by ring
      _ = (1 / M) ^ J * ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
      _ ≤ (1 / M) ^ J * 2 := by
          gcongr
          calc ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ i ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
                (summable_geometric_two).sum_le_tsum _ (fun i _ => by positivity)
            _ = 2 := tsum_geometric_two
      _ = 2 * (1 / M) ^ J := by ring
  -- the tail
  have hq : (1 / M) < 1 := by rw [div_lt_one hM0]; linarith
  have htail : ∑' i, ‖a (i + (J + 1))‖ ≤ (1 / M) ^ J := by
    have hs2 : Summable fun i : ℕ => 3 * (1 / M) ^ (J + 1) * (1 / M) ^ i :=
      (summable_geometric_of_lt_one (by positivity) hq).mul_left _
    calc ∑' i, ‖a (i + (J + 1))‖ ≤ ∑' i : ℕ, 3 * (1 / M) ^ (J + 1) * (1 / M) ^ i := by
          refine (hsumm.comp_injective (add_left_injective (J + 1))).tsum_le_tsum (fun i => ?_) hs2
          calc ‖a (i + (J + 1))‖ ≤ 3 * (1 / M) ^ (i + (J + 1)) := hterm _
            _ = _ := by ring
      _ = 3 * (1 / M) ^ (J + 1) * (1 - 1 / M)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]
      _ ≤ (1 / M) ^ J := by
          have h1 : (1 - 1 / M)⁻¹ ≤ 6 / 5 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            have : 1 / M ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hM
            linarith
          have h2 : 3 * (1 / M) ≤ 1 / 2 := by
            have : 1 / M ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hM
            linarith
          have h3 : 0 ≤ (1 / M) ^ J := by positivity
          calc 3 * (1 / M) ^ (J + 1) * (1 - 1 / M)⁻¹
              = (1 / M) ^ J * (3 * (1 / M)) * (1 - 1 / M)⁻¹ := by ring
            _ ≤ (1 / M) ^ J * (1 / 2) * (6 / 5) := by gcongr
            _ ≤ (1 / M) ^ J := by nlinarith
  linarith

end Untwisting
