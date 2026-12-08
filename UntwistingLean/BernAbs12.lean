import Mathlib
import UntwistingLean.BernAbs11

/-!
# Layer B, part 5: weighted row sums (stage (c), part 14)

* `wrconv_l2`, `wrconvS_l2`: Lemma 7.2 on rows with a weight in the space index;
* the reindexed weighted row sums of `x` against `Gs` and `Φ`
  (`Vx1_le`: `∑ μ_a ‖x_{a+1}‖² ≤ Gs`, `Wx1_le`: `∑ μ_{a+1} ‖x_{a+1}‖² ≤ 64 Gs`,
  `Wx2_le`: `∑ μ_{a+1} ‖x_{a+2}‖² ≤ Gs`, `Vx0_le`: `∑ μ_a ‖x_a‖² ≤ Φ/16 + 64 Gs`,
  `Wx0_le`: `∑ μ_{a+1} ‖x_a‖² ≤ 4Φ + 144 Gs`).
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- Weighted row sum `∑_a w_a ∑_b f_{a+e,b}²`. -/
def wrow (K : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e : ℕ) : ℝ :=
  ∑ a ∈ range K, w a * ∑ b ∈ range K, f (a + e) b ^ 2

lemma wrow_nonneg {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (f : ℕ → ℕ → ℝ) (e : ℕ) :
    0 ≤ wrow K w f e :=
  sum_nonneg fun a _ => mul_nonneg (hw a) (sum_nonneg fun _ _ => sq_nonneg _)

lemma wrconv_l2 {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e : ℕ) :
    ∑ a ∈ range K, w a * ∑ b ∈ range K, rconv u f e a b ^ 2
      ≤ c1 ^ 2 * nsq1 K u * wrow K w f e := by
  unfold wrow
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := conv1_l2 u (f (a + e)) K
  unfold rconv
  have := mul_le_mul_of_nonneg_left h (hw a)
  unfold nsq1 at this ⊢
  nlinarith

lemma wrconvS_l2 {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e : ℕ) :
    ∑ a ∈ range K, w a * ∑ b ∈ range K, rconvS u f e a b ^ 2
      ≤ c1 ^ 2 * nsq1 K u * wrow K w f e := by
  unfold wrow
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := conv1_l2 u (f (a + e)) K
  have hsh : ∑ b ∈ range K, rconvS u f e a b ^ 2 ≤ ∑ b ∈ range K, conv1 u (f (a + e)) b ^ 2 := by
    unfold rconvS
    rcases K with _ | K
    · simp
    rw [sum_range_succ', sum_range_succ (fun b => conv1 u (f (a + e)) b ^ 2)]
    simp only [show ¬(1 ≤ 0) by omega, if_false, Nat.le_add_left, if_true, Nat.add_sub_cancel]
    have := sq_nonneg (conv1 u (f (a + e)) K)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  have := mul_le_mul_of_nonneg_left (hsh.trans h) (hw a)
  unfold nsq1 at this ⊢
  nlinarith

lemma mu_succ_le_mub (a : ℕ) : mu (a + 1) ≤ 64 * mub (a + 1) := mu_le_mub (by omega)

lemma mub_succ (a : ℕ) : mub (a + 1) = mu a := by unfold mub; rw [if_pos (by omega)]; rfl

section rows
variable {K N : ℕ} {x : ℕ → ℕ → ℝ} (hK : N + 3 ≤ K) (hxT : ∀ a b, N < a + 2 * b → x a b = 0)
include hK hxT

/-- Shifting the space index of a weighted row sum: `∑_a v_{a+e} ‖x_{a+e}‖² ≤ ∑_a v_a ‖x_a‖²`. -/
lemma row_shift_le {v : ℕ → ℝ} (hv : ∀ a, 0 ≤ v a) (e : ℕ) :
    ∑ a ∈ range K, v (a + e) * ∑ b ∈ range K, x (a + e) b ^ 2
      ≤ ∑ a ∈ range K, v a * ∑ b ∈ range K, x a b ^ 2 := by
  have hg : ∀ a, 0 ≤ v a * ∑ b ∈ range K, x a b ^ 2 := fun a =>
    mul_nonneg (hv a) (sum_nonneg fun _ _ => sq_nonneg _)
  have hz : ∀ a, K ≤ a → v a * ∑ b ∈ range K, x a b ^ 2 = 0 := fun a ha => by
    rw [sum_eq_zero fun b _ => by rw [hxT a b (by omega)]; simp, mul_zero]
  calc ∑ a ∈ range K, v (a + e) * ∑ b ∈ range K, x (a + e) b ^ 2
      = ∑ a ∈ (range K).map (addRightEmbedding e), v a * ∑ b ∈ range K, x a b ^ 2 := by
        rw [sum_map]; rfl
    _ ≤ ∑ a ∈ range K, v a * ∑ b ∈ range K, x a b ^ 2 := by
        rw [← sum_filter_add_sum_filter_not ((range K).map (addRightEmbedding e)) (· < K)]
        rw [sum_eq_zero (s := ((range K).map (addRightEmbedding e)).filter (fun a => ¬ a < K))
          fun a ha => hz a (by simp only [mem_filter] at ha; omega), add_zero]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hg a
        intro a ha
        simp only [mem_filter, mem_map, mem_range] at ha ⊢
        exact ha.2

lemma Gs_eq_rows : Gs K x = ∑ a ∈ range K, mub a * ∑ b ∈ range K, x a b ^ 2 := by
  unfold Gs bsum; simp only [mul_sum]

lemma Vx1_le : wrow K mu x 1 ≤ Gs K x := by
  unfold wrow
  rw [Gs_eq_rows hK hxT]
  have := row_shift_le hK hxT (v := mub) mub_nonneg 1
  simp only [mub_succ] at this
  exact this

lemma Wx2_le : wrow K (fun a => mu (a + 1)) x 2 ≤ Gs K x := by
  unfold wrow
  rw [Gs_eq_rows hK hxT]
  have := row_shift_le hK hxT (v := mub) mub_nonneg 2
  simp only [show ∀ a, mub (a + 2) = mu (a + 1) from fun a => mub_succ (a + 1)] at this
  exact this

lemma Wx1_le : wrow K (fun a => mu (a + 1)) x 1 ≤ 64 * Gs K x := by
  unfold wrow
  rw [Gs_eq_rows hK hxT, mul_sum]
  have := row_shift_le hK hxT (v := fun a => 64 * mub a) (fun a => by
    have := mub_nonneg a; positivity) 1
  refine le_trans ?_ (this.trans (le_of_eq (sum_congr rfl fun a _ => by ring)))
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mu_succ_le_mub a)
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma Vx0_le : wrow K mu x 0 ≤ nsq K x / 16 + 64 * Gs K x := by
  unfold wrow nsq bsum
  rw [Gs_eq_rows hK hxT]
  simp only [Nat.add_zero]
  rcases K with _ | K
  · simp
  rw [sum_range_succ', sum_range_succ' (fun a => ∑ b ∈ range (K + 1), x a b ^ 2),
    sum_range_succ' (fun a => mub a * ∑ b ∈ range (K + 1), x a b ^ 2), mu_zero]
  have hmub0 : mub 0 = 0 := by unfold mub; simp
  rw [hmub0, zero_mul, add_zero]
  have e2 : 64 * ∑ a ∈ range K, mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2
      = ∑ a ∈ range K, 64 * (mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2) := by
    rw [mul_sum]
  have h1 : ∑ a ∈ range K, mu (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2
      ≤ ∑ a ∈ range K, 64 * (mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2) :=
    sum_le_sum fun a _ => by
      have := mul_le_mul_of_nonneg_right (mu_succ_le_mub a)
        (show 0 ≤ ∑ b ∈ range (K + 1), x (a + 1) b ^ 2 from sum_nonneg fun b _ => sq_nonneg _)
      linarith
  have h2 : 0 ≤ ∑ a ∈ range K, ∑ b ∈ range (K + 1), x (a + 1) b ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ b ∈ range (K + 1), x 0 b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma Wx0_le : wrow K (fun a => mu (a + 1)) x 0 ≤ 4 * nsq K x + 144 * Gs K x := by
  unfold wrow nsq bsum
  rw [Gs_eq_rows hK hxT]
  simp only [Nat.add_zero]
  rcases K with _ | K
  · simp
  rw [sum_range_succ', sum_range_succ' (fun a => ∑ b ∈ range (K + 1), x a b ^ 2),
    sum_range_succ' (fun a => mub a * ∑ b ∈ range (K + 1), x a b ^ 2)]
  have hmub0 : mub 0 = 0 := by unfold mub; simp
  rw [hmub0, zero_mul, add_zero, mul_add]
  have e2 : 144 * ∑ a ∈ range K, mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2
      = ∑ a ∈ range K, 144 * (mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2) := by
    rw [mul_sum]
  have hmu1 : mu (0 + 1) ≤ 4 := by have := mu_le 1; norm_num at this ⊢; linarith
  have h1 : ∑ a ∈ range K, mu (a + 1 + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2
      ≤ ∑ a ∈ range K, 144 * (mub (a + 1) * ∑ b ∈ range (K + 1), x (a + 1) b ^ 2) :=
    sum_le_sum fun a _ => by
      have h := mu_le (a + 1 + 1)
      have h' := mub_ge (show 1 ≤ a + 1 by omega)
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hm : mu (a + 1 + 1) ≤ 144 * mub (a + 1) := by
        push_cast at h h'; nlinarith
      have := mul_le_mul_of_nonneg_right hm
        (show 0 ≤ ∑ b ∈ range (K + 1), x (a + 1) b ^ 2 from sum_nonneg fun b _ => sq_nonneg _)
      linarith
  have h2 : 0 ≤ ∑ a ∈ range K, ∑ b ∈ range (K + 1), x (a + 1) b ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ b ∈ range (K + 1), x 0 b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hmu1 h3
  linarith

end rows

end Bern
end Untwisting
