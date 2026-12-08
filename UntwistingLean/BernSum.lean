import Mathlib
import UntwistingLean.BernArray

/-!
# Finite-sum inequalities for Theorem 7.1 (stage (c), part 2)

Generic tools: box sums, Cauchy–Schwarz and Young on finite sums, row convolutions
(`conv1` applied to each row of a two-index array), and their `ℓ²` bounds from Lemma 7.2.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- Box sum of a two-index array. -/
def bsum (K : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ range K, ∑ b ∈ range K, f a b

/-- The squared `ℓ²` norm over the box. -/
def nsq (K : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := bsum K fun a b => f a b ^ 2

lemma nsq_nonneg (K : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ nsq K f := by
  unfold nsq bsum; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- One-index squared norm. -/
def nsq1 (K : ℕ) (u : ℕ → ℝ) : ℝ := ∑ m ∈ range K, u m ^ 2

lemma nsq1_nonneg (K : ℕ) (u : ℕ → ℝ) : 0 ≤ nsq1 K u := by
  unfold nsq1; exact sum_nonneg fun _ _ => sq_nonneg _

lemma bsum_add (K : ℕ) (f g : ℕ → ℕ → ℝ) :
    bsum K (fun a b => f a b + g a b) = bsum K f + bsum K g := by
  unfold bsum; simp only [sum_add_distrib]

lemma bsum_le {K : ℕ} {f g : ℕ → ℕ → ℝ} (h : ∀ a < K, ∀ b < K, f a b ≤ g a b) :
    bsum K f ≤ bsum K g :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => h a (mem_range.1 ha) b (mem_range.1 hb)

lemma bsum_mul_left (K : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    bsum K (fun a b => c * f a b) = c * bsum K f := by
  unfold bsum; simp only [mul_sum]

/-- **Young**: `2 x y ≤ ε x² + y²/ε`. -/
lemma young {x y ε : ℝ} (hε : 0 < ε) : 2 * (x * y) ≤ ε * x ^ 2 + y ^ 2 / ε := by
  have h : 0 ≤ (ε * x - y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have e : (ε * x - y) ^ 2 / ε = ε * x ^ 2 - 2 * (x * y) + y ^ 2 / ε := by
    field_simp; ring
  linarith

/-- **Cauchy–Schwarz then Young on a box**: `2 ∑ f g ≤ ε ‖f‖² + ‖g‖²/ε`. -/
lemma two_bsum_le (K : ℕ) (f g : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    2 * bsum K (fun a b => f a b * g a b) ≤ ε * nsq K f + nsq K g / ε := by
  have h : ∀ a b, 2 * (f a b * g a b) ≤ ε * f a b ^ 2 + g a b ^ 2 / ε := fun a b => young hε
  unfold nsq bsum
  rw [mul_sum, mul_sum, sum_div]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun b _ => h a b

/-- Row convolution: `(u ⊛ f_a)_b`, in the time index, of row `a + e` of `f`. -/
noncomputable def rconv (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e a b : ℕ) : ℝ := conv1 u (f (a + e)) b

/-- **Lemma 7.2 on rows**: `∑_{a,b} (u ⊛ f_{a+e})_b² ≤ c₁² ‖u‖² ‖f‖²`, for a box large enough
for the shift (`K + e ≤ K'`). -/
lemma rconv_l2 (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e K K' : ℕ) (hK : K + e ≤ K') :
    nsq K (rconv u f e) ≤ c1 ^ 2 * (nsq1 K' u * nsq K' f) := by
  unfold nsq bsum rconv
  have h : ∀ a ∈ range K, ∑ b ∈ range K, conv1 u (f (a + e)) b ^ 2
      ≤ c1 ^ 2 * (nsq1 K u * ∑ b ∈ range K, f (a + e) b ^ 2) := fun a _ => conv1_l2 u _ K
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (nsq1_nonneg _ _)) (sq_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _
  · -- shift the row index and enlarge the box
    calc ∑ a ∈ range K, ∑ b ∈ range K, f (a + e) b ^ 2
        ≤ ∑ a ∈ range K, ∑ b ∈ range K', f (a + e) b ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
            fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ (range K).map (addRightEmbedding e), ∑ b ∈ range K', f a b ^ 2 := by
          rw [sum_map]; rfl
      _ ≤ ∑ a ∈ range K', ∑ b ∈ range K', f a b ^ 2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _
          intro a ha
          simp only [mem_map, mem_range, addRightEmbedding_apply] at ha ⊢
          obtain ⟨a', ha', rfl⟩ := ha
          omega

/-- **Lemma 7.2, two indices, on boxes of different sizes**. -/
lemma conv2_l2' (u v : ℕ → ℕ → ℝ) (K K' : ℕ) (hK : K ≤ K') :
    nsq K (conv2 u v) ≤ c2 ^ 2 * (nsq K' u * nsq K' v) := by
  have h := conv2_l2 u v K' K'
  have h1 : nsq K (conv2 u v) ≤ nsq K' (conv2 u v) := by
    unfold nsq bsum
    calc ∑ a ∈ range K, ∑ b ∈ range K, conv2 u v a b ^ 2
        ≤ ∑ a ∈ range K, ∑ b ∈ range K', conv2 u v a b ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_mono hK)
            fun _ _ _ => sq_nonneg _
      _ ≤ ∑ a ∈ range K', ∑ b ∈ range K', conv2 u v a b ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_mono hK) fun _ _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _
  exact h1.trans h

end Bern
end Untwisting
