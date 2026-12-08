import Mathlib
import UntwistingLean.BernAbs2

/-!
# The time-weight term: the two regimes and the trade (stage (c), part 5)

`notes/thm-AN-bernstein.md` §7.5, "Linear structure". With the budgets
`B_{ab} = μ_{a-1} x_{ab}² / (p²τ)` (`a ≥ 1`), `𝒢 = ∑ B`:
* regime `a ≥ 1, b ≤ a²`: `(a+2b)/τ · x² ≤ 48 p² B_{ab}`;
* regime `a² < b`: by the trade `x_{ab} ≤ t₁ x_{a+2,b-1} + t₂ L_{a,b-1}`,
  `(a+2b)/τ · x² ≤ 384 (r²/p²) B_{a+2,b-1} + 96 r² τ L_{a,b-1}²`.
Summing (`time_weight`), each budget is used at most once by each regime.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- The budget weight `μ_{a-1}` (zero at `a = 0`). -/
noncomputable def mub (a : ℕ) : ℝ := if 1 ≤ a then mu (a - 1) else 0

lemma mub_nonneg (a : ℕ) : 0 ≤ mub a := by unfold mub; split_ifs <;> simp [mu_nonneg]

/-- `μ_{a-1} ≥ a²/16` for `a ≥ 1`. -/
lemma mub_ge {a : ℕ} (ha : 1 ≤ a) : (a : ℝ) ^ 2 / 16 ≤ mub a := by
  unfold mub; rw [if_pos ha]
  have := mu_ge (a - 1)
  rw [Nat.cast_sub ha] at this
  push_cast at this
  simpa using this

/-- Reindexing a shifted box sum (`(a, b) ↦ (a+2, b-1)` is injective). -/
lemma shift_sum_le {K : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ a b, 0 ≤ g a b)
    (hgK : ∀ a b, K ≤ a → g a b = 0) :
    bsum K (fun a b => if 1 ≤ b then g (a + 2) (b - 1) else 0) ≤ bsum K g := by
  unfold bsum
  have h1 : ∀ a ∈ range K, ∑ b ∈ range K, (if 1 ≤ b then g (a + 2) (b - 1) else 0)
      ≤ ∑ b ∈ range K, g (a + 2) b := by
    intro a _
    rcases K with _ | K
    · simp
    · rw [sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, if_false, add_zero, Nat.le_add_left, if_true,
        Nat.add_sub_cancel]
      rw [sum_range_succ (fun b => g (a + 2) b)]
      linarith [hg (a + 2) K]
  refine (sum_le_sum h1).trans ?_
  calc ∑ a ∈ range K, ∑ b ∈ range K, g (a + 2) b
      = ∑ a ∈ (range K).map (addRightEmbedding 2), ∑ b ∈ range K, g a b := by
        rw [sum_map]; rfl
    _ ≤ ∑ a ∈ range K, ∑ b ∈ range K, g a b := by
        rw [← sum_filter_add_sum_filter_not ((range K).map (addRightEmbedding 2)) (· < K)]
        have hz : ∑ a ∈ ((range K).map (addRightEmbedding 2)).filter (fun a => ¬ a < K),
            ∑ b ∈ range K, g a b = 0 :=
          sum_eq_zero fun a ha => sum_eq_zero fun b _ => hgK a b (by
            simp only [mem_filter] at ha; omega)
        rw [hz, add_zero]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sum_nonneg fun _ _ => hg _ _
        intro a ha
        simp only [mem_filter, mem_map, mem_range] at ha ⊢
        exact ha.2

/-- The arithmetic of regime A: `a + 2b ≤ 48 μ_{a-1}` when `a ≥ 1` and `b ≤ a²`. -/
lemma regimeA {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ a ^ 2) : ((a : ℝ) + 2 * b) ≤ 48 * mub a := by
  have h := mub_ge ha
  have hb' : (b : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hb
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

/-- The arithmetic of regime B: `2 (a+2b) μ_a ((b+1)²/b³)² ≤ 384` when `1 ≤ b`, `a² < b`. -/
lemma regimeB {a b : ℕ} (hb : 1 ≤ b) (hab : a ^ 2 < b) :
    2 * ((a : ℝ) + 2 * b) * mu a * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2 ≤ 384 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (a : ℝ) ^ 2 < b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hmu := mu_le a
  have hmu0 := mu_nonneg a
  -- `μ_a ≤ (a+1)² ≤ 4b`, `a + 2b ≤ 3b`, `((b+1)²/b³)² ≤ 16/b²`
  have h1 : mu a ≤ 4 * b := by nlinarith
  have h2 : (a : ℝ) + 2 * b ≤ 3 * b := by nlinarith
  have h3 : (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2 ≤ 16 / (b : ℝ) ^ 2 := by
    have hb0 : (0 : ℝ) < b := by linarith
    rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((b : ℝ) + 1) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by nlinarith
    have h4 : (((b : ℝ) + 1) ^ 2) ^ 2 ≤ (4 * (b : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    rw [show ((b : ℝ) + 1) ^ (2 * 2) = (((b : ℝ) + 1) ^ 2) ^ 2 by rw [pow_mul]]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (b : ℝ))
    nlinarith
  have hb0 : (0 : ℝ) < b := by linarith
  have h5 : 0 ≤ (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2 := sq_nonneg _
  calc 2 * ((a : ℝ) + 2 * b) * mu a * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2
      ≤ 2 * (3 * b) * (4 * b) * (16 / (b : ℝ) ^ 2) := by
        gcongr
    _ = 384 := by field_simp; ring

/-- The arithmetic of the trade remainder: `(a + 2b) ((b+1)²/b³)² ≤ 48` when `1 ≤ b`, `a² < b`. -/
lemma regimeB' {a b : ℕ} (hb : 1 ≤ b) (hab : a ^ 2 < b) :
    ((a : ℝ) + 2 * b) * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2 ≤ 48 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (a : ℝ) ^ 2 < b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2 : (a : ℝ) + 2 * b ≤ 3 * b := by nlinarith
  have hb0 : (0 : ℝ) < b := by linarith
  have h3 : (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2 ≤ 16 / (b : ℝ) ^ 2 := by
    rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((b : ℝ) + 1) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by nlinarith
    have h4 : (((b : ℝ) + 1) ^ 2) ^ 2 ≤ (4 * (b : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    rw [show ((b : ℝ) + 1) ^ (2 * 2) = (((b : ℝ) + 1) ^ 2) ^ 2 by rw [pow_mul]]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (b : ℝ))
    nlinarith
  calc ((a : ℝ) + 2 * b) * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2
      ≤ (3 * b) * (16 / (b : ℝ) ^ 2) := by
        gcongr
    _ ≤ 48 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end Bern
end Untwisting
