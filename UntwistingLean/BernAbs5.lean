import Mathlib
import UntwistingLean.BernAbs4

/-!
# Layer A: the differential inequality for `Φ_N` from normalised bounds (stage (c), part 7)

`notes/thm-AN-bernstein.md` §7.5–7.6. At one point, with `p = 1/16` (`β = 2⁻⁸`) and
`r = 1/4096` (`γ = 2⁻²⁴`), the normalised arrays satisfy the hypotheses listed in `layerA`
(provided by Layer B and the geometry), and then
`∑_T [(a+2b)/τ x² + 2 x R̂ - 2 N̂Z] ≤ (4 + 4c₂⁴ + K_H/4096) Φ²` whenever
`τ Φ (1 + K_H + K_C + c₂⁴) ≤ 1`.

**Constants differ from the note** (recorded in `lean/PLAN.md`): the proof uses Young's inequality
with simple fixed weights instead of the note's Table 7.6, so the Lean `C_*` is
`4 + 4c₂⁴ + K_H/4096` and the smallness threshold is `τΦ (1 + K_H + K_C + c₂⁴) ≤ 1`; the
fractions of the good term used are `48p² + 384 r²/p² + 1/10 + o(1) < 1`.
-/

open Finset Real

namespace Untwisting
namespace Bern

section layerA
variable {K N : ℕ} {τ : ℝ}

/-- The good-term budget sum `Gs = ∑ μ_{a-1} x²` (`= p²τ 𝒢`). -/
noncomputable def Gs (K : ℕ) (x : ℕ → ℕ → ℝ) : ℝ := bsum K fun a b => mub a * x a b ^ 2

lemma Gs_nonneg (K : ℕ) (x : ℕ → ℕ → ℝ) : 0 ≤ Gs K x := by
  unfold Gs bsum; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mub_nonneg _) (sq_nonneg _)

/-- `Gs ≤ ∑_T μ_a x_{a+1,b}²`: the good terms cover all budgets. -/
lemma Gs_le_good {x : ℕ → ℕ → ℝ} (hxT : ∀ a b, N < a + 2 * b → x a b = 0) :
    Gs K x ≤ bsum K fun a b => if a + 2 * b ≤ N then mub (a + 1) * x (a + 1) b ^ 2 else 0 := by
  unfold Gs bsum
  rcases K with _ | K
  · simp
  rw [sum_range_succ']
  simp only [mub, show ¬(1 ≤ 0) by omega, if_false, zero_mul, sum_const_zero, add_zero]
  have h : ∀ a ∈ range K, ∑ b ∈ range (K + 1), (if 1 ≤ a + 1 then mu (a + 1 - 1) else 0)
      * x (a + 1) b ^ 2 = ∑ b ∈ range (K + 1), (if a + 2 * b ≤ N then
        (if 1 ≤ a + 1 then mu (a + 1 - 1) else 0) * x (a + 1) b ^ 2 else 0) := by
    intro a _
    refine sum_congr rfl fun b _ => ?_
    rcases le_or_gt (a + 2 * b) N with h1 | h1
    · rw [if_pos h1]
    · rw [if_neg (show ¬(a + 2 * b ≤ N) by omega), hxT (a + 1) b (by omega)]; simp
  rw [sum_congr rfl h, sum_range_succ (fun a => ∑ b ∈ range (K + 1), _)]
  have h0 : 0 ≤ ∑ b ∈ range (K + 1), (if K + 2 * b ≤ N then
      (if 1 ≤ K + 1 then mu (K + 1 - 1) else 0) * x (K + 1) b ^ 2 else 0) :=
    sum_nonneg fun b _ => by split_ifs <;> first | positivity | exact le_rfl |
      exact mul_nonneg (mu_nonneg _) (sq_nonneg _)
  linarith

/-- Shift in the time index only. -/
lemma shift_t_sum_le {K : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ a b, 0 ≤ g a b) :
    bsum K (fun a b => if 1 ≤ b then g a (b - 1) else 0) ≤ bsum K g := by
  unfold bsum
  refine sum_le_sum fun a _ => ?_
  rcases K with _ | K
  · simp
  · rw [sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, if_false, add_zero, Nat.le_add_left, if_true,
      Nat.add_sub_cancel]
    rw [sum_range_succ (fun b => g a b)]
    linarith [hg a K]

end layerA

end Bern
end Untwisting
