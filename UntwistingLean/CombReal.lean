import Mathlib
import UntwistingLean.Comb

/-!
# `lem:comb` in real form

The four combinatorial bounds of `Comb.lean`, cleared of denominators and cast to `ℝ`, in the form
used by the Nagumo induction.
-/

open Finset Nat

namespace Untwisting

lemma comb_i_real (l : ℕ) :
    ∑ j ∈ range (l + 1), ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) ≤ 12 / 5 * (2 * l)! := by
  have h := comb_i l
  have hf : (0 : ℚ) < ((2 * l)! : ℕ) := by exact_mod_cast factorial_pos _
  unfold S1 T1 at h
  rw [← sum_div, div_le_iff₀ hf] at h
  have h' : ((∑ j ∈ range (l + 1), ((l.choose j * (2 * j)! * (2 * l - 2 * j)! : ℕ) : ℚ) : ℚ) : ℝ)
      ≤ (((12 / 5 : ℚ) * ((2 * l)! : ℕ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

lemma comb_ii_real (l : ℕ) :
    ∑ j ∈ range l, ((l.choose (j + 1) : ℝ) * (2 * (j + 1))! * (2 * l + 2 - 2 * (j + 1))!)
      ≤ 1 / 5 * (2 * l + 2)! := by
  have h := comb_ii l
  have hf : (0 : ℚ) < ((2 * l + 2)! : ℕ) := by exact_mod_cast factorial_pos _
  unfold S2 at h
  rw [← sum_div, div_le_iff₀ hf] at h
  have h' : ((∑ j ∈ range l, ((l.choose (j + 1) * (2 * (j + 1))! * (2 * l + 2 - 2 * (j + 1))! : ℕ) : ℚ)
      : ℚ) : ℝ) ≤ (((1 / 5 : ℚ) * ((2 * l + 2)! : ℕ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

lemma comb_iv_real (l : ℕ) :
    ∑ j ∈ range l, ((l.choose (j + 1) : ℝ) * (2 * (j + 1) + 1)! * (2 * l - 2 * (j + 1) + 1)!)
      ≤ 3 / 5 * (2 * l + 2)! := by
  have h := comb_iv l
  have hf : (0 : ℚ) < ((2 * l + 2)! : ℕ) := by exact_mod_cast factorial_pos _
  unfold S4 at h
  rw [← sum_div, div_le_iff₀ hf] at h
  have h' : ((∑ j ∈ range l, ((l.choose (j + 1) * (2 * (j + 1) + 1)! * (2 * l - 2 * (j + 1) + 1)! : ℕ)
      : ℚ) : ℚ) : ℝ) ≤ (((3 / 5 : ℚ) * ((2 * l + 2)! : ℕ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

lemma comb_iii_real (l : ℕ) :
    ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      ((l ! : ℝ) / (a ! * b ! * (l - a - b)!) * ((2 * a)! * (2 * b)! * (2 * (l - a - b))!))
      ≤ 43 / 10 * (2 * l)! := by
  have h := comb_iii l
  unfold S3 at h
  have hf : (0 : ℝ) < (2 * l)! := by exact_mod_cast factorial_pos _
  have h' : ((∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      ((l ! * (2 * a)! * (2 * b)! * (2 * (l - a - b))! : ℕ) : ℚ) /
        ((a ! * b ! * (l - a - b)! * (2 * l)! : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((43 / 10 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [← div_le_iff₀ hf, sum_div]
  refine le_trans (le_of_eq ?_) h'
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  have h1 : (0 : ℝ) < a ! := by exact_mod_cast factorial_pos _
  have h2 : (0 : ℝ) < b ! := by exact_mod_cast factorial_pos _
  have h3 : (0 : ℝ) < (l - a - b)! := by exact_mod_cast factorial_pos _
  field_simp

end Untwisting
