import Mathlib
import UntwistingLean.BernXi2

/-!
# Stage (d), part 9: the normalised sums for the recursions of Lemmas 4.2/4.3

* `sum_choose_m_le`: `∑_{i ≤ a} C(a,i) m_i m_{n-i} ≤ c₁ m_n` for `a ≤ n`;
* `sum_choose_m_succ_le`: `∑_{i ≤ a} C(a,i) m_{i+1} m_{a-i} ≤ c₁ m_{a+1}`;
* `sum2_le`: a two-index Leibniz sum of majorised arrays, with an index shift `n ≥ a`.
-/

open Finset

namespace Untwisting
namespace Bern

lemma sum_choose_m_le {a n : ℕ} (han : a ≤ n) :
    ∑ i ∈ range (a + 1), (a.choose i : ℝ) * (mN i * mN (n - i)) ≤ c1 * mN n := by
  have h1 : ∀ i ∈ range (a + 1), (a.choose i : ℝ) * (mN i * mN (n - i)) ≤ kern n i * mN n := by
    intro i hi
    have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [← kern_eq (hia.trans han), mul_assoc]
    have hc : (a.choose i : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_le_choose i han
    have := (mN_pos i).le; have := (mN_pos (n - i)).le
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mN_pos n).le
  refine le_trans ?_ (row_sum n)
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun _ _ _ => kern_nonneg _ _

lemma sum_choose_m_succ_le (a : ℕ) :
    ∑ i ∈ range (a + 1), (a.choose i : ℝ) * (mN (i + 1) * mN (a - i)) ≤ c1 * mN (a + 1) := by
  have h1 : ∀ i ∈ range (a + 1), (a.choose i : ℝ) * (mN (i + 1) * mN (a - i))
      ≤ kern (a + 1) (i + 1) * mN (a + 1) := by
    intro i hi
    have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [← kern_eq (by omega : i + 1 ≤ a + 1), show a + 1 - (i + 1) = a - i by omega, mul_assoc]
    have hc0 : a.choose i ≤ (a + 1).choose (i + 1) := by rw [Nat.choose_succ_succ]; omega
    have hc : (a.choose i : ℝ) ≤ (a + 1).choose (i + 1) := by exact_mod_cast hc0
    have := (mN_pos (i + 1)).le; have := (mN_pos (a - i)).le
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mN_pos _).le
  refine le_trans ?_ (row_sum (a + 1))
  rw [sum_range_succ' (fun k => kern (a + 1) k)]
  linarith [kern_nonneg (a + 1) 0]

/-- A two-index Leibniz sum of majorised arrays: `X ≤ K_X m_i m_l R^i Q^l`,
`Y ≤ K_Y S m_{n-i} m_{b-l} R^{a-i} Q^{b-l}` (with `a ≤ n`). -/
lemma sum2_le {a b n : ℕ} (han : a ≤ n) {X Y : ℕ → ℕ → ℝ} {KX KY S R Q : ℝ}
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hKX : 0 ≤ KX) (hKYS : 0 ≤ KY * S)
    (hX0 : ∀ i l, 0 ≤ X i l) (hY0 : ∀ i l, 0 ≤ Y i l)
    (hX : ∀ i ≤ a, ∀ l ≤ b, X i l ≤ KX * (mN i * mN l) * (R ^ i * Q ^ l))
    (hY : ∀ i ≤ a, ∀ l ≤ b, Y i l ≤ KY * S * (mN (n - i) * mN (b - l)) * (R ^ (a - i) * Q ^ (b - l))) :
    ∑ i ∈ range (a + 1), ∑ l ∈ range (b + 1), (a.choose i : ℝ) * (b.choose l : ℝ) * (X i l * Y i l)
      ≤ c1 ^ 2 * (KX * (KY * S)) * (mN n * mN b) * (R ^ a * Q ^ b) := by
  have hterm : ∀ i ∈ range (a + 1), ∀ l ∈ range (b + 1),
      (a.choose i : ℝ) * (b.choose l : ℝ) * (X i l * Y i l)
        ≤ (KX * (KY * S) * (R ^ a * Q ^ b)) * (((a.choose i : ℝ) * (mN i * mN (n - i)))
          * ((b.choose l : ℝ) * (mN l * mN (b - l)))) := by
    intro i hi l hl
    have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hlb : l ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have hRa : R ^ i * R ^ (a - i) = R ^ a := by rw [← pow_add, Nat.add_sub_cancel' hia]
    have hQb : Q ^ l * Q ^ (b - l) = Q ^ b := by rw [← pow_add, Nat.add_sub_cancel' hlb]
    have hXi := hX i hia l hlb
    have hYi := hY i hia l hlb
    have hc : (0 : ℝ) ≤ (a.choose i : ℝ) * (b.choose l : ℝ) := by positivity
    calc (a.choose i : ℝ) * (b.choose l : ℝ) * (X i l * Y i l)
        ≤ (a.choose i : ℝ) * (b.choose l : ℝ) * ((KX * (mN i * mN l) * (R ^ i * Q ^ l))
          * (KY * S * (mN (n - i) * mN (b - l)) * (R ^ (a - i) * Q ^ (b - l)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hXi hYi (hY0 i l)
            (by have := (mN_pos i).le; have := (mN_pos l).le; positivity)) hc
      _ = _ := by rw [← hRa, ← hQb]; ring
  refine (sum_le_sum fun i hi => sum_le_sum fun l hl => hterm i hi l hl).trans ?_
  simp only [← mul_sum]
  rw [← sum_mul]
  have h1 := sum_choose_m_le (a := a) han
  have h2 := sum_choose_m_le (a := b) (n := b) le_rfl
  have hs2 : 0 ≤ ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (mN l * mN (b - l)) :=
    sum_nonneg fun i _ => by have := (mN_pos i).le; have := (mN_pos (b - i)).le; positivity
  have h : 0 ≤ KX * (KY * S) * (R ^ a * Q ^ b) := by positivity
  have hc1 : 0 ≤ c1 * mN n := by have := c1_pos.le; have := (mN_pos n).le; positivity
  calc KX * (KY * S) * (R ^ a * Q ^ b) * ((∑ i ∈ range (a + 1), (a.choose i : ℝ)
        * (mN i * mN (n - i))) * ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (mN l * mN (b - l)))
      ≤ KX * (KY * S) * (R ^ a * Q ^ b) * ((c1 * mN n) * (c1 * mN b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hs2 hc1) h
    _ = _ := by ring

end Bern
end Untwisting
