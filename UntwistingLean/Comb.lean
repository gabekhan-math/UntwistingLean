import Mathlib

/-!
# The combinatorial bounds `lem:comb`

For all `l ≥ 0`:
* (i)   `∑_{j=0}^{l} C(l,j) (2j)! (2l-2j)! / (2l)! ≤ 2.4`;
* (ii)  `∑_{j=1}^{l} C(l,j) (2j)! (2l+2-2j)! / (2l+2)! ≤ 0.2`;
* (iii) `∑_{a+b+c=l} l!/(a! b! c!) · (2a)! (2b)! (2c)! / (2l)! ≤ 4.3`;
* (iv)  `∑_{j=1}^{l} C(l,j) (2j+1)! (2l-2j+1)! / (2l+2)! ≤ 0.6`.

Method. Every term factors through `T₁(l,j) = C(l,j) (2j)! (2l-2j)! / (2l)! = C(l,j)/C(2l,2j)`, and
`C(2l,2j) ≥ C(l,j)²` (Vandermonde), so `T₁(l,j) ≤ 1/C(l,j)`. The reciprocal sum
`R(m) = ∑_j 1/C(m,j)` is at most `2 + 4/m` for `m ≥ 4`. The term of (iii) is exactly
`T₁(l,a) T₁(l-a,b)`, so (iii) follows from (i). Small `l` are checked by computation in the
kernel.
-/

open Nat Finset

namespace Untwisting

/-- `T₁(l,j) = C(l,j) (2j)! (2l-2j)! / (2l)!`. -/
def T1 (l j : ℕ) : ℚ := ((l.choose j * (2 * j)! * (2 * l - 2 * j)! : ℕ) : ℚ) / ((2 * l)! : ℕ)

/-- The sum in `lem:comb` (i). -/
def S1 (l : ℕ) : ℚ := ∑ j ∈ range (l + 1), T1 l j

/-- The sum in `lem:comb` (ii), indexed by `j + 1 ∈ [1, l]`. -/
def S2 (l : ℕ) : ℚ := ∑ j ∈ range l,
  ((l.choose (j + 1) * (2 * (j + 1))! * (2 * l + 2 - 2 * (j + 1))! : ℕ) : ℚ) / ((2 * l + 2)! : ℕ)

/-- The sum in `lem:comb` (iii), over `a + b + c = l`. -/
def S3 (l : ℕ) : ℚ := ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
  ((l ! * (2 * a)! * (2 * b)! * (2 * (l - a - b))! : ℕ) : ℚ) /
    ((a ! * b ! * (l - a - b)! * (2 * l)! : ℕ) : ℚ)

/-- The sum in `lem:comb` (iv), indexed by `j + 1 ∈ [1, l]`. -/
def S4 (l : ℕ) : ℚ := ∑ j ∈ range l,
  ((l.choose (j + 1) * (2 * (j + 1) + 1)! * (2 * l - 2 * (j + 1) + 1)! : ℕ) : ℚ) /
    ((2 * l + 2)! : ℕ)

/-- The reciprocal binomial sum `R(m) = ∑_j 1/C(m,j)`. -/
def R (m : ℕ) : ℚ := ∑ j ∈ range (m + 1), 1 / (m.choose j : ℚ)

/-! ### Binomial facts -/

/-- `C(l,j)² ≤ C(2l,2j)`: compare coefficients in `(x+y)^{2l} = ((x+y)^l)²` (Vandermonde). -/
lemma choose_sq_le (l j : ℕ) : l.choose j * l.choose j ≤ (2 * l).choose (2 * j) := by
  rw [two_mul l, Nat.add_choose_eq]
  have hmem : (j, j) ∈ antidiagonal (2 * j) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  exact single_le_sum (f := fun ij : ℕ × ℕ => l.choose ij.1 * l.choose ij.2)
    (fun _ _ => Nat.zero_le _) hmem

/-- `C(m,2) ≤ C(m,j)` for `2 ≤ j ≤ m - 2` (unimodality). -/
lemma choose_two_le {m j : ℕ} (h2 : 2 ≤ j) (hj : j + 2 ≤ m) : m.choose 2 ≤ m.choose j := by
  have key : ∀ r, 2 ≤ r → r ≤ m / 2 → m.choose 2 ≤ m.choose r := by
    intro r hr hrm
    induction r, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hjm : j ≤ m / 2
  · exact key j h2 hjm
  · rw [← Nat.choose_symm (by omega : j ≤ m)]
    exact key (m - j) (by omega) (by omega)

lemma T1_eq {l j : ℕ} (hj : j ≤ l) :
    T1 l j = (l.choose j : ℚ) / ((2 * l).choose (2 * j) : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j ≤ 2 * l)
  unfold T1
  rw [← h]
  have h1 : ((2 * j)! : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * l - 2 * j)! : ℚ) ≠ 0 := by positivity
  have h3 : ((2 * l).choose (2 * j) : ℚ) ≠ 0 := by
    have := Nat.choose_pos (by omega : 2 * j ≤ 2 * l); positivity
  push_cast
  field_simp

lemma T1_le {l j : ℕ} (hj : j ≤ l) : T1 l j ≤ 1 / (l.choose j : ℚ) := by
  rw [T1_eq hj]
  have hc : (0 : ℚ) < l.choose j := by have := Nat.choose_pos hj; positivity
  have hsq : ((l.choose j * l.choose j : ℕ) : ℚ) ≤ ((2 * l).choose (2 * j) : ℕ) := by
    exact_mod_cast choose_sq_le l j
  push_cast at hsq
  rw [div_le_div_iff₀ (by nlinarith) hc]
  nlinarith

lemma T1_nonneg (l j : ℕ) : 0 ≤ T1 l j := by unfold T1; positivity

/-- `R(m) ≤ 2 + 4/m` for `m ≥ 4`. -/
lemma R_le (n : ℕ) : R (n + 4) ≤ 2 + 4 / ((n + 4 : ℕ) : ℚ) := by
  unfold R
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_self, zero_add, Nat.choose_one_right]
  rw [show n + 3 = (n + 3) from rfl, show n + 4 = (n + 3) + 1 from rfl,
    Nat.choose_succ_self_right]
  have hm : (0 : ℚ) < ((n + 3 + 1 : ℕ) : ℚ) := by positivity
  -- the middle terms
  have hmid : ∑ i ∈ range (n + 1), 1 / (((n + 3 + 1).choose (i + 1 + 1) : ℕ) : ℚ)
      ≤ (n + 1) * (2 / (((n + 3 + 1) : ℕ) * ((n + 3) : ℕ) : ℚ)) := by
    have hc2 : (((n + 3 + 1).choose 2 : ℕ) : ℚ) = ((n + 3 + 1 : ℕ) : ℚ) * ((n + 3 : ℕ) : ℚ) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    calc ∑ i ∈ range (n + 1), 1 / (((n + 3 + 1).choose (i + 1 + 1) : ℕ) : ℚ)
        ≤ ∑ _i ∈ range (n + 1), 1 / (((n + 3 + 1).choose 2 : ℕ) : ℚ) := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          have hle := choose_two_le (m := n + 3 + 1) (j := i + 1 + 1) (by omega) (by omega)
          have hpos : (0 : ℚ) < (((n + 3 + 1).choose 2 : ℕ) : ℚ) := by
            have := Nat.choose_pos (by omega : 2 ≤ n + 3 + 1); exact_mod_cast this
          apply one_div_le_one_div_of_le hpos
          exact_mod_cast hle
      _ = (n + 1) * (2 / (((n + 3 + 1) : ℕ) * ((n + 3) : ℕ) : ℚ)) := by
          rw [sum_const, card_range, nsmul_eq_mul, hc2]
          push_cast; field_simp
  push_cast at hmid ⊢
  rw [show (n : ℚ) + 3 + 1 = n + 4 by ring] at hmid ⊢
  have hfin : ((n : ℚ) + 1) * (2 / (((n : ℚ) + 4) * ((n : ℚ) + 3))) ≤ 2 / ((n : ℚ) + 4) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have : (1 : ℚ) / ((n : ℚ) + 4) + 1 / ((n : ℚ) + 4) = 2 / ((n : ℚ) + 4) := by ring
  have h4 : (4 : ℚ) / ((n : ℚ) + 4) = 2 / ((n : ℚ) + 4) + 2 / ((n : ℚ) + 4) := by ring
  rw [div_one]
  linarith [hfin]

/-- `R(m) ≤ 8/3` for every `m`. -/
lemma R_le_eight_thirds (m : ℕ) : R m ≤ 8 / 3 := by
  rcases Nat.lt_or_ge m 6 with hm | hm
  · interval_cases m <;> decide +kernel
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
    refine (R_le n).trans ?_
    have : (6 : ℚ) ≤ ((n + 4 : ℕ) : ℚ) := by exact_mod_cast hm
    have h4 : 4 / ((n + 4 : ℕ) : ℚ) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- `S1(l) ≤ R(l)`. -/
lemma S1_le_R (l : ℕ) : S1 l ≤ R l :=
  sum_le_sum (fun j hj => T1_le (by have := mem_range.mp hj; omega))

/-! ### The four bounds -/

/-- `lem:comb` (i). -/
theorem comb_i (l : ℕ) : S1 l ≤ 12 / 5 := by
  rcases Nat.lt_or_ge l 10 with hl | hl
  · interval_cases l <;> decide +kernel
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 4 := ⟨l - 4, by omega⟩
    refine (S1_le_R _).trans ((R_le n).trans ?_)
    have : (10 : ℚ) ≤ ((n + 4 : ℕ) : ℚ) := by exact_mod_cast hl
    have h4 : 4 / ((n + 4 : ℕ) : ℚ) ≤ 2 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- The middle of the reciprocal sum: `∑_{k=1}^{m-1} 1/C(m,k) = R(m) - 2`, for `m ≥ 1`. -/
lemma R_middle (n : ℕ) :
    ∑ i ∈ range n, 1 / (((n + 1).choose (i + 1) : ℕ) : ℚ) = R (n + 1) - 2 := by
  unfold R
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, div_one]
  ring

/-- `lem:comb` (ii). -/
theorem comb_ii (l : ℕ) : S2 l ≤ 1 / 5 := by
  rcases Nat.lt_or_ge l 19 with hl | hl
  · interval_cases l <;> decide +kernel
  -- each term is at most `T₁(l+1, j+1) ≤ 1/C(l+1, j+1)`
  have hterm : ∀ j ∈ range l,
      ((l.choose (j + 1) * (2 * (j + 1))! * (2 * l + 2 - 2 * (j + 1))! : ℕ) : ℚ) /
        ((2 * l + 2)! : ℕ) ≤ 1 / (((l + 1).choose (j + 1) : ℕ) : ℚ) := by
    intro j hj
    have hj' := mem_range.mp hj
    refine le_trans ?_ (T1_le (by omega : j + 1 ≤ l + 1))
    unfold T1
    rw [show 2 * (l + 1) = 2 * l + 2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Nat.choose_le_choose (j + 1) (Nat.le_succ l)
    push_cast
    gcongr
  have h1 : S2 l ≤ R (l + 1) - 2 := by
    rw [← R_middle]; exact sum_le_sum hterm
  have e : l + 1 = (l - 3) + 4 := by omega
  rw [e] at h1
  have hR := R_le (l - 3)
  have h20 : (20 : ℚ) ≤ (((l - 3) + 4 : ℕ) : ℚ) := by exact_mod_cast (by omega : 20 ≤ (l - 3) + 4)
  have h4 : 4 / (((l - 3) + 4 : ℕ) : ℚ) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The term of (iv) is at most a third of `T₁(l,k)`, for `1 ≤ k ≤ l`. -/
lemma T4_le {l k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ l) :
    ((l.choose k * (2 * k + 1)! * (2 * l - 2 * k + 1)! : ℕ) : ℚ) / ((2 * l + 2)! : ℕ)
      ≤ T1 l k / 3 := by
  unfold T1
  set d := 2 * l - 2 * k with hd
  have hdq : (d : ℚ) = 2 * l - 2 * k := by
    rw [hd, Nat.cast_sub (by omega : 2 * k ≤ 2 * l)]; push_cast; ring
  rw [Nat.factorial_succ (2 * k), Nat.factorial_succ d, show 2 * l + 2 = (2 * l + 1) + 1 by ring,
    Nat.factorial_succ (2 * l + 1), Nat.factorial_succ (2 * l)]
  push_cast
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 3 * ((2 * (k : ℚ) + 1) * ((d : ℚ) + 1)) ≤ (2 * l + 1 + 1) * (2 * l + 1) := by
    rw [hdq]
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk1
    have h2 : (k : ℚ) ≤ l := by exact_mod_cast hk
    -- the difference is `(l+1)(l-1) + 3(2k-l)²`
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ l + 1) (by linarith : (0 : ℚ) ≤ l - 1),
      sq_nonneg (2 * (k : ℚ) - l)]
  have hP : (0 : ℚ) ≤ (l.choose k : ℚ) * ((2 * k)! : ℚ) * (d ! : ℚ) * ((2 * l)! : ℚ) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left key hP]

/-- `lem:comb` (iv). -/
theorem comb_iv (l : ℕ) : S4 l ≤ 3 / 5 := by
  have h1 : S4 l ≤ ∑ j ∈ range l, (1 / 3) * (1 / (l.choose (j + 1) : ℚ)) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    calc _ ≤ T1 l (j + 1) / 3 := T4_le (by omega) (by omega)
      _ ≤ (1 / 3) * (1 / (l.choose (j + 1) : ℚ)) := by
          have := T1_le (by omega : j + 1 ≤ l); linarith
  have h2 : ∑ j ∈ range l, 1 / (l.choose (j + 1) : ℚ) = R l - 1 := by
    unfold R; rw [sum_range_succ']; simp
  rw [← mul_sum, h2] at h1
  have := R_le_eight_thirds l
  linarith

/-- The term of (iii) factors as `T₁(l,a) T₁(l-a,b)`. -/
lemma T3_eq {l a b : ℕ} (ha : a ≤ l) (hb : b ≤ l - a) :
    ((l ! * (2 * a)! * (2 * b)! * (2 * (l - a - b))! : ℕ) : ℚ) /
      ((a ! * b ! * (l - a - b)! * (2 * l)! : ℕ) : ℚ) = T1 l a * T1 (l - a) b := by
  unfold T1
  rw [show 2 * l - 2 * a = 2 * (l - a) by omega, show 2 * (l - a) - 2 * b = 2 * (l - a - b) by omega]
  push_cast
  rw [Nat.cast_choose ℚ ha, Nat.cast_choose ℚ hb]
  have : ((l - a)! : ℚ) ≠ 0 := by positivity
  have : ((2 * (l - a))! : ℚ) ≠ 0 := by positivity
  field_simp

lemma T1_zero (l : ℕ) : T1 l 0 = 1 := by
  unfold T1; simp [Nat.factorial_ne_zero]

lemma T1_self (l : ℕ) : T1 l l = 1 := by
  unfold T1; simp [Nat.factorial_ne_zero]

/-- `lem:comb` (iii). -/
theorem comb_iii (l : ℕ) : S3 l ≤ 43 / 10 := by
  rcases Nat.lt_or_ge l 11 with hl | hl
  · interval_cases l <;> decide +kernel
  have hS3 : S3 l = ∑ a ∈ range (l + 1), T1 l a * S1 (l - a) := by
    unfold S3 S1
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    exact T3_eq (by have := mem_range.mp ha; omega) (by have := mem_range.mp hb; omega)
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  rw [hS3, sum_range_succ, sum_range_succ']
  simp only [T1_zero, T1_self, Nat.sub_zero, Nat.sub_self, one_mul]
  -- the middle terms
  have hmid : ∑ i ∈ range n, T1 (n + 1) (i + 1) * S1 (n + 1 - (i + 1))
      ≤ 12 / 5 * (R (n + 1) - 2) := by
    rw [← R_middle, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := T1_le (by omega : i + 1 ≤ n + 1)
    have h2 := comb_i (n + 1 - (i + 1))
    have h3 := T1_nonneg (n + 1) (i + 1)
    have h4 : (0 : ℚ) ≤ S1 (n + 1 - (i + 1)) :=
      sum_nonneg (fun j _ => T1_nonneg _ _)
    calc T1 (n + 1) (i + 1) * S1 (n + 1 - (i + 1)) ≤ T1 (n + 1) (i + 1) * (12 / 5) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 1 / (((n + 1).choose (i + 1) : ℕ) : ℚ) * (12 / 5) :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = 12 / 5 * (1 / (((n + 1).choose (i + 1) : ℕ) : ℚ)) := by ring
  have hS10 : S1 0 = 1 := by decide +kernel
  have hR := R_le (n - 3)
  rw [show n - 3 + 4 = n + 1 by omega] at hR
  have h11 : (11 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hl
  have h4 : 4 / ((n + 1 : ℕ) : ℚ) ≤ 4 / 11 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h11
  have hS1 := S1_le_R (n + 1)
  rw [hS10]
  linarith

end Untwisting
