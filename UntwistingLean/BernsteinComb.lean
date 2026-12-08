import Mathlib

/-!
# Factorial bookkeeping for the Bernstein route to `thm:AN` (stage (a))

`notes/thm-AN-bernstein.md`, §7.3 and §4.3. Write `m_n = n!/(n+1)²`. The **normalised kernel**
`k(n; n₁, n - n₁) = C(n, n₁) m_{n₁} m_{n-n₁} / m_n = ((n+1)/((n₁+1)(n-n₁+1)))²`
turns a Leibniz sum into a normalised convolution.

* `kern_eq`: the identity `C(n,n₁) m_{n₁} m_{n-n₁} = k · m_n`.
* `kern_le`, `kern_le_four`: `k ≤ 2/(n₁+1)² + 2/(n-n₁+1)²` and `k ≤ 4`.
* `row_sum` (**Lemma 4.0**): `∑_{n₁ ≤ n} k(n; n₁, n - n₁) ≤ c₁ = 2π²/3`.
* `conv1_l2`, `conv2_l2` (**Lemma 7.2**): the normalised convolution is bounded on `ℓ²`, with
  constant `c₁` in one index and `c₂ = c₁²` in two (squared: `c₁²` and `c₂²`). The proof is
  shorter than the
  note's Minkowski argument: Cauchy–Schwarz with the full kernel, `row_sum`, `k ≤ 4`, and the
  diagonal flip. It gives `4c₁ ≤ c₁²` and `16c₁² ≤ c₁⁴`, so the note's constants are met.

All sums are finite (`range`), as in the truncated quantity `Φ_N`.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- `m_n = n! / (n+1)²`. -/
noncomputable def mN (n : ℕ) : ℝ := (n.factorial : ℝ) / ((n : ℝ) + 1) ^ 2

lemma mN_pos (n : ℕ) : 0 < mN n := by unfold mN; positivity

/-- The normalised Leibniz kernel `((n+1)/((n₁+1)(n-n₁+1)))²`. -/
noncomputable def kern (n n₁ : ℕ) : ℝ :=
  (((n : ℝ) + 1) / (((n₁ : ℝ) + 1) * (((n - n₁ : ℕ) : ℝ) + 1))) ^ 2

lemma kern_nonneg (n n₁ : ℕ) : 0 ≤ kern n n₁ := by unfold kern; positivity

/-- Normalisation turns Leibniz into the kernel: `C(n,n₁) m_{n₁} m_{n-n₁} = k(n;n₁) m_n`. -/
lemma kern_eq {n n₁ : ℕ} (h : n₁ ≤ n) :
    (n.choose n₁ : ℝ) * mN n₁ * mN (n - n₁) = kern n n₁ * mN n := by
  have hf := Nat.choose_mul_factorial_mul_factorial h
  have hf' : (n.choose n₁ : ℝ) * (n₁.factorial : ℝ) * ((n - n₁).factorial : ℝ)
      = (n.factorial : ℝ) := by exact_mod_cast hf
  unfold mN kern
  rw [div_pow, ← hf']
  field_simp

/-- `(n+1)/((n₁+1)(n-n₁+1)) ≤ 1/(n₁+1) + 1/(n-n₁+1)`. -/
lemma ratio_le {n n₁ : ℕ} (h : n₁ ≤ n) :
    ((n : ℝ) + 1) / (((n₁ : ℝ) + 1) * (((n - n₁ : ℕ) : ℝ) + 1))
      ≤ 1 / ((n₁ : ℝ) + 1) + 1 / (((n - n₁ : ℕ) : ℝ) + 1) := by
  have e : ((n - n₁ : ℕ) : ℝ) = (n : ℝ) - n₁ := by rw [Nat.cast_sub h]
  rw [e]
  have h1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) - n₁ + 1 := by
    have : (n₁ : ℝ) ≤ n := by exact_mod_cast h
    linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff_of_pos_right (mul_pos h1 h2)]
  linarith

lemma kern_le {n n₁ : ℕ} (h : n₁ ≤ n) :
    kern n n₁ ≤ 2 / ((n₁ : ℝ) + 1) ^ 2 + 2 / (((n - n₁ : ℕ) : ℝ) + 1) ^ 2 := by
  unfold kern
  have hr := ratio_le h
  have h0 : 0 ≤ ((n : ℝ) + 1) / (((n₁ : ℝ) + 1) * (((n - n₁ : ℕ) : ℝ) + 1)) := by positivity
  set x := 1 / ((n₁ : ℝ) + 1)
  set y := 1 / (((n - n₁ : ℕ) : ℝ) + 1)
  have ex : 2 / ((n₁ : ℝ) + 1) ^ 2 = 2 * x ^ 2 := by simp only [x]; field_simp
  have ey : 2 / (((n - n₁ : ℕ) : ℝ) + 1) ^ 2 = 2 * y ^ 2 := by simp only [y]; field_simp
  rw [ex, ey]
  calc _ ≤ (x + y) ^ 2 := pow_le_pow_left₀ h0 hr 2
    _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

lemma kern_le_four {n n₁ : ℕ} (h : n₁ ≤ n) : kern n n₁ ≤ 4 := by
  have h1 : 2 / ((n₁ : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  have h2 : 2 / (((n - n₁ : ℕ) : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg (n - n₁) : (0 : ℝ) ≤ ((n - n₁ : ℕ) : ℝ))]
  linarith [kern_le h]

/-- `∑_{j<n} 1/(j+1)² ≤ ζ(2) = π²/6`. -/
lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ π ^ 2 / 6 := by
  have h := sum_le_hasSum (range (n + 1)) (fun i _ => by positivity) hasSum_zeta_two
  rw [sum_range_succ'] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    add_zero, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- `c₁ = 4ζ(2) = 2π²/3`. -/
noncomputable def c1 : ℝ := 2 * π ^ 2 / 3

lemma c1_pos : 0 < c1 := by unfold c1; positivity

lemma four_le_c1 : 4 ≤ c1 := by
  unfold c1
  have := Real.pi_gt_three
  nlinarith

/-- **Lemma 4.0** (row sums): `∑_{n₁ ≤ n} k(n; n₁, n-n₁) ≤ c₁`. -/
theorem row_sum (n : ℕ) : ∑ n₁ ∈ range (n + 1), kern n n₁ ≤ c1 := by
  have hb : ∀ n₁ ∈ range (n + 1), kern n n₁
      ≤ 2 / ((n₁ : ℝ) + 1) ^ 2 + 2 / (((n - n₁ : ℕ) : ℝ) + 1) ^ 2 :=
    fun n₁ h => kern_le (Nat.lt_succ_iff.1 (mem_range.1 h))
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib]
  have e2 : ∑ n₁ ∈ range (n + 1), 2 / (((n - n₁ : ℕ) : ℝ) + 1) ^ 2
      = ∑ n₁ ∈ range (n + 1), 2 / ((n₁ : ℝ) + 1) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have : n + 1 - 1 - j = n - j := by omega
    rw [this, Nat.sub_sub_self (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [e2, ← two_mul]
  have : ∑ n₁ ∈ range (n + 1), 2 / ((n₁ : ℝ) + 1) ^ 2
      = 2 * ∑ n₁ ∈ range (n + 1), 1 / ((n₁ : ℝ) + 1) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]
  unfold c1
  nlinarith [sum_inv_sq_le (n + 1)]

/-! ### Lemma 7.2: the normalised convolution on `ℓ²` -/

/-- One-index normalised convolution. -/
noncomputable def conv1 (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ n₁ ∈ range (n + 1), kern n n₁ * u n₁ * v (n - n₁)

/-- Cauchy–Schwarz with the kernel as weight: `(u ⊛ v)_n² ≤ c₁ ∑ k u² v²`. -/
lemma conv1_sq_le (u v : ℕ → ℝ) (n : ℕ) :
    conv1 u v n ^ 2 ≤ c1 * ∑ n₁ ∈ range (n + 1), kern n n₁ * (u n₁ ^ 2 * v (n - n₁) ^ 2) := by
  unfold conv1
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1))
    (r := fun n₁ => kern n n₁ * u n₁ * v (n - n₁)) (f := fun n₁ => kern n n₁)
    (g := fun n₁ => kern n n₁ * (u n₁ ^ 2 * v (n - n₁) ^ 2))
    (fun _ _ => kern_nonneg _ _) (fun _ _ => mul_nonneg (kern_nonneg _ _) (by positivity))
    (fun _ _ => le_of_eq (by ring))
  refine this.trans (mul_le_mul_of_nonneg_right (row_sum n) ?_)
  exact sum_nonneg fun _ _ => mul_nonneg (kern_nonneg _ _) (by positivity)

/-- Diagonal flip, bounded by the full box (nonnegative summands). -/
lemma diag_le_box (K : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    ∑ n ∈ range K, ∑ n₁ ∈ range (n + 1), F n₁ (n - n₁)
      ≤ (∑ i ∈ range K, ∑ j ∈ range K, F i j) := by
  rw [sum_range_diag_flip K F]
  refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hF i j
  intro j hj
  simp only [mem_range] at hj ⊢
  omega

/-- **Lemma 7.2, one index**: `‖u ⊛ v‖² ≤ c₁² ‖u‖² ‖v‖²` (indices `< K`). -/
theorem conv1_l2 (u v : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range K, conv1 u v n ^ 2
      ≤ c1 ^ 2 * ((∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2) := by
  have h1 : ∀ n ∈ range K, conv1 u v n ^ 2
      ≤ c1 * (4 * ∑ n₁ ∈ range (n + 1), u n₁ ^ 2 * v (n - n₁) ^ 2) := by
    intro n _
    refine (conv1_sq_le u v n).trans (mul_le_mul_of_nonneg_left ?_ c1_pos.le)
    rw [mul_sum]
    exact sum_le_sum fun n₁ hn₁ => mul_le_mul_of_nonneg_right
      (kern_le_four (Nat.lt_succ_iff.1 (mem_range.1 hn₁))) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← mul_sum]
  have hd := diag_le_box K (fun i j => u i ^ 2 * v j ^ 2) (fun _ _ => by positivity)
  have hbox : ∑ i ∈ range K, ∑ j ∈ range K, u i ^ 2 * v j ^ 2
      = (∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2 := by
    rw [sum_mul_sum]
  rw [hbox] at hd
  have hU : 0 ≤ (∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2 :=
    mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := four_le_c1
  have hc := c1_pos
  calc c1 * (4 * ∑ n ∈ range K, ∑ n₁ ∈ range (n + 1), u n₁ ^ 2 * v (n - n₁) ^ 2)
      ≤ c1 * (4 * ((∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2)) := by gcongr
    _ = (c1 * 4) * ((∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2) := by ring
    _ ≤ c1 ^ 2 * ((∑ i ∈ range K, u i ^ 2) * ∑ j ∈ range K, v j ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hU
        nlinarith

/-- Two-index normalised convolution (product kernel). -/
noncomputable def conv2 (u v : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ a₁ ∈ range (a + 1), ∑ b₁ ∈ range (b + 1),
    kern a a₁ * kern b b₁ * u a₁ b₁ * v (a - a₁) (b - b₁)

/-- `c₂ = c₁²`. -/
noncomputable def c2 : ℝ := c1 ^ 2

/-- **Lemma 7.2, two indices**: `‖u ⊛ v‖² ≤ c₂² ‖u‖² ‖v‖²` (indices in the box `< K₁ × < K₂`). -/
theorem conv2_l2 (u v : ℕ → ℕ → ℝ) (K₁ K₂ : ℕ) :
    ∑ a ∈ range K₁, ∑ b ∈ range K₂, conv2 u v a b ^ 2
      ≤ c2 ^ 2 * ((∑ a ∈ range K₁, ∑ b ∈ range K₂, u a b ^ 2)
          * ∑ a ∈ range K₁, ∑ b ∈ range K₂, v a b ^ 2) := by
  -- Cauchy–Schwarz on the product index set, with weight `k(a;a₁) k(b;b₁)` (row sums `≤ c₁²`)
  have hCS : ∀ a b, conv2 u v a b ^ 2 ≤ c1 ^ 2 * (16 *
      ∑ a₁ ∈ range (a + 1), ∑ b₁ ∈ range (b + 1), u a₁ b₁ ^ 2 * v (a - a₁) (b - b₁) ^ 2) := by
    intro a b
    unfold conv2
    rw [← sum_product', ← sum_product', mul_sum]
    set s := range (a + 1) ×ˢ range (b + 1)
    have hw : ∀ p ∈ s, 0 ≤ kern a p.1 * kern b p.2 :=
      fun p _ => mul_nonneg (kern_nonneg _ _) (kern_nonneg _ _)
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun p => kern a p.1 * kern b p.2 * u p.1 p.2 * v (a - p.1) (b - p.2))
      (f := fun p => kern a p.1 * kern b p.2)
      (g := fun p => kern a p.1 * kern b p.2 * (u p.1 p.2 ^ 2 * v (a - p.1) (b - p.2) ^ 2))
      hw (fun p hp => mul_nonneg (hw p hp) (by positivity)) (fun _ _ => le_of_eq (by ring))
    have hrow : ∑ p ∈ s, kern a p.1 * kern b p.2 ≤ c1 ^ 2 := by
      rw [sum_product, ← sum_mul_sum, sq]
      exact mul_le_mul (row_sum a) (row_sum b) (sum_nonneg fun _ _ => kern_nonneg _ _)
        c1_pos.le
    refine h.trans (mul_le_mul hrow ?_ (sum_nonneg fun p hp => mul_nonneg (hw p hp)
      (by positivity)) (by positivity))
    refine sum_le_sum fun p hp => ?_
    have hp1 : p.1 ≤ a := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
    have hp2 : p.2 ≤ b := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).2)
    have hk : kern a p.1 * kern b p.2 ≤ 16 := by
      have := kern_le_four hp1
      have := kern_le_four hp2
      have := kern_nonneg a p.1
      have := kern_nonneg b p.2
      nlinarith
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  -- sum over the box, flip both diagonals, and factor
  set U := ∑ a ∈ range K₁, ∑ b ∈ range K₂, u a b ^ 2
  set V := ∑ a ∈ range K₁, ∑ b ∈ range K₂, v a b ^ 2
  have hflip : ∑ a ∈ range K₁, ∑ b ∈ range K₂,
      ∑ a₁ ∈ range (a + 1), ∑ b₁ ∈ range (b + 1), u a₁ b₁ ^ 2 * v (a - a₁) (b - b₁) ^ 2
      ≤ U * V := by
    -- inner: for fixed `a, a₁`, flip in `b`
    have step1 : ∀ a ∈ range K₁, ∑ b ∈ range K₂,
        ∑ a₁ ∈ range (a + 1), ∑ b₁ ∈ range (b + 1), u a₁ b₁ ^ 2 * v (a - a₁) (b - b₁) ^ 2
        ≤ ∑ a₁ ∈ range (a + 1), ∑ i ∈ range K₂, ∑ j ∈ range K₂, u a₁ i ^ 2 * v (a - a₁) j ^ 2 := by
      intro a _
      rw [sum_comm]
      exact sum_le_sum fun a₁ _ =>
        diag_le_box K₂ (fun i j => u a₁ i ^ 2 * v (a - a₁) j ^ 2) (fun _ _ => by positivity)
    refine (sum_le_sum step1).trans ?_
    have step2 := diag_le_box K₁
      (fun a₁ a₂ => ∑ i ∈ range K₂, ∑ j ∈ range K₂, u a₁ i ^ 2 * v a₂ j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    refine step2.trans (le_of_eq ?_)
    simp only [U, V, sum_mul_sum]
  have hsum := sum_le_sum fun a (_ : a ∈ range K₁) => sum_le_sum fun b (_ : b ∈ range K₂) =>
    hCS a b
  refine hsum.trans ?_
  simp only [← mul_sum]
  have hUV : 0 ≤ U * V := mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := four_le_c1
  have hc := c1_pos
  have hc2 : (16 : ℝ) ≤ c1 ^ 2 := by nlinarith
  unfold c2
  calc c1 ^ 2 * (16 * ∑ a ∈ range K₁, ∑ b ∈ range K₂,
        ∑ a₁ ∈ range (a + 1), ∑ b₁ ∈ range (b + 1), u a₁ b₁ ^ 2 * v (a - a₁) (b - b₁) ^ 2)
      ≤ c1 ^ 2 * (16 * (U * V)) := by gcongr
    _ ≤ (c1 ^ 2) ^ 2 * (U * V) := by
        have : c1 ^ 2 * 16 ≤ c1 ^ 2 * c1 ^ 2 := mul_le_mul_of_nonneg_left hc2 (by positivity)
        nlinarith

/-! ### The class `𝒩` at the level of derivative arrays (rule 1 of §4.3)

An array `f : ℕ → ℕ → ℝ` (in practice `f a b = |∂_ξ^a ∂_t^b F|` at a point, or a covariant
analogue) is in `𝒩(K; P, Q)` if `|f a b| ≤ K m_a m_b P^a Q^b`. The product rule: a Leibniz
combination of two such arrays is in `𝒩(c₂ K_g K_h)`. -/

/-- Membership in the normalised class, one index. -/
def InN1 (K P : ℝ) (f : ℕ → ℝ) : Prop := ∀ n, |f n| ≤ K * mN n * P ^ n

/-- Membership in the normalised class `𝒩(K; P, Q)`, two indices. -/
def InN (K P Q : ℝ) (f : ℕ → ℕ → ℝ) : Prop := ∀ a b, |f a b| ≤ K * (mN a * mN b) * (P ^ a * Q ^ b)

/-- **Leibniz rule in `𝒩`, one index**: `|∑ C(n,i) g_i h_{n-i}| ≤ c₁ K_g K_h m_n Pⁿ`. -/
theorem leibniz1 {Kg Kh P : ℝ} (hP : 0 ≤ P) {g h : ℕ → ℝ} (hg : InN1 Kg P g) (hh : InN1 Kh P h)
    (n : ℕ) :
    |∑ i ∈ range (n + 1), (n.choose i : ℝ) * g i * h (n - i)| ≤ c1 * (Kg * Kh) * mN n * P ^ n := by
  have hKg : 0 ≤ Kg := by
    have := (abs_nonneg _).trans (hg 0); simpa [mN] using this
  have hKh : 0 ≤ Kh := by
    have := (abs_nonneg _).trans (hh 0); simpa [mN] using this
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), |(n.choose i : ℝ) * g i * h (n - i)|
      ≤ (Kg * Kh * mN n * P ^ n) * kern n i := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.choose i)]
    have hP' : P ^ i * P ^ (n - i) = P ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
    have key := kern_eq hin
    calc (n.choose i : ℝ) * |g i| * |h (n - i)|
        ≤ (n.choose i : ℝ) * (Kg * mN i * P ^ i) * (Kh * mN (n - i) * P ^ (n - i)) := by
          have := (mN_pos i).le
          gcongr
          all_goals first | exact hg _ | exact hh _
      _ = Kg * Kh * ((n.choose i : ℝ) * mN i * mN (n - i)) * (P ^ i * P ^ (n - i)) := by ring
      _ = (Kg * Kh * mN n * P ^ n) * kern n i := by rw [key, hP']; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have h0 : 0 ≤ Kg * Kh * mN n * P ^ n := by
    have := (mN_pos n).le; positivity
  calc (Kg * Kh * mN n * P ^ n) * ∑ i ∈ range (n + 1), kern n i
      ≤ (Kg * Kh * mN n * P ^ n) * c1 := mul_le_mul_of_nonneg_left (row_sum n) h0
    _ = c1 * (Kg * Kh) * mN n * P ^ n := by ring

/-- **Leibniz rule in `𝒩`, two indices**: a two-index Leibniz combination of arrays in
`𝒩(K_g)` and `𝒩(K_h)` is in `𝒩(c₂ K_g K_h)`. -/
theorem leibniz2 {Kg Kh P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) {g h : ℕ → ℕ → ℝ}
    (hg : InN Kg P Q g) (hh : InN Kh P Q h) (a b : ℕ) :
    |∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
        (a.choose i : ℝ) * (b.choose j : ℝ) * g i j * h (a - i) (b - j)|
      ≤ c2 * (Kg * Kh) * (mN a * mN b) * (P ^ a * Q ^ b) := by
  have hKg : 0 ≤ Kg := by
    have := (abs_nonneg _).trans (hg 0 0); simpa [mN] using this
  have hKh : 0 ≤ Kh := by
    have := (abs_nonneg _).trans (hh 0 0); simpa [mN] using this
  set C := Kg * Kh * (mN a * mN b) * (P ^ a * Q ^ b)
  have hC : 0 ≤ C := by have := (mN_pos a).le; have := (mN_pos b).le; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ range (a + 1), ∀ j ∈ range (b + 1),
      |(a.choose i : ℝ) * (b.choose j : ℝ) * g i j * h (a - i) (b - j)|
        ≤ C * (kern a i * kern b j) := by
    intro i hi j hj
    have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hjb : j ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a.choose i),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ b.choose j)]
    have hP' : P ^ i * P ^ (a - i) = P ^ a := by rw [← pow_add, Nat.add_sub_cancel' hia]
    have hQ' : Q ^ j * Q ^ (b - j) = Q ^ b := by rw [← pow_add, Nat.add_sub_cancel' hjb]
    have k1 := kern_eq hia
    have k2 := kern_eq hjb
    calc (a.choose i : ℝ) * (b.choose j : ℝ) * |g i j| * |h (a - i) (b - j)|
        ≤ (a.choose i : ℝ) * (b.choose j : ℝ) * (Kg * (mN i * mN j) * (P ^ i * Q ^ j))
            * (Kh * (mN (a - i) * mN (b - j)) * (P ^ (a - i) * Q ^ (b - j))) := by
          have := (mN_pos i).le
          have := (mN_pos j).le
          gcongr
          all_goals first | exact hg _ _ | exact hh _ _
      _ = Kg * Kh * (((a.choose i : ℝ) * mN i * mN (a - i))
            * ((b.choose j : ℝ) * mN j * mN (b - j)))
            * ((P ^ i * P ^ (a - i)) * (Q ^ j * Q ^ (b - j))) := by ring
      _ = C * (kern a i * kern b j) := by rw [k1, k2, hP', hQ']; simp only [C]; ring
  refine (sum_le_sum fun i hi => abs_sum_le_sum_abs _ _ |>.trans
    (sum_le_sum fun j hj => hterm i hi j hj)) |>.trans ?_
  simp only [← mul_sum]
  have hrow : ∑ i ∈ range (a + 1), kern a i * ∑ j ∈ range (b + 1), kern b j ≤ c2 := by
    rw [← sum_mul, c2, sq]
    exact mul_le_mul (row_sum a) (row_sum b) (sum_nonneg fun _ _ => kern_nonneg _ _) c1_pos.le
  calc C * ∑ i ∈ range (a + 1), kern a i * ∑ j ∈ range (b + 1), kern b j
      ≤ C * c2 := mul_le_mul_of_nonneg_left hrow hC
    _ = c2 * (Kg * Kh) * (mN a * mN b) * (P ^ a * Q ^ b) := by simp only [C]; ring

end Bern
end Untwisting
