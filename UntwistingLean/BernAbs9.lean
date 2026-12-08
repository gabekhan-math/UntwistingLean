import Mathlib
import UntwistingLean.BernAbs8

/-!
# Layer B, part 2: weight ratios and the shifted normalisation (stage (c), part 11)

* `Wt_shift_t`: `W_{a₁+a₂,b} C(b,l+1) ≤ 4 r s² F k(b-1;l) W_{a₁ l} W_{a₂,b-1-l}` (time loss 1);
* `Wt_ratio_a1`, `Wt_ratio_a2`, `Wt_ratio_t1`, `Wt_ratio_t2`: `W_{ab}` against `W_{a+1,b}`,
  `W_{a+2,b}`, `W_{a+2,b-1}`, `W_{a,b-1}`.
-/

open Finset Real

namespace Untwisting
namespace Bern

section
variable {p r s : ℝ}

lemma Wt_shift_t (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a₁ a₂ : ℕ) {b l : ℕ} (hl : l < b) :
    Wt p r s (a₁ + a₂) b * (b.choose (l + 1) : ℝ)
      ≤ 4 * (r * s ^ 2) * Ff a₁ a₂ * kern (b - 1) l
        * (Wt p r s a₁ l * Wt p r s a₂ (b - 1 - l)) := by
  have hl' : l ≤ b - 1 := by omega
  have hLS := Wt_LS_F p r s a₁ a₂ hl'
  have hsucc := Wt_succ_t p r s (a₁ + a₂) (b - 1)
  rw [show b - 1 + 1 = b by omega] at hsucc
  have hk := kern_eq hl'
  have hcs := choose_succ_le hl
  set X := Wt p r s (a₁ + a₂) (b - 1)
  have hX : 0 ≤ X := Wt_nonneg hp hr hs _ _
  have hrs : 0 ≤ r * s ^ 2 := by positivity
  have hml := mN_pos l
  have hmb := mN_pos b
  have hmb1 := mN_pos (b - 1)
  have hmr := mN_pos (b - 1 - l)
  have hc0 : (0 : ℝ) ≤ ((b - 1).choose l : ℝ) := Nat.cast_nonneg _
  -- `(m_{b-1}/m_b) C(b,l+1) ≤ 4 C(b-1,l)`
  have key : mN (b - 1) / mN b * (b.choose (l + 1) : ℝ) ≤ 4 * ((b - 1).choose l : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmb]
    have h1 : mN (b - 1) * (b.choose (l + 1) : ℝ) * (mN l * mN (b - 1 - l))
        ≤ 4 * ((b - 1).choose l : ℝ) * mN b * (mN l * mN (b - 1 - l)) := by
      have e : 4 * ((b - 1).choose l : ℝ) * mN b * (mN l * mN (b - 1 - l))
          = 4 * kern (b - 1) l * mN b * mN (b - 1) := by
        linear_combination (4 * mN b) * hk
      rw [e]
      have := mul_le_mul_of_nonneg_left hcs hmb1.le
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  rw [hsucc]
  calc X * (r * s ^ 2) * (mN (b - 1) / mN b) * (b.choose (l + 1) : ℝ)
      = (r * s ^ 2) * X * (mN (b - 1) / mN b * (b.choose (l + 1) : ℝ)) := by ring
    _ ≤ (r * s ^ 2) * X * (4 * ((b - 1).choose l : ℝ)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg hrs hX)
    _ = 4 * (r * s ^ 2) * (X * ((b - 1).choose l : ℝ)) := by ring
    _ = _ := by rw [hLS]; ring

lemma Wt_ratio_a1 (hp : 0 < p) (hs : 0 < s) (a b : ℕ) :
    Wt p r s a b = Wt p r s (a + 1) b * (mN (a + 1) / mN a) / (p * s) := by
  unfold Wt
  have := (mN_pos a).ne'; have := (mN_pos (a + 1)).ne'; have := (mN_pos b).ne'
  rw [show a + 1 + 2 * b = (a + 2 * b) + 1 by ring, pow_succ, pow_succ]
  field_simp

lemma Wt_ratio_a2 (hp : 0 < p) (hs : 0 < s) (a b : ℕ) :
    Wt p r s a b = Wt p r s (a + 2) b * √(mu a * mu (a + 1)) / (p ^ 2 * s ^ 2) := by
  have h := mN_two_ratio_sq a
  have h0 : 0 ≤ mN (a + 2) / mN a := div_nonneg (mN_pos _).le (mN_pos _).le
  have hsq : √(mu a * mu (a + 1)) = mN (a + 2) / mN a := by
    rw [← h, Real.sqrt_sq h0]
  rw [hsq]
  unfold Wt
  have := (mN_pos a).ne'; have := (mN_pos (a + 2)).ne'; have := (mN_pos b).ne'
  rw [show a + 2 + 2 * b = (a + 2 * b) + 2 by ring, pow_add, pow_add]
  field_simp
  ring

lemma Wt_ratio_t1 (hp : 0 < p) {a b : ℕ} (hb : 1 ≤ b) :
    Wt p r s a b = t1 p r a b * Wt p r s (a + 2) (b - 1) := by
  unfold Wt t1
  have := (mN_pos a).ne'; have := (mN_pos (a + 2)).ne'; have := (mN_pos b).ne'
  have := (mN_pos (b - 1)).ne'
  have e1 : r ^ b = r * r ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have e2 : s ^ (a + 2 * b) = s ^ (a + 2 + 2 * (b - 1)) := by congr 1; omega
  rw [e1, e2, show p ^ (a + 2) = p ^ a * p ^ 2 by rw [pow_add]]
  field_simp

lemma Wt_ratio_t2 {a b : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hsτ : s ^ 2 = τ) :
    Wt p r s a b = t2 r τ b * Wt p r s a (b - 1) := by
  unfold Wt t2
  have := (mN_pos a).ne'; have := (mN_pos b).ne'; have := (mN_pos (b - 1)).ne'
  have e1 : r ^ b = r * r ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have e2 : s ^ (a + 2 * b) = s ^ (a + 2 * (b - 1)) * s ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, hsτ]
  field_simp

end

end Bern
end Untwisting
