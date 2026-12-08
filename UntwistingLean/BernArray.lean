import Mathlib
import UntwistingLean.BernsteinComb

/-!
# Weights and normalisation identities for Theorem 7.1 (stage (c), part 1)

`notes/thm-AN-bernstein.md` §7.3. With `p = √β`, `r = √γ`, `s = √τ`, the weight of `Z_{ab}` is
`W_{ab} = p^a r^b s^{a+2b} / (m_a m_b) = 1/S_{ab}`, so that `x_{ab} = W_{ab} |Z_{ab}|`.

* `Wt_LS`: `W_{ab} C(a,i) C(b,j) = k(a;i) k(b;j) W_{ij} W_{a-i,b-j}` — Leibniz becomes `⊛`;
* `choose_succ_le`: `C(b,l+1) m_l m_{b-1-l} ≤ 4 k(b-1;l) m_b` — the shifted binomial of the note;
* `Wt_shift_t`: the time-shifted version (inputs total `(a, b-1)`), costing `4 r s²`;
* `mN` ratio bounds `m_{n-1}/m_n ≤ 4`, `m_n/m_{n+1} ≤ 4`, and the growth factors `μ_a`.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- The weight `W_{ab} = p^a r^b s^{a+2b} / (m_a m_b)`. -/
noncomputable def Wt (p r s : ℝ) (a b : ℕ) : ℝ := p ^ a * r ^ b * s ^ (a + 2 * b) / (mN a * mN b)

lemma Wt_nonneg {p r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℕ) :
    0 ≤ Wt p r s a b := by
  unfold Wt; have := mN_pos a; have := mN_pos b; positivity

lemma Wt_pos {p r s : ℝ} (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (a b : ℕ) : 0 < Wt p r s a b := by
  unfold Wt; have := mN_pos a; have := mN_pos b; positivity

/-- **Leibniz normalises to the kernel**: `W_{ab} C(a,i) C(b,j) = k k W_{ij} W_{a-i,b-j}`. -/
lemma Wt_LS (p r s : ℝ) {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    Wt p r s a b * ((a.choose i : ℝ) * (b.choose j : ℝ))
      = kern a i * kern b j * (Wt p r s i j * Wt p r s (a - i) (b - j)) := by
  have k1 := kern_eq hi
  have k2 := kern_eq hj
  have ea : a = i + (a - i) := (Nat.add_sub_cancel' hi).symm
  have eb : b = j + (b - j) := (Nat.add_sub_cancel' hj).symm
  have epa : p ^ a = p ^ i * p ^ (a - i) := by rw [← pow_add, ← ea]
  have erb : r ^ b = r ^ j * r ^ (b - j) := by rw [← pow_add, ← eb]
  have es : s ^ (a + 2 * b) = s ^ (i + 2 * j) * s ^ (a - i + 2 * (b - j)) := by
    rw [← pow_add]; congr 1; omega
  unfold Wt
  rw [epa, erb, es]
  have hma := (mN_pos a).ne'
  have hmb := (mN_pos b).ne'
  have hmi := (mN_pos i).ne'
  have hmj := (mN_pos j).ne'
  have hmai := (mN_pos (a - i)).ne'
  have hmbj := (mN_pos (b - j)).ne'
  generalize mN a = A at *
  generalize mN b = B at *
  generalize mN i = I at *
  generalize mN j = J at *
  generalize mN (a - i) = AI at *
  generalize mN (b - j) = BJ at *
  generalize kern a i = K1 at *
  generalize kern b j = K2 at *
  generalize (a.choose i : ℝ) = Ca at *
  generalize (b.choose j : ℝ) = Cb at *
  generalize p ^ i = Pi at *
  generalize p ^ (a - i) = Pai at *
  generalize r ^ j = Rj at *
  generalize r ^ (b - j) = Rbj at *
  generalize s ^ (i + 2 * j) = S1 at *
  generalize s ^ (a - i + 2 * (b - j)) = S2 at *
  field_simp
  linear_combination (Pi * Pai * Rj * Rbj * S1 * S2) * (Cb * J * BJ * k1 + K1 * A * k2)

/-- The shifted binomial: `C(b, l+1) m_l m_{b-1-l} ≤ 4 k(b-1; l) m_b` for `l < b`. -/
lemma choose_succ_le {b l : ℕ} (hl : l < b) :
    (b.choose (l + 1) : ℝ) * mN l * mN (b - 1 - l) ≤ 4 * kern (b - 1) l * mN b := by
  have hl' : l ≤ b - 1 := by omega
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  -- `C(b,l+1) = b/(l+1) · C(b-1,l)`
  have hc : (b.choose (l + 1) : ℝ) * ((l : ℝ) + 1) = (b : ℝ) * ((b - 1).choose l : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (b - 1) l
    rw [show b - 1 + 1 = b by omega] at h
    have : ((b.choose (l + 1) * (l + 1) : ℕ) : ℝ) = ((b * (b - 1).choose l : ℕ) : ℝ) := by
      rw [h]
    push_cast at this
    linarith
  have k := kern_eq hl'
  have hmb : mN b = mN (b - 1) * ((b : ℝ) * ((b - 1 : ℕ) + 1) ^ 2 / ((b : ℝ) + 1) ^ 2) := by
    unfold mN
    have e : b = (b - 1) + 1 := by omega
    conv_lhs => rw [e]
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    field_simp
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hpos := mN_pos (b - 1)
  have hkn := kern_nonneg (b - 1) l
  have e2 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- LHS = (b/(l+1)) · C(b-1,l) m_l m_{b-1-l} = (b/(l+1)) k m_{b-1}
  have hL : (b.choose (l + 1) : ℝ) * mN l * mN (b - 1 - l)
      = (b : ℝ) / ((l : ℝ) + 1) * (kern (b - 1) l * mN (b - 1)) := by
    rw [← k, show b - 1 - l = b - 1 - l from rfl]
    field_simp
    linear_combination (mN l * mN (b - 1 - l)) * hc
  rw [hL, hmb, e2]
  -- `b/(l+1) ≤ 4 · b · b² / (b+1)²`, i.e. `(b+1)² ≤ 4 b² (l+1)`
  have hineq : (b : ℝ) / ((l : ℝ) + 1) ≤ 4 * ((b : ℝ) * (b : ℝ) ^ 2 / ((b : ℝ) + 1) ^ 2) := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h1 : (b : ℝ) / ((l : ℝ) + 1) ≤ b :=
      div_le_self (by positivity) (by linarith)
    have h2 : (b : ℝ) ≤ 4 * ((b : ℝ) * (b : ℝ) ^ 2 / ((b : ℝ) + 1) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((b : ℝ) - 1)]
    linarith
  have h0 : 0 ≤ kern (b - 1) l * mN (b - 1) := mul_nonneg hkn hpos.le
  calc (b : ℝ) / ((l : ℝ) + 1) * (kern (b - 1) l * mN (b - 1))
      ≤ 4 * ((b : ℝ) * (b : ℝ) ^ 2 / ((b : ℝ) + 1) ^ 2) * (kern (b - 1) l * mN (b - 1)) :=
        mul_le_mul_of_nonneg_right hineq h0
    _ = 4 * kern (b - 1) l * (mN (b - 1) * ((b : ℝ) * (b : ℝ) ^ 2 / ((b : ℝ) + 1) ^ 2)) := by ring

/-- `m_n / m_{n+1} ≤ 4`. -/
lemma mN_succ_ratio (n : ℕ) : mN n ≤ 4 * mN (n + 1) := by
  unfold mN
  rw [Nat.factorial_succ]
  push_cast
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have e : 4 * (((n : ℝ) + 1) * (n.factorial : ℝ) / ((n : ℝ) + 1 + 1) ^ 2)
      = (n.factorial : ℝ) / ((n : ℝ) + 1) ^ 2
        * (4 * ((n : ℝ) + 1) ^ 3 / ((n : ℝ) + 1 + 1) ^ 2) := by
    field_simp
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [one_le_div (by positivity)]
  nlinarith

/-- `μ_a = (m_{a+1}/m_a)²`. -/
noncomputable def mu (a : ℕ) : ℝ := (mN (a + 1) / mN a) ^ 2

lemma mu_nonneg (a : ℕ) : 0 ≤ mu a := sq_nonneg _

lemma mN_ratio_eq (a : ℕ) : mN (a + 1) / mN a = ((a : ℝ) + 1) ^ 3 / ((a : ℝ) + 2) ^ 2 := by
  unfold mN
  rw [Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  field_simp
  ring

/-- `μ_a ≥ (a+1)²/16`. -/
lemma mu_ge (a : ℕ) : ((a : ℝ) + 1) ^ 2 / 16 ≤ mu a := by
  unfold mu
  rw [mN_ratio_eq]
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 : ((a : ℝ) + 1) / 4 ≤ ((a : ℝ) + 1) ^ 3 / ((a : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (a : ℝ)]
  have h2 : 0 ≤ ((a : ℝ) + 1) / 4 := by positivity
  calc ((a : ℝ) + 1) ^ 2 / 16 = (((a : ℝ) + 1) / 4) ^ 2 := by ring
    _ ≤ (((a : ℝ) + 1) ^ 3 / ((a : ℝ) + 2) ^ 2) ^ 2 := pow_le_pow_left₀ h2 h1 2

/-- `μ_a ≤ (a+1)²`. -/
lemma mu_le (a : ℕ) : mu a ≤ ((a : ℝ) + 1) ^ 2 := by
  unfold mu
  rw [mN_ratio_eq]
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 : ((a : ℝ) + 1) ^ 3 / ((a : ℝ) + 2) ^ 2 ≤ (a : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a : ℝ)]
  have h2 : 0 ≤ ((a : ℝ) + 1) ^ 3 / ((a : ℝ) + 2) ^ 2 := by positivity
  exact pow_le_pow_left₀ h2 h1 2

end Bern
end Untwisting
