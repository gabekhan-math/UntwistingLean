import Mathlib
import UntwistingLean.BernAbs3

/-!
# The time-weight term summed (stage (c), part 6)

`time_weight`: under the trade hypothesis,
`∑_T (a+2b)/τ · x² ≤ (48 p² + 384 r²/p²) Gs/(p²τ) + 96 r² τ ‖L‖²`, where `Gs = ∑ μ_{a-1} x²` is
`p²τ` times the good-term budget `𝒢`.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- `m_{b-1} / m_b = (b+1)²/b³` for `b ≥ 1`. -/
lemma mN_pred_ratio {b : ℕ} (hb : 1 ≤ b) : mN (b - 1) / mN b = ((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3 := by
  have h := mN_ratio_eq (b - 1)
  rw [show b - 1 + 1 = b by omega] at h
  have hb' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb]; simp
  rw [hb'] at h
  have h0 : 0 < mN b := mN_pos b
  have h1 : 0 < mN (b - 1) := mN_pos (b - 1)
  have hbb : (0 : ℝ) < b := by exact_mod_cast hb
  have e : mN (b - 1) / mN b = 1 / (mN b / mN (b - 1)) := by field_simp
  rw [e, h, show (b : ℝ) - 1 + 1 = b by ring, show (b : ℝ) - 1 + 2 = b + 1 by ring]
  field_simp

/-- `(m_{a+2}/m_a)² = μ_a μ_{a+1}`. -/
lemma mN_two_ratio_sq (a : ℕ) : (mN (a + 2) / mN a) ^ 2 = mu a * mu (a + 1) := by
  unfold mu
  have h0 := (mN_pos a).ne'
  have h1 := (mN_pos (a + 1)).ne'
  rw [← mul_pow]
  congr 1
  field_simp

/-- `μ_a ≤ 64 μ_{a-1}` for `a ≥ 1`. -/
lemma mu_le_mub {a : ℕ} (ha : 1 ≤ a) : mu a ≤ 64 * mub a := by
  have h1 := mu_le a
  have h2 := mub_ge ha
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

lemma mu_zero : mu 0 = 1 / 16 := by
  unfold mu mN; simp; norm_num

/-- The trade coefficients. -/
noncomputable def t1 (p r : ℝ) (a b : ℕ) : ℝ := r / p ^ 2 * (mN (a + 2) / mN a) * (mN (b - 1) / mN b)
noncomputable def t2 (r τ : ℝ) (b : ℕ) : ℝ := r * τ * (mN (b - 1) / mN b)

section tw
variable {K N : ℕ} {p r τ : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hτ : 0 < τ)
variable {x Lc : ℕ → ℕ → ℝ}
include hp hr hτ

/-- Pointwise time-weight bound at `(a, b)` in the triangle. -/
lemma tw_point (hx0 : ∀ a b, 0 ≤ x a b) (hL0 : ∀ a b, 0 ≤ Lc a b)
    (htr : ∀ a b, a + 2 * b ≤ N → 1 ≤ b →
      x a b ≤ t1 p r a b * x (a + 2) (b - 1) + t2 r τ b * Lc a (b - 1))
    {a b : ℕ} (hab : a + 2 * b ≤ N) :
    ((a : ℝ) + 2 * b) / τ * x a b ^ 2
      ≤ 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ))
        + 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)
            else 0)
        + 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0) := by
  have hp2 : 0 < p ^ 2 := by positivity
  have hmub0 := mub_nonneg a
  have hmub2 := mub_nonneg (a + 2)
  have hT1 : 0 ≤ (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ) else 0) := by
    split_ifs <;> positivity
  have hT2 : 0 ≤ (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0) := by split_ifs <;> positivity
  have hA : 0 ≤ 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ)) := by positivity
  by_cases hreg : 1 ≤ a ∧ b ≤ a ^ 2
  · -- regime A
    have h := regimeA hreg.1 hreg.2
    have e : 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ)) = 48 * mub a * x a b ^ 2 / τ := by
      field_simp
    have : ((a : ℝ) + 2 * b) / τ * x a b ^ 2 ≤ 48 * mub a * x a b ^ 2 / τ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hτ]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have : 0 ≤ 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2
        / (p ^ 2 * τ) else 0) := by positivity
    have : 0 ≤ 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0) := by positivity
    linarith
  · by_cases hb : 1 ≤ b
    · -- regime B: `a² < b`
      have hab2 : a ^ 2 < b := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0; simpa using (show 0 < b by omega)
        · push Not at hreg; exact hreg h0
      rw [if_pos hb, if_pos hb]
      have htr' := htr a b hab hb
      have hx := hx0 a b
      have hsq : x a b ^ 2 ≤ 2 * (t1 p r a b * x (a + 2) (b - 1)) ^ 2
          + 2 * (t2 r τ b * Lc a (b - 1)) ^ 2 := by
        have h0 : 0 ≤ t1 p r a b * x (a + 2) (b - 1) + t2 r τ b * Lc a (b - 1) := hx.trans htr'
        have := pow_le_pow_left₀ hx htr' 2
        nlinarith [sq_nonneg (t1 p r a b * x (a + 2) (b - 1) - t2 r τ b * Lc a (b - 1))]
      have hq := mN_pred_ratio hb
      have h2r := mN_two_ratio_sq a
      have hrB := regimeB hb hab2
      have hrB' := regimeB' hb hab2
      have hmub2' : mub (a + 2) = mu (a + 1) := by unfold mub; rw [if_pos (by omega)]; rfl
      have hab0 : (0 : ℝ) ≤ (a : ℝ) + 2 * b := by positivity
      -- the two pieces
      have e1 : ((a : ℝ) + 2 * b) / τ * (2 * (t1 p r a b * x (a + 2) (b - 1)) ^ 2)
          = (2 * ((a : ℝ) + 2 * b) * mu a * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2)
            * (r ^ 2 / p ^ 2) * (mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)) := by
        unfold t1
        rw [hmub2', ← hq]
        have : (r / p ^ 2 * (mN (a + 2) / mN a) * (mN (b - 1) / mN b) * x (a + 2) (b - 1)) ^ 2
            = r ^ 2 / (p ^ 2) ^ 2 * (mN (a + 2) / mN a) ^ 2 * (mN (b - 1) / mN b) ^ 2
              * x (a + 2) (b - 1) ^ 2 := by ring
        rw [this, h2r]
        field_simp
      have e2 : ((a : ℝ) + 2 * b) / τ * (2 * (t2 r τ b * Lc a (b - 1)) ^ 2)
          = (2 * (((a : ℝ) + 2 * b) * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2)) * r ^ 2 * τ
            * Lc a (b - 1) ^ 2 := by
        unfold t2
        rw [hq]
        field_simp
      have hX1 : 0 ≤ (r ^ 2 / p ^ 2) * (mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)) := by
        positivity
      have hX2 : 0 ≤ r ^ 2 * τ * Lc a (b - 1) ^ 2 := by positivity
      calc ((a : ℝ) + 2 * b) / τ * x a b ^ 2
          ≤ ((a : ℝ) + 2 * b) / τ * (2 * (t1 p r a b * x (a + 2) (b - 1)) ^ 2
              + 2 * (t2 r τ b * Lc a (b - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg hab0 hτ.le)
        _ = ((a : ℝ) + 2 * b) / τ * (2 * (t1 p r a b * x (a + 2) (b - 1)) ^ 2)
            + ((a : ℝ) + 2 * b) / τ * (2 * (t2 r τ b * Lc a (b - 1)) ^ 2) := by ring
        _ ≤ 384 * ((r ^ 2 / p ^ 2) * (mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)))
            + 96 * (r ^ 2 * τ * Lc a (b - 1) ^ 2) := by
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hrB hX1
            have := mul_le_mul_of_nonneg_right
              (show 2 * (((a : ℝ) + 2 * b) * (((b : ℝ) + 1) ^ 2 / (b : ℝ) ^ 3) ^ 2) ≤ 96 by
                linarith) hX2
            nlinarith
        _ ≤ _ := by nlinarith
    · -- `b = 0`, `a = 0`
      have hb0 : b = 0 := by omega
      subst hb0
      have ha0 : a = 0 := by
        by_contra h
        exact hreg ⟨Nat.one_le_iff_ne_zero.2 h, by simp⟩
      subst ha0
      simpa using hA

end tw

end Bern
end Untwisting
