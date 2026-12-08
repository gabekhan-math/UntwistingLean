import Mathlib
import UntwistingLean.BernSum

/-!
# The scalar coefficient arrays and their `ℓ²` bounds (stage (c), part 3)

`notes/thm-AN-bernstein.md` §7.4, in abstract form: arrays of nonnegative reals at one point,
with the inequalities that the geometry provides (stage (b)). Truncation at order `N`
(the note's §8.1 remark): an array is set to `0` outside the indices whose inputs have order
`≤ N`.

* `Wt_LS_F`: `W_{a₁+a₂,b} C(b,j) = F(a₁,a₂) k(b;j) W_{a₁ j} W_{a₂,b-j}`, with
  `F(a₁,a₂) = m_{a₁} m_{a₂} / m_{a₁+a₂} ≤ 4`;
* `Wt_succ_t`: `W_{A,m+1} = W_{A,m} · r s² · m_m/m_{m+1}`;
* `rh_le`: `ρ̂ ≤ x ⊛ x`; `ze_le`: `ζ̂' ≤ x ⊛ x`.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- `F(a₁, a₂) = m_{a₁} m_{a₂} / m_{a₁+a₂}`. -/
noncomputable def Ff (a₁ a₂ : ℕ) : ℝ := mN a₁ * mN a₂ / mN (a₁ + a₂)

lemma Ff_nonneg (a₁ a₂ : ℕ) : 0 ≤ Ff a₁ a₂ := by
  unfold Ff; have := mN_pos a₁; have := mN_pos a₂; have := mN_pos (a₁ + a₂); positivity

lemma Ff_le_four (a₁ a₂ : ℕ) : Ff a₁ a₂ ≤ 4 := by
  have h := kern_eq (show a₁ ≤ a₁ + a₂ by omega)
  rw [show a₁ + a₂ - a₁ = a₂ by omega] at h
  have hk := kern_le_four (show a₁ ≤ a₁ + a₂ by omega)
  have hc : (1 : ℝ) ≤ ((a₁ + a₂).choose a₁ : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hm := mN_pos (a₁ + a₂)
  have h0 : 0 ≤ mN a₁ * mN a₂ := by have := mN_pos a₁; have := mN_pos a₂; positivity
  unfold Ff
  rw [div_le_iff₀ hm]
  have : mN a₁ * mN a₂ ≤ ((a₁ + a₂).choose a₁ : ℝ) * mN a₁ * mN a₂ := by
    rw [mul_assoc]; exact le_mul_of_one_le_left h0 hc
  rw [h] at this
  nlinarith [kern_nonneg (a₁ + a₂) a₁]

lemma Ff_zero_left (a : ℕ) : Ff 0 a = 1 := by
  unfold Ff; rw [zero_add]; have := (mN_pos a).ne'; field_simp; simp [mN]

lemma Ff_zero_right (a : ℕ) : Ff a 0 = 1 := by
  unfold Ff; rw [add_zero]; have := (mN_pos a).ne'; field_simp; simp [mN]

/-- Spatial no-binomial normalisation: `W_{a₁+a₂,b} C(b,j) = F k(b;j) W_{a₁ j} W_{a₂,b-j}`. -/
lemma Wt_LS_F (p r s : ℝ) (a₁ a₂ : ℕ) {b j : ℕ} (hj : j ≤ b) :
    Wt p r s (a₁ + a₂) b * (b.choose j : ℝ)
      = Ff a₁ a₂ * kern b j * (Wt p r s a₁ j * Wt p r s a₂ (b - j)) := by
  have h := Wt_LS p r s (show a₁ ≤ a₁ + a₂ by omega) hj
  rw [show a₁ + a₂ - a₁ = a₂ by omega] at h
  have hk := kern_eq (show a₁ ≤ a₁ + a₂ by omega)
  rw [show a₁ + a₂ - a₁ = a₂ by omega] at hk
  have hc : (0 : ℝ) < ((a₁ + a₂).choose a₁ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hm := (mN_pos (a₁ + a₂)).ne'
  have hF : kern (a₁ + a₂) a₁ = ((a₁ + a₂).choose a₁ : ℝ) * Ff a₁ a₂ := by
    unfold Ff; rw [mul_div_assoc', eq_div_iff hm]; linear_combination -hk
  rw [hF] at h
  have : ((a₁ + a₂).choose a₁ : ℝ) * (Wt p r s (a₁ + a₂) b * (b.choose j : ℝ))
      = ((a₁ + a₂).choose a₁ : ℝ) * (Ff a₁ a₂ * kern b j
        * (Wt p r s a₁ j * Wt p r s a₂ (b - j))) := by
    linear_combination h
  exact mul_left_cancel₀ hc.ne' this

/-- `W_{A,m+1} = W_{A,m} · r s² · m_m / m_{m+1}`. -/
lemma Wt_succ_t (p r s : ℝ) (A m : ℕ) :
    Wt p r s A (m + 1) = Wt p r s A m * (r * s ^ 2) * (mN m / mN (m + 1)) := by
  unfold Wt
  have h1 := (mN_pos m).ne'
  have h2 := (mN_pos (m + 1)).ne'
  have h3 := (mN_pos A).ne'
  rw [show s ^ (A + 2 * (m + 1)) = s ^ (A + 2 * m) * s ^ 2 by rw [← pow_add]; ring_nf,
    pow_succ r m]
  field_simp

/-! ### Truncated normalised arrays -/

section arrays
variable (N : ℕ) (p r s : ℝ)

/-- `x_{ab} = W_{ab} z_{ab}` on the triangle `a + 2b ≤ N`, else `0`. -/
noncomputable def xt (z : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a + 2 * b ≤ N then Wt p r s a b * z a b else 0

/-- `ρ̂_{ij}` (truncated at `i + 2j ≤ N`). -/
noncomputable def rh (rho : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + 2 * j ≤ N then Wt p r s i j * rho i j else 0

/-- `ζ̂'_{i+1,j} = W_{i+1,j} ζ_{ij}` (index-shifted; truncated at order `≤ N`). -/
noncomputable def ze (zet : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if 1 ≤ i ∧ i + 2 * j ≤ N then Wt p r s i j * zet (i - 1) j else 0

end arrays

section bounds
variable {N : ℕ} {p r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s)
variable {z rho zet : ℕ → ℕ → ℝ}
include hp hr hs

lemma xt_nonneg (hz : ∀ a b, 0 ≤ z a b) (a b : ℕ) : 0 ≤ xt N p r s z a b := by
  unfold xt; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs a b) (hz a b)
  · exact le_rfl

/-- **`ρ̂ ≤ x ⊛ x`**. -/
lemma rh_le (hz : ∀ a b, 0 ≤ z a b)
    (hρ : ∀ i j, i + 2 * j ≤ N → rho i j ≤ ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1),
      (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ) * (z i₁ j₁ * z (i - i₁) (j - j₁)))
    (i j : ℕ) : rh N p r s rho i j ≤ conv2 (xt N p r s z) (xt N p r s z) i j := by
  unfold rh
  split_ifs with hij
  · have hW := Wt_nonneg hp hr hs i j
    refine (mul_le_mul_of_nonneg_left (hρ i j hij) hW).trans (le_of_eq ?_)
    unfold conv2
    rw [mul_sum]
    refine sum_congr rfl fun i₁ hi₁ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₁ hj₁ => ?_
    have hi : i₁ ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hi₁)
    have hj : j₁ ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hj₁)
    have h1 : i₁ + 2 * j₁ ≤ N := by omega
    have h2 : i - i₁ + 2 * (j - j₁) ≤ N := by omega
    unfold xt
    rw [if_pos h1, if_pos h2]
    have := Wt_LS p r s hi hj
    linear_combination (z i₁ j₁ * z (i - i₁) (j - j₁)) * this
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (kern_nonneg _ _) (kern_nonneg _ _)) (xt_nonneg hp hr hs hz _ _))
      (xt_nonneg hp hr hs hz _ _)

/-- **`ζ̂' ≤ x ⊛ x`**. -/
lemma ze_le (hz : ∀ a b, 0 ≤ z a b)
    (hζ : ∀ i j, i + 1 + 2 * j ≤ N → zet i j ≤ ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1),
      (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ) * (z i₁ j₁ * z (i - i₁ + 1) (j - j₁)))
    (i j : ℕ) : ze N p r s zet i j ≤ conv2 (xt N p r s z) (xt N p r s z) i j := by
  have hconv0 : 0 ≤ conv2 (xt N p r s z) (xt N p r s z) i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (kern_nonneg _ _) (kern_nonneg _ _)) (xt_nonneg hp hr hs hz _ _))
      (xt_nonneg hp hr hs hz _ _)
  unfold ze
  split_ifs with hij
  · obtain ⟨hi1, hij⟩ := hij
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show i' + 1 - 1 = i' by omega]
    have hW := Wt_nonneg hp hr hs (i' + 1) j
    refine (mul_le_mul_of_nonneg_left (hζ i' j (by omega)) hW).trans ?_
    unfold conv2
    rw [mul_sum]
    -- the sum over `i₁ ≤ i'` is part of the sum over `i₁ ≤ i' + 1`
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i' + 1 ≤ i' + 1 + 1))
      fun i₁ _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (kern_nonneg _ _) (kern_nonneg _ _)) (xt_nonneg hp hr hs hz _ _))
      (xt_nonneg hp hr hs hz _ _))
    refine sum_le_sum fun i₁ hi₁ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j₁ hj₁ => ?_
    have hi : i₁ ≤ i' := Nat.lt_succ_iff.1 (mem_range.1 hi₁)
    have hj : j₁ ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hj₁)
    have h1 : i₁ + 2 * j₁ ≤ N := by omega
    have h2 : i' + 1 - i₁ + 2 * (j - j₁) ≤ N := by omega
    unfold xt
    rw [if_pos h1, if_pos h2, show i' + 1 - i₁ = i' - i₁ + 1 by omega]
    have hL := Wt_LS p r s (show i₁ ≤ i' + 1 by omega) hj
    rw [show i' + 1 - i₁ = i' - i₁ + 1 by omega] at hL
    have hcc : (i'.choose i₁ : ℝ) ≤ ((i' + 1).choose i₁ : ℝ) := by
      exact_mod_cast Nat.choose_le_succ i' i₁
    have hz1 := hz i₁ j₁
    have hz2 := hz (i' - i₁ + 1) (j - j₁)
    have hcj : (0 : ℝ) ≤ (j.choose j₁ : ℝ) := Nat.cast_nonneg _
    calc Wt p r s (i' + 1) j * ((i'.choose i₁ : ℝ) * (j.choose j₁ : ℝ)
          * (z i₁ j₁ * z (i' - i₁ + 1) (j - j₁)))
        ≤ Wt p r s (i' + 1) j * (((i' + 1).choose i₁ : ℝ) * (j.choose j₁ : ℝ)
          * (z i₁ j₁ * z (i' - i₁ + 1) (j - j₁))) := by
          gcongr
      _ = kern (i' + 1) i₁ * kern j j₁ * (Wt p r s i₁ j₁ * z i₁ j₁)
            * (Wt p r s (i' - i₁ + 1) (j - j₁) * z (i' - i₁ + 1) (j - j₁)) := by
          linear_combination (z i₁ j₁ * z (i' - i₁ + 1) (j - j₁)) * hL
  · exact hconv0

end bounds

end Bern
end Untwisting
