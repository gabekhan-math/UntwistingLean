import Mathlib
import UntwistingLean.BernAbs5

/-!
# Layer A, raw form (stage (c), part 8)

`layerA_raw`: from the normalised hypotheses (good term, remainder, trade, `L ≤ P + Q`), the
evolution expression `E = ∑_T [(a+2b)/τ x² + 2 x R̂ - 2 N̂Z]` is bounded by an explicit expression
in `Φ = ‖x‖²`, `Gs`, `‖L‖²`, `‖P‖²`, `‖Q‖²`, `HH = ∑_T μ_{a+1} H²`, `CC = ∑_T μ_a Ĉ²`, for any Young
weights `λ_Q, λ₁, λ₀ > 0`.
-/

open Finset Real

namespace Untwisting
namespace Bern

section
variable {K N : ℕ} {p r τ : ℝ}

/-- The pointwise majorant. -/
lemma layerA_point (hp : 0 < p) (hr : 0 ≤ r) (hτ : 0 < τ)
    {x xp rhoh zeh Ch H Lc Rn NZ : ℕ → ℕ → ℝ} {Φ lQ l1 l0 : ℝ}
    (hx0 : ∀ a b, 0 ≤ x a b) (hL0 : ∀ a b, 0 ≤ Lc a b)
    (hΦ : 0 < Φ) (hlQ : 0 < lQ) (hl1 : 0 < l1) (hl0 : 0 < l0)
    (hLc : ∀ a b, Lc a b ≤ (conv2 rhoh x a b + conv2 zeh x a b) + conv2 rhoh xp a b)
    (hgood : ∀ a b, a + 2 * b ≤ N → mu a / (p ^ 2 * τ) * x (a + 1) b ^ 2
      - 2 * (mu a / (p ^ 2 * τ)) * Ch a b ^ 2 ≤ 2 * NZ a b)
    (hR : ∀ a b, a + 2 * b ≤ N → Rn a b ≤ Lc a b + √(mu a * mu (a + 1)) / (p ^ 2 * τ) * H a b)
    (htr : ∀ a b, a + 2 * b ≤ N → 1 ≤ b →
      x a b ≤ t1 p r a b * x (a + 2) (b - 1) + t2 r τ b * Lc a (b - 1))
    {a b : ℕ} (hab : a + 2 * b ≤ N) :
    ((a : ℝ) + 2 * b) / τ * x a b ^ 2 + 2 * (x a b * Rn a b) - 2 * NZ a b
      ≤ 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ))
        + 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)
            else 0)
        + 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0)
        + (Φ * x a b ^ 2 + (conv2 rhoh x a b + conv2 zeh x a b) ^ 2 / Φ)
        + (lQ * x a b ^ 2 + conv2 rhoh xp a b ^ 2 / lQ)
        + 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2) + l0 * (if a = 0 then x a b ^ 2 else 0)
            + (1 / l1 + 1 / (16 * l0)) * (mu (a + 1) * H a b ^ 2))
        - mub (a + 1) * x (a + 1) b ^ 2 / (p ^ 2 * τ)
        + 2 * (mu a * Ch a b ^ 2) / (p ^ 2 * τ) := by
  have hpt : 0 < p ^ 2 * τ := by positivity
  have hx := hx0 a b
  have hTW := tw_point hp hr hτ hx0 hL0 htr hab
  -- the remainder
  have hR' : 2 * (x a b * Rn a b) ≤ 2 * (x a b * (conv2 rhoh x a b + conv2 zeh x a b))
      + 2 * (x a b * conv2 rhoh xp a b)
      + 2 * (x a b * (√(mu a * mu (a + 1)) / (p ^ 2 * τ) * H a b)) := by
    have h1 := mul_le_mul_of_nonneg_left (hR a b hab) hx
    have h2 := mul_le_mul_of_nonneg_left (hLc a b) hx
    nlinarith
  have hY1 := young (x := x a b) (y := conv2 rhoh x a b + conv2 zeh x a b) hΦ
  have hY2 := young (x := x a b) (y := conv2 rhoh xp a b) hlQ
  -- the H-part
  have hH : 2 * (x a b * (√(mu a * mu (a + 1)) / (p ^ 2 * τ) * H a b))
      ≤ 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2) + l0 * (if a = 0 then x a b ^ 2 else 0)
          + (1 / l1 + 1 / (16 * l0)) * (mu (a + 1) * H a b ^ 2)) := by
    have hm0 := mu_nonneg a
    have hm1 := mu_nonneg (a + 1)
    have hsq : √(mu a * mu (a + 1)) = √(mu a) * √(mu (a + 1)) := Real.sqrt_mul hm0 _
    have e : 2 * (x a b * (√(mu a * mu (a + 1)) / (p ^ 2 * τ) * H a b))
        = 1 / (p ^ 2 * τ) * (2 * ((√(mu a) * x a b) * (√(mu (a + 1)) * H a b))) := by
      rw [hsq]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs0 := Real.sq_sqrt hm0
    have hs1 := Real.sq_sqrt hm1
    have hA : 0 ≤ 64 * l1 * (mub a * x a b ^ 2) := by
      have := mub_nonneg a; positivity
    have hB : 0 ≤ l0 * (if a = 0 then x a b ^ 2 else 0) := by
      split_ifs <;> positivity
    have hC1 : 0 ≤ 1 / l1 * (mu (a + 1) * H a b ^ 2) := by positivity
    have hC0 : 0 ≤ 1 / (16 * l0) * (mu (a + 1) * H a b ^ 2) := by positivity
    rcases Nat.eq_zero_or_pos a with ha | ha
    · -- `a = 0`: `μ_0 = 1/16`
      subst ha
      rw [if_pos rfl]
      have hmu0 : mu 0 = 1 / 16 := mu_zero
      have hY := young (x := x 0 b) (y := √(mu 0) * (√(mu (0 + 1)) * H 0 b)) hl0
      have e2 : (√(mu 0) * (√(mu (0 + 1)) * H 0 b)) ^ 2 = 1 / 16 * (mu (0 + 1) * H 0 b ^ 2) := by
        rw [mul_pow, mul_pow, hs0, hs1, hmu0]
      rw [e2] at hY
      have e3 : 2 * ((√(mu 0) * x 0 b) * (√(mu (0 + 1)) * H 0 b))
          = 2 * (x 0 b * (√(mu 0) * (√(mu (0 + 1)) * H 0 b))) := by ring
      rw [e3]
      have : 1 / 16 * (mu (0 + 1) * H 0 b ^ 2) / l0 = 1 / (16 * l0) * (mu (0 + 1) * H 0 b ^ 2) := by
        field_simp
      linarith
    · have hY := young (x := √(mu a) * x a b) (y := √(mu (a + 1)) * H a b) hl1
      rw [mul_pow, mul_pow, hs0, hs1] at hY
      have hmu := mu_le_mub (show 1 ≤ a by omega)
      have h64 : l1 * (mu a * x a b ^ 2) ≤ 64 * l1 * (mub a * x a b ^ 2) := by
        have := mul_le_mul_of_nonneg_right hmu (sq_nonneg (x a b))
        nlinarith
      have : mu (a + 1) * H a b ^ 2 / l1 = 1 / l1 * (mu (a + 1) * H a b ^ 2) := by field_simp
      nlinarith
  -- the good term
  have hG := hgood a b hab
  have hmub1 : mub (a + 1) = mu a := by unfold mub; rw [if_pos (by omega)]; rfl
  have eG : mu a / (p ^ 2 * τ) * x (a + 1) b ^ 2 = mub (a + 1) * x (a + 1) b ^ 2 / (p ^ 2 * τ) := by
    rw [hmub1]; ring
  have eC : 2 * (mu a / (p ^ 2 * τ)) * Ch a b ^ 2 = 2 * (mu a * Ch a b ^ 2) / (p ^ 2 * τ) := by ring
  rw [eG, eC] at hG
  linarith

end

section
variable {K N : ℕ} {p r τ : ℝ}

/-- **Layer A, summed**. -/
theorem layerA_raw (hK : N + 3 ≤ K) (hp : 0 < p) (hr : 0 ≤ r) (hτ : 0 < τ)
    {x xp rhoh zeh Ch H Lc Rn NZ : ℕ → ℕ → ℝ} {lQ l1 l0 : ℝ}
    (hx0 : ∀ a b, 0 ≤ x a b) (hxT : ∀ a b, N < a + 2 * b → x a b = 0)
    (hL0 : ∀ a b, 0 ≤ Lc a b)
    (hΦ : 0 < nsq K x) (hlQ : 0 < lQ) (hl1 : 0 < l1) (hl0 : 0 < l0)
    (hLc : ∀ a b, Lc a b ≤ (conv2 rhoh x a b + conv2 zeh x a b) + conv2 rhoh xp a b)
    (hgood : ∀ a b, a + 2 * b ≤ N → mu a / (p ^ 2 * τ) * x (a + 1) b ^ 2
      - 2 * (mu a / (p ^ 2 * τ)) * Ch a b ^ 2 ≤ 2 * NZ a b)
    (hR : ∀ a b, a + 2 * b ≤ N → Rn a b ≤ Lc a b + √(mu a * mu (a + 1)) / (p ^ 2 * τ) * H a b)
    (htr : ∀ a b, a + 2 * b ≤ N → 1 ≤ b →
      x a b ≤ t1 p r a b * x (a + 2) (b - 1) + t2 r τ b * Lc a (b - 1)) :
    bsum K (fun a b => if a + 2 * b ≤ N then
        ((a : ℝ) + 2 * b) / τ * x a b ^ 2 + 2 * (x a b * Rn a b) - 2 * NZ a b else 0)
      ≤ (48 * p ^ 2 + 384 * (r ^ 2 / p ^ 2) + 64 * l1 - 1) * (Gs K x / (p ^ 2 * τ))
        + 96 * r ^ 2 * τ * nsq K Lc
        + (nsq K x * nsq K x + nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b) / nsq K x)
        + (lQ * nsq K x + nsq K (conv2 rhoh xp) / lQ)
        + l0 * nsq K x / (p ^ 2 * τ)
        + (1 / l1 + 1 / (16 * l0)) / (p ^ 2 * τ)
          * bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0)
        + 2 / (p ^ 2 * τ) * bsum K (fun a b => if a + 2 * b ≤ N then mu a * Ch a b ^ 2 else 0) := by
  set Φ := nsq K x
  have hpt : 0 < p ^ 2 * τ := by positivity
  -- pointwise
  have hpt' : ∀ a b, (if a + 2 * b ≤ N then
      ((a : ℝ) + 2 * b) / τ * x a b ^ 2 + 2 * (x a b * Rn a b) - 2 * NZ a b else 0)
      ≤ 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ))
        + 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ)
            else 0)
        + 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0)
        + (Φ * x a b ^ 2 + (conv2 rhoh x a b + conv2 zeh x a b) ^ 2 / Φ)
        + (lQ * x a b ^ 2 + conv2 rhoh xp a b ^ 2 / lQ)
        + 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2) + l0 * (if a = 0 then x a b ^ 2 else 0))
        + (1 / l1 + 1 / (16 * l0)) / (p ^ 2 * τ)
          * (if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0)
        - (if a + 2 * b ≤ N then mub (a + 1) * x (a + 1) b ^ 2 else 0) / (p ^ 2 * τ)
        + 2 / (p ^ 2 * τ) * (if a + 2 * b ≤ N then mu a * Ch a b ^ 2 else 0) := by
    intro a b
    have hmub := mub_nonneg a
    have hmub2 := mub_nonneg (a + 2)
    have h1 : 0 ≤ 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ)) := by positivity
    have h2 : 0 ≤ 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2) * x (a + 2) (b - 1) ^ 2
        / (p ^ 2 * τ) else 0) := by split_ifs <;> positivity
    have h3 : 0 ≤ 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0) := by
      split_ifs <;> positivity
    have h4 : 0 ≤ Φ * x a b ^ 2 + (conv2 rhoh x a b + conv2 zeh x a b) ^ 2 / Φ := by positivity
    have h5 : 0 ≤ lQ * x a b ^ 2 + conv2 rhoh xp a b ^ 2 / lQ := by positivity
    have h6 : 0 ≤ 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2)
        + l0 * (if a = 0 then x a b ^ 2 else 0)) := by split_ifs <;> positivity
    by_cases hab : a + 2 * b ≤ N
    · simp only [hab, if_true]
      have := layerA_point hp hr hτ hx0 hL0 hΦ hlQ hl1 hl0 hLc hgood hR htr hab (Φ := Φ)
        (Ch := Ch) (H := H) (xp := xp)
      have e : 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2) + l0 * (if a = 0 then x a b ^ 2
          else 0) + (1 / l1 + 1 / (16 * l0)) * (mu (a + 1) * H a b ^ 2))
          = 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2) + l0 * (if a = 0 then x a b ^ 2
            else 0)) + (1 / l1 + 1 / (16 * l0)) / (p ^ 2 * τ) * (mu (a + 1) * H a b ^ 2) := by
        ring
      have e2 : 2 * (mu a * Ch a b ^ 2) / (p ^ 2 * τ) = 2 / (p ^ 2 * τ) * (mu a * Ch a b ^ 2) := by
        ring
      linarith
    · simp only [hab, if_false, mul_zero, zero_div, sub_zero, add_zero]
      linarith
  set f1 : ℕ → ℕ → ℝ := fun a b => 48 * p ^ 2 * (mub a * x a b ^ 2 / (p ^ 2 * τ))
  set f2 : ℕ → ℕ → ℝ := fun a b => 384 * (r ^ 2 / p ^ 2) * (if 1 ≤ b then mub (a + 2)
    * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ) else 0)
  set f3 : ℕ → ℕ → ℝ := fun a b => 96 * r ^ 2 * τ * (if 1 ≤ b then Lc a (b - 1) ^ 2 else 0)
  set f4 : ℕ → ℕ → ℝ := fun a b => Φ * x a b ^ 2 + (conv2 rhoh x a b + conv2 zeh x a b) ^ 2 / Φ
  set f5 : ℕ → ℕ → ℝ := fun a b => lQ * x a b ^ 2 + conv2 rhoh xp a b ^ 2 / lQ
  set f6 : ℕ → ℕ → ℝ := fun a b => 1 / (p ^ 2 * τ) * (64 * l1 * (mub a * x a b ^ 2)
    + l0 * (if a = 0 then x a b ^ 2 else 0))
  set f7 : ℕ → ℕ → ℝ := fun a b => (1 / l1 + 1 / (16 * l0)) / (p ^ 2 * τ)
    * (if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0)
  set f8 : ℕ → ℕ → ℝ := fun a b => (if a + 2 * b ≤ N then mub (a + 1) * x (a + 1) b ^ 2 else 0)
    / (p ^ 2 * τ)
  set f9 : ℕ → ℕ → ℝ := fun a b => 2 / (p ^ 2 * τ) * (if a + 2 * b ≤ N then mu a * Ch a b ^ 2
    else 0)
  have key : bsum K (fun a b => if a + 2 * b ≤ N then
      ((a : ℝ) + 2 * b) / τ * x a b ^ 2 + 2 * (x a b * Rn a b) - 2 * NZ a b else 0)
      ≤ bsum K f1 + bsum K f2 + bsum K f3 + bsum K f4 + bsum K f5 + bsum K f6 + bsum K f7
        - bsum K f8 + bsum K f9 := by
    refine (bsum_le fun a _ b _ => hpt' a b).trans (le_of_eq ?_)
    change bsum K (fun a b => f1 a b + f2 a b + f3 a b + f4 a b + f5 a b + f6 a b + f7 a b
      - f8 a b + f9 a b) = _
    unfold bsum
    simp only [sum_add_distrib, sum_sub_distrib]
  refine key.trans ?_
  -- bound the pieces
  have b1 : bsum K f1 = 48 * p ^ 2 * (Gs K x / (p ^ 2 * τ)) := by
    simp only [f1, Gs, bsum, ← mul_sum, ← sum_div]
  have b2 : bsum K f2 ≤ 384 * (r ^ 2 / p ^ 2) * (Gs K x / (p ^ 2 * τ)) := by
    have hsh := shift_sum_le (K := K) (g := fun a b => mub a * x a b ^ 2 / (p ^ 2 * τ))
      (fun a b => by have := mub_nonneg a; positivity) (fun a b ha => by
        rw [hxT a b (by omega)]; simp)
    have e : bsum K f2 = 384 * (r ^ 2 / p ^ 2) * bsum K (fun a b => if 1 ≤ b then
        mub (a + 2) * x (a + 2) (b - 1) ^ 2 / (p ^ 2 * τ) else 0) := by
      simp only [f2, bsum, ← mul_sum]
    have e2 : bsum K (fun a b => mub a * x a b ^ 2 / (p ^ 2 * τ)) = Gs K x / (p ^ 2 * τ) := by
      simp only [Gs, bsum, ← sum_div]
    rw [e, ← e2]
    exact mul_le_mul_of_nonneg_left hsh (by positivity)
  have b3 : bsum K f3 ≤ 96 * r ^ 2 * τ * nsq K Lc := by
    have hsht := shift_t_sum_le (K := K) (g := fun a b => Lc a b ^ 2) (fun a b => sq_nonneg _)
    have e : bsum K f3 = 96 * r ^ 2 * τ * bsum K (fun a b => if 1 ≤ b then Lc a (b - 1) ^ 2
        else 0) := by simp only [f3, bsum, ← mul_sum]
    rw [e]
    exact mul_le_mul_of_nonneg_left hsht (by positivity)
  have b4 : bsum K f4 = Φ * Φ + nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b) / Φ := by
    simp only [f4, Φ, nsq, bsum, sum_add_distrib, ← mul_sum, ← sum_div]
  have b5 : bsum K f5 = lQ * Φ + nsq K (conv2 rhoh xp) / lQ := by
    simp only [f5, Φ, nsq, bsum, sum_add_distrib, ← mul_sum, ← sum_div]
  have b6 : bsum K f6 ≤ 64 * l1 * (Gs K x / (p ^ 2 * τ)) + l0 * Φ / (p ^ 2 * τ) := by
    have hz : bsum K (fun a b => if a = 0 then x a b ^ 2 else 0) ≤ Φ :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => by
        dsimp only; split_ifs <;> first | exact le_rfl | positivity
    have e : bsum K f6 = 64 * l1 * (Gs K x / (p ^ 2 * τ))
        + l0 * bsum K (fun a b => if a = 0 then x a b ^ 2 else 0) / (p ^ 2 * τ) := by
      simp only [f6, Gs, bsum, mul_add, sum_add_distrib, ← mul_sum, ← sum_div]
      field_simp
    rw [e]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hl0.le) hpt.le
    linarith
  have b7 : bsum K f7 = (1 / l1 + 1 / (16 * l0)) / (p ^ 2 * τ)
      * bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0) := by
    simp only [f7, bsum, ← mul_sum]
  have b8 : Gs K x / (p ^ 2 * τ) ≤ bsum K f8 := by
    have hG := Gs_le_good (K := K) hxT
    have e : bsum K f8 = bsum K (fun a b => if a + 2 * b ≤ N then mub (a + 1) * x (a + 1) b ^ 2
        else 0) / (p ^ 2 * τ) := by simp only [f8, bsum, ← sum_div]
    rw [e]
    exact div_le_div_of_nonneg_right hG hpt.le
  have b9 : bsum K f9 = 2 / (p ^ 2 * τ)
      * bsum K (fun a b => if a + 2 * b ≤ N then mu a * Ch a b ^ 2 else 0) := by
    simp only [f9, bsum, ← mul_sum]
  rw [b1, b4, b5, b7, b9]
  linarith
end

end Bern
end Untwisting
