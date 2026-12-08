import Mathlib

/-!
# The static half of "eight against six"

`lem:CS` (Cauchy–Schwarz on an interval) and `lem:oneflank` (one flank) of
`untwisting-v5.tex`. Arclength is the real variable `s`; `κ` and `τ` are functions of `s`
at a fixed time, and `τ'` is the derivative of `τ`, so `τ'/τ = ∂ₛ log τ`.
-/

open MeasureTheory intervalIntegral Set

namespace Untwisting

/-- `lem:CS`, stated for a general function `f` with derivative `f'`:
`(f a - f b)² ≤ (∫ κ f'²) (∫ 1/κ)` on `[a,b]`, for `κ > 0`. -/
theorem cauchySchwarz_interval {a b : ℝ} (hab : a ≤ b) {κ f f' : ℝ → ℝ}
    (hκc : ContinuousOn κ (Icc a b)) (hκ : ∀ x ∈ Icc a b, 0 < κ x)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'c : ContinuousOn f' (Icc a b)) :
    (f a - f b) ^ 2 ≤ (∫ x in a..b, κ x * f' x ^ 2) * (∫ x in a..b, 1 / κ x) := by
  have hU : uIcc a b = Icc a b := uIcc_of_le hab
  have hκne : ∀ x ∈ Icc a b, κ x ≠ 0 := fun x hx => (hκ x hx).ne'
  have i1 : IntervalIntegrable (fun x => κ x * f' x ^ 2) volume a b :=
    (hκc.mul (hf'c.pow 2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable f' volume a b := hf'c.intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun x => 1 / κ x) volume a b :=
    (continuousOn_const.div hκc hκne).intervalIntegrable_of_Icc hab
  set A := ∫ x in a..b, κ x * f' x ^ 2
  set C := ∫ x in a..b, 1 / κ x
  have hB : ∫ x in a..b, f' x = f b - f a :=
    integral_eq_sub_of_hasDerivAt_of_le hab hfc hfd i2
  -- the quadratic `C λ² + 2Bλ + A` is nonnegative
  have key : ∀ l : ℝ, 0 ≤ C * (l * l) + 2 * (f b - f a) * l + A := by
    intro l
    have heq : EqOn (fun x => (κ x * f' x + l) ^ 2 / κ x)
        (fun x => κ x * f' x ^ 2 + (2 * l) * f' x + (l * l) * (1 / κ x)) (uIcc a b) := by
      intro x hx
      rw [hU] at hx
      have := hκne x hx
      field_simp
      ring
    have hint : ∫ x in a..b, (κ x * f' x + l) ^ 2 / κ x
        = A + (2 * l) * (f b - f a) + (l * l) * C := by
      rw [integral_congr heq, integral_add (i1.add (i2.const_mul _)) (i3.const_mul _),
        integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hB]
    have hnn : 0 ≤ ∫ x in a..b, (κ x * f' x + l) ^ 2 / κ x :=
      integral_nonneg hab (fun x hx => by
        have := hκ x hx
        positivity)
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- `lem:oneflank`. On a flank `[y₁, y₂]` with `Ξ = log(y₂/y₁)`, if `∫ 1/κ ≤ (1+δ)Ξ/b` and
`τ(y₁)/τ(y₂) ≥ A⁻¹ (y₂/y₁)²`, then `∫ κ (∂ₛ log τ)² ≥ b/(1+δ) · (4Ξ - 4 log A)`. -/
theorem oneflank {y₁ y₂ b δ A : ℝ} (hy₁ : 0 < y₁) (hy : y₁ < y₂) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hA : 1 ≤ A) (hΞA : Real.log A ≤ 2 * Real.log (y₂ / y₁))
    {κ τ τ' : ℝ → ℝ}
    (hκc : ContinuousOn κ (Icc y₁ y₂)) (hκ : ∀ x ∈ Icc y₁ y₂, 0 < κ x)
    (hτc : ContinuousOn τ (Icc y₁ y₂)) (hτ : ∀ x ∈ Icc y₁ y₂, 0 < τ x)
    (hτd : ∀ x ∈ Ioo y₁ y₂, HasDerivAt τ (τ' x) x) (hτ'c : ContinuousOn τ' (Icc y₁ y₂))
    (hlen : ∫ x in y₁..y₂, 1 / κ x ≤ (1 + δ) * Real.log (y₂ / y₁) / b)
    (hratio : A⁻¹ * (y₂ / y₁) ^ 2 ≤ τ y₁ / τ y₂) :
    b / (1 + δ) * (4 * Real.log (y₂ / y₁) - 4 * Real.log A)
      ≤ ∫ x in y₁..y₂, κ x * (τ' x / τ x) ^ 2 := by
  set Ξ := Real.log (y₂ / y₁) with hΞdef
  set R := Real.log A
  have hab : y₁ ≤ y₂ := hy.le
  have hΞ : 0 < Ξ := Real.log_pos (by rw [lt_div_iff₀ hy₁]; linarith)
  have hτne : ∀ x ∈ Icc y₁ y₂, τ x ≠ 0 := fun x hx => (hτ x hx).ne'
  -- Cauchy–Schwarz applied to `f = log τ`, `f' = τ'/τ`
  have hCS := cauchySchwarz_interval hab hκc hκ
    (f := fun x => Real.log (τ x)) (f' := fun x => τ' x / τ x)
    (hτc.log hτne)
    (fun x hx => (hτd x hx).log (hτne x (Ioo_subset_Icc_self hx)))
    (hτ'c.div hτc hτne)
  -- hCS is already in the right form
  set I := ∫ x in y₁..y₂, κ x * (τ' x / τ x) ^ 2
  have hI : 0 ≤ I := integral_nonneg hab (fun x hx => by
    have := hκ x hx
    positivity)
  -- the drop of `log τ` across the flank is at least `2Ξ - R ≥ 0`
  have h1 : y₁ ∈ Icc y₁ y₂ := ⟨le_rfl, hab⟩
  have h2 : y₂ ∈ Icc y₁ y₂ := ⟨hab, le_rfl⟩
  have hdrop : 2 * Ξ - R ≤ Real.log (τ y₁) - Real.log (τ y₂) := by
    have hA0 : 0 < A := by linarith
    have hq : 0 < y₂ / y₁ := div_pos (by linarith) hy₁
    have hpos : 0 < A⁻¹ * (y₂ / y₁) ^ 2 := by positivity
    have := Real.log_le_log hpos hratio
    rw [Real.log_div (hτne _ h1) (hτne _ h2),
      Real.log_mul (inv_pos.mpr hA0).ne' (pow_pos hq 2).ne',
      Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  have hdrop0 : 0 ≤ 2 * Ξ - R := by linarith
  have hsq : (2 * Ξ - R) ^ 2 ≤ (Real.log (τ y₁) - Real.log (τ y₂)) ^ 2 :=
    pow_le_pow_left₀ hdrop0 hdrop 2
  have hIC : I * (∫ x in y₁..y₂, 1 / κ x) ≤ I * ((1 + δ) * Ξ / b) :=
    mul_le_mul_of_nonneg_left hlen hI
  -- `(2Ξ - R)² ≥ Ξ (4Ξ - 4R)`
  have hkey : Ξ * (4 * Ξ - 4 * R) ≤ I * ((1 + δ) * Ξ / b) := by
    nlinarith [sq_nonneg R]
  have h1δ : 0 < 1 + δ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1δ]
  have : Ξ * (b * (4 * Ξ - 4 * R)) ≤ Ξ * (I * (1 + δ)) := by
    have := mul_le_mul_of_nonneg_left hkey hb.le
    field_simp at this ⊢
    nlinarith
  exact le_of_mul_le_mul_left this hΞ

end Untwisting
