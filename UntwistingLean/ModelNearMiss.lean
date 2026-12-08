import Mathlib

/-!
# The model near-miss `ψ = s - i d`

`prop:model` of `untwisting-v5.tex`: curvature, torsion and the exact Dirichlet integral
`𝒟₁ = 8 (arsinh x₁ - x₁ / √(1 + x₁²))`, `x₁ = ℓ/d`, for the model near-miss `ψ = s - i d`.
-/

open Real intervalIntegral Set

namespace Untwisting

/-- The model complex curvature `ψ(s) = s - i d`. -/
noncomputable def modelPsi (d s : ℝ) : ℂ := (s : ℂ) - (d : ℂ) * Complex.I

/-- `κ = |ψ| = √(s² + d²)`. -/
theorem model_kappa (d s : ℝ) : ‖modelPsi d s‖ = Real.sqrt (s ^ 2 + d ^ 2) := by
  rw [modelPsi, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- `τ = Im(ψ̄ ψₛ)/|ψ|² = d/(s² + d²)`, using `ψₛ = 1`. -/
theorem model_tau (d s : ℝ) :
    ((starRingEnd ℂ) (modelPsi d s) * 1).im / Complex.normSq (modelPsi d s)
      = d / (s ^ 2 + d ^ 2) := by
  simp [modelPsi, Complex.normSq_apply]
  ring_nf

/-- `prop:model`: the Dirichlet integral of the model near-miss over `|s| ≤ ℓ`, with
`κ = √(s²+d²)` and `∂ₛ log τ = -2s/(s²+d²)`. -/
theorem model_dirichlet (d ℓ : ℝ) (hd : 0 < d) :
    ∫ x in (-ℓ)..ℓ, Real.sqrt (x ^ 2 + d ^ 2) * (-2 * x / (x ^ 2 + d ^ 2)) ^ 2
      = 8 * (arsinh (ℓ / d) - (ℓ / d) / Real.sqrt (1 + (ℓ / d) ^ 2)) := by
  set S : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + d ^ 2) with hSdef
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + d ^ 2 := fun x => by positivity
  have hS : ∀ x, 0 < S x := fun x => Real.sqrt_pos.mpr (hpos x)
  have hS2 : ∀ x, S x ^ 2 = x ^ 2 + d ^ 2 := fun x => Real.sq_sqrt (hpos x).le
  -- `√(1 + (x/d)²) = S x / d`
  have hscale : ∀ x, Real.sqrt (1 + (x / d) ^ 2) = S x / d := by
    intro x
    rw [show 1 + (x / d) ^ 2 = (x ^ 2 + d ^ 2) / d ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg d), Real.sqrt_sq hd.le]
  -- the antiderivative `F x = 4 (arsinh (x/d) - x / S x)`
  set F : ℝ → ℝ := fun x => 4 * (arsinh (x / d) - x / S x)
  have hF : ∀ x, HasDerivAt F (Real.sqrt (x ^ 2 + d ^ 2) * (-2 * x / (x ^ 2 + d ^ 2)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun y => y / d) (1 / d) x := (hasDerivAt_id x).div_const d
    have h2 := h1.arsinh
    have h3 : HasDerivAt (fun y => y ^ 2 + d ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (d ^ 2)
    have h4 : HasDerivAt S (2 * x / (2 * S x)) x := h3.sqrt (hpos x).ne'
    have h5 := (hasDerivAt_id x).div h4 (hS x).ne'
    have h6 : HasDerivAt F _ x := (h2.sub h5).const_mul 4
    convert h6 using 1
    rw [hscale]
    simp only [id, smul_eq_mul]
    have hSx := hS x
    have hdne := hd.ne'
    rw [show Real.sqrt (x ^ 2 + d ^ 2) = S x from rfl, ← hS2 x]
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun x => Real.sqrt (x ^ 2 + d ^ 2) * (-2 * x / (x ^ 2 + d ^ 2)) ^ 2) MeasureTheory.volume
      (-ℓ) ℓ := by
    apply Continuous.intervalIntegrable
    have : Continuous fun x : ℝ => x ^ 2 + d ^ 2 := by fun_prop
    exact (this.sqrt).mul (((continuous_const.mul continuous_id).div this
      (fun x => (hpos x).ne')).pow 2)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint]
  have hodd : F (-ℓ) = - F ℓ := by
    simp only [F, S, neg_div, arsinh_neg, neg_sq]
    ring
  rw [hodd]
  simp only [F]
  rw [hscale ℓ]
  have hSl := hS ℓ
  field_simp
  ring

end Untwisting
