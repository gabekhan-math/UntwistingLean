import Mathlib

/-!
# The entropy identity (`lem:entropy`), pointwise

In a material coordinate `x`, with arclength density `ν > 0` (`ds = ν dx`), write
`κ_s, κ_ss, τ_s, τ_ss` for the arclength derivatives, so `κ_x = ν κ_s`, `(κ_s)_x = ν κ_ss`, etc.
The flow gives (F1) `ν_t = -κ² ν` and (F2)
`κ_t = κ_ss + κ³ - κτ²`, `τ_t = τ_ss + 2Aτ_s + 𝒱τ`, `A = κ_s/κ`, `𝒱 = 2κ² + 2A_s`,
with `A_s = κ_ss/κ - (κ_s/κ)²`.

With `ℓ = log u = log τ - 2 log κ`, the time derivative of the entropy density `κ ℓ ν` is
`∂_t(κ ℓ ν) = (κ B² + κτ² (2 - ℓ)) ν + ∂_x G`, where `B = τ_s/τ` and `G = κ_s ℓ + κ τ_s/τ`.

The flux `G` integrates to zero over a period, so `E' = ∫ κB² ds + ∫ κτ²(2 - log u) ds`.
-/

open Real

namespace Untwisting

/-- The algebraic core: with `κ, τ, ν > 0` and (F1)–(F2) substituted, the time derivative of
`κ ℓ ν` minus `(κB² + κτ²(2 - ℓ)) ν` is the `x`-derivative of the flux `G`. -/
lemma entropy_density_identity {κ τ ν κs κss τs τss ℓ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    -- the time derivative of `κ ℓ ν`
    let κt := κss + κ ^ 3 - κ * τ ^ 2
    let τt := τss + 2 * (κs / κ) * τs + (2 * κ ^ 2 + 2 * (κss / κ - (κs / κ) ^ 2)) * τ
    let νt := -κ ^ 2 * ν
    let ℓt := τt / τ - 2 * (κt / κ)
    -- the `x`-derivative of `G = κ_s ℓ + κ τ_s / τ`, with `ℓ_x = ν (τ_s/τ - 2 κ_s/κ)`
    let Gx := ν * κss * ℓ + κs * (ν * (τs / τ - 2 * (κs / κ)))
      + ν * κs * (τs / τ) + κ * (ν * (τss / τ - τs ^ 2 / τ ^ 2))
    κt * ℓ * ν + κ * ℓt * ν + κ * ℓ * νt
      = (κ * (τs / τ) ^ 2 + κ * τ ^ 2 * (2 - ℓ)) * ν + Gx := by
  intro κt τt νt ℓt Gx
  simp only [κt, τt, νt, ℓt, Gx]
  field_simp
  ring

end Untwisting
