import Mathlib
import UntwistingLean.ParabolicHolder

/-!
# The one outside input of `thm:AN`: Krylov's Schauder theorem for the scalar Cauchy problem

This is the statement used in the first paragraph of the proof of `lem:linear` (Appendix A):
for a real coefficient `a(y, t) ≥ a₀ > 0` on `ℝ × I` with `‖a‖_{E₀(I)} ≤ A₀`, where
`I = [t₀, t₀ + δ]` with `0 < δ ≤ 1` and `α = 1/2`, the map
`h ↦ (h_t - a h_yy, h(·, t₀))` is an isomorphism `E₁(I) → E₀(I) × C^{2+α}(ℝ)`, and its inverse is
bounded by a constant `C_K` depending only on `(α, a₀, A₀)`.

Source: N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS GSM 12
(1996), Thm 9.2.3 (existence and uniqueness in `C^{1+δ/2,2+δ}` for the Cauchy problem on
`(0, T) × ℝ^d`, data `g ∈ C^{2+δ}`, no compatibility condition, constant independent of `T`),
with the a priori estimate Thm 9.2.2; here `d = 1` and `δ = α = 1/2`. Krylov's theorem asks for a
zeroth-order coefficient `c ≤ -λ < 0`; the paper removes it by `h = e^{t - t₀} w`, which changes
the norms on `|I| ≤ 1` by a universal factor. Krylov's norms are the ones of
`ParabolicHolder.lean` (`[u]_{δ/2,δ}` with the gauge `|t - s|^{δ/2} + |x - y|^δ`), and his
uniqueness class `C^{1+δ/2,2+δ}` is `E₁(I)` (`IsE1`). Krylov's coefficient is defined for all
`t ∈ (0, T)`; extend `a` beyond the end of `I` by its value there (this preserves `‖a‖_{E₀}`).

`KrylovSchauder` is a `Prop`; theorems that use it take it as a hypothesis. It is the only
statement about parabolic PDE that the formalisation of `thm:AN` assumes.
-/

open Set

namespace Untwisting
namespace Parabolic

/-- **Krylov's Schauder theorem** ([Kr, Thm 9.2.3], `d = 1`, `α = 1/2`), in the form used in the
proof of `lem:linear`: for every `a₀ > 0` and `A₀` there is `C_K` such that, on every interval
`I = [t₀, t₀ + δ]` with `0 < δ ≤ 1`, for every real `a ∈ E₀(I)` with `a ≥ a₀` and
`‖a‖_{E₀(I)} ≤ A₀`, every `f ∈ E₀(I)` and every `g ∈ C^{2+α}(ℝ)`:
* there is `h ∈ E₁(I)` with `h_t - a h_yy = f` on `ℝ × I`, `h(·, t₀) = g`, and
  `‖h‖_{E₁(I)} ≤ C_K (‖f‖_{E₀(I)} + ‖g‖_{X₁})`;
* any two such solutions in `E₁(I)` agree on `ℝ × I`. -/
def KrylovSchauder : Prop :=
  ∀ a₀ A₀ : ℝ, 0 < a₀ → ∃ CK : ℝ, 0 < CK ∧
    ∀ t₀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ a : ℝ × ℝ → ℝ, IsE0 t₀ (t₀ + δ) a → e0Norm t₀ (t₀ + δ) a ≤ A₀ →
      (∀ p ∈ strip t₀ (t₀ + δ), a₀ ≤ a p) →
    ∀ f : ℝ × ℝ → ℝ, IsE0 t₀ (t₀ + δ) f →
    ∀ g g' g'' : ℝ → ℝ, IsX1 g g' g'' →
      (∃ h hy hyy ht : ℝ × ℝ → ℝ, IsE1 t₀ (t₀ + δ) h hy hyy ht ∧
        (∀ p ∈ strip t₀ (t₀ + δ), ht p - a p * hyy p = f p) ∧
        (∀ y, h (y, t₀) = g y) ∧
        e1Norm t₀ (t₀ + δ) h hy hyy ht ≤ CK * (e0Norm t₀ (t₀ + δ) f + x1Norm g g' g'')) ∧
      (∀ h hy hyy ht h' hy' hyy' ht' : ℝ × ℝ → ℝ,
        IsE1 t₀ (t₀ + δ) h hy hyy ht → IsE1 t₀ (t₀ + δ) h' hy' hyy' ht' →
        (∀ p ∈ strip t₀ (t₀ + δ), ht p - a p * hyy p = f p) →
        (∀ p ∈ strip t₀ (t₀ + δ), ht' p - a p * hyy' p = f p) →
        (∀ y, h (y, t₀) = g y) → (∀ y, h' (y, t₀) = g y) →
        ∀ p ∈ strip t₀ (t₀ + δ), h p = h' p)

end Parabolic
end Untwisting
