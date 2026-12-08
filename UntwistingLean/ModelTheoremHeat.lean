import Mathlib
import UntwistingLean.ModelTheorem
import UntwistingLean.FutureGap

/-!
# `thm:model` (b) for the heat flow

The linear model `ψ = s + iY` with `Y(·, h) = G_h * Y₀`, so the gap at time `h` is
`g(h) = -∫ G_h Y₀`. With the normal form `Y₀(0) = -d`, `Y₀'(0) = 0`, `|Y₀''| ≤ 1` on `|s| ≤ 1/2`, and
twistedness `ζ = s Y₀' - Y₀ > 0`: if the gap does not more than double by time `d^{1/2}` and is
still nonnegative at time `e² d^{1/2}`, then the Dirichlet integral over `|s| ≤ e d^{1/4}` is at least
`6 log(1/d) - 42`. No deficit without a fast opening.

The remaining hypotheses are integrability and decay conditions, which hold for profiles of
polynomial growth.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

theorem model_theorem_heat {d : ℝ} {Y Y' Y'' τ τ' : ℝ → ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hYg : ∀ s, HasDerivAt Y (Y' s) s)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0)
    (hζ : ∀ s, 0 < s * Y' s - Y s)
    (hτ : ∀ s, τ s = (s * Y' s - Y s) / (√(s ^ 2 + Y s ^ 2)) ^ 2) (hτc : Continuous τ)
    (hτpos : ∀ s, 0 < τ s) (hτd : ∀ s, HasDerivAt τ (τ' s) s) (hτ'c : Continuous τ')
    -- integrability and decay, at the two times `h' = d^{1/2}` and `e² d^{1/2}`
    (hGY : ∀ h' ∈ ({d ^ (1 / 2 : ℝ), exp 2 * d ^ (1 / 2 : ℝ)} : Set ℝ),
      Integrable (fun s => heatKernel h' s * Y s))
    (hWΦ : ∀ h' ∈ ({d ^ (1 / 2 : ℝ), exp 2 * d ^ (1 / 2 : ℝ)} : Set ℝ),
      Integrable (fun s => ((s * Y' s - Y s + ((-s) * Y' (-s) - Y (-s))) / 2 - d) / s ^ 2 * Phi h' s))
    (hinf : ∀ h' ∈ ({d ^ (1 / 2 : ℝ), exp 2 * d ^ (1 / 2 : ℝ)} : Set ℝ),
      Tendsto (fun s => Phi h' s * (((Y s + Y (-s)) / 2 + d) / s)) atTop (𝓝 0))
    (hint₁ : Integrable (fun s => (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * d ^ (1 / 2 : ℝ))) * s ^ 2)))
    (hint₂ : Integrable (fun s => (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * (exp 2 * d ^ (1 / 2 : ℝ)))) * s ^ 2)))
    -- no fast opening, and no inflection
    (hopen : -∫ s, heatKernel (d ^ (1 / 2 : ℝ)) s * Y s ≤ 2 * d)
    (hclose : 0 ≤ -∫ s, heatKernel (exp 2 * d ^ (1 / 2 : ℝ)) s * Y s) :
    6 * log (1 / d) - 42 ≤ ∫ x in (-(exp 1 * d ^ (1 / 4 : ℝ)))..(exp 1 * d ^ (1 / 4 : ℝ)),
      √(x ^ 2 + Y x ^ 2) * (τ' x / τ x) ^ 2 := by
  have hh₁ : 0 < d ^ (1 / 2 : ℝ) := rpow_pos_of_pos hd _
  have hh₂ : 0 < exp 2 * d ^ (1 / 2 : ℝ) := by positivity
  have m₁ : d ^ (1 / 2 : ℝ) ∈ ({d ^ (1 / 2 : ℝ), exp 2 * d ^ (1 / 2 : ℝ)} : Set ℝ) := by simp
  have m₂ : exp 2 * d ^ (1 / 2 : ℝ) ∈ ({d ^ (1 / 2 : ℝ), exp 2 * d ^ (1 / 2 : ℝ)} : Set ℝ) := by simp
  exact model_theorem_b' (g := fun h' => -∫ s, heatKernel h' s * Y s) hd hd1
    (fun x _ => hYg x) hY' hY'' hY0 hY'0
    (continuous_iff_continuousAt.mpr fun x => (hYg x).continuousAt) hζ hτ hτc hτpos hτd hτ'c
    (futuregap hh₁ hYg hY0 hY'0 (hGY _ m₁) (hWΦ _ m₁) (hinf _ m₁))
    (futuregap hh₂ hYg hY0 hY'0 (hGY _ m₂) (hWΦ _ m₂) (hinf _ m₂))
    hint₁ hint₂ hopen hclose

end Untwisting
