import Mathlib
import UntwistingLean.ModelTheoremHeat
import UntwistingLean.CoreII
import UntwistingLean.CoreDissipation
import UntwistingLean.SmallD

/-!
# The model theorem (`thm:model`)

The linear model `ψ = s + iY` with `Y(·, h) = G_h * Y₀`, gap `g(h) = -∫ G_h Y₀`, normal form
`Y₀(0) = -d`, `Y₀'(0) = 0`, `|Y₀''| ≤ 1` on `|s| ≤ 1/2`, gap `d ≤ 10⁻⁵`, twisted (`ζ = s Y₀' - Y₀ > 0`),
and a threshold `θ ≤ 1/2` with `θ² log(1/d) ≤ 1`.

(a) Static bounds: `II_loc ≤ 6 log(1/d) + 3`, and the doubled core dissipates at least `3/2`
    (`core_II`, `core_dissipation`).
(b) If the gap does not more than double by time `d^{1/2}` and is nonnegative at time
    `e² d^{1/2}`, then `𝒟_loc ≥ 6 log(1/d) - 42` (`model_theorem_heat`).

Hence `𝒟_loc - II_loc ≥ -45`: there is no deficit without a fast opening. Here `II_loc` is
taken over `|s| < θ`, which contains the super-flat part `I^θ`, so the bound holds a fortiori for
the paper's `II_loc`.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

theorem model_theorem {d θ : ℝ} {Y Y' Y'' τ τ' : ℝ → ℝ} (hd : 0 < d) (hd5 : d ≤ 1 / 100000)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hθL : θ ^ 2 * log (1 / d) ≤ 1)
    (hYg : ∀ s, HasDerivAt Y (Y' s) s)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0)
    (hζ : ∀ s, 0 < s * Y' s - Y s)
    (hτ : ∀ s, τ s = (s * Y' s - Y s) / (√(s ^ 2 + Y s ^ 2)) ^ 2) (hτc : Continuous τ)
    (hτpos : ∀ s, 0 < τ s) (hτd : ∀ s, HasDerivAt τ (τ' s) s) (hτ'c : Continuous τ')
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
    (hopen : -∫ s, heatKernel (d ^ (1 / 2 : ℝ)) s * Y s ≤ 2 * d)
    (hclose : 0 ≤ -∫ s, heatKernel (exp 2 * d ^ (1 / 2 : ℝ)) s * Y s) :
    -- (a) the static bounds
    (∫ s in (-θ)..θ, IIden s (Y s) (s * Y' s - Y s) ≤ 6 * log (1 / d) + 3) ∧
    (3 / 2 ≤ ∫ s in (-(2 * d))..(2 * d),
      √(s ^ 2 + Y s ^ 2) * ((s * Y' s - Y s) / √(s ^ 2 + Y s ^ 2) ^ 2) ^ 2) ∧
    -- (b) no deficit without a fast opening
    (-45 ≤ (∫ x in (-(exp 1 * d ^ (1 / 4 : ℝ)))..(exp 1 * d ^ (1 / 4 : ℝ)),
        √(x ^ 2 + Y x ^ 2) * (τ' x / τ x) ^ 2)
      - ∫ s in (-θ)..θ, IIden s (Y s) (s * Y' s - Y s)) := by
  obtain ⟨hL, hL3⟩ := small_d_bounds hd hd5
  have hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x := fun x _ => hYg x
  have hII := core_II (θ := θ) hd hL hL3 hθ0 hθ hθL hY hY' hY'' hY0 hY'0 (fun x _ => hζ x)
  have hcore := core_dissipation hd (by linarith) hY hY' hY'' hY0 hY'0
  have hD := model_theorem_heat hd (by linarith) hYg hY' hY'' hY0 hY'0 hζ hτ hτc hτpos hτd hτ'c
    hGY hWΦ hinf hint₁ hint₂ hopen hclose
  exact ⟨hII, hcore, by linarith⟩

end Untwisting
