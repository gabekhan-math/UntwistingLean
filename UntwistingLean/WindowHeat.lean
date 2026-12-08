import Mathlib
import UntwistingLean.Window
import UntwistingLean.NoOpen

/-!
# The out-of-plane heat equation in a window (`lem:lin` (b), the forcing)

At real points of a normalised window, `Y = Im ψ` solves `Y_σ = Y_ξξ + 𝒩` with
`𝒩 = Im[(ν⁻² - 1) ψ_ξξ - ν⁻³ ν_ξ ψ_ξ + η(ψψ* + iϖ)ψ]` (the paper's forcing), by (W3).
-/

open Set Metric Filter Topology

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- The forcing `𝒩` of the out-of-plane equation. -/
noncomputable def forcing (p : ℂ × ℂ) : ℝ :=
  (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p
    + w.η * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p).im

lemma hasDerivAt_Y_x {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    HasDerivAt (fun y : ℝ => (w.ψ (y, t)).im) (pξ w.ψ (x, t)).im x :=
  hasDerivAt_im (hasDerivAt_real_ξ w.aψ hp)

lemma hasDerivAt_Yx_x {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    HasDerivAt (fun y : ℝ => (pξ w.ψ (y, t)).im) (pξ (pξ w.ψ) (x, t)).im x :=
  hasDerivAt_im (hasDerivAt_real_ξ (analyticOnNhd_pξ w.aψ) hp)

/-- `Y_σ = Y_ξξ + 𝒩` at real points. -/
lemma hasDerivAt_Y_t {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    HasDerivAt (fun r : ℝ => (w.ψ (x, r)).im)
      ((pξ (pξ w.ψ) (x, t)).im + w.forcing (x, t)) t := by
  refine (hasDerivAt_im (hasDerivAt_real_σ w.aψ hp)).congr_deriv ?_
  rw [w.W3ψ _ hp, forcing, ← Complex.add_im]
  congr 1
  ring

/-- `ζ = Im(ψ̄ ψ_ξ) > 0` at real points (W4), the hypothesis `ζ(0) ≥ 0` of `gap_at_min`. -/
lemma zeta_pos {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    0 < (star (w.ψ (x, t)) * pξ w.ψ (x, t)).im := (w.W4 x t hp).2

/-- Continuity of an analytic function along the real points. -/
lemma continuousOn_real {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T)) :
    ContinuousOn (fun q : ℝ × ℝ => F ((q.1 : ℂ), (q.2 : ℂ)))
      {q : ℝ × ℝ | ((q.1 : ℂ), (q.2 : ℂ)) ∈ Upoly w.T} := by
  have hc : Continuous fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  exact hF.continuousOn.comp hc.continuousOn (fun q hq => hq)

end NormWindow

end Untwisting
