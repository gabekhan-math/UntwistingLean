import Mathlib
import UntwistingLean.Constants

/-!
# The plateau at a record time (`lem:record`)

At a record time with `m = M_t`, the interior estimate (`prop:arc` with `Λ = √m`) gives
`|∂_s κ| ≤ 42 m` on `γ_t`. If `κ(p) = √m`, then on the arc `|s - p| ≤ 1/(84√m)` the curvature is at
least `√m/2`, and the arc has total curvature at least `1/84`.
-/

open Set MeasureTheory Real intervalIntegral

namespace Untwisting

theorem record_plateau {κ κ' : ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hd : ∀ x, HasDerivAt κ (κ' x) x) (hgrad : ∀ x, |κ' x| ≤ 42 * m) (hp : κ p = √m) :
    (∀ x ∈ Icc (p - 1 / (84 * √m)) (p + 1 / (84 * √m)), √m / 2 ≤ κ x) ∧
    1 / 84 ≤ ∫ x in (p - 1 / (84 * √m))..(p + 1 / (84 * √m)), κ x := by
  set δ := 1 / (84 * √m)
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hδ : 0 < δ := by positivity
  have hsq : √m * √m = m := Real.mul_self_sqrt hm.le
  -- `κ` is `42m`-Lipschitz
  have hlip : ∀ x, |κ x - κ p| ≤ 42 * m * |x - p| := by
    intro x
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := κ) (C := 42 * m) (s := univ)
      (fun y _ => (hd y).differentiableAt)
      (fun y _ => by rw [(hd y).deriv, Real.norm_eq_abs]; exact hgrad y) convex_univ
      (mem_univ p) (mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hplat : ∀ x ∈ Icc (p - δ) (p + δ), √m / 2 ≤ κ x := by
    intro x hx
    have h1 : |x - p| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := hlip x
    rw [hp] at h2
    have h3 : 42 * m * |x - p| ≤ √m / 2 := by
      calc 42 * m * |x - p| ≤ 42 * m * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = √m / 2 := by simp only [δ]; field_simp; nlinarith [hsq]
    linarith [(abs_le.mp h2).1]
  refine ⟨hplat, ?_⟩
  have hcont : Continuous κ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  calc (1 : ℝ) / 84 = ∫ _x in (p - δ)..(p + δ), √m / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [δ]; field_simp; ring
    _ ≤ ∫ x in (p - δ)..(p + δ), κ x :=
        integral_mono_on (by linarith) intervalIntegrable_const (hcont.intervalIntegrable _ _) hplat

end Untwisting
