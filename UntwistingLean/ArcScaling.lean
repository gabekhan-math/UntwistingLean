import Mathlib
import UntwistingLean.WindowFlank

/-!
# Scaling of the local integrands

For `Ψ(y) = λ c ψ(λy)`, `Ψ₁(y) = λ² c ψ₁(λy)`, `Ψ₂(y) = λ³ c ψ₂(λy)` (`|c| = 1`, `0 < λ ≤ 1`):
`κ_Ψ = λκ`, `ζ_Ψ = λ³ζ`, `τ_Ψ = λτ`, `τ'_Ψ = λ²τ'`, so the Dirichlet integrand `κ(τ'/τ)²` scales by
`λ³` (`dir_scale`), and the weighted-dissipation integrand `ζ²/κ³ (log(ζ/κ⁴) - 2)⁺` is at least `λ³`
times the original (`ii_scale`): the weight `u = ζ/κ⁴` becomes `u/λ`, a shift of `log(1/λ) ≥ 0`.
Integrating `dy` gives the factor `λ²` (`integral_scale`).
-/

open Real Set

namespace Untwisting

section
variable {lam : ℝ} {c : ℂ} {ψ ψ1 ψ2 : ℝ → ℂ}

/-- The rescaled triple. -/
noncomputable def scl (lam : ℝ) (k : ℕ) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((lam ^ k : ℝ) : ℂ) * c * f (lam * y)

lemma star_scl (hc : ‖c‖ = 1) (j k : ℕ) (f g : ℝ → ℂ) (y : ℝ) :
    star (scl lam j c f y) * scl lam k c g y = ((lam ^ (j + k) : ℝ) : ℂ) * (star (f (lam * y)) * g (lam * y)) := by
  have hcc : starRingEnd ℂ c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  simp only [scl, Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [pow_add]; push_cast
  calc (lam : ℂ) ^ j * starRingEnd ℂ c * starRingEnd ℂ (f (lam * y)) * ((lam : ℂ) ^ k * c * g (lam * y))
      = (lam : ℂ) ^ j * (lam : ℂ) ^ k * (starRingEnd ℂ c * c) * (starRingEnd ℂ (f (lam * y)) * g (lam * y)) := by
        ring
    _ = _ := by rw [hcc, mul_one]

lemma norm_scl (hc : ‖c‖ = 1) (hlam : 0 < lam) (k : ℕ) (f : ℝ → ℂ) (y : ℝ) :
    ‖scl lam k c f y‖ = lam ^ k * ‖f (lam * y)‖ := by
  simp only [scl, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, mul_one,
    abs_of_pos (pow_pos hlam k)]

lemma tauW_scl (hc : ‖c‖ = 1) (hlam : 0 < lam) (y : ℝ) :
    tauW (scl lam 1 c ψ) (scl lam 2 c ψ1) y = lam * tauW ψ ψ1 (lam * y) := by
  unfold tauW
  rw [star_scl hc, norm_scl hc hlam, Complex.im_ofReal_mul]
  rcases eq_or_ne ‖ψ (lam * y)‖ 0 with h | h
  · rw [h]; simp
  · field_simp

lemma tauW'_scl (hc : ‖c‖ = 1) (hlam : 0 < lam) (y : ℝ) :
    tauW' (scl lam 1 c ψ) (scl lam 2 c ψ1) (scl lam 3 c ψ2) y
      = lam ^ 2 * tauW' ψ ψ1 ψ2 (lam * y) := by
  unfold tauW'
  rw [star_scl hc, star_scl hc, norm_scl hc hlam, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.re_ofReal_mul]
  rcases eq_or_ne ‖ψ (lam * y)‖ 0 with h | h
  · rw [h]; simp
  · field_simp; ring

/-- The Dirichlet integrand scales by `λ³`. -/
lemma dir_scale (hc : ‖c‖ = 1) (hlam : 0 < lam) (y : ℝ) :
    ‖scl lam 1 c ψ y‖ * (tauW' (scl lam 1 c ψ) (scl lam 2 c ψ1) (scl lam 3 c ψ2) y
        / tauW (scl lam 1 c ψ) (scl lam 2 c ψ1) y) ^ 2
      = lam ^ 3 * (‖ψ (lam * y)‖ * (tauW' ψ ψ1 ψ2 (lam * y) / tauW ψ ψ1 (lam * y)) ^ 2) := by
  rw [norm_scl hc hlam, tauW_scl hc hlam, tauW'_scl hc hlam]
  rcases eq_or_ne (tauW ψ ψ1 (lam * y)) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- The weighted-dissipation integrand. -/
noncomputable def iiInt (ψ ψ1 : ℝ → ℂ) (y : ℝ) : ℝ :=
  (star (ψ y) * ψ1 y).im ^ 2 / ‖ψ y‖ ^ 3 * max (log ((star (ψ y) * ψ1 y).im / ‖ψ y‖ ^ 4) - 2) 0

/-- The weighted-dissipation integrand is at least `λ³` times the original (weight shift
`log(1/λ) ≥ 0`), at a twisted point. -/
lemma ii_scale (hc : ‖c‖ = 1) (hlam : 0 < lam) (hlam1 : lam ≤ 1) {y : ℝ}
    (hζ : 0 < (star (ψ (lam * y)) * ψ1 (lam * y)).im) (hκ : 0 < ‖ψ (lam * y)‖) :
    lam ^ 3 * iiInt ψ ψ1 (lam * y) ≤ iiInt (scl lam 1 c ψ) (scl lam 2 c ψ1) y := by
  unfold iiInt
  rw [star_scl hc, norm_scl hc hlam, Complex.im_ofReal_mul]
  set ζ := (star (ψ (lam * y)) * ψ1 (lam * y)).im
  set κ := ‖ψ (lam * y)‖
  have e1 : (lam ^ (1 + 2) * ζ) ^ 2 / (lam ^ 1 * κ) ^ 3 = lam ^ 3 * (ζ ^ 2 / κ ^ 3) := by
    field_simp; ring
  have e2 : lam ^ (1 + 2) * ζ / (lam ^ 1 * κ) ^ 4 = ζ / κ ^ 4 * lam⁻¹ := by
    field_simp
  rw [e1, e2, Real.log_mul (by positivity) (by positivity)]
  have hl : 0 ≤ log lam⁻¹ := by rw [Real.log_inv]; linarith [Real.log_nonpos hlam.le hlam1]
  have hm : max (log (ζ / κ ^ 4) - 2) 0 ≤ max (log (ζ / κ ^ 4) + log lam⁻¹ - 2) 0 :=
    max_le_max (by linarith) le_rfl
  have : 0 ≤ lam ^ 3 * (ζ ^ 2 / κ ^ 3) := by positivity
  calc lam ^ 3 * (ζ ^ 2 / κ ^ 3 * max (log (ζ / κ ^ 4) - 2) 0)
      = lam ^ 3 * (ζ ^ 2 / κ ^ 3) * max (log (ζ / κ ^ 4) - 2) 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm this

end

/-- `∫_a^b λ³ f(λy) dy = λ² ∫_{λa}^{λb} f`. -/
lemma integral_scale {lam a b : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    ∫ y in a..b, lam ^ 3 * f (lam * y) = lam ^ 2 * ∫ s in (lam * a)..(lam * b), f s := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hlam.ne',
    smul_eq_mul]
  field_simp

end Untwisting
