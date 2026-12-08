import Mathlib
import UntwistingLean.WindowFlank

/-!
# Both flanks of the Dirichlet bound (`lem:static` (ii); Window Theorem (b))

The mirror image `φ(t) = -conj ψ(-t)` keeps the normal form `φ(0) = -id`, `φ'(0) = b` and
reflects `κ`, `ζ`, `τ` (`τ'` changes sign). So `flank_window` applied to `φ` gives the left flank
`[-y'', -d/b]`, and the two flanks together give
`∫_{flanks} κ (τ'/τ)² ≥ 2 b (4Ξ - 4 log 83)/(1 + δ) ≥ 8bΞ - 8b log 83 - b/4`
when `δ Ξ ≤ 1/32` (`8 log 83 ≈ 35.35`, so this is the paper's `8bΞ - 36b`).
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

set_option maxHeartbeats 4000000 in
/-- `lem:static` (ii): both flanks. -/
theorem flanks_window {ψ ψ' ψ'' : ℝ → ℂ} {A b d y'' : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hy : d / b < y'') (hyℓ : y'' ≤ b / (4 * A)) (hδ : A * y'' / b ≤ 1 / 1000)
    (hε : A * d / b ^ 2 ≤ 1 / 1000)
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (h2c : ContinuousOn ψ'' (Icc (-(b / (4 * A))) (b / (4 * A))))
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ))
    (hζ : ∀ y, d / b ≤ |y| → |y| ≤ y'' → 0 < (star (ψ y) * ψ' y).im)
    (hout : (star (ψ y'') * ψ' y'').im ≤ 41 * b * d)
    (hout' : (star (ψ (-y'')) * ψ' (-y'')).im ≤ 41 * b * d)
    (hΞ : log 83 ≤ 2 * log (y'' / (d / b))) (hδΞ : A * y'' / b * log (y'' / (d / b)) ≤ 1 / 32) :
    8 * b * log (y'' / (d / b)) - 8 * b * log 83 - b / 4
      ≤ (∫ x in (d / b)..y'', ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2)
        + ∫ x in (-y'')..(-(d / b)), ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2 := by
  set ℓ := b / (4 * A)
  set Ξ := log (y'' / (d / b))
  set δ := A * y'' / b
  have hy₁ : 0 < d / b := by positivity
  have hy''0 : 0 < y'' := hy₁.trans hy
  -- the right flank
  have hR := flank_window hA hb hd hy hyℓ hδ hε h1 h2 hB h2c hψ0 hψ'0
    (fun y hy' => hζ y (by rw [abs_of_pos (hy₁.trans_le hy'.1)]; exact hy'.1)
      (by rw [abs_of_pos (hy₁.trans_le hy'.1)]; exact hy'.2)) hout hΞ
  -- the mirror image
  have hmem : ∀ t ∈ Icc (-ℓ) ℓ, -t ∈ Icc (-ℓ) ℓ := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set φ : ℝ → ℂ := fun t => -star (ψ (-t))
  set φ' : ℝ → ℂ := fun t => star (ψ' (-t))
  set φ'' : ℝ → ℂ := fun t => -star (ψ'' (-t))
  have k1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt φ (φ' t) t := fun t ht => by
    have := (((h1 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).star).neg
    refine this.congr_deriv ?_
    simp [φ']
  have k2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt φ' (φ'' t) t := fun t ht => by
    have := ((h2 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).star
    refine this.congr_deriv ?_
    simp [φ'']
  have k3 : ∀ t ∈ Icc (-ℓ) ℓ, ‖φ'' t‖ ≤ A := fun t ht => by
    simp only [φ'', norm_neg, norm_star]; exact hB (-t) (hmem t ht)
  have k3c : ContinuousOn φ'' (Icc (-ℓ) ℓ) :=
    (continuous_star.comp_continuousOn (h2c.comp continuousOn_neg (fun t ht => hmem t ht))).neg
  have k4 : φ 0 = -((d : ℂ) * Complex.I) := by
    simp only [φ, neg_zero, hψ0, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have k5 : φ' 0 = (b : ℂ) := by simp [φ', hψ'0]
  -- reflected quantities
  have eκ : ∀ t, ‖φ t‖ = ‖ψ (-t)‖ := fun t => by simp [φ]
  have eζ : ∀ t, (star (φ t) * φ' t).im = (star (ψ (-t)) * ψ' (-t)).im := fun t => by
    simp only [φ, φ', Complex.star_def, map_neg, Complex.conj_conj, neg_mul,
      Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have eF : ∀ t, (star (φ t) * φ' t).re = -(star (ψ (-t)) * ψ' (-t)).re := fun t => by
    simp only [φ, φ', Complex.star_def, map_neg, Complex.conj_conj, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have eG : ∀ t, (star (φ t) * φ'' t).im = -(star (ψ (-t)) * ψ'' (-t)).im := fun t => by
    simp only [φ, φ'', Complex.star_def, map_neg, Complex.conj_conj, neg_mul, mul_neg, neg_neg,
      Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have eτ : ∀ t, tauW φ φ' t = tauW ψ ψ' (-t) := fun t => by simp only [tauW, eκ, eζ]
  have eτ' : ∀ t, tauW' φ φ' φ'' t = -tauW' ψ ψ' ψ'' (-t) := fun t => by
    simp only [tauW', eκ, eζ, eF, eG]; ring
  have hL := flank_window (ψ := φ) (ψ' := φ') (ψ'' := φ'') hA hb hd hy hyℓ hδ hε k1 k2 k3 k3c k4 k5
    (fun y hy' => by
      rw [eζ]
      have hy0 : 0 < y := hy₁.trans_le hy'.1
      exact hζ (-y) (by rw [abs_neg, abs_of_pos hy0]; exact hy'.1)
        (by rw [abs_neg, abs_of_pos hy0]; exact hy'.2))
    (by rw [eζ]; exact hout') hΞ
  have hint : ∫ x in (d / b)..y'', ‖φ x‖ * (tauW' φ φ' φ'' x / tauW φ φ' x) ^ 2
      = ∫ x in (-y'')..(-(d / b)), ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2 := by
    have : (fun x => ‖φ x‖ * (tauW' φ φ' φ'' x / tauW φ φ' x) ^ 2)
        = fun x => (fun y => ‖ψ y‖ * (tauW' ψ ψ' ψ'' y / tauW ψ ψ' y) ^ 2) (-x) := by
      funext x; simp only [eκ, eτ, eτ']; ring
    rw [this]
    exact intervalIntegral.integral_comp_neg (a := d / b) (b := y'')
      (fun y => ‖ψ y‖ * (tauW' ψ ψ' ψ'' y / tauW ψ ψ' y) ^ 2)
  rw [hint] at hL
  have hR' : b / (1 + δ) * (4 * Ξ - 4 * log 83)
      ≤ ∫ x in (d / b)..y'', ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2 := hR
  have hL' : b / (1 + δ) * (4 * Ξ - 4 * log 83)
      ≤ ∫ x in (-y'')..(-(d / b)), ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2 := hL
  -- combine
  have hΞ0 : 0 ≤ Ξ := by
    have := Real.log_pos (show (1 : ℝ) < 83 by norm_num); linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hlog83 : 0 ≤ log 83 := Real.log_nonneg (by norm_num)
  have key : 4 * b * Ξ - 4 * b * log 83 - b / 8 ≤ b / (1 + δ) * (4 * Ξ - 4 * log 83) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : δ * Ξ ≤ 1 / 32 := hδΞ
    nlinarith [mul_nonneg hb.le hδ0, mul_nonneg (mul_nonneg hb.le hδ0) hlog83]
  linarith

end Untwisting
