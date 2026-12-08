import Mathlib
import UntwistingLean.WindowGap
import UntwistingLean.NoOpen

/-!
# No fast opening on a window (`prop:noopen`)

At the central time of a window in normal form, `no_fast_opening` applies to the slice
`ψ(·, 0)`, with `A = 48` (`|ψ_ξξ|`), `A₃ = 768` (`|ψ_ξξξ|`, `d3psi_le`) and `C_Q = 6ℓ + 3 + d`.
Its gap predictions `hi1`, `hi2` now come from `lem:lin` (`gap_full`) at the times `h` and `e²h`,
through `window_inputs`. The remaining dynamic hypothesis is the paper's: the gap of the
persisting minimum stays at most `2d` at these two times (every critical point of `κ(·, t)` in
`[-ρ, ρ]` has `κ ≤ 2d`); its positivity is (W4).
-/

open MeasureTheory Real Set Metric Filter Topology

namespace Untwisting

/-- One Cauchy step from the disc of radius `a'` to that of radius `a`. -/
lemma norm_pξ_ball {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {a a' M : ℝ}
    (ha : 0 < a' - a) (ha'1 : a' ≤ 1)
    (hB : ∀ z σ, ‖z‖ < a' → σ ∈ ball (0 : ℂ) T → ‖F (z, σ)‖ ≤ M) {ξ σ : ℂ} (hξ : ‖ξ‖ < a)
    (hσ : σ ∈ ball (0 : ℂ) T) : ‖pξ F (ξ, σ)‖ ≤ M / (a' - a) := by
  refine norm_pξ_le hF ha (closedBall_sub hξ (by linarith)) hσ fun z hz => hB z σ ?_ hσ
  have := mem_sphere_ball hξ (by linarith : a + (a' - a) ≤ a') ha.le hz
  rwa [mem_ball, dist_zero_right] at this

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma d3psi_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ (pξ (pξ w.ψ)) (ξ, σ)‖ ≤ 768 := by
  have b1 : ∀ z σ, ‖z‖ < 3 / 4 → σ ∈ ball (0 : ℂ) w.T → ‖pξ w.ψ (z, σ)‖ ≤ 12 := fun z σ hz hσ => by
    have := w.dpsi_le_of w.aψ w.W2ψ (by norm_num) (by norm_num) hz hσ; norm_num at this; exact this
  have b2 : ∀ z σ, ‖z‖ < 5 / 8 → σ ∈ ball (0 : ℂ) w.T → ‖pξ (pξ w.ψ) (z, σ)‖ ≤ 96 :=
    fun z σ hz hσ => by
      have := norm_pξ_ball (analyticOnNhd_pξ w.aψ) (by norm_num : (0 : ℝ) < 3 / 4 - 5 / 8)
        (by norm_num) b1 hz hσ
      norm_num at this; exact this
  have := norm_pξ_ball (analyticOnNhd_pξ (analyticOnNhd_pξ w.aψ))
    (by norm_num : (0 : ℝ) < 5 / 8 - 1 / 2) (by norm_num) b2 hξ hσ
  norm_num at this; exact this

/-- The error of `gap_full`. -/
noncomputable def gapErr (d b h ℓ ρ lam C₁ C₂ : ℝ) : ℝ :=
  2 / b * (48 * (6 / w.T * (d + ρ + h)) * (12 * (6 / w.T) * (d + h) / b)
      + 6 / w.T * h * (12 / w.T * h)
      + 6 / w.T * (d + h) * (48 * (12 * (6 / w.T) * (d + h) / b) + 12 / w.T * h))
    + h * ((3000 * h + 4 * (6 / w.T) ^ 3 * (d + h) ^ 3 + 6 * (6 / w.T) ^ 2 * (d + h) ^ 2 * lam)
      + 5 * (6 * (6 / w.T) ^ 2 * (d + h) ^ 2 / lam
        + (2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) * lam) * h
      + 250 * ((2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) / lam) * h ^ 2
      + (C₂ + 2 * C₁) * 250 * (√2 * exp (-(ℓ ^ 2 / (32 * h)))))
    + 2 * h * (2 * (2 * (48 * (C₁ + 1)) / ℓ + 4 * (48 + d) / ℓ ^ 2))
      * (√2 * exp (-(ℓ ^ 2 / (32 * h))))

set_option maxHeartbeats 16000000 in
/-- **`prop:noopen` on a window.** -/
theorem noopen {d b h ℓ ρ lam C₁ C₂ R : ℝ} (hd : 0 < d) (hb : 0 < b) (hh : 0 < h)
    (hhT : exp 2 * h < w.T / 2) (hℓ : 0 < ℓ) (hℓ2 : ℓ < 1 / 2) (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hcχ'' : Continuous χ'') (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hC₁b : ∀ y, |χ' y| ≤ C₁) (hC₂b : ∀ y, |χ'' y| ≤ C₂)
    (hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0) (hχone : ∀ y, |y| ≤ ℓ / 2 → χ y = 1)
    (hχout : ∀ y, ℓ < |y| → χ y = 0)
    (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) (hψ'0 : pξ w.ψ (0, 0) = (b : ℂ))
    -- `lem:lin` (a): smallness at the later time `e²h` (it implies the same at `h`)
    (hs1 : 48 * ρ + 12 / w.T * (exp 2 * h) ≤ b / 2)
    (hs2 : 48 * (6 / w.T * (d + ρ + exp 2 * h)) ≤ b ^ 2 / 8)
    (hs3 : 12 * (6 / w.T) * (d + exp 2 * h) / b ≤ ρ)
    -- `lem:lin`: the prediction errors are at most `d/10`
    (hE1 : w.gapErr d b h ℓ ρ lam C₁ C₂ ≤ d / 10)
    (hE2 : w.gapErr d b (exp 2 * h) ℓ ρ lam C₁ C₂ ≤ d / 10)
    -- the dynamic hypothesis: no fast opening at `h` and `e²h`
    (hdyn : ∀ t ∈ ({h, exp 2 * h} : Set ℝ), ∀ y : ℝ, |y| ≤ ρ →
      (star (w.ψ (y, t)) * pξ w.ψ (y, t)).re = 0 → ‖w.ψ (y, t)‖ ≤ 2 * d)
    -- the static hypotheses of `no_fast_opening` (with `A = 48`, `A₃ = 768`, `C_Q = 6ℓ + 3 + d`)
    (hℓA : ℓ / 2 ≤ b / (4 * 48)) (hwin : exp 1 * √h ≤ ℓ / 2)
    (hsmall : (1 / 2 * d * 768 * √(π / (1 / (4 * (exp 2 * h))))
        + 48 * 768 * (2 / (exp 1 * (1 / (4 * (exp 2 * h)))) * √(π / (1 / (4 * (exp 2 * h)) / 2)))) / b
        + 4 * (6 * ℓ + 3 + d) / ℓ ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (ℓ / 2) ^ 2) * (2 * ℓ)
        ≤ 1 / 10 * d * √(π / h))
    (hgap : d / b < √h) (hδ : 48 * (exp 1 * √h) / b ≤ 1 / 1000)
    (hΞ : log 83 ≤ 2 * log (√h / (d / b)))
    (hδΞ : 48 * (exp 1 * √h) / b * log (exp 1 * √h / (d / b)) ≤ 1 / 32)
    (hpar3 : d * 768 * (exp 1 * √h) ^ 2 + 2 * 48 * 768 * (exp 1 * √h) ^ 4 ≤ b * d)
    (hd1 : d ≤ 1) (hL96 : 96 ≤ log (1 / d)) (hε : 48 * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000)
    (hlb : max (log b) 0 ≤ log (1 / d)) (hWb : log (3.42 * (b + 48 / b)) ≤ log (1 / d))
    (haR : log (1 / d) * d / b ≤ R) (hRℓ : R ≤ b / (4 * 48))
    (hR : 96 * log (1 / d) * 48 ^ 2 * R ^ 2 ≤ b ^ 2) :
    ∃ y'', √h ≤ y'' ∧ y'' ≤ exp 1 * √h ∧
      8 * b * log (√h / (d / b)) - 8 * b * log 83 - b / 4
          - (6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b)
        ≤ ((∫ x in (d / b)..y'', ‖w.ψ ((x : ℂ), ((0 : ℝ) : ℂ))‖
              * (tauW' (fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ (pξ w.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))) x
                / tauW (fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) x) ^ 2)
            + ∫ x in (-y'')..(-(d / b)), ‖w.ψ ((x : ℂ), ((0 : ℝ) : ℂ))‖
              * (tauW' (fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ (pξ w.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))) x
                / tauW (fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) x) ^ 2)
          - ∫ y in (-R)..R, (star (w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                * pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im ^ 2 / ‖w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 3
              * max (log ((star (w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                * pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im / ‖w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 4) - 2) 0 := by
  have hT := w.T_pos
  have he2 : 1 ≤ exp 2 := one_le_exp (by norm_num)
  have hhe : h ≤ exp 2 * h := by nlinarith
  have hhT' : h < w.T / 2 := lt_of_le_of_lt hhe hhT
  have hmem0 : ∀ y : ℝ, |y| < 1 / 2 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly w.T := fun y hy =>
    w.mem_real hy le_rfl (by linarith)
  -- `b ≤ 6`, so the Taylor interval `|y| ≤ b/192` lies in the half window
  have hb6 : b ≤ 6 := by
    have := w.dpsi_le (ξ := 0) (σ := 0) (by simp) (mem_ball_self hT)
    rwa [hψ'0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at this
  have hIy : ∀ y ∈ Icc (-(b / (4 * 48))) (b / (4 * 48)), |y| < 1 / 2 := fun y hy =>
    (abs_le.2 hy).trans_lt (by linarith)
  have hξy : ∀ y : ℝ, |y| < 1 / 2 → ‖(y : ℂ)‖ < 1 / 2 := fun y hy => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  -- `lem:lin` at `h` and `e²h`
  have hs1h : 48 * ρ + 12 / w.T * h ≤ b / 2 := le_trans (by gcongr) hs1
  have hs2h : 48 * (6 / w.T * (d + ρ + h)) ≤ b ^ 2 / 8 := le_trans (by gcongr) hs2
  have hs3h : 12 * (6 / w.T) * (d + h) / b ≤ ρ := le_trans (by gcongr) hs3
  obtain ⟨hI1, ys1, hys1, hc1, -, hG1⟩ := w.gap_full hd.le hb hh hhT' hℓ hℓ2 hρ hρ2 hlam hC₁ hC₂
    hχ hχ' hcχ'' hχ0 hχ1 hC₁b hC₂b hχin hχone hχout hψ0 hψ'0 hs1h hs2h hs3h
  obtain ⟨hI2, ys2, hys2, hc2, -, hG2⟩ := w.gap_full hd.le hb (by positivity) hhT hℓ hℓ2 hρ hρ2
    hlam hC₁ hC₂ hχ hχ' hcχ'' hχ0 hχ1 hC₁b hC₂b hχin hχone hχout hψ0 hψ'0 hs1 hs2 hs3
  have hpos : ∀ (y t : ℝ), |y| ≤ ρ → 0 ≤ t → t < w.T / 2 → 0 < ‖w.ψ (y, t)‖ := fun y t hy ht0 ht =>
    norm_pos_iff.2 (w.W4 y t (w.mem_real (hy.trans_lt hρ2) ht0 ht)).1
  have hys1ρ : |ys1| ≤ ρ := hys1.trans hs3h
  have hys2ρ : |ys2| ≤ ρ := hys2.trans hs3
  have hw1 := window_inputs (hpos ys1 h hys1ρ hh.le hhT')
    (hdyn h (by simp) ys1 hys1ρ hc1) (hG1.trans hE1)
  have hw2 := window_inputs (hpos ys2 (exp 2 * h) hys2ρ (by positivity) hhT)
    (hdyn (exp 2 * h) (by simp) ys2 hys2ρ hc2) (hG2.trans hE2)
  -- integrability in the exponential form of `window_lemma`
  have hexp : ∀ t > 0, Integrable (fun s => χ s * (w.Qw s - d) / s ^ 2 * Phi t s) →
      Integrable (fun s => χ s * (w.Qw s - d) / s ^ 2 * exp (-(1 / (4 * t)) * s ^ 2)) := by
    intro t ht hi
    have hc : √(t / π) ≠ 0 := (Real.sqrt_pos.2 (div_pos ht pi_pos)).ne'
    refine (hi.div_const (√(t / π))).congr (Eventually.of_forall fun s => ?_)
    simp only [Phi]; field_simp
  -- `|Q_e| + d ≤ 6ℓ + 3 + d` on `|s| ≤ ℓ`
  have hQ : ∀ s, |s| ≤ ℓ → |w.Qw s| + d ≤ 6 * ℓ + 3 + d := by
    intro s hs
    have hs2 : |s| < 1 / 2 := hs.trans_lt hℓ2
    have hs2' : |-s| < 1 / 2 := by rwa [abs_neg]
    have hp := hmem0 s hs2
    have hp' := hmem0 (-s) hs2'
    have y1 : |w.Yw s 0| ≤ 3 := (Complex.abs_im_le_norm _).trans (w.W2ψ _ hp)
    have y2 : |w.Yw (-s) 0| ≤ 3 := (Complex.abs_im_le_norm _).trans (w.W2ψ _ hp')
    have y3 : |w.Ywy s 0| ≤ 6 := (Complex.abs_im_le_norm _).trans (w.dpsi_le (hξy s hs2) hp.2)
    have y4 : |w.Ywy (-s) 0| ≤ 6 :=
      (Complex.abs_im_le_norm _).trans (w.dpsi_le (hξy (-s) hs2') hp'.2)
    rw [w.Qw_eq]
    have h1 := abs_sub (s * ((w.Ywy s 0 - w.Ywy (-s) 0) / 2)) ((w.Yw s 0 + w.Yw (-s) 0) / 2)
    rw [abs_mul, abs_div, abs_div, abs_two] at h1
    have h2 := abs_sub (w.Ywy s 0) (w.Ywy (-s) 0)
    have h3 := abs_add_le (w.Yw s 0) (w.Yw (-s) 0)
    have h4 : |s| * (|w.Ywy s 0 - w.Ywy (-s) 0| / 2) ≤ ℓ * 6 :=
      mul_le_mul hs (by linarith) (by positivity) hℓ.le
    linarith
  -- apply `no_fast_opening` to the slice at time `0`
  exact no_fast_opening (A := 48) (A₃ := 768) (CQ := 6 * ℓ + 3 + d) (χ := χ)
    (ψ := fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ' := fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ'' := fun y : ℝ => pξ (pξ w.ψ) ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ''' := fun y : ℝ => pξ (pξ (pξ w.ψ)) ((y : ℂ), ((0 : ℝ) : ℂ)))
    (by norm_num) (by norm_num) hb hd hh hℓ (by positivity)
    (fun y hy => hasDerivAt_real_ξ w.aψ (hmem0 y (hIy y hy)))
    (fun y hy => hasDerivAt_real_ξ (analyticOnNhd_pξ w.aψ) (hmem0 y (hIy y hy)))
    (fun y hy => hasDerivAt_real_ξ (analyticOnNhd_pξ (analyticOnNhd_pξ w.aψ)) (hmem0 y (hIy y hy)))
    (fun y hy => w.ddpsi_le (hξy y (hIy y hy)) (hmem0 y (hIy y hy)).2)
    (fun y hy => w.d3psi_le (hξy y (hIy y hy)) (hmem0 y (hIy y hy)).2)
    (by simp only [Complex.ofReal_zero]; exact hψ0)
    (by simp only [Complex.ofReal_zero]; exact hψ'0)
    (fun y hy => w.zeta_pos (hmem0 y (hIy y hy)))
    hχ0 hχ1 hχone hχout hℓA hwin hQ (hexp h hh hI1) (hexp (exp 2 * h) (by positivity) hI2)
    hw1.1 hw2.2
    hsmall hgap hδ hΞ hδΞ hpar3 hd1 hL96 hε hlb hWb haR hRℓ hR

end NormWindow

end Untwisting
