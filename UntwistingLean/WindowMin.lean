import Mathlib
import UntwistingLean.WindowLin
import UntwistingLean.GapAtMin
import UntwistingLean.MonotoneArc

/-!
# The minimum persists (`lem:lin` (a) on a window)

Normal form at `(0, 0)`: `ψ = -id`, `ψ_ξ = b > 0`. At a time `0 ≤ h < T̂/2`, on `|y| ≤ ρ`:
`|ψ_ξ - b| ≤ 48|y| + 2Ph ≤ b/2` and `|ψ| ≤ P(d + ρ + h)`, so `f = Re(ψ̄ ψ_ξ)` (half of `∂_y κ²`)
has `f' = |ψ_ξ|² + Re(ψ̄ ψ_ξξ) ≥ b²/8`. As `|f(0)| ≤ (3b/2) P(d+h)`, `f` has a unique zero `y*` in
`[-ρ, ρ]`, with `|y*| ≤ 12P(d+h)/b` (`min_persist`). There `gap_at_min_taylor` applies, with
`|X₀| ≤ Ph`, `|Y₁| ≤ 2Ph`, `|Y₀| ≤ P(d+h)`: the gap `|ψ(y*, h)|` is within
`(2/b)(48 K Y* + 2P²h² + P(d+h)(48 Y* + 2Ph))` of `m(h) = -Im ψ(0, h)`, with
`K = P(d+ρ+h)` and `Y* = 12P(d+h)/b`, i.e. within `pp(d+h)²/b²`.
-/

open Set Metric Filter Topology

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `|∂_σ ψ_ξ| ≤ 12/T̂` on `|ξ| < 1/2`, `|σ| < T̂/2`. -/
lemma psixi_sigma_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : ‖σ‖ < w.T / 2) :
    ‖pσ (pξ w.ψ) (ξ, σ)‖ ≤ 12 / w.T := by
  have hT := w.T_pos
  have hsub : closedBall σ (w.T / 2) ⊆ ball 0 w.T :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hξ1 : ξ ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; linarith
  have := norm_pσ_le (analyticOnNhd_pξ w.aψ) (by linarith) hsub hξ1 (M := 6) fun z hz =>
    w.dpsi_le hξ (hsub (sphere_subset_closedBall hz))
  rwa [show (6 : ℝ) / (w.T / 2) = 12 / w.T by field_simp; ring] at this

/-- `|ψ_ξ(y, r) - b| ≤ 48|y| + (12/T̂) r`. -/
lemma psixi_near {b : ℝ} (hψ'0 : pξ w.ψ (0, 0) = (b : ℂ)) {y r : ℝ} (hy : |y| < 1 / 2)
    (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ‖pξ w.ψ (y, r) - b‖ ≤ 48 * |y| + 12 / w.T * r := by
  have h1 : ‖pξ w.ψ (0, r) - pξ w.ψ (0, 0)‖ ≤ 12 / w.T * |r - 0| := by
    have := norm_sub_le_real (f := fun t : ℝ => pξ w.ψ ((0 : ℝ), t)) (a := 0) (b := r)
      (f' := fun t => pσ (pξ w.ψ) ((0 : ℝ), t)) (C := 12 / w.T)
      (fun t ht => by
        have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
        exact hasDerivAt_real_σ (analyticOnNhd_pξ w.aψ)
          (w.mem_real (by norm_num) ht'.1 (by linarith [ht'.2])))
      (fun t ht => by
        have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
        refine w.psixi_sigma_le (by simp) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; linarith [ht'.2])
    simpa using this
  have h2 : ‖pξ w.ψ (y, r) - pξ w.ψ (0, r)‖ ≤ 48 * |y - 0| := by
    have := norm_sub_le_real (f := fun x : ℝ => pξ w.ψ (x, (r : ℂ))) (a := 0) (b := y)
      (f' := fun x => pξ (pξ w.ψ) (x, (r : ℂ))) (C := 48)
      (fun x hx => hasDerivAt_real_ξ (analyticOnNhd_pξ w.aψ)
        (w.mem_real ((abs_le_of_mem_uIcc_zero hx).trans_lt hy) hr0 hr))
      (fun x hx => by
        have hx' : |x| ≤ |y| := abs_le_of_mem_uIcc_zero hx
        refine w.ddpsi_le ?_ (w.mem_real hy hr0 hr).2
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    simpa using this
  simp only [sub_zero, abs_of_nonneg hr0] at h1 h2
  rw [hψ'0] at h1
  calc ‖pξ w.ψ (y, r) - b‖ = ‖(pξ w.ψ (y, r) - pξ w.ψ (0, r)) + (pξ w.ψ (0, r) - b)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `|ψ(0, r) - ψ(0, 0)| ≤ (6/T̂) r`. -/
lemma psi0_drift {r : ℝ} (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ‖w.ψ ((0 : ℝ), r) - w.ψ (0, 0)‖ ≤ 6 / w.T * r := by
  have := norm_sub_le_real (f := fun t : ℝ => w.ψ ((0 : ℝ), t)) (a := 0) (b := r)
    (f' := fun t => pσ w.ψ ((0 : ℝ), t)) (C := 6 / w.T)
    (fun t ht => by
      have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
      exact hasDerivAt_real_σ w.aψ (w.mem_real (by norm_num) ht'.1 (by linarith [ht'.2])))
    (fun t ht => by
      have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
      refine w.psi_sigma_le (w.mem_real (by norm_num) ht'.1 (by linarith [ht'.2])).1 ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; linarith [ht'.2])
  simpa [abs_of_nonneg hr0] using this

set_option maxHeartbeats 8000000 in
/-- **`lem:lin` (a) on a window**: the minimum persists and its gap is close to `m(h)`. -/
theorem min_persist {d b h ρ : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hh0 : 0 ≤ h) (hh : h < w.T / 2)
    (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) (hψ'0 : pξ w.ψ (0, 0) = (b : ℂ))
    (hs1 : 48 * ρ + 12 / w.T * h ≤ b / 2)
    (hs2 : 48 * (6 / w.T * (d + ρ + h)) ≤ b ^ 2 / 8)
    (hs3 : 12 * (6 / w.T) * (d + h) / b ≤ ρ) :
    ∃ ys : ℝ, |ys| ≤ 12 * (6 / w.T) * (d + h) / b ∧
      (star (w.ψ (ys, h)) * pξ w.ψ (ys, h)).re = 0 ∧
      (∀ y : ℝ, |y| ≤ ρ → (star (w.ψ (y, h)) * pξ w.ψ (y, h)).re = 0 → y = ys) ∧
      |‖w.ψ (ys, h)‖ - -w.Yw 0 h| ≤ 2 / b * (48 * (6 / w.T * (d + ρ + h))
        * (12 * (6 / w.T) * (d + h) / b) + 6 / w.T * h * (12 / w.T * h)
        + 6 / w.T * (d + h) * (48 * (12 * (6 / w.T) * (d + h) / b) + 12 / w.T * h)) := by
  have hT := w.T_pos
  set P := 6 / w.T with hPdef
  have hP : 0 ≤ P := by positivity
  set I := Icc (-ρ) ρ
  have hI : ∀ y ∈ I, |y| < 1 / 2 := fun y hy => (abs_le.2 hy).trans_lt hρ2
  have hmem : ∀ y ∈ I, ((y : ℂ), (h : ℂ)) ∈ Upoly w.T := fun y hy => w.mem_real (hI y hy) hh0 hh
  set ψh : ℝ → ℂ := fun y => w.ψ (y, h)
  set ψh' : ℝ → ℂ := fun y => pξ w.ψ (y, h)
  set ψh'' : ℝ → ℂ := fun y => pξ (pξ w.ψ) (y, h)
  have d1 : ∀ y ∈ I, HasDerivAt ψh (ψh' y) y := fun y hy => hasDerivAt_real_ξ w.aψ (hmem y hy)
  have d2 : ∀ y ∈ I, HasDerivAt ψh' (ψh'' y) y := fun y hy =>
    hasDerivAt_real_ξ (analyticOnNhd_pξ w.aψ) (hmem y hy)
  have hξ : ∀ y ∈ I, ‖(y : ℂ)‖ < 1 / 2 := fun y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hI y hy
  -- bounds on `I`
  have hnear : ∀ y ∈ I, ‖ψh' y - b‖ ≤ b / 2 := fun y hy =>
    (w.psixi_near hψ'0 (hI y hy) hh0 hh).trans (by
      have : |y| ≤ ρ := abs_le.2 hy
      nlinarith [abs_nonneg y])
  have hlow : ∀ y ∈ I, b / 2 ≤ ‖ψh' y‖ := fun y hy => by
    have := hnear y hy
    have h2 : ‖(b : ℂ)‖ ≤ ‖ψh' y‖ + ‖ψh' y - b‖ := by
      calc ‖(b : ℂ)‖ = ‖ψh' y - (ψh' y - b)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h2
    linarith
  have hupp : ∀ y ∈ I, ‖ψh' y‖ ≤ 3 * b / 2 := fun y hy => by
    have := hnear y hy
    have h2 : ‖ψh' y‖ ≤ ‖ψh' y - b‖ + ‖(b : ℂ)‖ := by
      calc ‖ψh' y‖ = ‖(ψh' y - b) + b‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h2
    linarith
  have hK : ∀ y ∈ I, ‖ψh y‖ ≤ P * (d + ρ + h) := fun y hy =>
    (w.psi_small hd hψ0 (hI y hy) hh0 hh).trans (by
      have : |y| ≤ ρ := abs_le.2 hy
      gcongr)
  have hA : ∀ y ∈ I, ‖ψh'' y‖ ≤ 48 := fun y hy => w.ddpsi_le (hξ y hy) (hmem y hy).2
  -- `f = Re(ψ̄ ψ')`, `f' ≥ b²/8`
  set f : ℝ → ℝ := fun y => (star (ψh y) * ψh' y).re
  set f' : ℝ → ℝ := fun y => ‖ψh' y‖ ^ 2 + (star (ψh y) * ψh'' y).re
  have hf : ∀ y ∈ I, HasDerivAt f (f' y) y := fun y hy =>
    hasDerivAt_F (ψ := ψh) (ψ' := ψh') (ψ'' := ψh'') (d1 y hy) (d2 y hy)
  set c := b ^ 2 / 8
  have hc : 0 < c := by positivity
  have hf' : ∀ y ∈ I, c ≤ f' y := by
    intro y hy
    have e1 := hlow y hy
    have e2 : |(star (ψh y) * ψh'' y).re| ≤ P * (d + ρ + h) * 48 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (hK y hy) (hA y hy) (norm_nonneg _) (by positivity)
    have e3 : (b / 2) ^ 2 ≤ ‖ψh' y‖ ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
    have := neg_abs_le (star (ψh y) * ψh'' y).re
    have hb2 : (b / 2) ^ 2 = b ^ 2 / 4 := by ring
    have hc8 : c = b ^ 2 / 8 := rfl
    simp only [f']; linarith
  have hfc : ContinuousOn f I := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  -- `g = f - c y` is monotone on `I`
  have hgmono : MonotoneOn (fun y => f y - c * y) I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => ((hf y hy).sub ((hasDerivAt_id' y).const_mul c)).continuousAt.continuousWithinAt)
      (fun y hy => ((hf y (interior_subset hy)).sub
        ((hasDerivAt_id' y).const_mul c)).hasDerivWithinAt) (fun y hy => ?_)
    have := hf' y (interior_subset hy); simp only [mul_one]; linarith
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hρ.le⟩
  have hρI : ρ ∈ I := ⟨by linarith, le_rfl⟩
  have hmρI : -ρ ∈ I := ⟨le_rfl, by linarith⟩
  -- `|f(0)| ≤ (3b/2) P (d + h)`
  have hf0 : |f 0| ≤ 3 * b / 2 * (P * (d + h)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
    have hψ0h : ‖ψh 0‖ ≤ P * (d + h) := by
      have := w.psi_small hd hψ0 (y := 0) (by norm_num) hh0 hh
      simp only [abs_zero, add_zero] at this
      exact this
    calc ‖ψh 0‖ * ‖ψh' 0‖ ≤ P * (d + h) * (3 * b / 2) :=
          mul_le_mul hψ0h (hupp 0 h0I) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hY : |f 0| / c ≤ 12 * P * (d + h) / b := by
    rw [div_le_div_iff₀ hc hb]
    calc |f 0| * b ≤ 3 * b / 2 * (P * (d + h)) * b := mul_le_mul_of_nonneg_right hf0 hb.le
      _ = 12 * P * (d + h) * c := by simp only [c]; ring
  have hfρ : |f 0| ≤ c * ρ := by
    have := hY.trans hs3
    rwa [div_le_iff₀ hc, mul_comm] at this
  -- the zero
  have hgρ := hgmono h0I hρI hρ.le
  have hgmρ := hgmono hmρI h0I (by linarith)
  simp only at hgρ hgmρ
  have hfa : f (-ρ) ≤ 0 := by have := neg_abs_le (f 0); have := le_abs_self (f 0); nlinarith
  have hfb : 0 ≤ f ρ := by have := neg_abs_le (f 0); nlinarith
  obtain ⟨ys, hysI, hys0⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ) hfc ⟨hfa, hfb⟩
  -- `|y*| ≤ |f(0)|/c`
  have hysb : |ys| ≤ |f 0| / c := by
    rw [le_div_iff₀ hc]
    rcases le_total 0 ys with hy | hy
    · have := hgmono h0I hysI hy
      simp only [hys0] at this
      rw [abs_of_nonneg hy]; have := neg_abs_le (f 0); nlinarith
    · have := hgmono hysI h0I hy
      simp only [hys0] at this
      rw [abs_of_nonpos hy]; have := le_abs_self (f 0); nlinarith
  have hysY : |ys| ≤ 12 * P * (d + h) / b := hysb.trans hY
  refine ⟨ys, hysY, hys0, fun y hyρ hy0 => ?_, ?_⟩
  · -- uniqueness: `f` is strictly increasing on `I`
    have hyI : y ∈ I := abs_le.1 hyρ
    rcases lt_trichotomy y ys with hlt | heq | hgt
    · have := hgmono hyI hysI hlt.le
      simp only at this
      have h1 : f y = 0 := hy0
      rw [h1, hys0] at this; nlinarith
    · exact heq
    · have := hgmono hysI hyI hgt.le
      simp only at this
      have h1 : f y = 0 := hy0
      rw [h1, hys0] at this; nlinarith
  · -- the gap, by `gap_at_min_taylor`
    have hsubI : uIcc 0 ys ⊆ I := fun t ht => by
      have := abs_le_of_mem_uIcc_zero ht
      exact abs_le.1 (this.trans (abs_le.2 hysI))
    have hw : ψh' ys ≠ 0 := fun h0 => by
      have := hlow ys hysI; rw [h0, norm_zero] at this; linarith
    have hζ0 : 0 ≤ (star (ψh 0) * ψh' 0).im := (w.zeta_pos (hmem 0 h0I)).le
    have hX1 : 0 ≤ (ψh' 0).re := by
      have := hnear 0 h0I
      have h3 := Complex.abs_re_le_norm (ψh' 0 - b)
      rw [Complex.sub_re, Complex.ofReal_re] at h3
      have := neg_abs_le ((ψh' 0).re - b)
      linarith
    have key := gap_at_min_taylor (ψ := ψh) (ψ' := ψh') (ψ'' := ψh'') (A := 48)
      (K := P * (d + ρ + h)) (fun t ht => d1 t (hsubI ht)) (fun t ht => d2 t (hsubI ht))
      (fun t ht => hA t (hsubI ht)) (fun t ht => hK t (hsubI ht)) hys0 hw hζ0 hX1
    -- the inputs `|X₀| ≤ P h`, `|Y₁| ≤ 2P h`, `|Y₀| ≤ P(d + h)`
    have hX0 : |(ψh 0).re| ≤ P * h := by
      have := w.psi0_drift hh0 hh
      rw [hψ0] at this
      refine le_trans ?_ this
      refine (le_of_eq ?_).trans (Complex.abs_re_le_norm _)
      simp [ψh]
    have hY1 : |(ψh' 0).im| ≤ 12 / w.T * h := by
      have := w.psixi_near hψ'0 (y := 0) (by norm_num) hh0 hh
      simp only [abs_zero, mul_zero, zero_add] at this
      refine le_trans ?_ this
      refine (le_of_eq ?_).trans (Complex.abs_im_le_norm _)
      simp [ψh']
    have hY0 : |(ψh 0).im| ≤ P * (d + h) := by
      have := w.psi_small hd hψ0 (y := 0) (by norm_num) hh0 hh
      simp only [abs_zero, add_zero] at this
      exact (Complex.abs_im_le_norm _).trans this
    have hwl : b / 2 ≤ ‖ψh' ys‖ := hlow ys hysI
    have hnum0 : 0 ≤ 48 * (P * (d + ρ + h)) * |ys| + |(ψh 0).re| * |(ψh' 0).im|
        + |(ψh 0).im| * (48 * |ys| + |(ψh' 0).im|) := by positivity
    have hnum : 48 * (P * (d + ρ + h)) * |ys| + |(ψh 0).re| * |(ψh' 0).im|
        + |(ψh 0).im| * (48 * |ys| + |(ψh' 0).im|)
        ≤ 48 * (P * (d + ρ + h)) * (12 * P * (d + h) / b) + P * h * (12 / w.T * h)
          + P * (d + h) * (48 * (12 * P * (d + h) / b) + 12 / w.T * h) := by
      have a1 : 0 ≤ 48 * (P * (d + ρ + h)) := by positivity
      have a2 := mul_le_mul hX0 hY1 (abs_nonneg _) (by positivity)
      have a3 : 48 * |ys| + |(ψh' 0).im| ≤ 48 * (12 * P * (d + h) / b) + 12 / w.T * h := by
        linarith
      have a4 := mul_le_mul hY0 a3 (by positivity) (by positivity)
      have a5 := mul_le_mul_of_nonneg_left hysY a1
      linarith
    have hfin : (48 * (P * (d + ρ + h)) * |ys| + |(ψh 0).re| * |(ψh' 0).im|
        + |(ψh 0).im| * (48 * |ys| + |(ψh' 0).im|)) / ‖ψh' ys‖
        ≤ 2 / b * (48 * (P * (d + ρ + h)) * (12 * P * (d + h) / b) + P * h * (12 / w.T * h)
          + P * (d + h) * (48 * (12 * P * (d + h) / b) + 12 / w.T * h)) := by
      rw [div_le_iff₀ (by linarith), show 2 / b * (48 * (P * (d + ρ + h)) * (12 * P * (d + h) / b)
        + P * h * (12 / w.T * h) + P * (d + h) * (48 * (12 * P * (d + h) / b) + 12 / w.T * h))
        * ‖ψh' ys‖ = (48 * (P * (d + ρ + h)) * (12 * P * (d + h) / b) + P * h * (12 / w.T * h)
        + P * (d + h) * (48 * (12 * P * (d + h) / b) + 12 / w.T * h)) * (2 * ‖ψh' ys‖ / b) by
          field_simp]
      have : 1 ≤ 2 * ‖ψh' ys‖ / b := by rw [le_div_iff₀ hb]; linarith
      nlinarith
    have hYw : w.Yw 0 h = (ψh 0).im := rfl
    rw [hYw]
    exact key.trans hfin

end NormWindow

end Untwisting
