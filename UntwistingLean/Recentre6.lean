import Mathlib
import UntwistingLean.Recentre5

/-!
# Recentring, stage 3d: (W1), (W2), (W4), and the recentred window

`RecData.window`: the recentred quadruple is again a normalised window (same `Γ`, `η`, `T̂`).
-/

open Set Metric Filter Topology

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

omit D in
lemma conj_lc : starRingEnd ℂ lc = lc := by rw [lc_eq, Complex.conj_ofReal]

lemma φ_real {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) (3 / 64)) : D.φ x = (((D.φ x).re : ℝ) : ℂ) := by
  have h := D.hφc _ hx
  rw [Complex.conj_ofReal] at h
  exact Complex.ext (by simp) (by simp [(Complex.conj_eq_iff_im.1 h.symm)])

lemma θ_real {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) : (D.θ t).im = 0 := by
  have h := D.hθc _ ht
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

lemma E_norm_real {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) : ‖D.E t‖ = 1 := by
  simp only [E, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, D.θ_real ht]; simp

lemma E_le {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖D.E σ‖ ≤ 2 := by
  rw [E, Complex.norm_exp]
  have hb := D.hθb σ hσ
  have h1 : (Complex.I * D.θ σ).re ≤ 1 / 5 := by
    have := Complex.abs_im_le_norm (D.θ σ)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    rw [abs_le] at this; linarith
  have := (Real.exp_le_exp.2 h1).trans NormWindow.exp_fifth_lt.le
  linarith

lemma Es_le {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖D.Es σ‖ ≤ 2 := by
  rw [Es, Complex.norm_exp]
  have hb := D.hθb σ hσ
  have h1 : (-(Complex.I * D.θ σ)).re ≤ 1 / 5 := by
    have := Complex.abs_im_le_norm (D.θ σ)
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_neg]
    rw [abs_le] at this; linarith
  have := (Real.exp_le_exp.2 h1).trans NormWindow.exp_fifth_lt.le
  linarith

/-- `Φ` maps real points to real points. -/
lemma Φ_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    D.Φ ((x : ℂ), (t : ℂ)) = ((((D.φ (lc * x)).re : ℝ) : ℂ),
      (((D.σ0 + NormWindow.lamR ^ 2 * t : ℝ)) : ℂ)) := by
  have hx : lc * (x : ℂ) = ((NormWindow.lamR * x : ℝ) : ℂ) := by rw [lc_eq]; push_cast; ring
  have hm := lam_mem hp.1
  rw [hx] at hm
  simp only [Φ]
  refine Prod.ext ?_ ?_
  · simp only; rw [hx]; exact D.φ_real hm
  · simp only [lc_eq]; push_cast; ring

lemma φσ0_real {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) 1) :
    (D.φ (lc * x), ((D.σ0 : ℝ) : ℂ)) = ((((D.φ (lc * x)).re : ℝ) : ℂ), ((D.σ0 : ℝ) : ℂ)) := by
  have hx' : lc * (x : ℂ) = ((NormWindow.lamR * x : ℝ) : ℂ) := by rw [lc_eq]; push_cast; ring
  have hm := lam_mem hx
  rw [hx'] at hm ⊢
  rw [← D.φ_real hm]

-- (W1)
theorem W1ψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    D.ψs' p = starRingEnd ℂ (D.ψ' (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) := by
  have hpc := conj_mem_Upoly hp
  have hΦc : D.Φ (starRingEnd ℂ p.1, starRingEnd ℂ p.2)
      = (starRingEnd ℂ (D.Φ p).1, starRingEnd ℂ (D.Φ p).2) := by
    simp only [Φ]
    refine Prod.ext ?_ ?_
    · simp only
      rw [← D.hφc _ (lam_mem hp.1), map_mul, conj_lc]
    · simp only [map_add, map_mul, map_pow, conj_lc, Complex.conj_ofReal]
  have hEc : starRingEnd ℂ (D.E (starRingEnd ℂ p.2)) = D.Es p.2 := by
    simp only [E, Es, ← Complex.exp_conj, map_mul, Complex.conj_I, D.hθc _ hp.2, Complex.conj_conj]
    ring_nf
  simp only [ψ', ψs', map_mul, conj_lc, hΦc, hEc]
  rw [w.W1ψ _ (D.Φ_mem hp)]

theorem W1ν' (x t : ℝ) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) : (D.ν' (x, t)).im = 0 := by
  have h1 : (w.ν (D.Φ ((x : ℂ), (t : ℂ)))).im = 0 := by
    rw [D.Φ_real hp]; exact w.W1ν _ _ (by rw [← D.Φ_real hp]; exact D.Φ_mem hp)
  have h2 : (w.ν (D.φ (lc * x), D.σ0)).im = 0 := by
    rw [D.φσ0_real hp.1]
    exact w.W1ν _ _ (by rw [← D.φσ0_real hp.1]; exact D.φσ0_mem (lam_mem hp.1))
  simp only [ν', g, Complex.mul_im, Complex.inv_im, Complex.inv_re, h1, h2]; ring

theorem W1ϖ' (x t : ℝ) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) : (D.ϖ' (x, t)).im = 0 := by
  have h1 : (w.ϖ (D.Φ ((x : ℂ), (t : ℂ)))).im = 0 := by
    rw [D.Φ_real hp]; exact w.W1ϖ _ _ (by rw [← D.Φ_real hp]; exact D.Φ_mem hp)
  have hq1 : ((D.q : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hq]
  have hr : (D.σ0 : ℂ) + lc ^ 2 * (t : ℂ) = ((D.σ0 + NormWindow.lamR ^ 2 * t : ℝ) : ℂ) := by
    rw [lc_eq]; push_cast; ring
  have h2 : (w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * (t : ℂ))).im = 0 := by
    rw [hr]
    exact w.W1ϖ _ _ (by rw [← hr]; exact ⟨hq1, (w.recentre_time_mem D.hσ0 hp.2).1⟩)
  have hl2 : (lc ^ 2).im = 0 := by rw [lc_eq, ← Complex.ofReal_pow, Complex.ofReal_im]
  simp only [ϖ', Complex.mul_im, Complex.sub_im, h1, h2, hl2]; ring

-- (W2)
theorem W2ψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : ‖D.ψ' p‖ ≤ 3 := by
  simp only [ψ', norm_mul, lc_norm, D.hc0]
  have := D.E_le hp.2
  have := w.W2ψ _ (D.Φ_mem hp)
  nlinarith [norm_nonneg (D.E p.2), norm_nonneg (w.ψ (D.Φ p))]

theorem W2ψs' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : ‖D.ψs' p‖ ≤ 3 := by
  simp only [ψs', norm_mul, lc_norm, Complex.norm_conj, D.hc0]
  have := D.Es_le hp.2
  have := w.W2ψs _ (D.Φ_mem hp)
  nlinarith [norm_nonneg (D.Es p.2), norm_nonneg (w.ψs (D.Φ p))]

theorem W2ν' {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : D.ν' (ξ, 0) = 1 := by
  have hΦ : D.Φ (ξ, 0) = (D.φ (lc * ξ), ((D.σ0 : ℝ) : ℂ)) := by simp [Φ]
  simp only [ν', g, hΦ]
  exact mul_inv_cancel₀ (ν_ne (D.φσ0_mem (lam_mem hξ)))

theorem W2ϖ' (σ : ℂ) : D.ϖ' (0, σ) = 0 := by
  simp [ϖ', Φ, D.hφ0]

-- (W4)
theorem W4' (x t : ℝ) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    D.ψ' (x, t) ≠ 0 ∧ 0 < (star (D.ψ' (x, t)) * pξ D.ψ' (x, t)).im := by
  have hΦm := D.Φ_mem hp
  have hreal := D.Φ_real hp
  have hW := w.W4 _ _ (by rw [← hreal]; exact hΦm)
  rw [← hreal] at hW
  -- `g` is a positive real
  set h := w.ν (D.φ (lc * x), D.σ0)
  have hhm := D.φσ0_mem (lam_mem hp.1)
  have him : h.im = 0 := by
    simp only [h]; rw [D.φσ0_real hp.1]
    exact w.W1ν _ _ (by rw [← D.φσ0_real hp.1]; exact hhm)
  have hre : 3 / 4 < h.re := by
    have h1 := w.nu_sub_one_lt (ξ := D.φ (lc * x)) (σ := (D.σ0 : ℂ)) hhm
    have h2 := Complex.abs_re_le_norm (h - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    rw [abs_le] at h2; linarith [h2.1]
  have hhr : h = ((h.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hEn := D.E_norm_real hp.2
  constructor
  · simp only [ψ']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero lc_ne D.c0_ne) (D.E_ne _)) hW.1
  · rw [D.pξψ' hp]
    simp only [ψ', g]
    have hEE : starRingEnd ℂ (D.E (t : ℂ)) * D.E (t : ℂ) = 1 := by
      rw [Complex.conj_mul', hEn]; simp
    have hcc : starRingEnd ℂ D.c0 * D.c0 = 1 := by
      rw [Complex.conj_mul', D.hc0]; simp
    have e : star (lc * D.c0 * D.E (t : ℂ) * w.ψ (D.Φ (↑x, ↑t))) * (lc * D.c0 * D.E (t : ℂ)
        * (pξ w.ψ (D.Φ (↑x, ↑t)) * (h⁻¹ * lc)))
        = ((NormWindow.lamR ^ 3 / h.re : ℝ) : ℂ)
          * (star (w.ψ (D.Φ (↑x, ↑t))) * pξ w.ψ (D.Φ (↑x, ↑t))) := by
      rw [Complex.star_def, map_mul, map_mul, map_mul, conj_lc, hhr]
      have hlr : lc = ((NormWindow.lamR : ℝ) : ℂ) := lc_eq
      have h0 : h.re ≠ 0 := by linarith
      calc starRingEnd ℂ lc * starRingEnd ℂ D.c0 * starRingEnd ℂ (D.E ↑t) * starRingEnd ℂ (w.ψ (D.Φ (↑x, ↑t)))
            * (lc * D.c0 * D.E ↑t * (pξ w.ψ (D.Φ (↑x, ↑t)) * ((↑h.re)⁻¹ * lc)))
          = lc * lc * lc * (starRingEnd ℂ D.c0 * D.c0) * (starRingEnd ℂ (D.E ↑t) * D.E ↑t)
            * (↑h.re)⁻¹ * (starRingEnd ℂ (w.ψ (D.Φ (↑x, ↑t))) * pξ w.ψ (D.Φ (↑x, ↑t))) := by
              rw [conj_lc]; ring
        _ = _ := by rw [hcc, hEE, hlr]; push_cast; field_simp; rw [Complex.ofReal_re]
    rw [e, Complex.im_ofReal_mul]
    have hpos : 0 < NormWindow.lamR ^ 3 / h.re := by
      rw [NormWindow.lamR]; positivity
    exact mul_pos hpos hW.2

end RecData

end Untwisting
