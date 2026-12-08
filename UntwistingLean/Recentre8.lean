import Mathlib
import UntwistingLean.Recentre7
import UntwistingLean.WindowDeficit

/-!
# Pulling back from the recentred window

`RecData.pull_back`: a critical point `(y, t)` of the recentred window (real, `|y| < 1`) whose gap
exceeds twice the central gap maps to a critical point `a = φ(λy)` of the original window at the
time `σ₀ + λ²t`, with gap more than twice `κ(q, σ₀)` and `|a - q| ≤ (4/3) λ |y|`. This is how the
contrapositive of `NormWindow.noopen` (in the recentred window) produces the fast opening `FastNM`
used by `deficit_window`.
-/

open Set Metric Filter Topology

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

set_option maxHeartbeats 4000000 in
/-- `ψ̄' ψ'_ξ = (λ³/ν(φ, σ₀)) ψ̄ ψ_ξ ∘ Φ` at real points, with a positive real factor. -/
lemma star_pξ_real (x t : ℝ) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    ∃ r : ℝ, 0 < r ∧ star (D.ψ' (x, t)) * pξ D.ψ' (x, t)
      = (r : ℂ) * (star (w.ψ (D.Φ (x, t))) * pξ w.ψ (D.Φ (x, t))) := by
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
  refine ⟨NormWindow.lamR ^ 3 / h.re, by rw [NormWindow.lamR]; positivity, ?_⟩
  rw [D.pξψ' hp]
  simp only [ψ', g]
  have hEE : starRingEnd ℂ (D.E (t : ℂ)) * D.E (t : ℂ) = 1 := by
    rw [Complex.conj_mul', hEn]; simp
  have hcc : starRingEnd ℂ D.c0 * D.c0 = 1 := by
    rw [Complex.conj_mul', D.hc0]; simp
  have hlr : lc = ((NormWindow.lamR : ℝ) : ℂ) := lc_eq
  have h0 : h.re ≠ 0 := by linarith
  rw [Complex.star_def, map_mul, map_mul, map_mul, conj_lc]
  rw [show w.ν (D.φ (lc * ↑x), ↑D.σ0) = ((h.re : ℝ) : ℂ) from hhr]
  calc lc * starRingEnd ℂ D.c0 * starRingEnd ℂ (D.E ↑t) * starRingEnd ℂ (w.ψ (D.Φ (↑x, ↑t)))
        * (lc * D.c0 * D.E ↑t * (pξ w.ψ (D.Φ (↑x, ↑t)) * ((↑h.re)⁻¹ * lc)))
      = lc * lc * lc * (starRingEnd ℂ D.c0 * D.c0) * (starRingEnd ℂ (D.E ↑t) * D.E ↑t)
        * (↑h.re)⁻¹ * (starRingEnd ℂ (w.ψ (D.Φ (↑x, ↑t))) * pξ w.ψ (D.Φ (↑x, ↑t))) := by ring
    _ = _ := by rw [hcc, hEE, hlr]; push_cast; field_simp

lemma norm_ψ'_real (x t : ℝ) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    ‖D.ψ' (x, t)‖ = 1 / 32 * ‖w.ψ (D.Φ (x, t))‖ := by
  simp only [ψ', norm_mul, lc_norm, D.hc0, D.E_norm_real hp.2]; ring

lemma norm_ψ'_00 : ‖D.ψ' (0, 0)‖ = 1 / 32 * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ := by
  have h := D.window_center.1
  change D.ψ' (0, 0) = _ at h
  rw [h, norm_mul, norm_mul, lc_norm, D.hc0]; ring

/-- `|φ(λy) - q| ≤ (4/3) λ |y|`. -/
lemma φ_lip {y : ℝ} (hy : |y| < 1) : ‖D.φ (lc * y) - D.q‖ ≤ 4 / 3 * (1 / 32) * |y| := by
  have hb : ∀ z ∈ ball (0 : ℂ) (3 / 64), ‖(w.ν (D.φ z, D.σ0))⁻¹‖ ≤ 4 / 3 := fun z hz => by
    have := (w.nu_bounds (D.φσ0_mem hz)).1
    rw [norm_inv]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hyb : (y : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have := NormWindow.mvt_ball (c := 0) (R := 3 / 64) (x := 0) (y := lc * y) (g := D.φ)
    (g' := fun z => (w.ν (D.φ z, D.σ0))⁻¹) (fun z hz => D.hφd z hz) hb
    (mem_ball_self (by norm_num)) (lam_mem hyb)
  rw [D.hφ0, sub_zero, norm_mul, lc_norm, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- **Pull-back.** -/
theorem pull_back {y t : ℝ} (hp : ((y : ℂ), (t : ℂ)) ∈ Upoly w.T)
    (hcrit : (star (D.ψ' (y, t)) * pξ D.ψ' (y, t)).re = 0)
    (hbig : 2 * ‖D.ψ' (0, 0)‖ < ‖D.ψ' (y, t)‖) :
    pξ w.Fk ((((D.φ (lc * y)).re : ℝ) : ℂ), ((D.σ0 + NormWindow.lamR ^ 2 * t : ℝ) : ℂ)) = 0 ∧
      2 * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
        < ‖w.ψ ((((D.φ (lc * y)).re : ℝ) : ℂ), ((D.σ0 + NormWindow.lamR ^ 2 * t : ℝ) : ℂ))‖ ∧
      |(D.φ (lc * y)).re - D.q| ≤ 4 / 3 * (1 / 32) * |y| := by
  have hreal := D.Φ_real hp
  have hΦm := D.Φ_mem hp
  rw [hreal] at hΦm
  obtain ⟨r, hr, he⟩ := D.star_pξ_real y t hp
  refine ⟨?_, ?_, ?_⟩
  · rw [w.crit_iff hΦm, ← hreal]
    rw [he, Complex.re_ofReal_mul] at hcrit
    exact (mul_eq_zero.1 hcrit).resolve_left hr.ne'
  · rw [D.norm_ψ'_00, D.norm_ψ'_real y t hp, hreal] at hbig
    linarith
  · have hy : |y| < 1 := by
      have := hp.1; rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
    have := D.φ_lip hy
    have hre : |(D.φ (lc * y)).re - D.q| ≤ ‖D.φ (lc * y) - D.q‖ := by
      have := Complex.abs_re_le_norm (D.φ (lc * y) - D.q)
      rwa [Complex.sub_re, Complex.ofReal_re] at this
    linarith

end RecData

end Untwisting
