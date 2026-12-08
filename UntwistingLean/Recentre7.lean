import Mathlib
import UntwistingLean.Recentre6

/-!
# Recentring: the recentred window and its normal form

`RecData.window`: the recentred quadruple is a normalised window (same `Γ`, `η`, `T̂`).
`NormWindow.exists_recData`: recentring data exist at every real `(q, σ₀)` with `|q| ≤ 1/4`,
`|σ₀| ≤ T̂/4`, for any unit rotation `c₀`.
`RecData.normal_form`: with `c₀ = -i d/ψ(q, σ₀)` (`d = |ψ(q, σ₀)|`), at a critical point of
`κ(·, σ₀)` the recentred window is in normal form: `ψ'(0,0) = -i λd`, and
`∂_ξ ψ'(0,0) = λ² ζ(q, σ₀)/(d ν(q, σ₀))`, a positive real. This closes the gap of
`notes/paper-fixes-from-lean.md`, item 1: `lem:lin`, `prop:noopen` (and the rest of the
near-miss theory, which is proved at the centre of a window) apply at every (NM) near-miss.
-/

open Set Metric Filter Topology

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

/-- **The recentred window.** -/
noncomputable def window : NormWindow Γ where
  η := w.η
  T := w.T
  ψ := D.ψ'
  ψs := D.ψs'
  ν := D.ν'
  ϖ := D.ϖ'
  hΓ := w.hΓ
  hη0 := w.hη0
  hη1 := w.hη1
  hT0 := w.hT0
  hT1 := w.hT1
  hηT := w.hηT
  aψ := D.aψ'
  aψs := D.aψs'
  aν := D.aν'
  aϖ := D.aϖ'
  W1ψ := fun p hp => D.W1ψ' hp
  W1ν := fun x t hp => D.W1ν' x t hp
  W1ϖ := fun x t hp => D.W1ϖ' x t hp
  W2ψ := fun p hp => D.W2ψ' hp
  W2ψs := fun p hp => D.W2ψs' hp
  W2ν := fun ξ hξ => D.W2ν' hξ
  W2ϖ := fun σ _ => D.W2ϖ' σ
  W3ψ := fun p hp => D.W3ψ' hp
  W3ν := fun p hp => D.W3ν' hp
  W3ϖ := fun p hp => D.W3ϖ' hp
  W4 := fun x t hp => D.W4' x t hp

lemma Φ00 : D.Φ (0, 0) = ((D.q : ℂ), (D.σ0 : ℂ)) := by simp [Φ, D.hφ0]

lemma E0 : D.E 0 = 1 := by simp [E, D.hθ0]

lemma g0 : D.g (lc * 0) = (w.ν ((D.q : ℂ), (D.σ0 : ℂ)))⁻¹ := by simp [g, D.hφ0]

/-- The recentred window at its centre. -/
lemma window_center : D.window.ψ (0, 0) = lc * D.c0 * w.ψ ((D.q : ℂ), (D.σ0 : ℂ)) ∧
    pξ D.window.ψ (0, 0) = lc ^ 2 * D.c0 * pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))
      * (w.ν ((D.q : ℂ), (D.σ0 : ℂ)))⁻¹ := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ Upoly w.T := ⟨mem_ball_self one_pos, mem_ball_self w.T_pos⟩
  refine ⟨?_, ?_⟩
  · show D.ψ' (0, 0) = _
    simp only [ψ', D.E0, D.Φ00]; ring
  · show pξ D.ψ' (0, 0) = _
    rw [D.pξψ' h0]
    simp only [D.E0, D.Φ00, D.g0]; ring

end RecData

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- Recentring data exist at every `(q, σ₀)` in the range of (NM), for any unit rotation. -/
theorem exists_recData {σ0 q : ℝ} (hσ0 : |σ0| ≤ w.T / 4) (hq : |q| ≤ 1 / 4) {c0 : ℂ}
    (hc0 : ‖c0‖ = 1) : ∃ D : RecData w, D.σ0 = σ0 ∧ D.q = q ∧ D.c0 = c0 := by
  obtain ⟨S, φ, -, -, -, hφ0, hφ⟩ := w.arclength hσ0 hq
  obtain ⟨θ, hθ0, hθd, hθc, hθb⟩ := w.gauge hσ0 hq
  exact ⟨{ σ0 := σ0, q := q, hσ0 := hσ0, hq := hq, φ := φ, θ := θ, c0 := c0, hc0 := hc0
           hφd := fun z hz => (hφ z hz).2.2.1
           hφm := fun z hz => (hφ z hz).1
           hφ0 := hφ0
           hφc := fun z hz => (hφ z hz).2.2.2
           hθ0 := hθ0, hθd := hθd, hθc := hθc, hθb := hθb }, rfl, rfl, rfl⟩

/-- **Normal form at a near-miss.** At a critical point `q` of `κ(·, σ₀)` with gap
`d = |ψ(q, σ₀)|`, the recentred window with `c₀ = -i d/ψ(q, σ₀)` has `ψ'(0,0) = -i (λd)` and
`∂_ξ ψ'(0,0) = b'` real and positive. -/
theorem normal_form {σ0 q : ℝ} (hσ0 : |σ0| ≤ w.T / 4) (hq : |q| ≤ 1 / 4)
    (hcrit : (star (w.ψ (q, σ0)) * pξ w.ψ (q, σ0)).re = 0) :
    ∃ D : RecData w, D.σ0 = σ0 ∧ D.q = q ∧
      D.window.ψ (0, 0) = -(((lamR * ‖w.ψ (q, σ0)‖ : ℝ) : ℂ) * Complex.I) ∧
      ∃ b' : ℝ, 0 < b' ∧ pξ D.window.ψ (0, 0) = (b' : ℂ) := by
  have hT := w.T_pos
  have hp : ((q : ℂ), (σ0 : ℂ)) ∈ Upoly w.T := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  obtain ⟨hψ0, hζ⟩ := w.W4 q σ0 hp
  set ψ0 := w.ψ (q, σ0)
  set dd := ‖ψ0‖
  have hd : 0 < dd := norm_pos_iff.2 hψ0
  set c0 : ℂ := -Complex.I * (dd : ℂ) / ψ0
  have hc0 : ‖c0‖ = 1 := by
    simp only [c0, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd, one_mul]
    exact div_self hd.ne'
  obtain ⟨D, hDσ, hDq, hDc⟩ := w.exists_recData hσ0 hq hc0
  obtain ⟨hc1, hc2⟩ := D.window_center
  rw [hDσ, hDq, hDc] at hc1 hc2
  refine ⟨D, hDσ, hDq, ?_, ?_⟩
  · rw [hc1, RecData.lc_eq]
    simp only [c0]
    field_simp
    push_cast; ring
  · -- `c₀ ∂_ξψ = -i d ∂_ξψ/ψ = -i (ψ̄ ∂_ξψ)/d = ζ/d` (as `Re(ψ̄ ∂_ξψ) = 0`)
    set a1 := pξ w.ψ (q, σ0)
    set ν0 := w.ν ((q : ℂ), (σ0 : ℂ))
    have hν0m := w.nu_bounds hp
    have hνim : ν0.im = 0 := w.W1ν q σ0 hp
    have hνre : 3 / 4 < ν0.re := by
      have h1 := w.nu_sub_one_lt (ξ := (q : ℂ)) (σ := (σ0 : ℂ)) hp
      have h2 := Complex.abs_re_le_norm (ν0 - 1)
      rw [Complex.sub_re, Complex.one_re] at h2
      rw [abs_le] at h2; linarith [h2.1]
    have hνr : ν0 = ((ν0.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hνim])
    set ζ := (star ψ0 * a1).im
    have hz : star ψ0 * a1 = ((ζ : ℝ) : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · rw [hcrit]; simp
      · simp [ζ]
    have hψψ : star ψ0 * ψ0 = ((dd ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; simp [dd]
    have key : c0 * a1 = ((ζ / dd : ℝ) : ℂ) := by
      have hψne : ψ0 ≠ 0 := hψ0
      have hsne : star ψ0 ≠ 0 := by simpa using hψne
      have hd0 : (dd : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have e1 : a1 = star ψ0 * a1 / star ψ0 := (mul_div_cancel_left₀ a1 hsne).symm
      have e2 : star ψ0 * ψ0 = (dd : ℂ) ^ 2 := by rw [hψψ]; push_cast; ring
      calc c0 * a1 = (-Complex.I * (dd : ℂ) / ψ0) * ((ζ : ℂ) * Complex.I / star ψ0) := by
            rw [e1, hz]
        _ = -(Complex.I * Complex.I) * (dd : ℂ) * (ζ : ℂ) / (star ψ0 * ψ0) := by
            field_simp
        _ = ((ζ / dd : ℝ) : ℂ) := by
            rw [e2, Complex.I_mul_I]; push_cast; field_simp
    refine ⟨NormWindow.lamR ^ 2 * (ζ / dd) / ν0.re, ?_, ?_⟩
    · rw [NormWindow.lamR]; exact div_pos (by positivity) (by linarith)
    · rw [hc2, RecData.lc_eq]
      have : (NormWindow.lamR : ℂ) ^ 2 * c0 * a1 * ν0⁻¹
          = (NormWindow.lamR : ℂ) ^ 2 * (c0 * a1) * ν0⁻¹ := by ring
      rw [this, key]
      conv_lhs => rw [hνr]
      push_cast
      ring

end NormWindow

end Untwisting
