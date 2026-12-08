import Mathlib
import UntwistingLean.Recentre

/-!
# Recentring, stage 2: the gauge phase and the domain

With scale `λ = 1/32`, the new variables `p' = (ξ', σ') ∈ Û` correspond to
`Φ(p') = (φ(λξ'), σ₀ + λ²σ')`, which lies in the half window (`recentre_mem`). The gauge phase `θ`
solves `θ' = -ηλ² ϖ(q, σ₀ + λ²σ')`, `θ(0) = 0`; it is real on the reals (so `θ(σ̄') = conj θ(σ')`)
and `|θ| ≤ λ²/5`, so `|e^{±iθ}| ≤ 2` (`gauge`).
-/

open Set Metric Filter Topology

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- The scale of the recentred window. -/
noncomputable def lamR : ℝ := 1 / 32

lemma recentre_time_mem {σ0 : ℝ} (hσ0 : |σ0| ≤ w.T / 4) {σ' : ℂ} (hσ' : σ' ∈ ball (0 : ℂ) w.T) :
    (σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ' ∈ ball (0 : ℂ) w.T ∧ ‖(σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ'‖ < w.T / 2 := by
  have hT := w.T_pos
  have h1 : ‖(σ0 : ℂ)‖ ≤ w.T / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖σ'‖ < w.T := by rwa [mem_ball, dist_zero_right] at hσ'
  have h3 : ‖(lamR : ℂ) ^ 2 * σ'‖ ≤ w.T / 1024 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, lamR]; norm_num; linarith
  have h4 : ‖(σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ'‖ ≤ ‖(σ0 : ℂ)‖ + ‖(lamR : ℂ) ^ 2 * σ'‖ := norm_add_le _ _
  refine ⟨?_, by linarith⟩
  rw [mem_ball, dist_zero_right]; linarith

set_option maxHeartbeats 8000000 in
/-- The gauge phase. -/
theorem gauge {σ0 q : ℝ} (hσ0 : |σ0| ≤ w.T / 4) (hq : |q| ≤ 1 / 4) :
    ∃ θ : ℂ → ℂ, θ 0 = 0 ∧
      (∀ σ' ∈ ball (0 : ℂ) w.T, HasDerivAt θ
        (-((w.η : ℂ) * (lamR : ℂ) ^ 2 * w.ϖ ((q : ℂ), (σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ'))) σ') ∧
      (∀ σ' ∈ ball (0 : ℂ) w.T, θ (starRingEnd ℂ σ') = starRingEnd ℂ (θ σ')) ∧
      ∀ σ' ∈ ball (0 : ℂ) w.T, ‖θ σ'‖ ≤ 1 / 5000 := by
  have hT := w.T_pos
  have hqn : ‖(q : ℂ)‖ < 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqb : (q : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; linarith
  set g : ℂ → ℂ := fun σ' => -((w.η : ℂ) * (lamR : ℂ) ^ 2 * w.ϖ ((q : ℂ), (σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ'))
  have hgd : ∀ σ' ∈ ball (0 : ℂ) w.T, DifferentiableAt ℂ g σ' := by
    intro σ' hσ'
    have hm := (w.recentre_time_mem hσ0 hσ').1
    have h1 : HasDerivAt (fun σ' : ℂ => (σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ') ((lamR : ℂ) ^ 2) σ' := by
      simpa using ((hasDerivAt_id σ').const_mul ((lamR : ℂ) ^ 2)).const_add (σ0 : ℂ)
    have h2 := (hasDerivAt_slice_σ w.aϖ (ξ := (q : ℂ)) ⟨hqb, hm⟩).comp σ' h1
    exact ((h2.const_mul _).neg).differentiableAt
  have hgD : DifferentiableOn ℂ g (ball (0 : ℂ) w.T) := fun σ' hσ' =>
    (hgd σ' hσ').differentiableWithinAt
  obtain ⟨θ, hθ0, hθ⟩ := hgD.isExactOn_ball.with_val_at 0 0
  have hgb : ∀ σ' ∈ ball (0 : ℂ) w.T, ‖g σ'‖ ≤ 9 * w.η / 1024 := by
    intro σ' hσ'
    have hm := w.recentre_time_mem hσ0 hσ'
    have hv := w.varpi_le hqn hm.1
    have hl : ‖(lamR : ℂ) ^ 2‖ = 1 / 1024 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, lamR]; norm_num
    simp only [g, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w.hη0, hl]
    have := w.hη1; have := w.hη0
    nlinarith [norm_nonneg (w.ϖ ((q : ℂ), (σ0 : ℂ) + (lamR : ℂ) ^ 2 * σ'))]
  refine ⟨θ, hθ0, hθ, ?_, ?_⟩
  · -- realness on the reals
    have hθreal : ∀ x : ℝ, ((x : ℂ) ∈ ball (((0 : ℝ) : ℂ)) w.T) → (θ x).im = 0 := by
      intro x hx
      have hx' : |x| < w.T := by
        rwa [Complex.ofReal_zero, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hx
      have hmb : ∀ t : ℝ, |t| < w.T → (t : ℂ) ∈ ball (0 : ℂ) w.T := fun t ht => by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
      have hsub : ∀ t ∈ uIcc 0 x, |t| < w.T := fun t ht => by
        rcases le_total 0 x with h | h
        · rw [uIcc_of_le h] at ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, abs_lt.1 hx']
        · rw [uIcc_of_ge h] at ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, abs_lt.1 hx']
      have hd : ∀ t ∈ uIcc 0 x, HasDerivWithinAt (fun t : ℝ => (θ t).im) ((g t).im) (uIcc 0 x) t :=
        fun t ht => (hasDerivAt_im (hθ _ (hmb t (hsub t ht))).comp_ofReal).hasDerivWithinAt
      have hb : ∀ t ∈ uIcc 0 x, ‖(g t).im‖ ≤ 0 := by
        intro t ht
        have hm := w.recentre_time_mem hσ0 (hmb t (hsub t ht))
        have hreal : ((σ0 : ℂ) + (lamR : ℂ) ^ 2 * (t : ℂ)) = ((σ0 + lamR ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring
        have := w.W1ϖ q (σ0 + lamR ^ 2 * t) (by rw [← hreal]; exact ⟨hqb, hm.1⟩)
        have hϖr : (w.ϖ ((q : ℂ), (σ0 : ℂ) + (lamR : ℂ) ^ 2 * (t : ℂ))).im = 0 := by
          rw [hreal]; exact this
        have hl2 : ((lamR : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
        rw [norm_le_zero_iff]
        simp only [g]
        simp [Complex.mul_im, hϖr, hl2]
      have := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
        right_mem_uIcc
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Complex.ofReal_zero, hθ0, Complex.zero_im] at this
      exact this
    have := reflect_of_real (c := 0) (R := w.T) hT
      (fun z hz => (hθ z (by simpa using hz)).differentiableAt.differentiableWithinAt) hθreal
    intro σ' hσ'
    exact this σ' (by simpa using hσ')
  · intro σ' hσ'
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) w.T := mem_ball_self hT
    have := mvt_ball (c := 0) (R := w.T) (x := 0) (y := σ') (g := θ) (g' := g)
      (fun z hz => hθ z hz) hgb h0 hσ'
    rw [hθ0, sub_zero, sub_zero] at this
    have hσn : ‖σ'‖ < w.T := by rwa [mem_ball, dist_zero_right] at hσ'
    have hT1 := w.hT1
    have hηT := w.hηT
    have hη0 := w.hη0
    calc ‖θ σ'‖ ≤ 9 * w.η / 1024 * ‖σ'‖ := this
      _ ≤ 9 * w.η / 1024 * w.T := by gcongr
      _ = 9 / 1024 * (w.η * w.T) := by ring
      _ ≤ 9 / 1024 * (1 / 45) := by gcongr
      _ ≤ 1 / 5000 := by norm_num

end NormWindow

end Untwisting
