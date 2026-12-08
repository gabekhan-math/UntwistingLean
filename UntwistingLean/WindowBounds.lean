import Mathlib
import UntwistingLean.WindowHeat

/-!
# Cauchy bounds in a window

On the half disc `|ξ| < 1/2` (all `σ ∈ D(0, T̂)`): `|ψ_ξ|, |ψ*_ξ| ≤ 6`, `|ψ_ξξ| ≤ 48`,
`3/4 ≤ |ν| ≤ 5/4`, `|ν_ξ| ≤ 5/2`, `|ϖ| ≤ 9`, and the forcing satisfies `|𝒩| ≤ 250`.
These are the uniform bounds `B` of `gap_prediction_loc` (with `ℓ' = 1/2`).
-/

open Set Metric Filter Topology

namespace Untwisting

/-- The one-variable Cauchy estimate for `∂_ξ`. -/
lemma norm_pξ_le {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {ξ σ : ℂ}
    {r M : ℝ} (hr : 0 < r) (hsub : closedBall ξ r ⊆ ball 0 1) (hσ : σ ∈ ball (0 : ℂ) T)
    (hM : ∀ z ∈ sphere ξ r, ‖F (z, σ)‖ ≤ M) : ‖pξ F (ξ, σ)‖ ≤ M / r := by
  have hd : DifferentiableOn ℂ (fun z => F (z, σ)) (closedBall ξ r) := fun z hz =>
    (hasDerivAt_slice_ξ hF ⟨hsub hz, hσ⟩).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z => F (z, σ)) (ball ξ r) := by
    apply DifferentiableOn.diffContOnCl; rw [closure_ball ξ hr.ne']; exact hd
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hM
  rwa [(hasDerivAt_slice_ξ hF ⟨hsub (mem_closedBall_self hr.le), hσ⟩).deriv] at this

lemma closedBall_sub {ξ : ℂ} {a r ρ : ℝ} (hξ : ‖ξ‖ < a) (h : a + r ≤ ρ) :
    closedBall ξ r ⊆ ball 0 ρ :=
  closedBall_subset_ball' (by rw [dist_zero_right]; linarith)

lemma mem_sphere_ball {ξ z : ℂ} {a r ρ : ℝ} (hξ : ‖ξ‖ < a) (h : a + r ≤ ρ) (hr : 0 ≤ r)
    (hz : z ∈ sphere ξ r) : z ∈ ball (0 : ℂ) ρ :=
  closedBall_sub hξ h (sphere_subset_closedBall hz)

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma dpsi_le_of {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T))
    (hB : ∀ p ∈ Upoly w.T, ‖F p‖ ≤ 3) {ξ σ : ℂ} {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hξ : ‖ξ‖ < a) (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖pξ F (ξ, σ)‖ ≤ 3 / (1 - a) := by
  have hr : 0 < 1 - a := by linarith
  exact norm_pξ_le hF hr (closedBall_sub hξ (by linarith)) hσ fun z hz =>
    hB _ ⟨mem_sphere_ball hξ (by linarith) hr.le hz, hσ⟩

/-- `|ψ_ξ| ≤ 6` on `|ξ| < 1/2`. -/
lemma dpsi_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ w.ψ (ξ, σ)‖ ≤ 6 := by
  have := w.dpsi_le_of w.aψ w.W2ψ (by norm_num) (by norm_num) hξ hσ; norm_num at this; exact this

lemma dpsis_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ w.ψs (ξ, σ)‖ ≤ 6 := by
  have := w.dpsi_le_of w.aψs w.W2ψs (by norm_num) (by norm_num) hξ hσ; norm_num at this
  exact this

/-- `|ψ_ξξ| ≤ 48` on `|ξ| < 1/2`. -/
lemma ddpsi_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ (pξ w.ψ) (ξ, σ)‖ ≤ 48 := by
  have h := norm_pξ_le (analyticOnNhd_pξ w.aψ) (by norm_num : (0 : ℝ) < 1 / 4)
    (closedBall_sub hξ (by norm_num)) hσ (M := 12) fun z hz => by
      have hz' : ‖z‖ < 3 / 4 := by
        have := mem_sphere_ball hξ (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 3 / 4) (by norm_num) hz
        rwa [mem_ball, dist_zero_right] at this
      have := w.dpsi_le_of w.aψ w.W2ψ (by norm_num) (by norm_num) hz' hσ
      norm_num at this; exact this
  norm_num at h; exact h

lemma nu_bounds {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : 3 / 4 ≤ ‖w.ν p‖ ∧ ‖w.ν p‖ ≤ 5 / 4 := by
  have h := w.nu_sub_one_lt (ξ := p.1) (σ := p.2) hp
  have h1 : ‖w.ν p‖ ≤ ‖w.ν p - 1‖ + ‖(1 : ℂ)‖ := by
    calc ‖w.ν p‖ = ‖(w.ν p - 1) + 1‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖(1 : ℂ)‖ ≤ ‖w.ν p‖ + ‖w.ν p - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖w.ν p - (w.ν p - 1)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h1 h2
  constructor <;> linarith

/-- `|ν_ξ| ≤ 5/2` on `|ξ| < 1/2`. -/
lemma dnu_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖pξ w.ν (ξ, σ)‖ ≤ 5 / 2 := by
  have h := norm_pξ_le w.aν (by norm_num : (0 : ℝ) < 1 / 2) (closedBall_sub hξ (by norm_num)) hσ
    (M := 5 / 4) fun z hz =>
      (w.nu_bounds ⟨mem_sphere_ball hξ (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1) (by norm_num) hz,
        hσ⟩).2
  norm_num at h; exact h

/-- `|ϖ| ≤ 9` on `|ξ| < 1/2`: `ϖ(0, ·) = 0` and `|ϖ_ξ| ≤ 18` there. -/
lemma varpi_le {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖w.ϖ (ξ, σ)‖ ≤ 9 := by
  have hsub : ∀ z ∈ ball (0 : ℂ) (1 / 2), (z, σ) ∈ Upoly w.T := fun z hz =>
    ⟨ball_subset_ball (by norm_num) hz, hσ⟩
  have hd : ∀ z ∈ ball (0 : ℂ) (1 / 2),
      HasDerivWithinAt (fun z => w.ϖ (z, σ)) (pξ w.ϖ (z, σ)) (ball 0 (1 / 2)) z := fun z hz =>
    (hasDerivAt_slice_ξ w.aϖ (hsub z hz)).hasDerivWithinAt
  have hb : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖pξ w.ϖ (z, σ)‖ ≤ 18 := by
    intro z hz
    have hz' : ‖z‖ < 1 / 2 := by rwa [mem_ball, dist_zero_right] at hz
    rw [w.W3ϖ _ (hsub z hz), norm_div, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have e1 := w.W2ψ _ (hsub z hz)
    have e2 := w.W2ψs _ (hsub z hz)
    have e3 := w.dpsi_le hz' hσ
    have e4 := w.dpsis_le hz' hσ
    have := norm_sub_le (w.ψs (z, σ) * pξ w.ψ (z, σ)) (w.ψ (z, σ) * pξ w.ψs (z, σ))
    rw [norm_mul, norm_mul] at this
    have : ‖w.ψs (z, σ)‖ * ‖pξ w.ψ (z, σ)‖ ≤ 3 * 6 :=
      mul_le_mul e2 e3 (norm_nonneg _) (by norm_num)
    have : ‖w.ψ (z, σ)‖ * ‖pξ w.ψs (z, σ)‖ ≤ 3 * 6 :=
      mul_le_mul e1 e4 (norm_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hξb : ξ ∈ ball (0 : ℂ) (1 / 2) := by rwa [mem_ball, dist_zero_right]
  have := (convex_ball (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hξb
  rw [w.W2ϖ σ hσ, sub_zero, sub_zero] at this
  linarith

/-- `|𝒩| ≤ 250` at real points with `|x| < 1/2`. -/
lemma forcing_le {x t : ℝ} (hx : |x| < 1 / 2) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    |w.forcing (x, t)| ≤ 250 := by
  set p : ℂ × ℂ := ((x : ℂ), (t : ℂ))
  have hξ : ‖(x : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hσ := hp.2
  obtain ⟨n1, n2⟩ := w.nu_bounds hp
  have hν0 : w.ν p ≠ 0 := by intro h; rw [h, norm_zero] at n1; norm_num at n1
  have hinv : ‖(w.ν p)⁻¹‖ ≤ 4 / 3 := by
    rw [norm_inv]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ ‖(w.ν p)⁻¹‖ := norm_nonneg _
  have e1 := w.ddpsi_le hξ hσ
  have e2 := w.dnu_le hξ hσ
  have e3 := w.dpsi_le hξ hσ
  have e4 := w.W2ψ p hp
  have e5 := w.W2ψs p hp
  have e6 := w.varpi_le hξ hσ
  have hη := w.hη0
  have hη1 := w.hη1
  -- the three terms
  have t1 : ‖((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p‖ ≤ 25 / 9 * 48 := by
    rw [norm_mul]
    have : ‖(w.ν p)⁻¹ ^ 2 - 1‖ ≤ 25 / 9 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_one]; nlinarith
    exact mul_le_mul this e1 (norm_nonneg _) (by norm_num)
  have t2 : ‖(w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p‖ ≤ (4 / 3) ^ 3 * (5 / 2) * 6 := by
    rw [norm_mul, norm_mul, norm_pow]
    have : ‖(w.ν p)⁻¹‖ ^ 3 ≤ (4 / 3) ^ 3 := pow_le_pow_left₀ hinv0 hinv 3
    have := mul_le_mul this e2 (norm_nonneg _) (by norm_num)
    exact mul_le_mul this e3 (norm_nonneg _) (by norm_num)
  have t3 : ‖(w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p‖ ≤ 1 * 18 * 3 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    have : ‖w.ψ p * w.ψs p + Complex.I * w.ϖ p‖ ≤ 18 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have : ‖w.ψ p‖ * ‖w.ψs p‖ ≤ 3 * 3 := mul_le_mul e4 e5 (norm_nonneg _) (by norm_num)
      linarith
    have := mul_le_mul hη1 this (norm_nonneg _) (by norm_num)
    exact mul_le_mul this e4 (norm_nonneg _) (by norm_num)
  have hs := norm_sub_le (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p)
    ((w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p)
  have ha := norm_add_le (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p
    - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p) ((w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p)
  have hi := Complex.abs_im_le_norm (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p
    - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p
    + (w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p)
  unfold forcing
  have : (25 / 9 * 48 : ℝ) + (4 / 3) ^ 3 * (5 / 2) * 6 + 1 * 18 * 3 ≤ 250 := by norm_num
  linarith

end NormWindow

end Untwisting
