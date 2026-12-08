import Mathlib

/-!
# Normalised windows (`def:window`, the class `𝔈(η)`)

A normalised window is a quadruple `(ψ, ψ*, ν, ϖ)` of holomorphic (= analytic) functions of
`p = (ξ, σ)` on the polydisc `Û = D(0,1) × D(0,T̂)`, with (W1) real structure, (W2) bounds and
normalisation, (W3) the intrinsic system, (W4) twistedness. Partial derivatives are
`∂_ξ F = DF·(1,0)` and `∂_σ F = DF·(0,1)` (`pξ`, `pσ`).

First consequences:
* `analyticOnNhd_pξ`, `hasDerivAt_slice_ξ`, `hasDerivAt_slice_σ`, and the real slices
  (`hasDerivAt_real_ξ`, `hasDerivAt_real_σ`);
* `nu_sub_one_le`: `|ν - 1| ≤ e^{9η|σ|} - 1` (Grönwall along `t ↦ tσ`), and `nu_sub_one_lt`:
  `|ν - 1| < 1/4` on `Û`.
-/

open Set Metric Filter Topology

namespace Untwisting

/-- The polydisc `Û = D(0,1) × D(0,T)`. -/
noncomputable def Upoly (T : ℝ) : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) T

lemma isOpen_Upoly (T : ℝ) : IsOpen (Upoly T) := isOpen_ball.prod isOpen_ball

/-- `∂_ξ F`. -/
noncomputable def pξ (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := fderiv ℂ F p (1, 0)

/-- `∂_σ F`. -/
noncomputable def pσ (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := fderiv ℂ F p (0, 1)

/-- A normalised window (`def:window`). -/
structure NormWindow (Γ : ℝ) where
  η : ℝ
  T : ℝ
  (ψ ψs ν ϖ : ℂ × ℂ → ℂ)
  hΓ : 2 ≤ Γ
  hη0 : 0 ≤ η
  hη1 : η ≤ 1
  hT0 : 1 / (300 * Real.log Γ) ≤ T
  hT1 : T ≤ 1
  hηT : η * T ≤ 1 / 45
  aψ : AnalyticOnNhd ℂ ψ (Upoly T)
  aψs : AnalyticOnNhd ℂ ψs (Upoly T)
  aν : AnalyticOnNhd ℂ ν (Upoly T)
  aϖ : AnalyticOnNhd ℂ ϖ (Upoly T)
  /-- (W1) -/
  W1ψ : ∀ p ∈ Upoly T, ψs p = starRingEnd ℂ (ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2))
  W1ν : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Upoly T → (ν (x, t)).im = 0
  W1ϖ : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Upoly T → (ϖ (x, t)).im = 0
  /-- (W2) -/
  W2ψ : ∀ p ∈ Upoly T, ‖ψ p‖ ≤ 3
  W2ψs : ∀ p ∈ Upoly T, ‖ψs p‖ ≤ 3
  W2ν : ∀ ξ ∈ ball (0 : ℂ) 1, ν (ξ, 0) = 1
  W2ϖ : ∀ σ ∈ ball (0 : ℂ) T, ϖ (0, σ) = 0
  /-- (W3) -/
  W3ψ : ∀ p ∈ Upoly T, pσ ψ p = (ν p)⁻¹ ^ 2 * pξ (pξ ψ) p - (ν p)⁻¹ ^ 3 * pξ ν p * pξ ψ p
    + η * (ψ p * ψs p + Complex.I * ϖ p) * ψ p
  W3ν : ∀ p ∈ Upoly T, pσ ν p = -(η * (ψ p * ψs p * ν p))
  W3ϖ : ∀ p ∈ Upoly T, pξ ϖ p = (ψs p * pξ ψ p - ψ p * pξ ψs p) / (2 * Complex.I)
  /-- (W4) -/
  W4 : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Upoly T →
    ψ (x, t) ≠ 0 ∧ 0 < (star (ψ (x, t)) * pξ ψ (x, t)).im

section partials
variable {F : ℂ × ℂ → ℂ} {T : ℝ}

lemma analyticOnNhd_pξ (hF : AnalyticOnNhd ℂ F (Upoly T)) : AnalyticOnNhd ℂ (pξ F) (Upoly T) := by
  have h1 := hF.fderiv
  have h2 : AnalyticOnNhd ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (1, 0)) univ :=
    ContinuousLinearMap.analyticOnNhd (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))) univ
  exact h2.comp h1 (mapsTo_univ _ _)

lemma analyticOnNhd_pσ (hF : AnalyticOnNhd ℂ F (Upoly T)) : AnalyticOnNhd ℂ (pσ F) (Upoly T) := by
  have h1 := hF.fderiv
  have h2 : AnalyticOnNhd ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) univ :=
    ContinuousLinearMap.analyticOnNhd (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))) univ
  exact h2.comp h1 (mapsTo_univ _ _)

lemma hasFDerivAt_of_mem (hF : AnalyticOnNhd ℂ F (Upoly T)) {p : ℂ × ℂ} (hp : p ∈ Upoly T) :
    HasFDerivAt F (fderiv ℂ F p) p :=
  (hF p hp).differentiableAt.hasFDerivAt

lemma hasDerivAt_slice_ξ (hF : AnalyticOnNhd ℂ F (Upoly T)) {ξ σ : ℂ} (hp : (ξ, σ) ∈ Upoly T) :
    HasDerivAt (fun z => F (z, σ)) (pξ F (ξ, σ)) ξ :=
  (hasFDerivAt_of_mem hF hp).comp_hasDerivAt ξ ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ σ))

lemma hasDerivAt_slice_σ (hF : AnalyticOnNhd ℂ F (Upoly T)) {ξ σ : ℂ} (hp : (ξ, σ) ∈ Upoly T) :
    HasDerivAt (fun w => F (ξ, w)) (pσ F (ξ, σ)) σ :=
  (hasFDerivAt_of_mem hF hp).comp_hasDerivAt σ ((hasDerivAt_const σ ξ).prodMk (hasDerivAt_id σ))

lemma hasDerivAt_real_ξ (hF : AnalyticOnNhd ℂ F (Upoly T)) {x t : ℝ}
    (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly T) :
    HasDerivAt (fun y : ℝ => F (y, t)) (pξ F (x, t)) x :=
  (hasDerivAt_slice_ξ hF hp).comp_ofReal

lemma hasDerivAt_real_σ (hF : AnalyticOnNhd ℂ F (Upoly T)) {x t : ℝ}
    (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly T) :
    HasDerivAt (fun r : ℝ => F (x, r)) (pσ F (x, t)) t :=
  (hasDerivAt_slice_σ hF hp).comp_ofReal

end partials

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma mem_segment {ξ σ : ℂ} (hp : (ξ, σ) ∈ Upoly w.T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ξ, (t : ℂ) * σ) ∈ Upoly w.T := by
  refine ⟨hp.1, ?_⟩
  have h2 := hp.2
  rw [mem_ball, dist_zero_right] at h2 ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖σ‖ ≤ 1 * ‖σ‖ := by gcongr; exact ht.2
    _ = ‖σ‖ := one_mul _
    _ < w.T := h2

/-- `|ν - 1| ≤ e^{9η|σ|} - 1` on `Û`, by Grönwall along the segment `t ↦ tσ`. -/
theorem nu_sub_one_le {ξ σ : ℂ} (hp : (ξ, σ) ∈ Upoly w.T) :
    ‖w.ν (ξ, σ) - 1‖ ≤ Real.exp (9 * w.η * ‖σ‖) - 1 := by
  set K := 9 * w.η * ‖σ‖
  have hK : 0 ≤ K := by have := w.hη0; positivity
  set f : ℝ → ℂ := fun t => w.ν (ξ, (t : ℂ) * σ) - 1
  set a : ℝ → ℂ := fun t => -(w.η * (w.ψ (ξ, (t : ℂ) * σ) * w.ψs (ξ, (t : ℂ) * σ))) * σ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (a t * (f t + 1)) t := by
    intro t ht
    have hm := w.mem_segment hp ht
    have hin : HasDerivAt (fun t : ℝ => (t : ℂ) * σ) σ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const σ
    have := ((hasDerivAt_slice_σ w.aν hm).comp t hin).sub_const 1
    refine this.congr_deriv ?_
    rw [w.W3ν _ hm]
    simp only [a, f, sub_add_cancel]
    ring
  have hcont : ContinuousOn f (Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ K := by
    intro t ht
    have hm := w.mem_segment hp ht
    simp only [a, K, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg w.hη0]
    have h1 := w.W2ψ _ hm
    have h2 := w.W2ψs _ hm
    have : ‖w.ψ (ξ, (t : ℂ) * σ)‖ * ‖w.ψs (ξ, (t : ℂ) * σ)‖ ≤ 9 := by
      nlinarith [norm_nonneg (w.ψ (ξ, (t : ℂ) * σ)), norm_nonneg (w.ψs (ξ, (t : ℂ) * σ))]
    have := w.hη0
    have : 0 ≤ ‖σ‖ := norm_nonneg _
    nlinarith
  have h0 : ‖f 0‖ ≤ 0 := by
    simp only [f, Complex.ofReal_zero, zero_mul]
    rw [w.W2ν ξ hp.1, sub_self, norm_zero]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖a t * (f t + 1)‖ ≤ K * ‖f t‖ + K := by
    intro t ht
    have := ha t (Ico_subset_Icc_self ht)
    rw [norm_mul]
    calc ‖a t‖ * ‖f t + 1‖ ≤ K * (‖f t‖ + 1) :=
          mul_le_mul this ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) hK
      _ = K * ‖f t‖ + K := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0 hbound 1
    ⟨zero_le_one, le_rfl⟩
  have hf1 : f 1 = w.ν (ξ, σ) - 1 := by simp [f]
  rw [hf1, sub_zero] at hg
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · rw [← hK0, gronwallBound_K0] at hg
    simp only [zero_add, zero_mul] at hg
    rw [← hK0, Real.exp_zero, sub_self]; exact hg
  · rw [gronwallBound_of_K_ne_0 hKpos.ne'] at hg
    rw [div_self hKpos.ne'] at hg
    simpa using hg

/-- `|ν - 1| < 1/4` on `Û`. -/
theorem nu_sub_one_lt {ξ σ : ℂ} (hp : (ξ, σ) ∈ Upoly w.T) : ‖w.ν (ξ, σ) - 1‖ < 1 / 4 := by
  refine (w.nu_sub_one_le hp).trans_lt ?_
  have hσ : ‖σ‖ < w.T := by have := hp.2; rwa [mem_ball, dist_zero_right] at this
  have h1 : 9 * w.η * ‖σ‖ ≤ 1 / 5 := by
    have := w.hηT; have := w.hη0
    nlinarith [norm_nonneg σ]
  have h2 : Real.exp (1 / 5) < 5 / 4 := by
    have he := Real.exp_one_lt_d9
    have e5 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hc
    push Not at hc
    have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hc 5
    rw [e5] at this
    norm_num at this
    linarith
  have := Real.exp_le_exp.2 h1
  linarith

end NormWindow

end Untwisting
