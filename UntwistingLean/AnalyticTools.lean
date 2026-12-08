import UntwistingLean.AnalyticCore

/-!
# Complex derivatives at real points

For `G : ℂ × ℂ → ℂ` analytic on an open set: `∂_ξ G`, `∂_σ G` are analytic; the mixed partials
commute; and at a real point, `∂_ξ G` and `∂_σ G` are the derivatives of the restrictions of `G`
to real lines.
-/

open Set Metric Filter Topology

namespace Untwisting

variable {G : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}

lemma analyticAt_apply_fderiv {p : ℂ × ℂ} (hG : AnalyticAt ℂ G p) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun q => fderiv ℂ G q v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hG.fderiv

lemma AnalyticOnNhd.pξ (hG : AnalyticOnNhd ℂ G U) : AnalyticOnNhd ℂ (pξ G) U :=
  fun p hp => analyticAt_apply_fderiv (hG p hp) (1, 0)

lemma AnalyticOnNhd.pσ (hG : AnalyticOnNhd ℂ G U) : AnalyticOnNhd ℂ (pσ G) U :=
  fun p hp => analyticAt_apply_fderiv (hG p hp) (0, 1)

lemma fderiv_apply_fderiv {p : ℂ × ℂ} (hG : AnalyticAt ℂ G p) (v w : ℂ × ℂ) :
    fderiv ℂ (fun q => fderiv ℂ G q v) p w = fderiv ℂ (fderiv ℂ G) p w v := by
  have hd : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) p) p :=
    hG.fderiv.differentiableAt.hasFDerivAt
  have := hd.clm_apply (hasFDerivAt_const v p)
  rw [this.fderiv]
  simp

/-- The mixed partials of an analytic function commute. -/
lemma pξ_pσ {p : ℂ × ℂ} (hG : AnalyticAt ℂ G p) : pξ (pσ G) p = pσ (pξ G) p := by
  unfold pξ pσ
  rw [fderiv_apply_fderiv hG, fderiv_apply_fderiv hG]
  exact (hG.contDiffAt.isSymmSndFDerivAt_of_omega).eq _ _

/-- At a real point, `∂_ξ G` is the derivative along the real `ξ`-line. -/
lemma hasDerivAt_ξ {ξ t : ℝ} (hG : DifferentiableAt ℂ G ((ξ : ℂ), (t : ℂ))) :
    HasDerivAt (fun s : ℝ => G ((s : ℂ), (t : ℂ))) (pξ G ((ξ : ℂ), (t : ℂ))) ξ := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ), (t : ℂ))) ((1 : ℂ), (0 : ℂ)) ξ := by
    have := (Complex.ofRealCLM.hasDerivAt (x := ξ)).prodMk (hasDerivAt_const ξ (t : ℂ))
    simpa using this
  have := (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ξ h1
  unfold pξ; exact this

/-- At a real point, `∂_σ G` is the derivative along the real `σ`-line. -/
lemma hasDerivAt_σ {ξ t : ℝ} (hG : DifferentiableAt ℂ G ((ξ : ℂ), (t : ℂ))) :
    HasDerivAt (fun s : ℝ => G ((ξ : ℂ), (s : ℂ))) (pσ G ((ξ : ℂ), (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((ξ : ℂ), (s : ℂ))) ((0 : ℂ), (1 : ℂ)) t := by
    have := (hasDerivAt_const t (ξ : ℂ)).prodMk (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa using this
  have := (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
  unfold pσ; exact this

/-- Real points of an open set form an open set of each real line. -/
lemma eventually_real_ξ (hU : IsOpen U) {ξ t : ℝ} (h : ((ξ : ℂ), (t : ℂ)) ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 ξ, ((s : ℂ), (t : ℂ)) ∈ U :=
  ((Complex.continuous_ofReal.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (hU.mem_nhds h))

lemma eventually_real_σ (hU : IsOpen U) {ξ t : ℝ} (h : ((ξ : ℂ), (t : ℂ)) ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 t, ((ξ : ℂ), (s : ℂ)) ∈ U :=
  ((continuous_const.prodMk Complex.continuous_ofReal).continuousAt.preimage_mem_nhds
    (hU.mem_nhds h))

end Untwisting
