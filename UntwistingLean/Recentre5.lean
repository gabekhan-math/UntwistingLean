import Mathlib
import UntwistingLean.Recentre4

/-!
# Recentring, stage 3c: the system (W3) for the recentred quadruple

`Es = E⁻¹`, `c̄₀ = c₀⁻¹`, `g = h⁻¹` turn (W3) into rational identities; the `ν_ξ(φ, σ₀)` terms
cancel (the arclength Laplacian is invariant) and the gauge term removes `ϖ(q, ·)`.
-/

open Set Metric Filter Topology

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

lemma Es_eq (σ : ℂ) : D.Es σ = (D.E σ)⁻¹ := by
  simp only [Es, E, Complex.exp_neg]

lemma E_ne (σ : ℂ) : D.E σ ≠ 0 := Complex.exp_ne_zero _

lemma conj_c0 : starRingEnd ℂ D.c0 = D.c0⁻¹ := by
  have h := D.hc0
  have h0 : D.c0 ≠ 0 := fun h' => by rw [h', norm_zero] at h; norm_num at h
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

lemma c0_ne : D.c0 ≠ 0 := fun h' => by have := D.hc0; rw [h', norm_zero] at this; norm_num at this

omit D in
lemma lc_ne : lc ≠ 0 := by rw [lc_eq, NormWindow.lamR]; norm_num

lemma g_eq (z : ℂ) : D.g z = (w.ν (D.φ z, D.σ0))⁻¹ := rfl

/-- `∂_ξ' ∂_ξ' ψ'`. -/
lemma pξpξψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ (pξ D.ψ') p = lc * D.c0 * D.E p.2 * (pξ (pξ w.ψ) (D.Φ p) * (D.g (lc * p.1) * lc)
      * (D.g (lc * p.1) * lc) + pξ w.ψ (D.Φ p) * (-(pξ w.ν (D.φ (lc * p.1), D.σ0) * D.g (lc * p.1))
        / w.ν (D.φ (lc * p.1), D.σ0) ^ 2 * lc * lc)) := by
  refine pξ_eq (analyticOnNhd_pξ D.aψ') hp ?_
  have h2 : HasDerivAt (fun z => D.g (lc * z) * lc) (-(pξ w.ν (D.φ (lc * p.1), D.σ0)
      * D.g (lc * p.1)) / w.ν (D.φ (lc * p.1), D.σ0) ^ 2 * lc * lc) p.1 :=
    ((D.hasDerivAt_g (lam_mem hp.1)).comp p.1 (hasDerivAt_lam p.1)).mul_const lc
  have h := ((D.hasDerivAt_FΦ_ξ (analyticOnNhd_pξ w.aψ) hp).mul h2).const_mul (lc * D.c0 * D.E p.2)
  refine h.congr_of_eventuallyEq ?_
  have hU : Upoly w.T ∈ 𝓝 p := (isOpen_Upoly _).mem_nhds hp
  have hc : Continuous fun z : ℂ => (z, p.2) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hU)] with z hz
  exact D.pξψ' hz

/-- (W3) for `ψ'`. -/
theorem W3ψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ D.ψ' p = (D.ν' p)⁻¹ ^ 2 * pξ (pξ D.ψ') p - (D.ν' p)⁻¹ ^ 3 * pξ D.ν' p * pξ D.ψ' p
      + w.η * (D.ψ' p * D.ψs' p + Complex.I * D.ϖ' p) * D.ψ' p := by
  have hΦ := D.Φ_mem hp
  have hold := w.W3ψ _ hΦ
  have hn : w.ν (D.Φ p) ≠ 0 := ν_ne hΦ
  have hh : w.ν (D.φ (lc * p.1), D.σ0) ≠ 0 := ν_ne (D.φσ0_mem (lam_mem hp.1))
  rw [D.pσψ' hp, D.pξpξψ' hp, D.pξν' hp, D.pξψ' hp, hold]
  simp only [ν', ψ', ψs', ϖ', D.Es_eq, D.conj_c0, D.g_eq]
  have hE := D.E_ne p.2
  have hc := D.c0_ne
  have hl : lc ≠ 0 := lc_ne
  field_simp
  ring

/-- (W3) for `ν'`. -/
theorem W3ν' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ D.ν' p = -(w.η * (D.ψ' p * D.ψs' p * D.ν' p)) := by
  have hold := w.W3ν _ (D.Φ_mem hp)
  rw [D.pσν' hp, hold]
  simp only [ν', ψ', ψs', D.Es_eq, D.conj_c0]
  have hE := D.E_ne p.2
  have hc := D.c0_ne
  field_simp

/-- (W3) for `ϖ'`. -/
theorem W3ϖ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ D.ϖ' p = (D.ψs' p * pξ D.ψ' p - D.ψ' p * pξ D.ψs' p) / (2 * Complex.I) := by
  have hold := w.W3ϖ _ (D.Φ_mem hp)
  rw [D.pξϖ' hp, hold, D.pξψ' hp, D.pξψs' hp]
  simp only [ψ', ψs', D.Es_eq, D.conj_c0]
  have hE := D.E_ne p.2
  have hc := D.c0_ne
  field_simp

end RecData

end Untwisting
