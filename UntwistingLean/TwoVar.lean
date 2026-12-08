import UntwistingLean.Window

/-!
# Holomorphic functions of two variables: iterated time derivatives

Generic facts for `F : ℂ × ℂ → ℂ` analytic on an open set `U`, used to derive the recursions of
`thm:nagumo` from the window equations (W3):
* `pξ_pσ_comm`: `∂_ξ ∂_σ F = ∂_σ ∂_ξ F` (symmetry of the second derivative), and its iterate
  `pξ_iter_comm`: `∂_ξ ∂_σ^l F = ∂_σ^l ∂_ξ F`;
* `slice_iter`: the `l`-th derivative of the time slice `s ↦ F(z, s)` is `∂_σ^l F(z, s)`;
* `iter_mul`: the Leibniz rule for `∂_σ^l (F G)`;
* `deriv_slice_ξ`, `deriv2_slice_ξ`: space derivatives of a space slice are `∂_ξ F`, `∂_ξ² F`.
-/

open Metric Set Filter Topology

namespace Untwisting

section
variable {U : Set (ℂ × ℂ)} {F G : ℂ × ℂ → ℂ}

lemma anξ (hF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (pξ F) U := by
  have h2 : AnalyticOnNhd ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (1, 0)) univ :=
    ContinuousLinearMap.analyticOnNhd (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))) univ
  exact h2.comp hF.fderiv (mapsTo_univ _ _)

lemma anσ (hF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (pσ F) U := by
  have h2 : AnalyticOnNhd ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) univ :=
    ContinuousLinearMap.analyticOnNhd (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))) univ
  exact h2.comp hF.fderiv (mapsTo_univ _ _)

lemma anσ_iter (hF : AnalyticOnNhd ℂ F U) (l : ℕ) : AnalyticOnNhd ℂ (pσ^[l] F) U := by
  induction l with
  | zero => exact hF
  | succ l ih => rw [Function.iterate_succ_apply']; exact anσ ih

lemma pσ_congr (hU : IsOpen U) (h : ∀ q ∈ U, F q = G q) : ∀ q ∈ U, pσ F q = pσ G q := by
  intro q hq
  have : F =ᶠ[𝓝 q] G := Filter.mem_of_superset (hU.mem_nhds hq) h
  simp only [pσ, this.fderiv_eq]

lemma pξ_congr (hU : IsOpen U) (h : ∀ q ∈ U, F q = G q) : ∀ q ∈ U, pξ F q = pξ G q := by
  intro q hq
  have : F =ᶠ[𝓝 q] G := Filter.mem_of_superset (hU.mem_nhds hq) h
  simp only [pξ, this.fderiv_eq]

lemma pσ_iter_congr (hU : IsOpen U) (h : ∀ q ∈ U, F q = G q) (l : ℕ) :
    ∀ q ∈ U, (pσ^[l] F) q = (pσ^[l] G) q := by
  induction l with
  | zero => exact h
  | succ l ih =>
    simp only [Function.iterate_succ_apply']
    exact pσ_congr hU ih

lemma fderiv_apply_const {p : ℂ × ℂ} (hd : DifferentiableAt ℂ (fderiv ℂ F) p) (v w : ℂ × ℂ) :
    fderiv ℂ (fun q => fderiv ℂ F q v) p w = fderiv ℂ (fderiv ℂ F) p w v := by
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- `∂_ξ ∂_σ F = ∂_σ ∂_ξ F` for analytic `F`. -/
lemma pξ_pσ_comm (hF : AnalyticOnNhd ℂ F U) {p : ℂ × ℂ} (hp : p ∈ U) :
    pξ (pσ F) p = pσ (pξ F) p := by
  have hd : DifferentiableAt ℂ (fderiv ℂ F) p := (hF.fderiv p hp).differentiableAt
  have hs := (hF p hp).contDiffAt.isSymmSndFDerivAt_of_omega (𝕜 := ℂ)
  show fderiv ℂ (fun q => fderiv ℂ F q (0, 1)) p (1, 0) = fderiv ℂ (fun q => fderiv ℂ F q (1, 0)) p (0, 1)
  rw [fderiv_apply_const hd, fderiv_apply_const hd]
  exact hs _ _

/-- `∂_ξ ∂_σ^l F = ∂_σ^l ∂_ξ F` on `U`. -/
lemma pξ_iter_comm (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (l : ℕ) :
    ∀ q ∈ U, pξ (pσ^[l] F) q = (pσ^[l] (pξ F)) q := by
  induction l with
  | zero => intro q _; rfl
  | succ l ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    rw [pξ_pσ_comm (anσ_iter hF l) hq]
    exact pσ_congr hU ih q hq

lemma hasDerivAt_slice_σ' (hF : AnalyticOnNhd ℂ F U) {z s : ℂ} (hp : (z, s) ∈ U) :
    HasDerivAt (fun r => F (z, r)) (pσ F (z, s)) s :=
  (hF _ hp).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id s))

lemma hasDerivAt_slice_ξ' (hF : AnalyticOnNhd ℂ F U) {z s : ℂ} (hp : (z, s) ∈ U) :
    HasDerivAt (fun r => F (r, s)) (pξ F (z, s)) z :=
  (hF _ hp).differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z s))

/-- The `l`-th derivative of the time slice is `∂_σ^l F`. -/
lemma slice_iter (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (l : ℕ) :
    ∀ z s, (z, s) ∈ U → iteratedDeriv l (fun r => F (z, r)) s = (pσ^[l] F) (z, s) := by
  induction l with
  | zero => intro z s _; simp
  | succ l ih =>
    intro z s hp
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hopen : IsOpen {r : ℂ | (z, r) ∈ U} := hU.preimage (by fun_prop)
    have heq : iteratedDeriv l (fun r => F (z, r)) =ᶠ[𝓝 s] fun r => (pσ^[l] F) (z, r) :=
      Filter.mem_of_superset (hopen.mem_nhds hp) fun r hr => ih z r hr
    rw [heq.deriv_eq]
    exact (hasDerivAt_slice_σ' (anσ_iter hF l) hp).deriv

lemma analyticAt_slice_σ (hF : AnalyticOnNhd ℂ F U) {z s : ℂ} (hp : (z, s) ∈ U) :
    AnalyticAt ℂ (fun r => F (z, r)) s :=
  (hF _ hp).comp (f := fun r : ℂ => (z, r)) (by fun_prop)

/-- Leibniz in time: `∂_σ^l (F G) = ∑ C(l, i) ∂_σ^i F ∂_σ^{l-i} G`. -/
lemma iter_mul (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U) (l : ℕ)
    {z s : ℂ} (hp : (z, s) ∈ U) :
    (pσ^[l] (fun q => F q * G q)) (z, s) = ∑ i ∈ Finset.range (l + 1),
      (l.choose i : ℂ) * (pσ^[i] F) (z, s) * (pσ^[l - i] G) (z, s) := by
  have hFG : AnalyticOnNhd ℂ (fun q => F q * G q) U := fun q hq => (hF q hq).mul (hG q hq)
  rw [← slice_iter hU hFG l z s hp]
  rw [iteratedDeriv_fun_mul (analyticAt_slice_σ hF hp).contDiffAt
    (analyticAt_slice_σ hG hp).contDiffAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slice_iter hU hF i z s hp, slice_iter hU hG (l - i) z s hp]

lemma deriv_slice_ξ (hF : AnalyticOnNhd ℂ F U) {z s : ℂ} (hp : (z, s) ∈ U) :
    deriv (fun r => F (r, s)) z = pξ F (z, s) :=
  (hasDerivAt_slice_ξ' hF hp).deriv

lemma deriv2_slice_ξ (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) {z s : ℂ} (hp : (z, s) ∈ U) :
    deriv (deriv (fun r => F (r, s))) z = pξ (pξ F) (z, s) := by
  have hopen : IsOpen {r : ℂ | (r, s) ∈ U} := hU.preimage (by fun_prop)
  have heq : deriv (fun r => F (r, s)) =ᶠ[𝓝 z] fun r => pξ F (r, s) :=
    Filter.mem_of_superset (hopen.mem_nhds hp) fun r hr => deriv_slice_ξ hF hr
  rw [heq.deriv_eq]
  exact deriv_slice_ξ (anξ hF) hp

end

end Untwisting
