import Mathlib
import UntwistingLean.Recentre3

/-!
# Recentring, stage 3b: derivatives of the recentred quadruple

Chain rule along slices (`pξ_eq`, `pσ_eq`: an analytic function's partial derivative is its slice
derivative). With `u = λξ'`, `h = ν(φ(u), σ₀)`, `g = 1/h = φ'(u)`, `g' = -ν_ξ(φ(u), σ₀) g / h²`:
`∂_ξ' ψ' = λ c₀ E ψ_ξ(Φ) λ g`, `∂_ξ' ψ*' = λ c̄₀ E* ψ*_ξ(Φ) λ g`, `∂_ξ' ν' = ν_ξ(Φ) λ g · g + ν(Φ) λ g'`,
`∂_ξ' ϖ' = λ² ϖ_ξ(Φ) λ g`, `∂_σ' ψ' = λ c₀ (E iθ' ψ(Φ) + E ψ_σ(Φ) λ²)`, `∂_σ' ν' = ν_σ(Φ) λ² g`.
-/

open Set Metric Filter Topology

namespace Untwisting

lemma pξ_eq {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {p : ℂ × ℂ} {X : ℂ}
    (hp : p ∈ Upoly T) (h : HasDerivAt (fun z => F (z, p.2)) X p.1) : pξ F p = X :=
  (hasDerivAt_slice_ξ hF (ξ := p.1) (σ := p.2) hp).unique h

lemma pσ_eq {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {p : ℂ × ℂ} {X : ℂ}
    (hp : p ∈ Upoly T) (h : HasDerivAt (fun u => F (p.1, u)) X p.2) : pσ F p = X :=
  (hasDerivAt_slice_σ hF (ξ := p.1) (σ := p.2) hp).unique h

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

lemma hasDerivAt_lam (z : ℂ) : HasDerivAt (fun z : ℂ => lc * z) lc z := by
  simpa using (hasDerivAt_id z).const_mul lc

lemma hasDerivAt_time (σ : ℂ) :
    HasDerivAt (fun σ : ℂ => (D.σ0 : ℂ) + lc ^ 2 * σ) (lc ^ 2) σ := by
  simpa using ((hasDerivAt_id σ).const_mul (lc ^ 2)).const_add (D.σ0 : ℂ)

/-- The space slice of `Φ`: `z ↦ φ(λz)`, derivative `λ g(λz)`. -/
lemma hasDerivAt_φlam {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun z => D.φ (lc * z)) (D.g (lc * z) * lc) z :=
  (D.hφd _ (lam_mem hz)).comp z (hasDerivAt_lam z)

/-- `g' = -ν_ξ(φ, σ₀) g / h²`. -/
lemma hasDerivAt_g {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 / 64)) :
    HasDerivAt D.g (-(pξ w.ν (D.φ z, D.σ0) * D.g z) / w.ν (D.φ z, D.σ0) ^ 2) z := by
  have h1 : HasDerivAt (fun z => w.ν (D.φ z, D.σ0)) (pξ w.ν (D.φ z, D.σ0) * D.g z) z :=
    (hasDerivAt_slice_ξ w.aν (D.φσ0_mem hz)).comp z (D.hφd z hz)
  exact h1.inv (ν_ne (D.φσ0_mem hz))

/-- Space slices through `Φ`: `z ↦ F(Φ(z, σ))` has derivative `F_ξ(Φ) λ g(λz)`. -/
lemma hasDerivAt_FΦ_ξ {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T)) {p : ℂ × ℂ}
    (hp : p ∈ Upoly w.T) :
    HasDerivAt (fun z => F (D.Φ (z, p.2))) (pξ F (D.Φ p) * (D.g (lc * p.1) * lc)) p.1 := by
  have h1 : HasDerivAt (fun u => F (u, (D.Φ p).2)) (pξ F (D.Φ p)) (D.φ (lc * p.1)) :=
    hasDerivAt_slice_ξ hF (ξ := (D.Φ p).1) (σ := (D.Φ p).2) (D.Φ_mem hp)
  exact h1.comp p.1 (D.hasDerivAt_φlam hp.1)

set_option maxHeartbeats 2000000 in
/-- Time slices through `Φ`: `u ↦ F(Φ(ξ, u))` has derivative `F_σ(Φ) λ²`. -/
lemma hasDerivAt_FΦ_σ {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T)) {p : ℂ × ℂ}
    (hp : p ∈ Upoly w.T) :
    HasDerivAt (fun u => F (D.Φ (p.1, u))) (pσ F (D.Φ p) * lc ^ 2) p.2 := by
  have hΦ : D.Φ p = (D.φ (lc * p.1), (D.σ0 : ℂ) + lc ^ 2 * p.2) := rfl
  have h1 : HasDerivAt (fun u => F (D.φ (lc * p.1), u)) (pσ F (D.Φ p))
      ((D.σ0 : ℂ) + lc ^ 2 * p.2) := by
    have hm := D.Φ_mem hp
    rw [hΦ] at hm ⊢
    exact hasDerivAt_slice_σ hF hm
  have e : (fun u => F (D.Φ (p.1, u)))
      = (fun u => F (D.φ (lc * p.1), u)) ∘ (fun u => (D.σ0 : ℂ) + lc ^ 2 * u) := rfl
  rw [e]
  exact h1.comp p.2 (D.hasDerivAt_time p.2)

lemma hasDerivAt_E {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) w.T) :
    HasDerivAt D.E (D.E σ * (Complex.I * -((w.η : ℂ) * lc ^ 2
      * w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * σ)))) σ := by
  have := ((D.hθd σ hσ).const_mul Complex.I).cexp
  rw [← lc_eq] at this
  exact this.congr_deriv (by simp only [E])

-- the partial derivatives
lemma pξψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ D.ψ' p = lc * D.c0 * D.E p.2 * (pξ w.ψ (D.Φ p) * (D.g (lc * p.1) * lc)) := by
  refine pξ_eq D.aψ' hp ?_
  change HasDerivAt (fun z => lc * D.c0 * D.E p.2 * w.ψ (D.Φ (z, p.2))) _ _
  exact (D.hasDerivAt_FΦ_ξ w.aψ hp).const_mul (lc * D.c0 * D.E p.2)

lemma pξψs' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ D.ψs' p = lc * starRingEnd ℂ D.c0 * D.Es p.2 * (pξ w.ψs (D.Φ p) * (D.g (lc * p.1) * lc)) := by
  refine pξ_eq D.aψs' hp ?_
  change HasDerivAt (fun z => lc * starRingEnd ℂ D.c0 * D.Es p.2 * w.ψs (D.Φ (z, p.2))) _ _
  exact (D.hasDerivAt_FΦ_ξ w.aψs hp).const_mul (lc * starRingEnd ℂ D.c0 * D.Es p.2)

lemma pξν' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ D.ν' p = pξ w.ν (D.Φ p) * (D.g (lc * p.1) * lc) * D.g (lc * p.1)
      + w.ν (D.Φ p) * (-(pξ w.ν (D.φ (lc * p.1), D.σ0) * D.g (lc * p.1))
        / w.ν (D.φ (lc * p.1), D.σ0) ^ 2 * lc) := by
  refine pξ_eq D.aν' hp ?_
  have h2 : HasDerivAt (fun z => D.g (lc * z)) (-(pξ w.ν (D.φ (lc * p.1), D.σ0) * D.g (lc * p.1))
      / w.ν (D.φ (lc * p.1), D.σ0) ^ 2 * lc) p.1 :=
    (D.hasDerivAt_g (lam_mem hp.1)).comp p.1 (hasDerivAt_lam p.1)
  change HasDerivAt (fun z => w.ν (D.Φ (z, p.2)) * D.g (lc * z)) _ _
  exact (D.hasDerivAt_FΦ_ξ w.aν hp).mul h2

lemma pξϖ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ D.ϖ' p = lc ^ 2 * (pξ w.ϖ (D.Φ p) * (D.g (lc * p.1) * lc)) := by
  refine pξ_eq D.aϖ' hp ?_
  change HasDerivAt (fun z => lc ^ 2 * (w.ϖ (D.Φ (z, p.2))
    - w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))) _ _
  have := ((D.hasDerivAt_FΦ_ξ w.aϖ hp).sub_const
    (w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))).const_mul (lc ^ 2)
  simpa using this

lemma pσψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ D.ψ' p = lc * D.c0 * (D.E p.2 * (Complex.I * -((w.η : ℂ) * lc ^ 2
      * w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))) * w.ψ (D.Φ p)
      + D.E p.2 * (pσ w.ψ (D.Φ p) * lc ^ 2)) := by
  refine pσ_eq D.aψ' hp ?_
  have h := (D.hasDerivAt_E hp.2).mul (D.hasDerivAt_FΦ_σ w.aψ hp)
  have h2 : HasDerivAt (fun u => lc * D.c0 * (D.E u * w.ψ (D.Φ (p.1, u))))
      (lc * D.c0 * (D.E p.2 * (Complex.I * -((w.η : ℂ) * lc ^ 2
      * w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))) * w.ψ (D.Φ (p.1, p.2))
      + D.E p.2 * (pσ w.ψ (D.Φ p) * lc ^ 2))) p.2 := h.const_mul (lc * D.c0)
  change HasDerivAt (fun u => lc * D.c0 * D.E u * w.ψ (D.Φ (p.1, u))) _ _
  refine (h2.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  ring

lemma pσν' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ D.ν' p = pσ w.ν (D.Φ p) * lc ^ 2 * D.g (lc * p.1) := by
  refine pσ_eq D.aν' hp ?_
  change HasDerivAt (fun u => w.ν (D.Φ (p.1, u)) * D.g (lc * p.1)) _ _
  exact (D.hasDerivAt_FΦ_σ w.aν hp).mul_const (D.g (lc * p.1))

end RecData

end Untwisting
