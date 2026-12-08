import Mathlib
import UntwistingLean.WindowHolo
import UntwistingLean.FastRareAll

/-!
# Fast openings of one branch are rare, in a window

For the branch `ξ(σ)` of `NormWindow.holo` through `(q, σ_c)`, put `ρ = r'/8` and
`g(σ) = κ(ξ(σ), σ)` at real times. On `[σ_c - ρ, σ_c + 2ρ]`, `g > 0` (W4), `g` is continuous, and
`G(σ) = F(ξ(σ), σ)` is holomorphic on the `6ρ`-thickening (which lies in `D(σ_c, r')`), equals
`g²` at real times, and is bounded by `9`. So `fastrare_all` gives
`|{σ ∈ [σ_c - ρ, σ_c + ρ] : g ≤ θ, g opens fast}| ≤ (7 log₂(72/θ²) + 40) c√θ`
(`NormWindow.branch_fastrare`).
-/

open MeasureTheory Set Metric Filter Topology

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- The working domain of `holo` lies in the half window. -/
lemma holo_dom {q σc : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4) :
    (∀ z ∈ closedBall (q : ℂ) (w.holoR q σc), ‖z‖ < 1 / 2) ∧
    (∀ u ∈ ball (σc : ℂ) (w.holoR' q σc), ‖u‖ < w.T / 2) := by
  have hT := w.T_pos
  have hT1 := w.hT1
  set a := w.holoA q σc
  set M := w.holoM
  have hM : M = 2304 / w.T := rfl
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2304 : 2304 ≤ M := by rw [hM, le_div_iff₀ hT]; nlinarith
  have hqn : ‖(q : ℂ)‖ ≤ 1 / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hσn : ‖(σc : ℂ)‖ ≤ w.T / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hσcb : (σc : ℂ) ∈ ball (0 : ℂ) w.T := by rw [mem_ball, dist_zero_right]; linarith
  have ha288 : ‖a‖ ≤ 288 := w.c2 (by linarith) hσcb
  have hr32 : w.holoR q σc ≤ 1 / 32 := by
    show ‖a‖ / (4 * M) ≤ 1 / 32
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr'T : w.holoR' q σc ≤ w.T / 32 := by
    refine (min_le_left _ _).trans ?_
    show ‖a‖ / (4 * M) ≤ w.T / 32
    rw [hM, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  constructor
  · intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖(q : ℂ)‖ + ‖z - q‖ := by
      calc ‖z‖ = ‖(q : ℂ) + (z - q)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  · intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have : ‖u‖ ≤ ‖(σc : ℂ)‖ + ‖u - σc‖ := by
      calc ‖u‖ = ‖(σc : ℂ) + (u - σc)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith

lemma holo_mem {q σc : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4) {z u : ℂ}
    (hz : z ∈ closedBall (q : ℂ) (w.holoR q σc)) (hu : u ∈ ball (σc : ℂ) (w.holoR' q σc)) :
    (z, u) ∈ Upoly w.T := by
  have hT := w.T_pos
  obtain ⟨h1, h2⟩ := w.holo_dom hq hσc
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_zero_right]; linarith [h1 z hz]
  · rw [mem_ball, dist_zero_right]; linarith [h2 u hu]

/-- The thickening of `[σ_c - ρ, σ_c + 2ρ]` by `6ρ` lies in `D(σ_c, 8ρ)`. -/
lemma thickening_sub {σc ρ : ℝ} (hρ : 0 < ρ) :
    thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc (σc - ρ) (σc + ρ + ρ)) ⊆ ball (σc : ℂ) (8 * ρ) := by
  intro z hz
  obtain ⟨y, ⟨x, hx, rfl⟩, hzy⟩ := mem_thickening_iff.1 hz
  rw [mem_ball, dist_eq_norm]
  have hxσ : ‖((x : ℂ) - σc)‖ ≤ 2 * ρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  rw [dist_eq_norm] at hzy
  calc ‖z - σc‖ = ‖(z - x) + ((x : ℂ) - σc)‖ := by ring_nf
    _ ≤ ‖z - x‖ + ‖(x : ℂ) - σc‖ := norm_add_le _ _
    _ < 6 * ρ + 2 * ρ := by linarith
    _ = 8 * ρ := by ring

set_option maxHeartbeats 8000000 in
/-- **One branch: fast openings are rare.** -/
theorem branch_fastrare {q σc θ c : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) (hr' : 0 < w.holoR' q σc)
    (hcρ : c * Real.sqrt θ ≤ w.holoR' q σc / 8)
    {ξf : ℂ → ℂ} (hξd : DifferentiableOn ℂ ξf (ball (σc : ℂ) (w.holoR' q σc)))
    (hξm : ∀ σ ∈ ball (σc : ℂ) (w.holoR' q σc), ξf σ ∈ closedBall (q : ℂ) (w.holoR q σc))
    (hξr : ∀ σ ∈ ball (σc : ℂ) (w.holoR' q σc), σ.im = 0 → (ξf σ).im = 0) :
    volume {σ ∈ Icc (σc - w.holoR' q σc / 8) (σc + w.holoR' q σc / 8) |
        ‖w.ψ (ξf σ, σ)‖ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt ‖w.ψ (ξf σ, σ)‖),
          2 * ‖w.ψ (ξf σ, σ)‖ < ‖w.ψ (ξf (σ + h : ℝ), (σ + h : ℝ))‖}
      ≤ ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (c * Real.sqrt θ)) := by
  set r' := w.holoR' q σc
  set ρ := r' / 8
  have hρ : 0 < ρ := by positivity
  have h8 : 8 * ρ = r' := by simp only [ρ]; ring
  have hI : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), (x : ℂ) ∈ ball (σc : ℂ) r' := by
    intro x hx
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- the branch point at a real time is a real point of the window
  have hrealpt : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ),
      ξf x = (((ξf x).re : ℝ) : ℂ) ∧ ((((ξf x).re : ℝ) : ℂ), (x : ℂ)) ∈ Upoly w.T := by
    intro x hx
    have hreq : ξf x = (((ξf x).re : ℝ) : ℂ) :=
      (Complex.ext (by simp) (by simp [hξr _ (hI x hx) (Complex.ofReal_im x)])).trans rfl
    refine ⟨hreq, ?_⟩
    rw [← hreq]
    exact w.holo_mem hq hσc (hξm _ (hI x hx)) (hI x hx)
  set g : ℝ → ℝ := fun σ => ‖w.ψ (ξf σ, σ)‖
  have hgpos : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), 0 < g x := by
    intro x hx
    obtain ⟨hreq, hm⟩ := hrealpt x hx
    simp only [g]; rw [hreq]
    exact norm_pos_iff.2 (w.W4 _ _ hm).1
  have hgc : ContinuousOn g (Icc (σc - ρ) (σc + ρ + ρ)) := by
    intro x hx
    have hxb := hI x hx
    have h1 : ContinuousAt (fun σ : ℝ => ξf σ) x :=
      ((hξd.differentiableAt (isOpen_ball.mem_nhds hxb)).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    have h2 : ContinuousAt w.ψ (ξf x, (x : ℂ)) :=
      (w.aψ _ (w.holo_mem hq hσc (hξm _ hxb) hxb)).continuousAt
    have h3 : ContinuousAt (fun σ : ℝ => (ξf σ, (σ : ℂ))) x :=
      h1.prodMk Complex.continuous_ofReal.continuousAt
    exact (continuous_norm.continuousAt.comp
      (ContinuousAt.comp (g := w.ψ) (f := fun σ : ℝ => (ξf σ, (σ : ℂ))) h2 h3)).continuousWithinAt
  set G : ℂ → ℂ := fun σ => w.Fk (ξf σ, σ)
  have hsub := thickening_sub (σc := σc) hρ
  rw [h8] at hsub
  have hGd : DifferentiableOn ℂ G (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc (σc - ρ) (σc + ρ + ρ))) := by
    refine DifferentiableOn.mono ?_ hsub
    intro σ hσ
    have hp := w.holo_mem hq hσc (hξm σ hσ) hσ
    have hF := (w.aFk _ hp).differentiableAt
    have hξ := (hξd.differentiableAt (isOpen_ball.mem_nhds hσ))
    have h3 : DifferentiableAt ℂ (fun σ => (ξf σ, σ)) σ := hξ.prodMk differentiableAt_id
    exact (DifferentiableAt.comp (g := w.Fk) (f := fun σ => (ξf σ, σ)) σ hF h3).differentiableWithinAt
  have hGg : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), G x = ((g x ^ 2 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hreq, hm⟩ := hrealpt x hx
    simp only [G, g]; rw [hreq]; exact w.Fk_real hm
  have hGM : ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc (σc - ρ) (σc + ρ + ρ)), ‖G z‖ ≤ 9 :=
    fun z hz => w.Fk_le (w.holo_mem hq hσc (hξm z (hsub hz)) (hsub hz))
  have := fastrare_all (a := σc - ρ) (b := σc + ρ) hθ hθ1 hρ (by norm_num) (by linarith) hc hcρ
    hgpos hgc hGd hGg hGM
  exact this

/-- At real points `∂_ξ ψ* = conj ∂_ξ ψ` (from (W1)). -/
lemma pξ_psis_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    pξ w.ψs (x, t) = starRingEnd ℂ (pξ w.ψ (x, t)) := by
  have h1 : HasDerivAt (fun z => w.ψs (z, t)) (pξ w.ψs (x, t)) x := hasDerivAt_slice_ξ w.aψs hp
  have h2 := (hasDerivAt_slice_ξ w.aψ hp).conj_conj
  rw [Complex.conj_ofReal] at h2
  have heq : (fun z => w.ψs (z, (t : ℂ))) =ᶠ[𝓝 (x : ℂ)]
      (starRingEnd ℂ ∘ (fun z => w.ψ (z, (t : ℂ))) ∘ starRingEnd ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hp.1] with z hz
    rw [w.W1ψ (z, (t : ℂ)) ⟨hz, hp.2⟩]
    simp [Complex.conj_ofReal]
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- At real points `∂_ξ F = 2 Re(ψ̄ ψ_ξ)`, so the zeros of `∂_ξ F` are the critical points of
`κ²`, the minima used by `min_persist`. -/
lemma pξFk_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    pξ w.Fk (x, t) = ((2 * (star (w.ψ (x, t)) * pξ w.ψ (x, t)).re : ℝ) : ℂ) := by
  have h := (hasDerivAt_slice_ξ w.aψ hp).mul (hasDerivAt_slice_ξ w.aψs hp)
  have hF : HasDerivAt (fun z => w.Fk (z, t)) (pξ w.Fk (x, t)) x := hasDerivAt_slice_ξ w.aFk hp
  rw [hF.unique h, w.pξ_psis_real hp, w.psis_real hp]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma crit_iff {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    pξ w.Fk (x, t) = 0 ↔ (star (w.ψ (x, t)) * pξ w.ψ (x, t)).re = 0 := by
  rw [w.pξFk_real hp, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

end NormWindow

end Untwisting
