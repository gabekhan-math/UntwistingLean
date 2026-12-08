import Mathlib
import UntwistingLean.Recentre2

/-!
# Recentring, stage 3: the recentred quadruple

The data (`RecData`): the arclength inverse `φ` (stage 1), the gauge phase `θ` (stage 2) and a unit
rotation `c₀`. With `λ = 1/32`, `Φ(ξ', σ') = (φ(λξ'), σ₀ + λ²σ')` and `g = 1/ν(φ, σ₀)` (`= φ'`):
`ψ' = λ c₀ e^{iθ} ψ∘Φ`, `ψ*' = λ c̄₀ e^{-iθ} ψ*∘Φ`, `ν' = (ν∘Φ) g(λξ')`,
`ϖ' = λ² (ϖ∘Φ - ϖ(q, σ₀ + λ²σ'))`.
This file: the domain and analyticity (by composition of one-variable analytic maps).
-/

open Set Metric Filter Topology

namespace Untwisting

/-- The data of a recentring of a window at a real point `(q, σ₀)`. -/
structure RecData {Γ : ℝ} (w : NormWindow Γ) where
  σ0 : ℝ
  q : ℝ
  hσ0 : |σ0| ≤ w.T / 4
  hq : |q| ≤ 1 / 4
  φ : ℂ → ℂ
  θ : ℂ → ℂ
  c0 : ℂ
  hc0 : ‖c0‖ = 1
  hφd : ∀ z ∈ ball (0 : ℂ) (3 / 64), HasDerivAt φ (w.ν (φ z, σ0))⁻¹ z
  hφm : ∀ z ∈ ball (0 : ℂ) (3 / 64), φ z ∈ closedBall (q : ℂ) (1 / 8)
  hφ0 : φ 0 = q
  hφc : ∀ z ∈ ball (0 : ℂ) (3 / 64), φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z)
  hθ0 : θ 0 = 0
  hθd : ∀ σ' ∈ ball (0 : ℂ) w.T, HasDerivAt θ
    (-((w.η : ℂ) * (NormWindow.lamR : ℂ) ^ 2
      * w.ϖ ((q : ℂ), (σ0 : ℂ) + (NormWindow.lamR : ℂ) ^ 2 * σ'))) σ'
  hθc : ∀ σ' ∈ ball (0 : ℂ) w.T, θ (starRingEnd ℂ σ') = starRingEnd ℂ (θ σ')
  hθb : ∀ σ' ∈ ball (0 : ℂ) w.T, ‖θ σ'‖ ≤ 1 / 5000

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

/-- `λ` as a complex number. -/
noncomputable def lc : ℂ := (NormWindow.lamR : ℂ)

lemma lc_eq : lc = (NormWindow.lamR : ℂ) := rfl

/-- The change of variables. -/
noncomputable def Φ (p : ℂ × ℂ) : ℂ × ℂ := (D.φ (lc * p.1), (D.σ0 : ℂ) + lc ^ 2 * p.2)

/-- `φ' = 1/ν(φ, σ₀)`. -/
noncomputable def g (z : ℂ) : ℂ := (w.ν (D.φ z, D.σ0))⁻¹

noncomputable def E (σ : ℂ) : ℂ := Complex.exp (Complex.I * D.θ σ)
noncomputable def Es (σ : ℂ) : ℂ := Complex.exp (-(Complex.I * D.θ σ))

noncomputable def ψ' (p : ℂ × ℂ) : ℂ := lc * D.c0 * D.E p.2 * w.ψ (D.Φ p)
noncomputable def ψs' (p : ℂ × ℂ) : ℂ := lc * starRingEnd ℂ D.c0 * D.Es p.2 * w.ψs (D.Φ p)
noncomputable def ν' (p : ℂ × ℂ) : ℂ := w.ν (D.Φ p) * D.g (lc * p.1)
noncomputable def ϖ' (p : ℂ × ℂ) : ℂ :=
  lc ^ 2 * (w.ϖ (D.Φ p) - w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))

lemma lc_norm : ‖lc‖ = 1 / 32 := by
  rw [lc_eq, Complex.norm_real, Real.norm_eq_abs, NormWindow.lamR]; norm_num

lemma lam_mem {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : lc * ξ ∈ ball (0 : ℂ) (3 / 64) := by
  rw [mem_ball, dist_zero_right, norm_mul, lc_norm]
  rw [mem_ball, dist_zero_right] at hξ; nlinarith [norm_nonneg ξ]

lemma φ_half {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 / 64)) : ‖D.φ z‖ < 1 / 2 := by
  have hm := D.hφm z hz
  rw [mem_closedBall, dist_eq_norm] at hm
  have hqn : ‖(D.q : ℂ)‖ ≤ 1 / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact D.hq
  have : ‖D.φ z‖ ≤ ‖(D.q : ℂ)‖ + ‖D.φ z - D.q‖ := by
    calc ‖D.φ z‖ = ‖(D.q : ℂ) + (D.φ z - D.q)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  linarith

lemma φ_mem1 {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 / 64)) : D.φ z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]; linarith [D.φ_half hz]

lemma σ0_mem : ((D.σ0 : ℝ) : ℂ) ∈ ball (0 : ℂ) w.T := by
  have := w.T_pos
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hσ0]

/-- `Φ` maps the new polydisc into the half window. -/
lemma Φ_mem {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : D.Φ p ∈ Upoly w.T :=
  ⟨D.φ_mem1 (lam_mem hp.1), (w.recentre_time_mem D.hσ0 hp.2).1⟩

lemma Φ_half {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    ‖(D.Φ p).1‖ < 1 / 2 ∧ ‖(D.Φ p).2‖ < w.T / 2 :=
  ⟨D.φ_half (lam_mem hp.1), (w.recentre_time_mem D.hσ0 hp.2).2⟩

omit D in
lemma ν_ne {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : w.ν p ≠ 0 := fun h => by
  have := (w.nu_bounds hp).1; rw [h, norm_zero] at this; norm_num at this

lemma φσ0_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 / 64)) : (D.φ z, ((D.σ0 : ℝ) : ℂ)) ∈ Upoly w.T :=
  ⟨D.φ_mem1 hz, D.σ0_mem⟩

-- analyticity
lemma aφ : AnalyticOnNhd ℂ D.φ (ball (0 : ℂ) (3 / 64)) :=
  DifferentiableOn.analyticOnNhd (fun z hz => (D.hφd z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball

lemma aθ : AnalyticOnNhd ℂ D.θ (ball (0 : ℂ) w.T) :=
  DifferentiableOn.analyticOnNhd (fun z hz => (D.hθd z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball

lemma aΦ : AnalyticOnNhd ℂ D.Φ (Upoly w.T) := by
  intro p hp
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => lc * p.1) p :=
    (analyticAt_const.mul analyticAt_fst)
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => D.φ (lc * p.1)) p :=
    AnalyticAt.comp (g := D.φ) (f := fun p : ℂ × ℂ => lc * p.1) (D.aφ _ (lam_mem hp.1)) h1
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => (D.σ0 : ℂ) + lc ^ 2 * p.2) p :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_snd)
  exact h2.prod h3

lemma ag : AnalyticOnNhd ℂ D.g (ball (0 : ℂ) (3 / 64)) := by
  intro z hz
  have h1 : AnalyticAt ℂ (fun z => (D.φ z, ((D.σ0 : ℝ) : ℂ))) z :=
    (D.aφ z hz).prod analyticAt_const
  exact (AnalyticAt.comp (g := w.ν) (f := fun z => (D.φ z, ((D.σ0 : ℝ) : ℂ)))
    (w.aν _ (D.φσ0_mem hz)) h1).inv (ν_ne (D.φσ0_mem hz))

lemma comp_Φ {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T)) :
    AnalyticOnNhd ℂ (fun p => F (D.Φ p)) (Upoly w.T) := fun p hp =>
  AnalyticAt.comp (g := F) (f := D.Φ) (hF _ (D.Φ_mem hp)) (D.aΦ p hp)

lemma aE : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => D.E p.2) (Upoly w.T) := fun p hp =>
  (AnalyticAt.cexp' (analyticAt_const.mul (AnalyticAt.comp (g := D.θ) (f := fun p : ℂ × ℂ => p.2)
    (D.aθ _ hp.2) analyticAt_snd)))

lemma aEs : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => D.Es p.2) (Upoly w.T) := fun p hp =>
  (AnalyticAt.cexp' ((analyticAt_const.mul (AnalyticAt.comp (g := D.θ) (f := fun p : ℂ × ℂ => p.2)
    (D.aθ _ hp.2) analyticAt_snd)).neg))

lemma aψ' : AnalyticOnNhd ℂ D.ψ' (Upoly w.T) := fun p hp =>
  ((analyticAt_const.mul (D.aE p hp)).mul (D.comp_Φ w.aψ p hp))

lemma aψs' : AnalyticOnNhd ℂ D.ψs' (Upoly w.T) := fun p hp =>
  ((analyticAt_const.mul (D.aEs p hp)).mul (D.comp_Φ w.aψs p hp))

lemma aν' : AnalyticOnNhd ℂ D.ν' (Upoly w.T) := fun p hp =>
  (D.comp_Φ w.aν p hp).mul (AnalyticAt.comp (g := D.g) (f := fun p : ℂ × ℂ => lc * p.1)
    (D.ag _ (lam_mem hp.1)) (analyticAt_const.mul analyticAt_fst))

lemma aϖ' : AnalyticOnNhd ℂ D.ϖ' (Upoly w.T) := by
  intro p hp
  have hq1 : ((D.q : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hq]
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => w.ϖ ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2)) p := by
    have hin : AnalyticAt ℂ (fun p : ℂ × ℂ => ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2)) p :=
      analyticAt_const.prod (analyticAt_const.add (analyticAt_const.mul analyticAt_snd))
    exact AnalyticAt.comp (g := w.ϖ)
      (f := fun p : ℂ × ℂ => ((D.q : ℂ), (D.σ0 : ℂ) + lc ^ 2 * p.2))
      (w.aϖ _ ⟨hq1, (w.recentre_time_mem D.hσ0 hp.2).1⟩) hin
  exact analyticAt_const.mul ((D.comp_Φ w.aϖ p hp).sub h2)

end RecData

end Untwisting
