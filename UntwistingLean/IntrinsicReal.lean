import UntwistingLean.AnalyticTools

/-!
# lem:intrinsic at real points

`RealCore`: holomorphic `ψ, ψ*, ν, ϖ` on an open set `U` whose real points have times in `(0, ω)`,
with `ψ* = conj ψ(conj ·)`, matched at real points to the flow in the arclength chart at time `t'`:
`|ψ| = κ`, `Im(ψ̄ ψ_ξ) = N κ² τ`, `ν = N := ν(x,t)/ν(x,t')`, and the gauge term
`ϖ = Im(ψ̄ ψ_σ)/κ² - (2τ κ_s/κ + τ_s)`. From these and (F1), (F2) we derive, at real points,
the three equations of the complexified intrinsic system (W3).
-/

open Set Metric Filter Topology

namespace Untwisting

/-- The Frenet factor `B = κ_s/κ + iτ` along the arclength chart. -/
noncomputable def chartB (Φ : OmegaFlow) (x0 t' r t : ℝ) : ℂ :=
  ((Φ.κs (Φ.chart x0 t' r) t / Φ.κ (Φ.chart x0 t' r) t : ℝ) : ℂ)
    + Complex.I * ((Φ.τ (Φ.chart x0 t' r) t : ℝ) : ℂ)

/-- The hypotheses of the analytic core at one centre `(x₀, t')`, on an open set `U`. -/
structure RealCore (Φ : OmegaFlow) (x0 t' : ℝ) (U : Set (ℂ × ℂ)) (ψ ψs ν ϖ : ℂ × ℂ → ℂ) : Prop where
  ht' : t' ∈ Ico 0 Φ.ω
  hU : IsOpen U
  hUt : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ U → t ∈ Ioo 0 Φ.ω
  aψ : AnalyticOnNhd ℂ ψ U
  aψs : AnalyticOnNhd ℂ ψs U
  aν : AnalyticOnNhd ℂ ν U
  aϖ : AnalyticOnNhd ℂ ϖ U
  hconj : ∀ p ∈ U, ψs p = starRingEnd ℂ (ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2))
  I1 : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ U → ‖ψ (s, t)‖ = Φ.κ (Φ.chart x0 t' s) t
  I2 : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ U → (star (ψ (s, t)) * pξ ψ (s, t)).im
    = Φ.ν (Φ.chart x0 t' s) t / Φ.ν (Φ.chart x0 t' s) t'
      * (Φ.κ (Φ.chart x0 t' s) t ^ 2 * Φ.τ (Φ.chart x0 t' s) t)
  I3 : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ U →
    ν (s, t) = ((Φ.ν (Φ.chart x0 t' s) t / Φ.ν (Φ.chart x0 t' s) t' : ℝ) : ℂ)
  I4 : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ U →
    ϖ (s, t) = (((star (ψ (s, t)) * pσ ψ (s, t)).im / Φ.κ (Φ.chart x0 t' s) t ^ 2
      - (2 * Φ.τ (Φ.chart x0 t' s) t * (Φ.κs (Φ.chart x0 t' s) t / Φ.κ (Φ.chart x0 t' s) t)
        + Φ.τs (Φ.chart x0 t' s) t) : ℝ) : ℂ)

namespace RealCore
variable {Φ : OmegaFlow} {x0 t' : ℝ} {U : Set (ℂ × ℂ)} {ψ ψs ν ϖ : ℂ × ℂ → ℂ}
  (R : RealCore Φ x0 t' U ψ ψs ν ϖ)
include R

/-- Shorthand for the material point of the chart. -/
local notation "X" s => Φ.chart x0 t' s

lemma time_mem {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) : t ∈ Ico 0 Φ.ω :=
  ⟨(R.hUt s t h).1.le, (R.hUt s t h).2⟩

lemma kappa_pos {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) : 0 < Φ.κ (X s) t :=
  Φ.hκ _ _ (R.time_mem h)

lemma N_pos {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    0 < Φ.ν (X s) t / Φ.ν (X s) t' :=
  div_pos (Φ.hν _ _ (R.time_mem h)) (Φ.hν _ _ R.ht')

/-- `ψ* = ψ̄` at real points. -/
lemma psis_real {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    ψs (s, t) = starRingEnd ℂ (ψ (s, t)) := by
  rw [R.hconj _ h]; simp

/-- `ψ ψ̄ = κ²` at real points. -/
lemma mul_conj_eq {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    ψ (s, t) * starRingEnd ℂ (ψ (s, t)) = ((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, R.I1 s t h]

lemma psi_ne {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) : ψ (s, t) ≠ 0 := by
  intro h0
  have := R.I1 s t h
  rw [h0, norm_zero] at this
  exact (R.kappa_pos h).ne' this.symm

/-- The derivative of `κ(x(s), t)` in the chart: `N κ_s`. -/
lemma hasDerivAt_kappa_ξ {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    HasDerivAt (fun r => Φ.κ (X r) t)
      (Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κs (X s) t) s := by
  have := (Φ.hxκ (X s) t (R.time_mem h)).comp s (OmegaFlow.hasDerivAt_chart R.ht' s)
  rw [show Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κs (X s) t
      = Φ.ν (X s) t * Φ.κs (X s) t * (1 / Φ.ν (X s) t') by ring]
  exact this

/-- **`ψ_ξ = ψ N (κ_s/κ + iτ)` at real points.** -/
lemma pξ_psi {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pξ ψ (s, t) = ψ (s, t) * ((Φ.ν (X s) t / Φ.ν (X s) t' : ℝ) : ℂ)
      * (((Φ.κs (X s) t / Φ.κ (X s) t : ℝ) : ℂ) + Complex.I * ((Φ.τ (X s) t : ℝ) : ℂ)) := by
  set N := Φ.ν (X s) t / Φ.ν (X s) t'
  set κ := Φ.κ (X s) t
  have hκ := R.kappa_pos h
  -- the real part of `ψ̄ ψ_ξ`, by differentiating `ψ ψ̄ = κ²` along the real line
  have hd := hasDerivAt_ξ (R.aψ _ h).differentiableAt
  have hg : HasDerivAt (fun r : ℝ => ψ (r, t) * starRingEnd ℂ (ψ (r, t)))
      (pξ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) + ψ (s, t) * starRingEnd ℂ (pξ ψ (s, t))) s :=
    hd.mul hd.star
  have hk : HasDerivAt (fun r : ℝ => ((Φ.κ (X r) t ^ 2 : ℝ) : ℂ))
      (((2 * κ * (N * Φ.κs (X s) t)) : ℝ) : ℂ) s := by
    have := ((R.hasDerivAt_kappa_ξ h).pow 2).ofReal_comp
    convert this using 2; push_cast; ring
  have heq : (fun r : ℝ => ψ (r, t) * starRingEnd ℂ (ψ (r, t))) =ᶠ[𝓝 s]
      fun r : ℝ => ((Φ.κ (X r) t ^ 2 : ℝ) : ℂ) := by
    filter_upwards [eventually_real_ξ R.hU h] with r hr
    exact R.mul_conj_eq hr
  have hu := hg.unique (hk.congr_of_eventuallyEq heq)
  set z := starRingEnd ℂ (ψ (s, t)) * pξ ψ (s, t)
  have hre : z.re = κ * (N * Φ.κs (X s) t) := by
    have e : pξ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) + ψ (s, t) * starRingEnd ℂ (pξ ψ (s, t))
        = ((2 * z.re : ℝ) : ℂ) := by
      rw [show ψ (s, t) * starRingEnd ℂ (pξ ψ (s, t)) = starRingEnd ℂ z by simp [z, mul_comm]]
      rw [show pξ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) = z by simp [z, mul_comm]]
      rw [Complex.add_conj]
    rw [e] at hu
    have := congrArg Complex.re hu
    simp only [Complex.ofReal_re] at this
    linarith
  have him : z.im = N * (κ ^ 2 * Φ.τ (X s) t) := R.I2 s t h
  have hz : z = ((κ * (N * Φ.κs (X s) t) : ℝ) : ℂ) + ((N * (κ ^ 2 * Φ.τ (X s) t) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.mk_eq_add_mul_I, ← hre, ← him]
  -- solve for `ψ_ξ`
  have hmc := R.mul_conj_eq h
  have hκc : ((κ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hκ 2).ne'
  have key : ((κ ^ 2 : ℝ) : ℂ) * pξ ψ (s, t) = ψ (s, t) * z := by
    rw [← hmc]; simp only [z]; ring
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [hz] at key
  apply mul_left_cancel₀ hκc
  rw [key]
  push_cast
  field_simp

/-- The gauge constant `c = 2τ κ_s/κ + τ_s` at a real point. -/
local notation "cg" s ", " t => (2 * Φ.τ (Φ.chart x0 t' s) t * (Φ.κs (Φ.chart x0 t' s) t /
  Φ.κ (Φ.chart x0 t' s) t) + Φ.τs (Φ.chart x0 t' s) t)

/-- `ϖ` is real at real points. -/
lemma varpi_real {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    ϖ (s, t) = (((ϖ (s, t)).re : ℝ) : ℂ) := by
  rw [R.I4 s t h, Complex.ofReal_re]

/-- **`ψ_σ = ψ (κ_t/κ + i(ϖ + c))` at real points**, with `κ_t = κ_ss + κ³ - κτ²`. -/
lemma pσ_psi {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pσ ψ (s, t) = ψ (s, t) * ((((Φ.κss (X s) t + Φ.κ (X s) t ^ 3 - Φ.κ (X s) t * Φ.τ (X s) t ^ 2)
      / Φ.κ (X s) t : ℝ) : ℂ) + Complex.I * (ϖ (s, t) + (((cg s, t) : ℝ) : ℂ))) := by
  set κ := Φ.κ (X s) t
  set kt := Φ.κss (X s) t + κ ^ 3 - κ * Φ.τ (X s) t ^ 2
  have hκ := R.kappa_pos h
  have hd := hasDerivAt_σ (R.aψ _ h).differentiableAt
  have hg : HasDerivAt (fun r : ℝ => ψ (s, r) * starRingEnd ℂ (ψ (s, r)))
      (pσ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) + ψ (s, t) * starRingEnd ℂ (pσ ψ (s, t))) t :=
    hd.mul hd.star
  have hk : HasDerivAt (fun r : ℝ => ((Φ.κ (X s) r ^ 2 : ℝ) : ℂ)) (((2 * κ * kt) : ℝ) : ℂ) t := by
    have := ((Φ.hF2κ (X s) t (R.hUt s t h)).pow 2).ofReal_comp
    convert this using 2; push_cast; ring
  have heq : (fun r : ℝ => ψ (s, r) * starRingEnd ℂ (ψ (s, r))) =ᶠ[𝓝 t]
      fun r : ℝ => ((Φ.κ (X s) r ^ 2 : ℝ) : ℂ) := by
    filter_upwards [eventually_real_σ R.hU h] with r hr
    exact R.mul_conj_eq hr
  have hu := hg.unique (hk.congr_of_eventuallyEq heq)
  have hw : ϖ (s, t) + (((cg s, t) : ℝ) : ℂ)
      = (((starRingEnd ℂ (ψ (s, t)) * pσ ψ (s, t)).im / κ ^ 2 : ℝ) : ℂ) := by
    rw [R.I4 s t h, show star (ψ (↑s, ↑t)) = starRingEnd ℂ (ψ (↑s, ↑t)) from rfl]; push_cast; ring
  set z := starRingEnd ℂ (ψ (s, t)) * pσ ψ (s, t)
  have hre : z.re = κ * kt := by
    have e : pσ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) + ψ (s, t) * starRingEnd ℂ (pσ ψ (s, t))
        = ((2 * z.re : ℝ) : ℂ) := by
      rw [show ψ (s, t) * starRingEnd ℂ (pσ ψ (s, t)) = starRingEnd ℂ z by simp [z, mul_comm]]
      rw [show pσ ψ (s, t) * starRingEnd ℂ (ψ (s, t)) = z by simp [z, mul_comm]]
      rw [Complex.add_conj]
    rw [e] at hu
    have := congrArg Complex.re hu
    simp only [Complex.ofReal_re] at this
    linarith
  have hz : z = ((κ * kt : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.mk_eq_add_mul_I, ← hre]
  have hmc := R.mul_conj_eq h
  have hκc : ((κ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hκ 2).ne'
  have key : ((κ ^ 2 : ℝ) : ℂ) * pσ ψ (s, t) = ψ (s, t) * z := by
    rw [← hmc]; simp only [z]; ring
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [hw]
  rw [hz] at key
  apply mul_left_cancel₀ hκc
  rw [key]
  push_cast
  field_simp

/-- **`ν_σ = -κ² ν` at real points** (F1). -/
lemma pσ_nu {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pσ ν (s, t) = -((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) * ν (s, t) := by
  have hd := hasDerivAt_σ (R.aν _ h).differentiableAt
  have hk : HasDerivAt (fun r : ℝ => ((Φ.ν (X s) r / Φ.ν (X s) t' : ℝ) : ℂ))
      (((-Φ.κ (X s) t ^ 2 * Φ.ν (X s) t / Φ.ν (X s) t' : ℝ)) : ℂ) t :=
    ((Φ.hF1 (X s) t (R.hUt s t h)).div_const _).ofReal_comp
  have heq : (fun r : ℝ => ν (s, r)) =ᶠ[𝓝 t] fun r : ℝ => ((Φ.ν (X s) r / Φ.ν (X s) t' : ℝ) : ℂ) := by
    filter_upwards [eventually_real_σ R.hU h] with r hr
    exact R.I3 s r hr
  rw [hd.unique (hk.congr_of_eventuallyEq heq), R.I3 s t h]
  push_cast; ring

/-- Derivatives along the chart: `d/ds f(x(s), t) = N f'` when `∂_x f = ν f'`. -/
lemma chart_deriv {s t : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf : HasDerivAt (fun x => f x t) (Φ.ν (X s) t * f' (X s) t) (X s)) :
    HasDerivAt (fun r => f (X r) t) (Φ.ν (X s) t / Φ.ν (X s) t' * f' (X s) t) s := by
  have := hf.comp s (OmegaFlow.hasDerivAt_chart R.ht' s)
  rw [show Φ.ν (X s) t / Φ.ν (X s) t' * f' (X s) t
      = Φ.ν (X s) t * f' (X s) t * (1 / Φ.ν (X s) t') by ring]
  exact this

lemma pξ_psi' {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pξ ψ (s, t) = ψ (s, t) * ν (s, t) * chartB Φ x0 t' s t := by
  rw [R.pξ_psi h, R.I3 s t h]; rfl

/-- **`ψ_ξξ` at real points**, by differentiating `ψ_ξ = ψ ν B` along the real line. -/
lemma pξ_pξ_psi {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pξ (pξ ψ) (s, t) = pξ ψ (s, t) * ν (s, t) * chartB Φ x0 t' s t + ψ (s, t) * pξ ν (s, t) * chartB Φ x0 t' s t
      + ψ (s, t) * ν (s, t) * ((((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κss (X s) t * Φ.κ (X s) t
          - Φ.κs (X s) t * (Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κs (X s) t)) / Φ.κ (X s) t ^ 2 : ℝ) : ℂ)
        + Complex.I * ((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.τs (X s) t : ℝ) : ℂ)) := by
  have ht := R.time_mem h
  have hκ := R.kappa_pos h
  have hL := hasDerivAt_ξ (AnalyticOnNhd.pξ R.aψ _ h).differentiableAt
  have hψ := hasDerivAt_ξ (R.aψ _ h).differentiableAt
  have hν := hasDerivAt_ξ (R.aν _ h).differentiableAt
  have hks := R.chart_deriv (f := Φ.κs) (f' := Φ.κss) (Φ.hxκs (X s) t ht)
  have hk := R.chart_deriv (f := Φ.κ) (f' := Φ.κs) (Φ.hxκ (X s) t ht)
  have hτ := R.chart_deriv (f := Φ.τ) (f' := Φ.τs) (Φ.hxτ (X s) t ht)
  have hB : HasDerivAt (fun r => chartB Φ x0 t' r t)
      ((((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κss (X s) t * Φ.κ (X s) t
          - Φ.κs (X s) t * (Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κs (X s) t)) / Φ.κ (X s) t ^ 2 : ℝ) : ℂ)
        + Complex.I * ((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.τs (X s) t : ℝ) : ℂ)) s :=
    ((hks.div hk hκ.ne').ofReal_comp).add (hτ.ofReal_comp.const_mul Complex.I)
  have hR := (hψ.mul hν).mul hB
  have heq : (fun r : ℝ => pξ ψ (r, t)) =ᶠ[𝓝 s] fun r : ℝ => ψ (r, t) * ν (r, t) * chartB Φ x0 t' r t := by
    filter_upwards [eventually_real_ξ R.hU h] with r hr
    exact R.pξ_psi' hr
  rw [hL.unique (hR.congr_of_eventuallyEq heq)]
  simp only [Pi.mul_apply]
  push_cast
  ring

/-- **`ψ_ξσ` at real points**, by differentiating `ψ_ξ = ψ ν B` in time. -/
lemma pσ_pξ_psi {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pσ (pξ ψ) (s, t) = pσ ψ (s, t) * ν (s, t) * chartB Φ x0 t' s t + ψ (s, t) * pσ ν (s, t) * chartB Φ x0 t' s t
      + ψ (s, t) * ν (s, t) * (((((Φ.κsss (X s) t + 4 * Φ.κ (X s) t ^ 2 * Φ.κs (X s) t
          - Φ.κs (X s) t * Φ.τ (X s) t ^ 2 - 2 * Φ.κ (X s) t * Φ.τ (X s) t * Φ.τs (X s) t)
          * Φ.κ (X s) t - Φ.κs (X s) t * (Φ.κss (X s) t + Φ.κ (X s) t ^ 3
            - Φ.κ (X s) t * Φ.τ (X s) t ^ 2)) / Φ.κ (X s) t ^ 2 : ℝ) : ℂ)
        + Complex.I * ((Φ.τss (X s) t + 2 * (Φ.κs (X s) t / Φ.κ (X s) t) * Φ.τs (X s) t
          + (2 * Φ.κ (X s) t ^ 2 + 2 * (Φ.κss (X s) t / Φ.κ (X s) t
            - (Φ.κs (X s) t / Φ.κ (X s) t) ^ 2)) * Φ.τ (X s) t : ℝ) : ℂ)) := by
  have ht := R.hUt s t h
  have hκ := R.kappa_pos h
  have hL := hasDerivAt_σ (AnalyticOnNhd.pξ R.aψ _ h).differentiableAt
  have hψ := hasDerivAt_σ (R.aψ _ h).differentiableAt
  have hν := hasDerivAt_σ (R.aν _ h).differentiableAt
  have hks := Φ.hκst (X s) t ht
  have hk := Φ.hF2κ (X s) t ht
  have hτ := Φ.hF2τ (X s) t ht
  have hB : HasDerivAt (fun r => chartB Φ x0 t' s r)
      (((((Φ.κsss (X s) t + 4 * Φ.κ (X s) t ^ 2 * Φ.κs (X s) t
          - Φ.κs (X s) t * Φ.τ (X s) t ^ 2 - 2 * Φ.κ (X s) t * Φ.τ (X s) t * Φ.τs (X s) t)
          * Φ.κ (X s) t - Φ.κs (X s) t * (Φ.κss (X s) t + Φ.κ (X s) t ^ 3
            - Φ.κ (X s) t * Φ.τ (X s) t ^ 2)) / Φ.κ (X s) t ^ 2 : ℝ) : ℂ)
        + Complex.I * ((Φ.τss (X s) t + 2 * (Φ.κs (X s) t / Φ.κ (X s) t) * Φ.τs (X s) t
          + (2 * Φ.κ (X s) t ^ 2 + 2 * (Φ.κss (X s) t / Φ.κ (X s) t
            - (Φ.κs (X s) t / Φ.κ (X s) t) ^ 2)) * Φ.τ (X s) t : ℝ) : ℂ)) t :=
    ((hks.div hk hκ.ne').ofReal_comp).add (hτ.ofReal_comp.const_mul Complex.I)
  have hR := (hψ.mul hν).mul hB
  have heq : (fun r : ℝ => pξ ψ (s, r)) =ᶠ[𝓝 t] fun r : ℝ => ψ (s, r) * ν (s, r) * chartB Φ x0 t' s r := by
    filter_upwards [eventually_real_σ R.hU h] with r hr
    exact R.pξ_psi' hr
  rw [hL.unique (hR.congr_of_eventuallyEq heq)]
  simp only [Pi.mul_apply]
  push_cast
  ring

lemma nu_ne {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) : ν (s, t) ≠ 0 := by
  rw [R.I3 s t h]; exact_mod_cast (R.N_pos h).ne'

/-- **(W3) for `ν` at real points.** -/
lemma W3ν_real {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pσ ν (s, t) = -(ψ (s, t) * ψs (s, t) * ν (s, t)) := by
  rw [R.pσ_nu h, R.psis_real h, R.mul_conj_eq h]; ring

/-- **(W3) for `ψ` at real points** (lem:intrinsic). -/
lemma W3ψ_real {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pσ ψ (s, t) = (ν (s, t))⁻¹ ^ 2 * pξ (pξ ψ) (s, t)
      - (ν (s, t))⁻¹ ^ 3 * pξ ν (s, t) * pξ ψ (s, t)
      + (ψ (s, t) * ψs (s, t) + Complex.I * ϖ (s, t)) * ψ (s, t) := by
  have hn := R.nu_ne h
  have hκ := R.kappa_pos h
  rw [R.pξ_pξ_psi h, R.pξ_psi' h, R.psis_real h, R.mul_conj_eq h, R.pσ_psi h]
  set n := ν (s, t)
  set B := chartB Φ x0 t' s t
  set q := pξ ν (s, t)
  set D := (((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κss (X s) t * Φ.κ (X s) t
          - Φ.κs (X s) t * (Φ.ν (X s) t / Φ.ν (X s) t' * Φ.κs (X s) t)) / Φ.κ (X s) t ^ 2 : ℝ) : ℂ)
        + Complex.I * ((Φ.ν (X s) t / Φ.ν (X s) t' * Φ.τs (X s) t : ℝ) : ℂ)
  have hR : n⁻¹ ^ 2 * (ψ (s, t) * n * B * n * B + ψ (s, t) * q * B + ψ (s, t) * n * D)
      - n⁻¹ ^ 3 * q * (ψ (s, t) * n * B)
      + (((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) + Complex.I * ϖ (s, t)) * ψ (s, t)
      = ψ (s, t) * (B ^ 2 + D / n + ((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) + Complex.I * ϖ (s, t)) := by
    field_simp; ring
  rw [hR]
  congr 1
  have hnN : n = ((Φ.ν (X s) t / Φ.ν (X s) t' : ℝ) : ℂ) := R.I3 s t h
  have hN := R.N_pos h
  have hNc : ((Φ.ν (X s) t / Φ.ν (X s) t' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : D / n = (((Φ.κss (X s) t / Φ.κ (X s) t - (Φ.κs (X s) t / Φ.κ (X s) t) ^ 2) : ℝ) : ℂ)
      + Complex.I * ((Φ.τs (X s) t : ℝ) : ℂ) := by
    rw [hnN, div_eq_iff hNc]
    simp only [D]
    push_cast
    field_simp
  rw [hD]
  simp only [B, chartB]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.div_im] <;>
    field_simp <;> ring

/-- `ψ*_ξ = conj ψ_ξ` at real points. -/
lemma pξ_psis {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pξ ψs (s, t) = starRingEnd ℂ (pξ ψ (s, t)) := by
  have hL := hasDerivAt_ξ (R.aψs _ h).differentiableAt
  have hR := (hasDerivAt_ξ (R.aψ _ h).differentiableAt).star
  have heq : (fun r : ℝ => ψs (r, t)) =ᶠ[𝓝 s] fun r : ℝ => star (ψ (r, t)) := by
    filter_upwards [eventually_real_ξ R.hU h] with r hr
    exact R.psis_real hr
  exact hL.unique (hR.congr_of_eventuallyEq heq)

/-- At real points, `ϖ = Im(ψ_σ/ψ) - c`. -/
lemma varpi_eq {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    ϖ (s, t) = (((pσ ψ (s, t) / ψ (s, t)).im - (cg s, t) : ℝ) : ℂ) := by
  have hψ := R.psi_ne h
  have e : pσ ψ (s, t) / ψ (s, t) = ((((Φ.κss (X s) t + Φ.κ (X s) t ^ 3
      - Φ.κ (X s) t * Φ.τ (X s) t ^ 2) / Φ.κ (X s) t : ℝ) : ℂ)
      + Complex.I * (ϖ (s, t) + (((cg s, t) : ℝ) : ℂ))) := by
    rw [R.pσ_psi h]; field_simp
  rw [e, R.varpi_real h]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.ofReal_re]
  push_cast; ring

/-- **(W3) for `ϖ` at real points**: `ϖ_ξ = (ψ* ψ_ξ - ψ ψ*_ξ)/2i`, i.e. `∂_s ϖ = ζ`. -/
lemma W3ϖ_real {s t : ℝ} (h : ((s : ℂ), (t : ℂ)) ∈ U) :
    pξ ϖ (s, t) = (ψs (s, t) * pξ ψ (s, t) - ψ (s, t) * pξ ψs (s, t)) / (2 * Complex.I) := by
  have ht := R.time_mem h
  have hκ := R.kappa_pos h
  have hψ := R.psi_ne h
  set N := Φ.ν (X s) t / Φ.ν (X s) t' with hNdef
  -- the right-hand side is `N κ² τ`
  have hRHS : (ψs (s, t) * pξ ψ (s, t) - ψ (s, t) * pξ ψs (s, t)) / (2 * Complex.I)
      = ((N * (Φ.κ (X s) t ^ 2 * Φ.τ (X s) t) : ℝ) : ℂ) := by
    rw [R.pξ_psis h, R.psis_real h]
    have e : ψ (s, t) * starRingEnd ℂ (pξ ψ (s, t))
        = starRingEnd ℂ (starRingEnd ℂ (ψ (s, t)) * pξ ψ (s, t)) := by simp [mul_comm]
    rw [e, Complex.sub_conj, ← R.I2 s t h]
    rw [show star (ψ (↑s, ↑t)) = starRingEnd ℂ (ψ (↑s, ↑t)) from rfl]
    push_cast
    field_simp
  rw [hRHS]
  -- the left-hand side, by differentiating `ϖ = Im(ψ_σ/ψ) - c` along the real line
  have hL := hasDerivAt_ξ (R.aϖ _ h).differentiableAt
  have hf : HasDerivAt (fun r : ℝ => pσ ψ (r, t) / ψ (r, t))
      ((pξ (pσ ψ) (s, t) * ψ (s, t) - pσ ψ (s, t) * pξ ψ (s, t)) / ψ (s, t) ^ 2) s :=
    (hasDerivAt_ξ (AnalyticOnNhd.pσ R.aψ _ h).differentiableAt).div
      (hasDerivAt_ξ (R.aψ _ h).differentiableAt) hψ
  have hfi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hks := R.chart_deriv (f := Φ.κs) (f' := Φ.κss) (Φ.hxκs (X s) t ht)
  have hk := R.chart_deriv (f := Φ.κ) (f' := Φ.κs) (Φ.hxκ (X s) t ht)
  have hτ := R.chart_deriv (f := Φ.τ) (f' := Φ.τs) (Φ.hxτ (X s) t ht)
  have hτs := R.chart_deriv (f := Φ.τs) (f' := Φ.τss) (Φ.hxτs (X s) t ht)
  have hc := ((hτ.const_mul 2).mul (hks.div hk hκ.ne')).add hτs
  have hφ := (hfi.sub hc).ofReal_comp
  have heq : (fun r : ℝ => ϖ (r, t)) =ᶠ[𝓝 s] fun r : ℝ =>
      ((((pσ ψ (r, t) / ψ (r, t)).im - (cg r, t)) : ℝ) : ℂ) := by
    filter_upwards [eventually_real_ξ R.hU h] with r hr
    exact R.varpi_eq hr
  rw [hL.unique (hφ.congr_of_eventuallyEq heq)]
  -- evaluate `Im f'` with the mixed partial
  rw [pξ_pσ (R.aψ _ h), R.pσ_pξ_psi h, R.pσ_nu h, R.pξ_psi' h, R.I3 s t h, ← hNdef]
  set B := chartB Φ x0 t' s t
  set P := pσ ψ (s, t)
  set Ψ := ψ (s, t)
  have hsimp : ∀ (Bt : ℂ), (P * ((N : ℝ) : ℂ) * B + Ψ * (-((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ)) * B
      + Ψ * ((N : ℝ) : ℂ) * Bt) * Ψ - P * (Ψ * ((N : ℝ) : ℂ) * B)
      = Ψ ^ 2 * (-((Φ.κ (X s) t ^ 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) * B + ((N : ℝ) : ℂ) * Bt) := by
    intro Bt; ring
  rw [hsimp, mul_div_cancel_left₀ _ (pow_ne_zero 2 hψ)]
  simp only [B, chartB, Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Pi.div_apply, Pi.mul_apply]
  congr 1
  field_simp
  ring

end RealCore

end Untwisting
