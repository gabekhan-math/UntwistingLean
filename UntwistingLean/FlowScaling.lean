import UntwistingLean.FlowLevels
import UntwistingLean.WindowFlank

/-!
# `lem:scaling`, real quantities (Step 3 on the flow, part (B))

At the centre time `t_c` of a flow patch, with `x = y(x_c + wξ̂)` and the normalised window
`ψ̂(ξ̂, σ) = ε⁻¹ψ(x_c + wξ̂, t_c + w²σ)`:
`κ(x) = ε κ̂(ξ̂)`, `κ²τ(x) = (ε²/w) ζ̂(ξ̂)` with `ζ̂ = Im(ψ̂̄ ∂ψ̂)`, and the weighted-dissipation density
`κτ²(log u - 2)⁺ = (ε/w²) ζ̂²/κ̂³ (log(ζ̂/κ̂⁴) + Σ - 2)⁺` with the weight shift
`Σ = log(1/(ε²w))` (`II_density`, `II_density_le`).
-/

open Set Metric Real

namespace Untwisting

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

lemma mem_center {ξh : ℝ} (hξ : |ξh| < 1) :
    (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ)) ∈ P.U := by
  have hw := P.hw
  refine ⟨?_, mem_ball_self (by have := P.T_pos; positivity)⟩
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show P.xc + P.w * ξh - P.xc = P.w * ξh by ring, abs_mul, abs_of_pos hw]
  nlinarith [abs_nonneg ξh]

lemma A_real0 (ξh : ℝ) : P.A ((ξh : ℂ), 0) = (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ)) := by
  simp [Patch.A]

/-- `κ = ε κ̂` at the centre time. -/
lemma kappa_eq {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξh)) P.tc = P.ε * ‖P.window.ψ ((ξh : ℂ), 0)‖ := by
  show _ = P.ε * ‖(P.ε : ℂ)⁻¹ * P.ψ (P.A ((ξh : ℂ), 0))‖
  rw [P.A_real0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hε,
    P.hκ _ _ (P.mem_center hξ)]
  field_simp [P.hε.ne']

/-- `κ²τ = (ε²/w) ζ̂` at the centre time. -/
lemma zeta_eq {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξh)) P.tc ^ 2 * Φ.τ (P.y (P.xc + P.w * ξh)) P.tc
      = P.ε ^ 2 / P.w * (star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im := by
  have hmem : ((ξh : ℂ), (0 : ℂ)) ∈ Upoly P.T := by
    refine ⟨?_, mem_ball_self P.T_pos⟩
    rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hd := P.pξψh hmem
  have hζ := P.hζ _ _ (P.mem_center hξ)
  have hν0 := Φ.hν (P.y (P.xc + P.w * ξh)) P.tc P.tc_mem
  rw [div_self hν0.ne', one_mul] at hζ
  show _ = P.ε ^ 2 / P.w * (star ((P.ε : ℂ)⁻¹ * P.ψ (P.A ((ξh : ℂ), 0))) * pξ P.ψh ((ξh : ℂ), 0)).im
  rw [hd, P.A_real0]
  have e : star ((P.ε : ℂ)⁻¹ * P.ψ (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ)))
      * ((P.ε : ℂ)⁻¹ * P.w * pξ P.ψ (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ)))
      = ((P.w / P.ε ^ 2 : ℝ) : ℂ) * (star (P.ψ (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ)))
        * pξ P.ψ (((P.xc + P.w * ξh : ℝ) : ℂ), ((P.tc : ℝ) : ℂ))) := by
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e, Complex.im_ofReal_mul, ← hζ]
  have := P.hε; have := P.hw
  field_simp

/-- **The weighted-dissipation density under scaling** (lem:scaling): with `Σ = log(1/(ε²w))`. -/
lemma II_density {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξh)) P.tc * Φ.τ (P.y (P.xc + P.w * ξh)) P.tc ^ 2
        * max (log (Φ.τ (P.y (P.xc + P.w * ξh)) P.tc / Φ.κ (P.y (P.xc + P.w * ξh)) P.tc ^ 2) - 2) 0
      = P.ε / P.w ^ 2 * ((star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im ^ 2
          / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 3
          * max (log ((star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im
            / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 4) + log (1 / (P.ε ^ 2 * P.w)) - 2) 0) := by
  set x := P.y (P.xc + P.w * ξh)
  have hκ0 : 0 < Φ.κ x P.tc := Φ.hκ _ _ P.tc_mem
  have hτ0 : 0 < Φ.τ x P.tc := Φ.hτ _ _ P.tc_mem
  have hk := P.kappa_eq hξ
  have hz := P.zeta_eq hξ
  set k := ‖P.window.ψ ((ξh : ℂ), 0)‖
  set z := (star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im
  have hε := P.hε
  have hw := P.hw
  have hk0 : 0 < k := by
    have : 0 < P.ε * k := hk ▸ hκ0
    exact pos_of_mul_pos_right this hε.le
  have hz0 : 0 < z := by
    have : 0 < P.ε ^ 2 / P.w * z := by rw [← hz]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  -- `τ = (ε²/w) z/(ε k)²`
  have hτ : Φ.τ x P.tc = z / (P.w * k ^ 2) := by
    have : Φ.κ x P.tc ^ 2 * Φ.τ x P.tc = P.ε ^ 2 / P.w * z := hz
    rw [hk] at this
    field_simp at this ⊢
    nlinarith [sq_nonneg P.ε, mul_pos hε hε]
  have hu : Φ.τ x P.tc / Φ.κ x P.tc ^ 2 = z / k ^ 4 * (1 / (P.ε ^ 2 * P.w)) := by
    rw [hτ, hk]; field_simp
  have hlog : log (Φ.τ x P.tc / Φ.κ x P.tc ^ 2) = log (z / k ^ 4) + log (1 / (P.ε ^ 2 * P.w)) := by
    rw [hu, Real.log_mul (by positivity) (by positivity)]
  rw [hlog, hτ, hk]
  have e : P.ε * k * (z / (P.w * k ^ 2)) ^ 2 = P.ε / P.w ^ 2 * (z ^ 2 / k ^ 3) := by
    field_simp
  rw [e]
  ring

/-- The weight shift costs at most `Σ⁺`. -/
lemma II_density_le {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξh)) P.tc * Φ.τ (P.y (P.xc + P.w * ξh)) P.tc ^ 2
        * max (log (Φ.τ (P.y (P.xc + P.w * ξh)) P.tc / Φ.κ (P.y (P.xc + P.w * ξh)) P.tc ^ 2) - 2) 0
      ≤ P.ε / P.w ^ 2 * ((star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im ^ 2
          / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 3
          * (max (log ((star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im
            / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 4) - 2) 0 + max (log (1 / (P.ε ^ 2 * P.w))) 0)) := by
  rw [P.II_density hξ]
  have h0 : 0 ≤ P.ε / P.w ^ 2 := by have := P.hε; have := P.hw; positivity
  have h1 : 0 ≤ (star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im ^ 2
      / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h1) h0
  refine max_le ?_ (by positivity)
  have := le_max_left (log ((star (P.window.ψ ((ξh : ℂ), 0)) * pξ P.window.ψ ((ξh : ℂ), 0)).im
    / ‖P.window.ψ ((ξh : ℂ), 0)‖ ^ 4) - 2) 0
  have := le_max_left (log (1 / (P.ε ^ 2 * P.w))) 0
  linarith

lemma continuous_nu_slice : Continuous fun x => Φ.ν x P.tc :=
  Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, P.tc_mem⟩

lemma continuous_chart : Continuous P.y :=
  continuous_iff_continuousAt.2 fun ξ => (P.hyd ξ).continuousAt

/-- **Integrals along the chart**: arclength integrals at the centre time over material intervals
are `w` times integrals in the window coordinate. -/
lemma integral_chart {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    ∫ x in P.y (P.xc + P.w * a)..P.y (P.xc + P.w * b), g x * Φ.ν x P.tc
      = P.w * ∫ ξh in a..b, g (P.y (P.xc + P.w * ξh)) := by
  set φ : ℝ → ℝ := fun ξh => P.y (P.xc + P.w * ξh) with hφ
  have hφd : ∀ ξh, HasDerivAt φ (P.w / Φ.ν (φ ξh) P.tc) ξh := fun ξh => by
    have h1 := P.hyd (P.xc + P.w * ξh)
    have h2 : HasDerivAt (fun ξh : ℝ => P.xc + P.w * ξh) P.w ξh := by
      simpa using ((hasDerivAt_id ξh).const_mul P.w).const_add P.xc
    have := h1.comp ξh h2
    refine this.congr_deriv ?_
    simp only [φ]; ring
  have hφc : Continuous fun ξh => P.w / Φ.ν (φ ξh) P.tc := by
    refine continuous_const.div ((P.continuous_nu_slice).comp ?_) fun ξh => (Φ.hν _ _ P.tc_mem).ne'
    exact P.continuous_chart.comp (by fun_prop)
  have hG : Continuous fun x => g x * Φ.ν x P.tc := hg.mul P.continuous_nu_slice
  have := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := φ)
    (f' := fun ξh => P.w / Φ.ν (φ ξh) P.tc) (g := fun x => g x * Φ.ν x P.tc)
    (fun ξh _ => hφd ξh) hφc.continuousOn hG
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξh _ => ?_
  have hν := Φ.hν (φ ξh) P.tc P.tc_mem
  simp only [Function.comp_apply]
  field_simp
  simp only [φ]; ring

/-- The window's real slices at `σ = 0`. -/
noncomputable abbrev wψ (ξh : ℝ) : ℂ := P.window.ψ ((ξh : ℂ), ((0 : ℝ) : ℂ))
noncomputable abbrev wψ1 (ξh : ℝ) : ℂ := pξ P.window.ψ ((ξh : ℂ), ((0 : ℝ) : ℂ))
noncomputable abbrev wψ2 (ξh : ℝ) : ℂ := pξ (pξ P.window.ψ) ((ξh : ℂ), ((0 : ℝ) : ℂ))

lemma memW {ξh : ℝ} (hξ : |ξh| < 1) : ((ξh : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly P.window.T := by
  refine ⟨?_, ?_⟩
  · rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  · rw [Complex.ofReal_zero]; exact mem_ball_self P.window.T_pos

/-- `τ = tauW/w` at the centre time. -/
lemma tau_eq {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.τ (P.y (P.xc + P.w * ξh)) P.tc = tauW P.wψ P.wψ1 ξh / P.w := by
  have hk := P.kappa_eq hξ
  have hz := P.zeta_eq hξ
  have hκ0 : 0 < Φ.κ (P.y (P.xc + P.w * ξh)) P.tc := Φ.hκ _ _ P.tc_mem
  have hε := P.hε
  have hw := P.hw
  have hk0 : 0 < ‖P.window.ψ ((ξh : ℂ), 0)‖ := by
    have : 0 < P.ε * ‖P.window.ψ ((ξh : ℂ), 0)‖ := hk ▸ hκ0
    exact pos_of_mul_pos_right this hε.le
  unfold tauW
  simp only [wψ, wψ1, Complex.ofReal_zero]
  rw [hk] at hz
  field_simp
  field_simp at hz
  nlinarith [hz, sq_nonneg P.ε, mul_pos hε hε]

/-- `τ_s = tauW'/w²` at the centre time. -/
lemma taus_eq {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.τs (P.y (P.xc + P.w * ξh)) P.tc = tauW' P.wψ P.wψ1 P.wψ2 ξh / P.w ^ 2 := by
  have hw := P.hw
  set F : ℝ → ℝ := fun ξh => Φ.τ (P.y (P.xc + P.w * ξh)) P.tc
  -- derivative through the flow
  have hF1 : HasDerivAt F (P.w * Φ.τs (P.y (P.xc + P.w * ξh)) P.tc) ξh := by
    have h1 := Φ.hxτ (P.y (P.xc + P.w * ξh)) P.tc P.tc_mem
    have h2 := P.hyd (P.xc + P.w * ξh)
    have h3 : HasDerivAt (fun ξh : ℝ => P.xc + P.w * ξh) P.w ξh := by
      simpa using ((hasDerivAt_id ξh).const_mul P.w).const_add P.xc
    have := (h1.comp _ h2).comp ξh h3
    refine this.congr_deriv ?_
    have hν := Φ.hν (P.y (P.xc + P.w * ξh)) P.tc P.tc_mem
    field_simp
  -- derivative through the window
  have hmem := P.memW hξ
  have hd1 : HasDerivAt P.wψ (P.wψ1 ξh) ξh := hasDerivAt_real_ξ P.window.aψ hmem
  have hd2 : HasDerivAt P.wψ1 (P.wψ2 ξh) ξh := hasDerivAt_real_ξ (analyticOnNhd_pξ P.window.aψ) hmem
  have hne : P.wψ ξh ≠ 0 := (P.window.W4 ξh 0 hmem).1
  have hT := (hasDerivAt_tauW hd1 hd2 hne).div_const P.w
  have hopen : IsOpen {ξ : ℝ | |ξ| < 1} := isOpen_lt continuous_abs continuous_const
  have heq : F =ᶠ[nhds ξh] fun ξ => tauW P.wψ P.wψ1 ξ / P.w :=
    Filter.mem_of_superset (hopen.mem_nhds hξ) fun ξ hξ' => P.tau_eq hξ'
  have hF2 := hT.congr_of_eventuallyEq heq
  have := hF1.unique hF2
  field_simp
  field_simp at this
  linarith

/-- **The Dirichlet density under scaling**: `κ (τ_s/τ)² = (ε/w²) κ̂ (tauW'/tauW)²`. -/
lemma Dir_density {ξh : ℝ} (hξ : |ξh| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξh)) P.tc
        * (Φ.τs (P.y (P.xc + P.w * ξh)) P.tc / Φ.τ (P.y (P.xc + P.w * ξh)) P.tc) ^ 2
      = P.ε / P.w ^ 2 * (‖P.wψ ξh‖ * (tauW' P.wψ P.wψ1 P.wψ2 ξh / tauW P.wψ P.wψ1 ξh) ^ 2) := by
  have hw := P.hw
  have hk := P.kappa_eq hξ
  rw [P.taus_eq hξ, P.tau_eq hξ, hk]
  have hτ0 : 0 < Φ.τ (P.y (P.xc + P.w * ξh)) P.tc := Φ.hτ _ _ P.tc_mem
  rw [P.tau_eq hξ] at hτ0
  have htw : tauW P.wψ P.wψ1 ξh ≠ 0 := by
    intro h; rw [h, zero_div] at hτ0; exact lt_irrefl _ hτ0
  simp only [wψ, Complex.ofReal_zero]
  field_simp

end FlowPatch

end Untwisting
