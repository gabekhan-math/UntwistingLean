import UntwistingLean.FlowScaling
import UntwistingLean.DeficitIntegral

/-!
# Real quantities in a recentred window (Step 3 on the flow, part (B) at any time)

Let `P` be a flow patch and `D` a recentring of its normalised window at a real point `(q, σ₀)`.
The recentred arclength coordinate `s` (in which `ψ_a(s) = ψ̂(φ(s), σ₀)`, `φ' = 1/ν̂`) is the real
arclength at the real time `t = t_c + w²σ₀`, divided by `w`:
the material point is `x(s) = y(x_c + w φ(s))` and `d/ds S(x(s), t) = w` (`arclength_rec`).
In this coordinate all real quantities are exact rescalings (`ε` the amplitude):
`κ = ε|ψ_a|`, `κ²τ = (ε²/w) Im(ψ̄_a ψ_a')`, `τ = tauW/w`, `τ_s = tauW'/w²`, so
`κB² = (ε/w²) dirA` (`Dir_rec`) and the weighted-dissipation density is `(ε/w²)` times the
window's with the weight shift `Σ = log(1/(ε²w))` (`II_rec`). Integrals over real arclength are
`w` times integrals in `s` (`integral_rec`).
-/

open Set Metric Real Filter Topology

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

lemma hopen_lam : IsOpen {s : ℝ | |s| < NormWindow.lamR} := isOpen_lt continuous_abs continuous_const

/-- `ψ_a' = ψ_{a,1}` along the arc. -/
lemma hasDerivAt_ψa {s : ℝ} (hs : |s| < NormWindow.lamR) : HasDerivAt D.ψa (D.ψa1 s) s := by
  have hl := lamR_pos
  have hl0 : (NormWindow.lamR : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hc := D.c0_ne
  have heq : (fun s : ℝ => ((NormWindow.lamR : ℂ) * D.c0)⁻¹
      * D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) =ᶠ[𝓝 s] D.ψa :=
    Filter.mem_of_superset (hopen_lam.mem_nhds hs) fun s' hs' => (D.ψa_eq hs').1.symm
  have hd : HasDerivAt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
      (pξ D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) (s / NormWindow.lamR) :=
    hasDerivAt_real_ξ D.window.aψ (D.mem_win hs)
  have hlin : HasDerivAt (fun s : ℝ => s / NormWindow.lamR) (1 / NormWindow.lamR) s := by
    simpa using (hasDerivAt_id s).div_const NormWindow.lamR
  have := (hd.scomp s hlin).const_mul (((NormWindow.lamR : ℂ) * D.c0)⁻¹)
  refine (this.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [(D.ψa_eq hs).2.1, Complex.real_smul]
  push_cast
  field_simp

/-- `ψ_{a,1}' = ψ_{a,2}` along the arc. -/
lemma hasDerivAt_ψa1 {s : ℝ} (hs : |s| < NormWindow.lamR) : HasDerivAt D.ψa1 (D.ψa2 s) s := by
  have hl := lamR_pos
  have hl0 : (NormWindow.lamR : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hc := D.c0_ne
  have heq : (fun s : ℝ => ((NormWindow.lamR : ℂ) ^ 2 * D.c0)⁻¹
      * pξ D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) =ᶠ[𝓝 s] D.ψa1 :=
    Filter.mem_of_superset (hopen_lam.mem_nhds hs) fun s' hs' => (D.ψa_eq hs').2.1.symm
  have hd : HasDerivAt (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
      (pξ (pξ D.window.ψ) (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) (s / NormWindow.lamR) :=
    hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ) (D.mem_win hs)
  have hlin : HasDerivAt (fun s : ℝ => s / NormWindow.lamR) (1 / NormWindow.lamR) s := by
    simpa using (hasDerivAt_id s).div_const NormWindow.lamR
  have := (hd.scomp s hlin).const_mul (((NormWindow.lamR : ℂ) ^ 2 * D.c0)⁻¹)
  refine (this.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [(D.ψa_eq hs).2.2, Complex.real_smul]
  push_cast
  field_simp

lemma ball_of_lam {s : ℝ} (hs : |s| < NormWindow.lamR) : (s : ℂ) ∈ ball (0 : ℂ) (3 / 64) := by
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have : NormWindow.lamR = 1 / 32 := rfl
  linarith

end RecData

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ) (D : RecData P.window)

/-- The real time of the recentring. -/
noncomputable abbrev tr : ℝ := P.tc + P.w ^ 2 * D.σ0
/-- The material point at recentred arclength `s`. -/
noncomputable abbrev xr (s : ℝ) : ℝ := P.y (P.xc + P.w * (D.φ s).re)

lemma tr_mem : P.tr D ∈ Ico 0 Φ.ω := by
  have hw := P.hw
  have hT := P.T_pos
  have h1 := P.htime
  have hσ : |D.σ0| ≤ P.T / 4 := D.hσ0
  have hw2 : 0 < P.w ^ 2 := by positivity
  have hb : |P.w ^ 2 * D.σ0| ≤ P.w ^ 2 * P.T := by
    rw [abs_mul, abs_of_pos hw2]
    exact mul_le_mul_of_nonneg_left (by linarith) hw2.le
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  exact ⟨by simp only [tr]; linarith, by simp only [tr]; linarith⟩

lemma tr_lt : P.tr D < Φ.ω := (P.tr_mem D).2

lemma memR {s : ℝ} (hs : |s| < NormWindow.lamR) :
    (((P.xc + P.w * (D.φ s).re : ℝ) : ℂ), ((P.tr D : ℝ) : ℂ)) ∈ P.U := by
  have hw := P.hw
  have hT := P.T_pos
  have hφ := D.φ_half (RecData.ball_of_lam hs)
  have hre : |(D.φ s).re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hφ
  have hσ : |D.σ0| ≤ P.T / 4 := D.hσ0
  have hw2 : 0 < P.w ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show P.xc + P.w * (D.φ s).re - P.xc = P.w * (D.φ s).re by ring, abs_mul, abs_of_pos hw]
    nlinarith
  · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show P.tr D - P.tc = P.w ^ 2 * D.σ0 by simp only [tr]; ring, abs_mul, abs_of_pos hw2]
    nlinarith

lemma A_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    P.A (D.φ s, (D.σ0 : ℂ)) = (((P.xc + P.w * (D.φ s).re : ℝ) : ℂ), ((P.tr D : ℝ) : ℂ)) := by
  rw [D.φ_real (RecData.ball_of_lam hs)]
  simp only [Patch.A, tr]
  push_cast
  simp

lemma memWR {s : ℝ} (hs : |s| < NormWindow.lamR) : (D.φ s, ((D.σ0 : ℝ) : ℂ)) ∈ Upoly P.T :=
  D.φσ0_mem (RecData.ball_of_lam hs)

/-- `κ = ε|ψ_a|`. -/
lemma kappa_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.κ (P.xr D s) (P.tr D) = P.ε * ‖D.ψa s‖ := by
  show _ = P.ε * ‖(P.ε : ℂ)⁻¹ * P.ψ (P.A (D.φ s, (D.σ0 : ℂ)))‖
  rw [P.A_rec D hs, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hε,
    P.hκ _ _ (P.memR D hs)]
  field_simp [P.hε.ne']

/-- `ν̂ = ν(x, t)/ν(x, t_c)` at the recentred point. -/
lemma nu_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    P.window.ν (D.φ s, (D.σ0 : ℂ))
      = ((Φ.ν (P.xr D s) (P.tr D) / Φ.ν (P.xr D s) P.tc : ℝ) : ℂ) := by
  show P.ν (P.A (D.φ s, (D.σ0 : ℂ))) = _
  rw [P.A_rec D hs, P.hν _ _ (P.memR D hs)]

lemma g_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    D.g s = ((Φ.ν (P.xr D s) P.tc / Φ.ν (P.xr D s) (P.tr D) : ℝ) : ℂ) := by
  rw [RecData.g_eq, P.nu_rec D hs]
  push_cast
  rw [inv_div]

/-- `κ²τ = (ε²/w) Im(ψ̄_a ψ_a')`. -/
lemma zeta_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.κ (P.xr D s) (P.tr D) ^ 2 * Φ.τ (P.xr D s) (P.tr D)
      = P.ε ^ 2 / P.w * (star (D.ψa s) * D.ψa1 s).im := by
  have hd := P.pξψh (P.memWR D hs)
  have hζ := P.hζ _ _ (P.memR D hs)
  have hν0 : 0 < Φ.ν (P.xr D s) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D s) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  have e1 : star (D.ψa s) * D.ψa1 s
      = (((P.w / P.ε ^ 2) * (Φ.ν (P.xr D s) P.tc / Φ.ν (P.xr D s) (P.tr D)) : ℝ) : ℂ)
        * (star (P.ψ (((P.xc + P.w * (D.φ s).re : ℝ) : ℂ), ((P.tr D : ℝ) : ℂ)))
          * pξ P.ψ (((P.xc + P.w * (D.φ s).re : ℝ) : ℂ), ((P.tr D : ℝ) : ℂ))) := by
    show star ((P.ε : ℂ)⁻¹ * P.ψ (P.A (D.φ s, (D.σ0 : ℂ))))
      * (pξ P.ψh (D.φ s, ((D.σ0 : ℝ) : ℂ)) * D.g s) = _
    rw [hd, P.g_rec D hs, P.A_rec D hs]
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e1, Complex.im_ofReal_mul, hζ]
  have := P.hε; have := P.hw
  field_simp

/-- `τ = tauW/w`. -/
lemma tau_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.τ (P.xr D s) (P.tr D) = tauW D.ψa D.ψa1 s / P.w := by
  have hk := P.kappa_rec D hs
  have hz := P.zeta_rec D hs
  have hκ0 : 0 < Φ.κ (P.xr D s) (P.tr D) := Φ.hκ _ _ (P.tr_mem D)
  have hε := P.hε
  have hw := P.hw
  have hk0 : 0 < ‖D.ψa s‖ := by
    have : 0 < P.ε * ‖D.ψa s‖ := hk ▸ hκ0
    exact pos_of_mul_pos_right this hε.le
  unfold tauW
  rw [hk] at hz
  field_simp
  field_simp at hz
  nlinarith [hz, sq_nonneg P.ε, mul_pos hε hε]

/-- The chart at the recentred time: `dx/ds = w/ν(x, t)`. -/
lemma hasDerivAt_xr {s : ℝ} (hs : |s| < NormWindow.lamR) :
    HasDerivAt (P.xr D) (P.w / Φ.ν (P.xr D s) (P.tr D)) s := by
  have hb := RecData.ball_of_lam hs
  have h1 : HasDerivAt (fun s : ℝ => (D.φ s).re) ((P.window.ν (D.φ s, D.σ0))⁻¹).re s :=
    (D.hφd _ hb).real_of_complex
  rw [P.nu_rec D hs, ← Complex.ofReal_inv, Complex.ofReal_re] at h1
  have h2 := (h1.const_mul P.w).const_add P.xc
  have h3 := P.hyd (P.xc + P.w * (D.φ s).re)
  have := h3.comp s h2
  refine this.congr_deriv ?_
  have hν0 : 0 < Φ.ν (P.xr D s) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D s) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  simp only [xr] at hν0 hν1 ⊢
  field_simp

/-- **The recentred coordinate is real arclength over `w`.** -/
lemma arclength_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    HasDerivAt (fun s => Φ.S (P.xr D s) (P.tr D)) P.w s := by
  have := (Φ.hxS (P.xr D s) (P.tr D) (P.tr_mem D)).comp s (P.hasDerivAt_xr D hs)
  refine this.congr_deriv ?_
  have hν1 : 0 < Φ.ν (P.xr D s) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  field_simp

/-- `τ_s = tauW'/w²`. -/
lemma taus_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.τs (P.xr D s) (P.tr D) = tauW' D.ψa D.ψa1 D.ψa2 s / P.w ^ 2 := by
  have hw := P.hw
  set F : ℝ → ℝ := fun s => Φ.τ (P.xr D s) (P.tr D)
  have hF1 : HasDerivAt F (P.w * Φ.τs (P.xr D s) (P.tr D)) s := by
    have := (Φ.hxτ (P.xr D s) (P.tr D) (P.tr_mem D)).comp s (P.hasDerivAt_xr D hs)
    refine this.congr_deriv ?_
    have hν1 : 0 < Φ.ν (P.xr D s) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
    field_simp
  have hne : D.ψa s ≠ 0 := (D.twist_a hs).1
  have hT := (hasDerivAt_tauW (D.hasDerivAt_ψa hs) (D.hasDerivAt_ψa1 hs) hne).div_const P.w
  have heq : F =ᶠ[𝓝 s] fun s => tauW D.ψa D.ψa1 s / P.w :=
    Filter.mem_of_superset (RecData.hopen_lam.mem_nhds hs) fun s' hs' => P.tau_rec D hs'
  have := hF1.unique (hT.congr_of_eventuallyEq heq)
  field_simp
  field_simp at this
  linarith

/-- **The Dirichlet density in a recentred window**: `κ(τ_s/τ)² = (ε/w²) dirA`. -/
lemma Dir_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.κ (P.xr D s) (P.tr D) * (Φ.τs (P.xr D s) (P.tr D) / Φ.τ (P.xr D s) (P.tr D)) ^ 2
      = P.ε / P.w ^ 2 * D.dirA s := by
  have hw := P.hw
  have hτ0 : 0 < Φ.τ (P.xr D s) (P.tr D) := Φ.hτ _ _ (P.tr_mem D)
  rw [P.tau_rec D hs] at hτ0
  have htw : tauW D.ψa D.ψa1 s ≠ 0 := by
    intro h; rw [h, zero_div] at hτ0; exact lt_irrefl _ hτ0
  rw [P.taus_rec D hs, P.tau_rec D hs, P.kappa_rec D hs, RecData.dirA]
  field_simp

/-- The algebra of the weight shift. -/
lemma II_alg {ε w κ τ k z : ℝ} (hε : 0 < ε) (hw : 0 < w) (hκ0 : 0 < κ) (hτ0 : 0 < τ)
    (hk : κ = ε * k) (hz : κ ^ 2 * τ = ε ^ 2 / w * z) :
    κ * τ ^ 2 * max (log (τ / κ ^ 2) - 2) 0
      = ε / w ^ 2 * (z ^ 2 / k ^ 3 * max (log (z / k ^ 4) + log (1 / (ε ^ 2 * w)) - 2) 0) := by
  have hk0 : 0 < k := by
    have : 0 < ε * k := hk ▸ hκ0
    exact pos_of_mul_pos_right this hε.le
  have hz0 : 0 < z := by
    have : 0 < ε ^ 2 / w * z := by rw [← hz]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hτ : τ = z / (w * k ^ 2) := by
    rw [hk] at hz
    field_simp at hz ⊢
    nlinarith [sq_nonneg ε, mul_pos hε hε]
  have hu : τ / κ ^ 2 = z / k ^ 4 * (1 / (ε ^ 2 * w)) := by
    rw [hτ, hk]; field_simp
  have hlog : log (τ / κ ^ 2) = log (z / k ^ 4) + log (1 / (ε ^ 2 * w)) := by
    rw [hu, Real.log_mul (by positivity) (by positivity)]
  rw [hlog, hτ, hk]
  have e : ε * k * (z / (w * k ^ 2)) ^ 2 = ε / w ^ 2 * (z ^ 2 / k ^ 3) := by
    field_simp
  rw [e]
  ring

/-- **The weighted-dissipation density in a recentred window** (weight shift `Σ = log(1/(ε²w))`). -/
lemma II_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.κ (P.xr D s) (P.tr D) * Φ.τ (P.xr D s) (P.tr D) ^ 2
        * max (log (Φ.τ (P.xr D s) (P.tr D) / Φ.κ (P.xr D s) (P.tr D) ^ 2) - 2) 0
      = P.ε / P.w ^ 2 * ((star (D.ψa s) * D.ψa1 s).im ^ 2 / ‖D.ψa s‖ ^ 3
          * max (log ((star (D.ψa s) * D.ψa1 s).im / ‖D.ψa s‖ ^ 4)
            + log (1 / (P.ε ^ 2 * P.w)) - 2) 0) :=
  II_alg P.hε P.hw (Φ.hκ _ _ (P.tr_mem D)) (Φ.hτ _ _ (P.tr_mem D)) (P.kappa_rec D hs)
    (P.zeta_rec D hs)

/-- The shifted density is at most the window's plus the shift `Σ⁺` (a pointwise bound). -/
lemma II_rec_le {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.κ (P.xr D s) (P.tr D) * Φ.τ (P.xr D s) (P.tr D) ^ 2
        * max (log (Φ.τ (P.xr D s) (P.tr D) / Φ.κ (P.xr D s) (P.tr D) ^ 2) - 2) 0
      ≤ P.ε / P.w ^ 2 * (iiInt D.ψa D.ψa1 s
          + (star (D.ψa s) * D.ψa1 s).im ^ 2 / ‖D.ψa s‖ ^ 3 * max (log (1 / (P.ε ^ 2 * P.w))) 0) := by
  rw [P.II_rec D hs]
  have h0 : 0 ≤ P.ε / P.w ^ 2 := by have := P.hε; have := P.hw; positivity
  refine mul_le_mul_of_nonneg_left ?_ h0
  unfold iiInt
  set z := (star (D.ψa s) * D.ψa1 s).im
  set k := ‖D.ψa s‖
  have h1 : 0 ≤ z ^ 2 / k ^ 3 := by
    have := (D.twist_a hs).1
    positivity
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h1
  refine max_le ?_ (by positivity)
  have := le_max_left (log (z / k ^ 4) - 2) 0
  have := le_max_left (log (1 / (P.ε ^ 2 * P.w))) 0
  linarith

lemma continuous_nu_tr : Continuous fun x => Φ.ν x (P.tr D) :=
  Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, P.tr_mem D⟩

/-- **Integrals over real arclength in a recentred window**: `∫ f ds = w ∫ f(x(s)) ds'`. -/
lemma integral_rec {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : |a| < NormWindow.lamR)
    (hb : |b| < NormWindow.lamR) :
    ∫ x in P.xr D a..P.xr D b, f x * Φ.ν x (P.tr D) = P.w * ∫ s in a..b, f (P.xr D s) := by
  have hsub : ∀ s ∈ uIcc a b, |s| < NormWindow.lamR := by
    intro s hs
    rw [mem_uIcc] at hs
    have := abs_lt.1 ha; have := abs_lt.1 hb
    refine abs_lt.2 ⟨?_, ?_⟩ <;> rcases hs with h | h <;> linarith [h.1, h.2]
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (P.xr D) (P.w / Φ.ν (P.xr D s) (P.tr D)) s :=
    fun s hs => P.hasDerivAt_xr D (hsub s hs)
  have hc : ContinuousOn (fun s => P.w / Φ.ν (P.xr D s) (P.tr D)) (uIcc a b) := by
    refine continuousOn_const.div ?_ fun s _ => (Φ.hν _ _ (P.tr_mem D)).ne'
    exact (P.continuous_nu_tr D).comp_continuousOn
      fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hG : Continuous fun x => f x * Φ.ν x (P.tr D) := hf.mul (P.continuous_nu_tr D)
  have := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := P.xr D)
    (f' := fun s => P.w / Φ.ν (P.xr D s) (P.tr D)) (g := fun x => f x * Φ.ν x (P.tr D)) hd hc hG
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hν := Φ.hν (P.xr D s) (P.tr D) (P.tr_mem D)
  simp only [Function.comp_apply]
  field_simp

end FlowPatch

end Untwisting
