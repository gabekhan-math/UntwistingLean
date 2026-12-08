import UntwistingLean.FlowRec
import UntwistingLean.MonotoneArc

/-!
# Window quantities are intrinsic (Step 3 on the flow, part (D), first layer)

In a recentred window (`FlowRec.lean`), every quantity the window theory uses at the recentred
point is a real geometric quantity of the flow at the real point `x(s)`, rescaled by the level
scales `(ε, w)` only:
* `Re(ψ̄_a ψ_a') = (w/ε²) κ κ_s` (`re_rec`), so critical points of `|ψ_a|` are critical points of `κ`;
* the arclength slope `|ψ_a'| = (w/ε) √(κ_s² + κ²τ²)` (`slope_rec`);
* the window's weighted-dissipation integrand is `(w²/ε) κτ²(log(ε²w u) - 2)⁺` (`iiInt_rec`);
* the window's Dirichlet integrand is `(w²/ε) κ(τ_s/τ)²` (`dirA_rec`).
So a statement about a near-miss that is phrased through these quantities does not depend on the
window in which it is read, only on the level.
-/

open Set Metric Real Filter Topology

namespace Untwisting

/-- The real slope `|ψ_s| = √(κ_s² + κ²τ²)`. -/
noncomputable def OmegaFlow.slope (Φ : OmegaFlow) (x r : ℝ) : ℝ :=
  √(Φ.κs x r ^ 2 + Φ.κ x r ^ 2 * Φ.τ x r ^ 2)

/-- The weighted-dissipation integrand at scales `(ε, w)`: `κτ²(log(ε²w u) - 2)⁺`, `u = τ/κ²`. -/
noncomputable def OmegaFlow.iiN (Φ : OmegaFlow) (ε w x r : ℝ) : ℝ :=
  Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2 * (ε ^ 2 * w)) - 2) 0

/-- The Dirichlet integrand `κB² = κ(τ_s/τ)²`. -/
noncomputable def OmegaFlow.dirN (Φ : OmegaFlow) (x r : ℝ) : ℝ :=
  Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2

/-- The integral of `f` over the arclength ball of radius `ρ` about `x` at time `r`. -/
noncomputable def OmegaFlow.locInt (Φ : OmegaFlow) (f : ℝ → ℝ) (x r ρ : ℝ) : ℝ :=
  ∫ x' in {x' | |Φ.S x' r - Φ.S x r| ≤ ρ}, f x' * Φ.ν x' r

namespace OmegaFlow
variable (Φ : OmegaFlow)

lemma slice_cont {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 Φ.ω))
    {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : Continuous fun x => f x r :=
  hf.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hr⟩

lemma continuous_iiN {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Continuous fun x => Φ.iiN ε w x r := by
  have hκ := Φ.slice_cont Φ.hcκ hr
  have hτ := Φ.slice_cont Φ.hcτ hr
  unfold iiN
  refine (hκ.mul (hτ.pow 2)).mul (Continuous.max ?_ continuous_const)
  refine (Continuous.log ?_ fun x => ?_).sub continuous_const
  · exact (hτ.div (hκ.pow 2) fun x => pow_ne_zero _ (Φ.hκ x r hr).ne').mul continuous_const
  · have := Φ.hκ x r hr
    have := Φ.hτ x r hr
    positivity

lemma continuous_dirN {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : Continuous fun x => Φ.dirN x r := by
  have hκ := Φ.slice_cont Φ.hcκ hr
  have hτ := Φ.slice_cont Φ.hcτ hr
  have hτs := Φ.slice_cont Φ.hcτs hr
  unfold dirN
  exact hκ.mul ((hτs.div hτ fun x => (Φ.hτ x r hr).ne').pow 2)

lemma strictMono_S {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : StrictMono fun x => Φ.S x r :=
  strictMono_of_hasDerivAt_pos (fun x => Φ.hxS x r hr) fun x => Φ.hν x r hr

end OmegaFlow

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ) (D : RecData P.window)

/-- `Re(ψ̄_a ψ_a') = (w/ε²) κ κ_s`. -/
lemma re_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    (star (D.ψa s) * D.ψa1 s).re
      = P.w / P.ε ^ 2 * (Φ.κ (P.xr D s) (P.tr D) * Φ.κs (P.xr D s) (P.tr D)) := by
  have hε := P.hε
  have hw := P.hw
  -- the flow side
  have hF : HasDerivAt (fun s => Φ.κ (P.xr D s) (P.tr D) ^ 2)
      (2 * Φ.κ (P.xr D s) (P.tr D) * (P.w * Φ.κs (P.xr D s) (P.tr D))) s := by
    have h1 := (Φ.hxκ (P.xr D s) (P.tr D) (P.tr_mem D)).comp s (P.hasDerivAt_xr D hs)
    have h1' : HasDerivAt (fun s => Φ.κ (P.xr D s) (P.tr D)) (P.w * Φ.κs (P.xr D s) (P.tr D)) s := by
      refine h1.congr_deriv ?_
      have hν1 : 0 < Φ.ν (P.xr D s) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
      field_simp
    have := h1'.pow 2
    refine this.congr_deriv ?_
    simp
  -- the window side
  have hW : HasDerivAt (fun s => P.ε ^ 2 * ‖D.ψa s‖ ^ 2)
      (P.ε ^ 2 * (2 * (star (D.ψa s) * D.ψa1 s).re)) s :=
    (hasDerivAt_normSq (D.hasDerivAt_ψa hs)).const_mul _
  have heq : (fun s => Φ.κ (P.xr D s) (P.tr D) ^ 2) =ᶠ[𝓝 s] fun s => P.ε ^ 2 * ‖D.ψa s‖ ^ 2 :=
    Filter.mem_of_superset (RecData.hopen_lam.mem_nhds hs) fun s' hs' => by
      show Φ.κ (P.xr D s') (P.tr D) ^ 2 = P.ε ^ 2 * ‖D.ψa s'‖ ^ 2
      rw [P.kappa_rec D hs']; ring
  have := hF.unique (hW.congr_of_eventuallyEq heq)
  field_simp
  linarith

/-- `|ψ_a'|² = (w/ε)² (κ_s² + κ²τ²)`. -/
lemma slope_sq_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    ‖D.ψa1 s‖ ^ 2 = (P.w / P.ε) ^ 2
      * (Φ.κs (P.xr D s) (P.tr D) ^ 2 + Φ.κ (P.xr D s) (P.tr D) ^ 2 * Φ.τ (P.xr D s) (P.tr D) ^ 2) := by
  have hε := P.hε
  have hw := P.hw
  have hκ0 : 0 < Φ.κ (P.xr D s) (P.tr D) := Φ.hκ _ _ (P.tr_mem D)
  have hk := P.kappa_rec D hs
  have hk0 : 0 < ‖D.ψa s‖ := by
    have : 0 < P.ε * ‖D.ψa s‖ := hk ▸ hκ0
    exact pos_of_mul_pos_right this hε.le
  have hre := P.re_rec D hs
  have him := P.zeta_rec D hs
  -- `|ψ̄ ψ'|² = |ψ|² |ψ'|²`
  have hn : ‖star (D.ψa s) * D.ψa1 s‖ ^ 2 = ‖D.ψa s‖ ^ 2 * ‖D.ψa1 s‖ ^ 2 := by
    rw [norm_mul, norm_star]; ring
  have hsq : ‖star (D.ψa s) * D.ψa1 s‖ ^ 2
      = (star (D.ψa s) * D.ψa1 s).re ^ 2 + (star (D.ψa s) * D.ψa1 s).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hk2 : ‖D.ψa s‖ ^ 2 = Φ.κ (P.xr D s) (P.tr D) ^ 2 / P.ε ^ 2 := by
    rw [hk]; field_simp
  have him' : (star (D.ψa s) * D.ψa1 s).im
      = P.w / P.ε ^ 2 * (Φ.κ (P.xr D s) (P.tr D) ^ 2 * Φ.τ (P.xr D s) (P.tr D)) := by
    rw [him]; field_simp
  rw [hn, hre, him', hk2] at hsq
  have hκ2 : 0 < Φ.κ (P.xr D s) (P.tr D) ^ 2 / P.ε ^ 2 := by positivity
  have := hsq
  field_simp at this ⊢
  nlinarith [this, hκ2, sq_nonneg (‖D.ψa1 s‖), mul_pos hκ0 hκ0]

/-- **The arclength slope is intrinsic**: `|ψ_a'| = (w/ε) |ψ_s|`. -/
lemma slope_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    ‖D.ψa1 s‖ = P.w / P.ε * Φ.slope (P.xr D s) (P.tr D) := by
  have hε := P.hε
  have hw := P.hw
  rw [OmegaFlow.slope, ← Real.sqrt_sq (norm_nonneg (D.ψa1 s)), P.slope_sq_rec D hs,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **The window's weighted-dissipation integrand is intrinsic.** -/
lemma iiInt_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    iiInt D.ψa D.ψa1 s = P.w ^ 2 / P.ε * Φ.iiN P.ε P.w (P.xr D s) (P.tr D) := by
  have hε := P.hε
  have hw := P.hw
  have hκ0 : 0 < Φ.κ (P.xr D s) (P.tr D) := Φ.hκ _ _ (P.tr_mem D)
  have hτ0 : 0 < Φ.τ (P.xr D s) (P.tr D) := Φ.hτ _ _ (P.tr_mem D)
  have hk := P.kappa_rec D hs
  have him := P.zeta_rec D hs
  have hk' : ‖D.ψa s‖ = Φ.κ (P.xr D s) (P.tr D) / P.ε := by rw [hk]; field_simp
  have him' : (star (D.ψa s) * D.ψa1 s).im
      = P.w / P.ε ^ 2 * (Φ.κ (P.xr D s) (P.tr D) ^ 2 * Φ.τ (P.xr D s) (P.tr D)) := by
    rw [him]; field_simp
  unfold iiInt OmegaFlow.iiN
  rw [hk', him']
  set κ := Φ.κ (P.xr D s) (P.tr D)
  set τ := Φ.τ (P.xr D s) (P.tr D)
  have e1 : P.w / P.ε ^ 2 * (κ ^ 2 * τ) / (κ / P.ε) ^ 4 = τ / κ ^ 2 * (P.ε ^ 2 * P.w) := by
    field_simp
  have e2 : (P.w / P.ε ^ 2 * (κ ^ 2 * τ)) ^ 2 / (κ / P.ε) ^ 3 = P.w ^ 2 / P.ε * (κ * τ ^ 2) := by
    field_simp
  rw [e1, e2]
  ring

/-- **The window's Dirichlet integrand is intrinsic.** -/
lemma dirA_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    D.dirA s = P.w ^ 2 / P.ε * Φ.dirN (P.xr D s) (P.tr D) := by
  have hε := P.hε
  have hw := P.hw
  have h := P.Dir_rec D hs
  unfold OmegaFlow.dirN
  rw [h]
  field_simp

/-- The real arclength along the recentred coordinate. -/
lemma S_rec {s : ℝ} (hs : |s| < NormWindow.lamR) :
    Φ.S (P.xr D s) (P.tr D) = Φ.S (P.xr D 0) (P.tr D) + P.w * s := by
  have hsub : ∀ s' ∈ uIcc 0 s, |s'| < NormWindow.lamR := fun s' hs' => by
    rw [mem_uIcc] at hs'
    have := abs_lt.1 hs
    refine abs_lt.2 ⟨?_, ?_⟩ <;> rcases hs' with h | h <;> linarith [h.1, h.2]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Φ.S (P.xr D s) (P.tr D)) (f' := fun _ => P.w)
    (fun s' hs' => P.arclength_rec D (hsub s' hs')) intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  linarith

lemma xr_zero : P.xr D 0 = P.y (P.xc + P.w * D.q) := by
  simp only [xr, Complex.ofReal_zero, D.hφ0, Complex.ofReal_re]

/-- **Arclength balls in a recentred window**: the ball of radius `wR` about `x(0)` is
`[x(-R), x(R)]`, and integrals over it are `w` times integrals in `s`. -/
lemma locInt_rec {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) :
    Φ.locInt f (P.xr D 0) (P.tr D) (P.w * R) = P.w * ∫ s in (-R)..R, f (P.xr D s) := by
  have hw := P.hw
  have hm := Φ.strictMono_S (P.tr_mem D)
  have hRa : |R| < NormWindow.lamR := by rwa [abs_of_nonneg hR0]
  have hRb : |-R| < NormWindow.lamR := by rwa [abs_neg, abs_of_nonneg hR0]
  have hset : {x' | |Φ.S x' (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * R}
      = Icc (P.xr D (-R)) (P.xr D R) := by
    ext x'
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    have e1 := P.S_rec D hRa
    have e2 := P.S_rec D hRb
    constructor
    · intro h
      refine ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
      · show Φ.S (P.xr D (-R)) (P.tr D) ≤ Φ.S x' (P.tr D)
        rw [e2]; linarith [h.1]
      · show Φ.S x' (P.tr D) ≤ Φ.S (P.xr D R) (P.tr D)
        rw [e1]; linarith [h.2]
    · intro h
      have h1 : Φ.S (P.xr D (-R)) (P.tr D) ≤ Φ.S x' (P.tr D) := hm.monotone h.1
      have h2 : Φ.S x' (P.tr D) ≤ Φ.S (P.xr D R) (P.tr D) := hm.monotone h.2
      rw [e2] at h1; rw [e1] at h2
      constructor <;> linarith
  have hle : P.xr D (-R) ≤ P.xr D R := by
    refine hm.le_iff_le.1 ?_
    show Φ.S (P.xr D (-R)) (P.tr D) ≤ Φ.S (P.xr D R) (P.tr D)
    rw [P.S_rec D hRa, P.S_rec D hRb]; nlinarith
  unfold OmegaFlow.locInt
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact P.integral_rec D hf hRb hRa

lemma abs_lt_of_mem {R s : ℝ} (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) (hs : s ∈ uIcc (-R) R) :
    |s| < NormWindow.lamR := by
  rw [mem_uIcc] at hs
  refine abs_lt.2 ⟨?_, ?_⟩ <;> rcases hs with h | h <;> linarith [h.1, h.2]

/-- The window's weighted-dissipation integral over `|s| ≤ R` is `(w/ε)` times the flow's
(scale-`(ε, w)`) weighted dissipation over the arclength ball of radius `wR`. -/
lemma IIint_rec {R : ℝ} (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) :
    ∫ s in (-R)..R, iiInt D.ψa D.ψa1 s
      = P.w / P.ε * Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R) := by
  have hε := P.hε
  have hw := P.hw
  rw [P.locInt_rec D (Φ.continuous_iiN hε hw (P.tr_mem D)) hR0 hR,
    intervalIntegral.integral_congr (g := fun s => P.w ^ 2 / P.ε * Φ.iiN P.ε P.w (P.xr D s) (P.tr D))
      fun s hs => P.iiInt_rec D (abs_lt_of_mem hR0 hR hs),
    intervalIntegral.integral_const_mul]
  field_simp

/-- The same for the Dirichlet integral. -/
lemma DirInt_rec {R : ℝ} (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) :
    ∫ s in (-R)..R, D.dirA s
      = P.w / P.ε * Φ.locInt (fun x => Φ.dirN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R) := by
  have hε := P.hε
  have hw := P.hw
  rw [P.locInt_rec D (Φ.continuous_dirN (P.tr_mem D)) hR0 hR,
    intervalIntegral.integral_congr (g := fun s => P.w ^ 2 / P.ε * Φ.dirN (P.xr D s) (P.tr D))
      fun s hs => P.dirA_rec D (abs_lt_of_mem hR0 hR hs),
    intervalIntegral.integral_const_mul]
  field_simp

/-- The window's curvature at the recentred point. -/
lemma kappa_at : ‖P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ = Φ.κ (P.xr D 0) (P.tr D) / P.ε := by
  have h := P.kappa_rec D (s := 0) (by rw [abs_zero]; exact RecData.lamR_pos)
  have e : D.ψa 0 = P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)) := by
    simp only [RecData.ψa, Complex.ofReal_zero, D.hφ0]
  rw [← e, h]
  field_simp [P.hε.ne']

/-- The window's metric at the recentred point. -/
lemma nu_at : (P.window.ν ((D.q : ℂ), (D.σ0 : ℂ))).re
    = Φ.ν (P.xr D 0) (P.tr D) / Φ.ν (P.xr D 0) P.tc := by
  have h := P.nu_rec D (s := 0) (by rw [abs_zero]; exact RecData.lamR_pos)
  simp only [Complex.ofReal_zero, D.hφ0] at h
  rw [h, Complex.ofReal_re]

/-- The window's `ξ`-slope at the recentred point: `|ψ_ξ| = ν̂ (w/ε) |ψ_s|`. -/
lemma pxi_at : ‖pξ P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
    = P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)
      * (Φ.ν (P.xr D 0) (P.tr D) / Φ.ν (P.xr D 0) P.tc) := by
  have h0 : |(0 : ℝ)| < NormWindow.lamR := by rw [abs_zero]; exact RecData.lamR_pos
  have h := P.slope_rec D h0
  have hg := P.g_rec D h0
  have hν0 : 0 < Φ.ν (P.xr D 0) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D 0) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  have e : D.ψa1 0 = pξ P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)) * D.g 0 := by
    simp only [RecData.ψa1, Complex.ofReal_zero, D.hφ0]
  rw [e, norm_mul] at h
  have hg' : D.g ((0 : ℝ) : ℂ) = D.g 0 := by rw [Complex.ofReal_zero]
  rw [← hg', hg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  field_simp at h ⊢
  linarith

lemma _root_.Untwisting.OmegaFlow.slope_pos {x r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : 0 < Φ.slope x r := by
  unfold OmegaFlow.slope
  have := Φ.hκ x r hr
  have := Φ.hτ x r hr
  exact Real.sqrt_pos.2 (by positivity)

/-- **`IIval` is intrinsic**: with `k = κ/ε`, `b = (w/ε)|ψ_s|` at the real point, the window's
`IIval` is `(w/ε)` times the flow's weighted dissipation (at scales `(ε, w)`) over the arclength
ball of radius `w · max(log(1/(λk)) k/b, 2θ/b)`. -/
lemma IIval_eq {θ t q : ℝ} (h : |t| ≤ P.window.T / 4 ∧ |q| ≤ 1 / 4) {R : ℝ}
    (hRdef : R = max (log (1 / (NormWindow.lamR * (Φ.κ (P.xr (P.window.recAt h) 0)
        (P.tr (P.window.recAt h)) / P.ε))) * (Φ.κ (P.xr (P.window.recAt h) 0)
        (P.tr (P.window.recAt h)) / P.ε) / (P.w / P.ε * Φ.slope (P.xr (P.window.recAt h) 0)
        (P.tr (P.window.recAt h))))
      (2 * θ / (P.w / P.ε * Φ.slope (P.xr (P.window.recAt h) 0) (P.tr (P.window.recAt h)))))
    (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) :
    P.window.IIval θ t q = P.w / P.ε * Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr (P.window.recAt h)))
      (P.xr (P.window.recAt h) 0) (P.tr (P.window.recAt h)) (P.w * R) := by
  set D := P.window.recAt h with hD
  unfold NormWindow.IIval
  rw [dite_cond_eq_true (eq_true h), ← hD, P.kappa_at D, P.pxi_at D, P.nu_at D]
  have hε := P.hε
  have hw := P.hw
  have hl := RecData.lamR_pos
  have hν0 : 0 < Φ.ν (P.xr D 0) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D 0) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  have hsl := Φ.slope_pos (r := P.tr D) (x := P.xr D 0) (P.tr_mem D)
  set k := Φ.κ (P.xr D 0) (P.tr D) / P.ε
  set sl := Φ.slope (P.xr D 0) (P.tr D)
  set ρ := Φ.ν (P.xr D 0) (P.tr D) / Φ.ν (P.xr D 0) P.tc
  have hρ : 0 < ρ := by positivity
  have e : NormWindow.lamR * max (log (1 / (NormWindow.lamR * k)) * (NormWindow.lamR * k)
        / (NormWindow.lamR ^ 2 * (P.w / P.ε * sl * ρ) / ρ))
      (2 * (NormWindow.lamR * θ) / (NormWindow.lamR ^ 2 * (P.w / P.ε * sl * ρ) / ρ)) = R := by
    rw [hRdef, mul_max_of_nonneg _ _ hl.le]
    congr 1 <;> field_simp
  rw [e]
  exact P.IIint_rec D hR0 hR

/-- **`Dval` is intrinsic**: the flow's Dirichlet integral over the arclength ball of radius
`w λ e √(√(λk) Γ^{-C})`, times `w/ε`. -/
lemma Dval_eq {C t q : ℝ} (h : |t| ≤ P.window.T / 4 ∧ |q| ≤ 1 / 4) {R : ℝ}
    (hRdef : R = NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR * (Φ.κ (P.xr (P.window.recAt h) 0)
        (P.tr (P.window.recAt h)) / P.ε)) * Γ ^ (-C))))
    (hR : R < NormWindow.lamR) :
    P.window.Dval C t q = P.w / P.ε * Φ.locInt (fun x => Φ.dirN x (P.tr (P.window.recAt h)))
      (P.xr (P.window.recAt h) 0) (P.tr (P.window.recAt h)) (P.w * R) := by
  set D := P.window.recAt h with hD
  unfold NormWindow.Dval
  rw [dite_cond_eq_true (eq_true h), ← hD, P.kappa_at D, ← hRdef]
  have hR0 : 0 ≤ R := by rw [hRdef]; have := RecData.lamR_pos; positivity
  exact P.DirInt_rec D hR0 hR

end FlowPatch

end Untwisting
