import Mathlib
import UntwistingLean.BernCore5
import UntwistingLean.LevelZeroCore

/-!
# Stage (e), part 9: `AnalyticCore Φ` from `SmoothRealisation Φ` (Theorem 4.6 = `thm:AN`)

`analyticCore_of_smoothRealisation`. Constants: `τ₀ = 1/(8C_* + 4K_th + 2c₁⁴)`, time scale
`T = τ₀/M`, `δ = 1/20`, `c₀ = τ₀/(20·32768·64·c₁²)`, `C₀ = 8(1-δ)⁻²`, `M₀ = 1`.
-/

open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Set Filter Topology Finset Metric

namespace Untwisting
open Curve Curve.CurveFlow Bern Ana

lemma pξ_add_mulI {F G : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p)
    (hG : DifferentiableAt ℂ G p) :
    pξ (fun q => F q + G q * Complex.I) p = pξ F p + pξ G p * Complex.I := by
  unfold pξ
  have e : fderiv ℂ (fun q => F q + G q * Complex.I) p = fderiv ℂ F p + Complex.I • fderiv ℂ G p :=
    (hF.hasFDerivAt.add (hG.hasFDerivAt.mul_const Complex.I)).fderiv
  rw [e]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pσ_add_mulI {F G : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p)
    (hG : DifferentiableAt ℂ G p) :
    pσ (fun q => F q + G q * Complex.I) p = pσ F p + pσ G p * Complex.I := by
  unfold pσ
  have e : fderiv ℂ (fun q => F q + G q * Complex.I) p = fderiv ℂ F p + Complex.I • fderiv ℂ G p :=
    (hF.hasFDerivAt.add (hG.hasFDerivAt.mul_const Complex.I)).fderiv
  rw [e]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma im_star_mul (a b c d : ℝ) :
    (star ((a : ℂ) + (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I)).im
      = a * d - b * c := by
  simp [Complex.mul_im, Complex.mul_re]; ring

lemma norm_re_im (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = √(a ^ 2 + b ^ 2) := by
  rw [Complex.norm_add_mul_I]

set_option maxHeartbeats 1000000 in
/-- **Theorem 4.6 (`thm:AN`), from the smooth-curve hypothesis.** -/
theorem analyticCore_of_smoothRealisation {Φ : OmegaFlow} (hR : SmoothRealisation Φ) :
    AnalyticCore Φ := by
  have hCs := Cstar_pos; have hKt := Kth_pos; have hc1 := c1_pos; have hc4 := four_le_c1
  have hCs4 : 4 ≤ Cstar := by
    unfold Cstar
    have h1 := A_nonneg.2.2.2.2.2.2.2
    have h2 : 0 ≤ c2 ^ 4 := by have := c2_pos; positivity
    have h3 : 0 ≤ KHc / 4096 := by positivity
    linarith
  set τ0 : ℝ := 1 / (8 * Cstar + 4 * Kth + 2 * c1 ^ 4) with hτ0def
  have hden : 0 < 8 * Cstar + 4 * Kth + 2 * c1 ^ 4 := by positivity
  have hτ0 : 0 < τ0 := by positivity
  have hτa : 8 * Cstar * τ0 ≤ 1 := by
    rw [hτ0def, mul_one_div, div_le_one hden]; nlinarith [pow_pos hc1 4]
  have hτb : 4 * Kth * τ0 ≤ 1 := by
    rw [hτ0def, mul_one_div, div_le_one hden]; nlinarith [pow_pos hc1 4]
  have hτc : τ0 * c1 ^ 4 ≤ 1 / 2 := by
    rw [hτ0def, one_div_mul_eq_div, div_le_iff₀ hden]; nlinarith
  have hτ1 : τ0 ≤ 1 / 32 := by
    rw [hτ0def, div_le_div_iff₀ hden (by norm_num)]; nlinarith [pow_pos hc1 4]
  set δ : ℝ := 1 / 20 with hδ
  set c0 : ℝ := τ0 / (20 * 32768 * 64 * c1 ^ 2) with hc0def
  have hc0 : 0 < c0 := by positivity
  refine ⟨c0, 8 * ((1 - δ)⁻¹) ^ 2, 1, hc0, ?_, one_pos, ?_⟩
  · rw [hc0def, div_le_iff₀ (by positivity)]; nlinarith
  intro M hM1 x0 t1 t' h0 h1 hκM ht'
  have hM : 0 < M := by linarith
  set T := τ0 / M with hTdef
  have hT : 0 < T := by positivity
  have hTM : T * M = τ0 := by rw [hTdef]; field_simp
  have hT2 : T ≤ 1 / (2 * M) := by
    rw [hTdef, div_le_div_iff₀ hM (by positivity)]; nlinarith
  have hM2 : 0 < 1 / (2 * M) := by positivity
  have hMe : 2 / M = 4 * (1 / (2 * M)) := by field_simp; try ring
  have hMe' : 1 / M = 2 * (1 / (2 * M)) := by field_simp; try ring
  rw [abs_le] at ht'
  have hA0 : 0 ≤ t' - T / 2 := by linarith
  have hBω : t' + T < Φ.ω := by linarith
  obtain ⟨C, hRe⟩ := hR (t' - T / 2) (t' + T) hA0 (by linarith) hBω
  have hwin1 : ∀ r ∈ Icc (t' - T / 2) (t' + T), r ∈ Icc (t1 - 2 / M) (t1 + 1 / M) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have S : CoreSetup Φ C M T t' :=
    { hM := hM, hT := hT, h0 := hA0, hω := hBω, hRe := hRe
      hTC := by
        have : 8 * Cstar * M * T = 8 * Cstar * τ0 := by rw [← hTM]; ring
        linarith
      hTK := by
        have : 4 * Kth * M * T = 4 * Kth * τ0 := by rw [← hTM]; ring
        linarith
      hk := fun x => hκM x _ (hwin1 _ ⟨le_rfl, by linarith⟩)
      hsm := by rw [hTM]; exact hτc }
  have hκC := S.kappa_ne
  have hX0 : Φ.chart x0 t' 0 = x0 := S.chart_zero' x0
  have hX := S.chart_deriv x0
  have hTb : C.a + T < C.b := by rw [S.ha, S.hb]; linarith
  set X := Φ.chart x0 t' with hXdef
  have s1 := sD1 hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have s2 := sD2 hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have sN := sDN hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have sϖ := sDϖ hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have hR := core_R hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have hρ := core_ρ hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm
  have hσ : 0 ≤ T / 4 := by positivity
  have hQ2 : 0 < 2 * Qc T := by unfold Qc; positivity
  -- the numerical inclusions
  have hsTM : √T * √M = √τ0 := by rw [← Real.sqrt_mul hT.le, hTM]
  have hsτ : 0 < √τ0 := Real.sqrt_pos.2 hτ0
  have hsτ1 : √τ0 ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have hRc : Rc T * (c0 / √M) ≤ δ := by
    have e1 : Rc T * (c0 / √M) = 64 * c1 ^ 2 * c0 / √τ0 := by
      rw [← hsTM]; unfold Rc; field_simp; try ring
    have e2 : 64 * c1 ^ 2 * c0 = τ0 / 655360 := by rw [hc0def]; field_simp; try ring
    have e3 : τ0 ≤ √τ0 := by have := Real.mul_self_sqrt hτ0.le; nlinarith
    rw [e1, e2, div_div, div_le_iff₀ (by positivity), hδ]; nlinarith
  have hQc : 2 * Qc T * (c0 / M) ≤ δ := by
    have e : 2 * Qc T * (c0 / M) = 32768 * c0 / τ0 := by
      unfold Qc; rw [← hTM]; field_simp; try ring
    have e2 : 32768 * c0 = τ0 / (20 * 64 * c1 ^ 2) := by rw [hc0def]; field_simp; try ring
    rw [e, e2, div_div, div_le_iff₀ (by positivity), hδ]
    have h64 : 1 ≤ 64 * c1 ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h64 hτ0.le]
  have hc0T : c0 / M ≤ T / 4 := by
    have h4 : c0 ≤ τ0 / 4 := by
      rw [hc0def, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h64 : 4 ≤ 20 * 32768 * 64 * c1 ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h64 hτ0.le]
    calc c0 / M ≤ (τ0 / 4) / M := div_le_div_of_nonneg_right h4 hM.le
      _ = T / 4 := by rw [hTdef]; ring
  have hδ1 : δ < 1 := by rw [hδ]; norm_num
  -- points of the core polydisc
  have hP1 : ∀ p ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M), ‖(Rc T : ℂ) * p.1‖ ≤ δ := by
    intro p hp
    have := mem_ball_zero_iff.1 hp.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact le_trans (mul_le_mul_of_nonneg_left this.le hR.le) hRc
  have hP2 : ∀ p ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M),
      ‖((2 * Qc T : ℝ) : ℂ) * (p.2 - t')‖ ≤ δ := by
    intro p hp
    have := hp.2; rw [mem_ball, dist_eq_norm] at this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ2]
    exact le_trans (mul_le_mul_of_nonneg_left this.le hQ2.le) hQc
  have hPU : ∀ p ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M),
      p ∈ ball (0 : ℂ) (1 / Rc T) ×ˢ ball (t' : ℂ) (1 / (2 * Qc T)) := by
    intro p hp
    have h1 := hP1 p hp; have h2 := hP2 p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ2] at h2
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, lt_div_iff₀ hR]; linarith
    · rw [mem_ball, dist_eq_norm, lt_div_iff₀ hQ2]; linarith
  -- real points
  have hreal : ∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M) →
      |s| < 1 / Rc T ∧ |s| * Rc T < 1 ∧ |t - t'| < T / 4 ∧ |t - t'| * (2 * Qc T) < 1 := by
    intro s t hst
    have h1 := hP1 _ hst; have h2 := hP2 _ hst
    simp only at h1 h2
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hR] at h1
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hQ2] at h2
    have ht0 := hst.2; rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at ht0
    refine ⟨by rw [lt_div_iff₀ hR]; linarith, by linarith, by linarith, by linarith⟩
  have hwin : ∀ t : ℝ, |t - t'| < T / 4 → t ∈ Icc (t' - T / 2) (t' + T) := by
    intro t ht; rw [abs_lt] at ht; constructor <;> linarith
  have hWin : ∀ (x t : ℝ), |t - t'| < T / 4 → (x, t) ∈ C.Win := by
    intro x t ht; refine ⟨mem_univ _, ?_⟩; rw [S.ha, S.hb]; rw [abs_lt] at ht
    constructor <;> linarith
  set F1 := extG (dF C t' X (ck1 C x0 t')) t' (Rc T) (2 * Qc T)
  set F2 := extG (dF C t' X (ck2 C x0 t')) t' (Rc T) (2 * Qc T)
  set FN := extG (dF C t' X (Nf C.γ t')) t' (Rc T) (2 * Qc T)
  set Fϖ := extG (dF C t' X (C.varpi x0 t')) t' (Rc T) (2 * Qc T)
  have a1 := s1.extG_analytic hρ hσ
  have a2 := s2.extG_analytic hρ hσ
  have aN := sN.extG_analytic hρ hσ
  have aϖ := sϖ.extG_analytic hρ hσ
  have hδ2 : 2 * (((1 - δ)⁻¹) ^ 2 - 1) ≤ 1 / 4 := by rw [hδ]; norm_num
  refine ⟨fun p => F1 p + F2 p * Complex.I, fun p => F1 p - F2 p * Complex.I, FN, Fϖ,
    fun p hp => (a1 p (hPU p hp)).add ((a2 p (hPU p hp)).mul analyticAt_const),
    fun p hp => (a1 p (hPU p hp)).sub ((a2 p (hPU p hp)).mul analyticAt_const),
    fun p hp => aN p (hPU p hp), fun p hp => aϖ p (hPU p hp), ?_, ?_, ?_⟩
  · intro p hp
    have hU := hPU p hp
    have b1 := s1.extG_bound hρ hσ hδ1 (hP1 p hp) (hP2 p hp)
    have b2 := s2.extG_bound hρ hσ hδ1 (hP1 p hp) (hP2 p hp)
    have bN := sN.extG_sub_bound hρ hσ hδ1 (hP1 p hp) (hP2 p hp)
    rw [GN_center hκC x0 hX0 hX hM hT S.ha hTb S.hTC S.hTK S.hk' S.hsm] at bN
    have hB : 2 * (2 * √M) * ((1 - δ)⁻¹) ^ 2 + 2 * (2 * √M) * ((1 - δ)⁻¹) ^ 2
        = 8 * ((1 - δ)⁻¹) ^ 2 * √M := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have c1' : F1 ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) = (starRingEnd ℂ) (F1 p) :=
        s1.extG_conj hρ hσ hU
      have c2' : F2 ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) = (starRingEnd ℂ) (F2 p) :=
        s2.extG_conj hρ hσ hU
      show F1 p - F2 p * Complex.I
        = (starRingEnd ℂ) (F1 ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2)
          + F2 ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) * Complex.I)
      rw [c1', c2', map_add, map_mul, Complex.conj_conj, Complex.conj_conj, Complex.conj_I]
      ring
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]; linarith
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]; linarith
    · simpa using bN.trans hδ2
  · intro s t hst
    obtain ⟨hs1, hs2, ht1, ht2⟩ := hreal s t hst
    have htw := hwin t ht1
    have hq := hWin (X s) t ht1
    have hqI : (X s, t).2 ∈ Icc C.a C.b := C.Win_Icc hq
    have htI : t ∈ Icc (t' - T / 2) (t' + T) := htw
    have v1 : F1 ((s : ℂ), (t : ℂ)) = (ck1 C x0 t' (X s, t) : ℂ) := s1.extG_real hρ hσ hs1 hs2 ht1 ht2
    have v2 : F2 ((s : ℂ), (t : ℂ)) = (ck2 C x0 t' (X s, t) : ℂ) := s2.extG_real hρ hσ hs1 hs2 ht1 ht2
    have vN : FN ((s : ℂ), (t : ℂ)) = (Nf C.γ t' (X s, t) : ℂ) := sN.extG_real hρ hσ hs1 hs2 ht1 ht2
    have vϖ : Fϖ ((s : ℂ), (t : ℂ)) = (C.varpi x0 t' (X s, t) : ℂ) :=
      sϖ.extG_real hρ hσ hs1 hs2 ht1 ht2
    have hmemU : ((s : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (1 / Rc T) ×ˢ ball (t' : ℂ) (1 / (2 * Qc T)) :=
      hPU _ hst
    have d1 := (a1 _ hmemU).differentiableAt
    have d2 := (a2 _ hmemU).differentiableAt
    have px1 : pξ F1 ((s : ℂ), (t : ℂ)) = (Dξ C.γ t' (ck1 C x0 t') (X s, t) : ℂ) :=
      s1.pξ_real hρ hσ hs1 hs2 ht1 ht2
    have px2 : pξ F2 ((s : ℂ), (t : ℂ)) = (Dξ C.γ t' (ck2 C x0 t') (X s, t) : ℂ) :=
      s2.pξ_real hρ hσ hs1 hs2 ht1 ht2
    have pt1 : pσ F1 ((s : ℂ), (t : ℂ)) = (Pt (ck1 C x0 t') (X s, t) : ℂ) :=
      s1.pσ_real hρ hσ hs1 hs2 ht1 ht2
    have pt2 : pσ F2 ((s : ℂ), (t : ℂ)) = (Pt (ck2 C x0 t') (X s, t) : ℂ) :=
      s2.pσ_real hρ hσ hs1 hs2 ht1 ht2
    have hnorm := ck_normsq hκC x0 t' hqI
    have hκx := S.hRe.hκ (X s) t htI
    have hκpos : 0 < Φ.κ (X s) t := Φ.hκ _ _ (S.mem_win htI)
    have hν1 := S.hRe.hν (X s) t htI
    have hν2 := S.hRe.hν (X s) t' S.ht'
    have hNf : Nf C.γ t' (X s, t) = Φ.ν (X s) t / Φ.ν (X s) t' := by
      unfold Nf w0; rw [hν1, hν2, div_eq_mul_inv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖F1 _ + F2 _ * Complex.I‖ = _
      rw [v1, v2, norm_re_im, hnorm, Real.sqrt_sq (norm_nonneg _), hκx]
    · show (star (F1 _ + F2 _ * Complex.I) * pξ (fun p => F1 p + F2 p * Complex.I) _).im = _
      rw [pξ_add_mulI d1 d2, v1, v2, px1, px2, im_star_mul, ck_xi hκC x0 t' hqI]
      unfold etaξ
      rw [hNf, C.zeta_eq_twistDensity, S.hRe.hζ _ _ htI]
    · show FN _ = _
      rw [vN, hNf]
    · show Fϖ _ = _
      rw [vϖ]
      congr 1
      show C.varpi x0 t' (X s, t) = (star (F1 _ + F2 _ * Complex.I)
        * pσ (fun p => F1 p + F2 p * Complex.I) _).im / Φ.κ (X s) t ^ 2 - _
      rw [pσ_add_mulI d1 d2, v1, v2, pt1, pt2, im_star_mul, ck_t hκC x0 t' hq,
        S.Ds_zeta htI, hκx]
      field_simp
      ring
  · intro t hst
    obtain ⟨hs1, hs2, ht1, ht2⟩ := hreal 0 t (by simpa using hst)
    have v : Fϖ (((0 : ℝ) : ℂ), (t : ℂ)) = (dF C t' X (C.varpi x0 t') 0 0 0 t : ℂ) :=
      sϖ.extG_real hρ hσ hs1 hs2 ht1 ht2
    rw [Complex.ofReal_zero] at v
    show Fϖ _ = 0
    rw [v]
    unfold dF
    simp only [Function.iterate_zero, id, hX0]
    rw [varpi_x0 hκC x0 t' t, Complex.ofReal_zero]

/-- **The main theorem from `OmegaFlow` + `SmoothRealisation`**: no closed twisted curve
shortening flow that stays twisted up to its singular time is realised by smooth flows. -/
theorem false_of_smoothRealisation (Φ : OmegaFlow) (hR : SmoothRealisation Φ) : False :=
  false_of_AnalyticCore Φ (analyticCore_of_smoothRealisation hR)

end Untwisting
