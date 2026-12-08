import Mathlib
import UntwistingLean.WindowForcing
import UntwistingLean.DuhamelLocal

/-!
# `lem:lin` on a window

`quartic_of_forcing` (AM-GM with weight `λ`) puts the small-forcing bound into the quartic form of
`gap_prediction_loc`; `NormWindow.lin` is then `lem:lin` (b)+(c) for a window centred at the
near-miss: the gap `-Im ψ(0, h)` is predicted by `d - ∫ W̃ Φ_h` with an explicit error. With
`λ = √h` the error is `pp (h² + h(d+h)³ + h^{3/2}(d+h)² + h^{5/2})` plus the exponentially small
cutoff term, i.e. `pp(h² + h d³)` for `h ≤ d^{1/2}`; this is within `d/Γ` on the horizon
`h ≤ d^{1/2} Γ^{-C_*}`.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

/-- AM-GM: the forcing bound as an even quartic in `y`. -/
lemma quartic_of_forcing {P e e' r h lam y : ℝ} (hP : 0 ≤ P) (he' : 0 ≤ e') (hee : e' ≤ e)
    (hr0 : 0 ≤ r) (hrh : r ≤ h) (hlam : 0 < lam) :
    3000 * r + P ^ 3 * (e' + |y|) ^ 3 + 6 * P ^ 2 * |y| * (e' + |y|) ^ 2
      ≤ (3000 * h + 4 * P ^ 3 * e ^ 3 + 6 * P ^ 2 * e ^ 2 * lam)
        + (6 * P ^ 2 * e ^ 2 / lam + (2 * P ^ 3 + 6 * P ^ 2) * lam) * y ^ 2
        + ((2 * P ^ 3 + 6 * P ^ 2) / lam) * y ^ 4 := by
  set a := |y|
  have ha : 0 ≤ a := abs_nonneg y
  have hy2 : y ^ 2 = a ^ 2 := (sq_abs y).symm
  have hy4 : y ^ 4 = a ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hy2]
  rw [hy2, hy4]
  have he : 0 ≤ e := he'.trans hee
  -- `(e' + a)³ ≤ 4(e³ + a³)` and `a (e' + a)² ≤ 2 e² a + 2 a³`
  have c1 : (e' + a) ^ 3 ≤ 4 * (e ^ 3 + a ^ 3) := by
    have : e' ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ he' hee 3
    nlinarith [sq_nonneg (e' - a), mul_nonneg he' ha, sq_nonneg e', sq_nonneg a]
  have c2 : a * (e' + a) ^ 2 ≤ 2 * e ^ 2 * a + 2 * a ^ 3 := by
    have : e' ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ he' hee 2
    nlinarith [sq_nonneg (e' - a), mul_nonneg he' ha]
  -- `a ≤ (a²/λ + λ)/2`, `a³ ≤ (λ a² + a⁴/λ)/2`
  have c3 : a ≤ (a ^ 2 / lam + lam) / 2 := by
    rw [div_add' _ _ _ hlam.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - lam)]
  have c4 : a ^ 3 ≤ (lam * a ^ 2 + a ^ 4 / lam) / 2 := by
    rw [add_div' _ _ _ hlam.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (lam - a))]
  have hP2 : 0 ≤ P ^ 2 := by positivity
  have hP3 : 0 ≤ P ^ 3 := by positivity
  have k1 : P ^ 3 * (e' + a) ^ 3 ≤ 4 * P ^ 3 * e ^ 3 + 4 * P ^ 3 * a ^ 3 := by nlinarith
  have k2 : 6 * P ^ 2 * a * (e' + a) ^ 2 ≤ 12 * P ^ 2 * e ^ 2 * a + 12 * P ^ 2 * a ^ 3 := by
    nlinarith
  have k3 : 12 * P ^ 2 * e ^ 2 * a ≤ 6 * P ^ 2 * e ^ 2 * (a ^ 2 / lam + lam) := by
    have : 0 ≤ 12 * P ^ 2 * e ^ 2 := by positivity
    nlinarith
  have k4 : (4 * P ^ 3 + 12 * P ^ 2) * a ^ 3 ≤ (2 * P ^ 3 + 6 * P ^ 2) * (lam * a ^ 2 + a ^ 4 / lam) := by
    have : 0 ≤ 4 * P ^ 3 + 12 * P ^ 2 := by positivity
    nlinarith
  have e1 : 6 * P ^ 2 * e ^ 2 * (a ^ 2 / lam + lam) = 6 * P ^ 2 * e ^ 2 / lam * a ^ 2
      + 6 * P ^ 2 * e ^ 2 * lam := by field_simp
  have e2 : (2 * P ^ 3 + 6 * P ^ 2) * (lam * a ^ 2 + a ^ 4 / lam)
      = (2 * P ^ 3 + 6 * P ^ 2) * lam * a ^ 2 + (2 * P ^ 3 + 6 * P ^ 2) / lam * a ^ 4 := by
    field_simp
  nlinarith

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- The out-of-plane curvature `Y = Im ψ` at real points. -/
noncomputable def Yw (y r : ℝ) : ℝ := (w.ψ (y, r)).im

/-- `Y_ξ = Im ψ_ξ` at real points. -/
noncomputable def Ywy (y r : ℝ) : ℝ := (pξ w.ψ (y, r)).im

lemma continuousOn_forcing :
    ContinuousOn (fun q : ℝ × ℝ => w.forcing ((q.1 : ℂ), (q.2 : ℂ)))
      {q : ℝ × ℝ | ((q.1 : ℂ), (q.2 : ℂ)) ∈ Upoly w.T} := by
  have hν0 : ∀ p ∈ Upoly w.T, w.ν p ≠ 0 := fun p hp h => by
    have := (w.nu_bounds hp).1; rw [h, norm_zero] at this; norm_num at this
  have hinv : ContinuousOn (fun p => (w.ν p)⁻¹) (Upoly w.T) := w.aν.continuousOn.inv₀ hν0
  have hψ := w.aψ.continuousOn
  have hψs := w.aψs.continuousOn
  have hϖ := w.aϖ.continuousOn
  have h1 := (analyticOnNhd_pξ (analyticOnNhd_pξ w.aψ)).continuousOn
  have h2 := (analyticOnNhd_pξ w.aν).continuousOn
  have h3 := (analyticOnNhd_pξ w.aψ).continuousOn
  have hexpr : ContinuousOn (fun p => ((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p
      - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p
      + (w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p) (Upoly w.T) :=
    ((((hinv.pow 2).sub continuousOn_const).mul h1).sub (((hinv.pow 3).mul h2).mul h3)).add
      ((continuousOn_const.mul ((hψ.mul hψs).add (continuousOn_const.mul hϖ))).mul hψ)
  have hc : Continuous fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  exact Complex.continuous_im.comp_continuousOn (hexpr.comp hc.continuousOn (fun q hq => hq))

set_option maxHeartbeats 8000000 in
/-- **`lem:lin` (b)+(c) on a window** centred at the near-miss (`ψ(0,0) = -id`, `Im ψ_ξ(0,0) = 0`):
for `0 < h < T̂/2`, the gap `-Im ψ(0, h)` is predicted by `d - ∫ W̃ Φ_h` (with `W̃` built from
`χ · Im ψ(·, 0)`), within `h (A₀ + 5A₂h + 250A₄h² + 250(C₂ + 2C₁)√2 e^{-ℓ²/(32h)})`, where, with
`P = 6/T̂`, `e = d + h` and any `λ > 0`,
`A₀ = 3000h + 4P³e³ + 6P²e²λ`, `A₂ = 6P²e²/λ + (2P³ + 6P²)λ`, `A₄ = (2P³ + 6P²)/λ`. -/
theorem lin {d h ℓ lam C₁ C₂ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hhT : h < w.T / 2) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ < 1 / 2) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hcχ'' : Continuous χ'') (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hC₁b : ∀ y, |χ' y| ≤ C₁) (hC₂b : ∀ y, |χ'' y| ≤ C₂)
    (hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0) (hχc : χ 0 = 1)
    (hχout : ∀ y, ℓ < |y| → χ y = 0)
    (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) (hψ'0 : (pξ w.ψ (0, 0)).im = 0) :
    |-w.Yw 0 h - (d - ∫ s, ((s * cutYy χ χ' w.Yw w.Ywy s 0 - cutY χ w.Yw s 0
      + ((-s) * cutYy χ χ' w.Yw w.Ywy (-s) 0 - cutY χ w.Yw (-s) 0)) / 2 - d) / s ^ 2 * Phi h s)|
      ≤ h * ((3000 * h + 4 * (6 / w.T) ^ 3 * (d + h) ^ 3 + 6 * (6 / w.T) ^ 2 * (d + h) ^ 2 * lam)
        + 5 * (6 * (6 / w.T) ^ 2 * (d + h) ^ 2 / lam + (2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) * lam) * h
        + 250 * ((2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) / lam) * h ^ 2
        + (C₂ + 2 * C₁) * 250 * (√2 * exp (-(ℓ ^ 2 / (32 * h))))) := by
  have hT := w.T_pos
  set P := 6 / w.T
  have hP : 0 ≤ P := by positivity
  have hmem : ∀ y r : ℝ, |y| < 1 / 2 → r ∈ Icc 0 h → ((y : ℂ), (r : ℂ)) ∈ Upoly w.T :=
    fun y r hy hr => w.mem_real hy hr.1 (by linarith [hr.2])
  have hsub : {y : ℝ | |y| < 1 / 2} ×ˢ Icc 0 h ⊆ {q : ℝ × ℝ | ((q.1 : ℂ), (q.2 : ℂ)) ∈ Upoly w.T} :=
    fun q hq => hmem q.1 q.2 hq.1 hq.2
  have hcont : ∀ {F : ℂ × ℂ → ℂ}, AnalyticOnNhd ℂ F (Upoly w.T) →
      ContinuousOn (fun q : ℝ × ℝ => (F ((q.1 : ℂ), (q.2 : ℂ))).im)
        ({y : ℝ | |y| < 1 / 2} ×ˢ Icc 0 h) := fun hF =>
    (Complex.continuous_im.comp_continuousOn (w.continuousOn_real hF)).mono hsub
  have hA₀ : 0 ≤ 3000 * h + 4 * P ^ 3 * (d + h) ^ 3 + 6 * P ^ 2 * (d + h) ^ 2 * lam := by positivity
  have hA₂ : 0 ≤ 6 * P ^ 2 * (d + h) ^ 2 / lam + (2 * P ^ 3 + 6 * P ^ 2) * lam := by positivity
  have hA₄ : 0 ≤ (2 * P ^ 3 + 6 * P ^ 2) / lam := by positivity
  refine gap_prediction_loc (ℓ' := 1 / 2) (B := 250) (N := fun y r => w.forcing (y, r))
    (Yyy := fun y r => (pξ (pξ w.ψ) (y, r)).im) hh hℓ hℓ2 hA₀ hA₂ hA₄ hC₁ hC₂ (by norm_num)
    hχ hχ' hcχ'' hχ0 hχ1 hC₁b hC₂b hχin hχc hχout
    (fun r hr y hy => w.hasDerivAt_Y_x (hmem y r hy hr))
    (fun r hr y hy => w.hasDerivAt_Yx_x (hmem y r hy hr))
    (fun r hr y hy => w.hasDerivAt_Y_t (hmem y r hy (Ioo_subset_Icc_self hr)))
    (hcont w.aψ) (hcont (analyticOnNhd_pξ w.aψ)) (w.continuousOn_forcing.mono hsub)
    (fun y hy r hr => ?_) (fun y r hr hyl => ?_) ?_ ?_
  · have hp := hmem y r hy hr
    have hξ : ‖(y : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_, ?_, ?_, w.forcing_le hy hp⟩
    · exact (Complex.abs_im_le_norm _).trans ((w.W2ψ _ hp).trans (by norm_num))
    · exact (Complex.abs_im_le_norm _).trans ((w.dpsi_le hξ hp.2).trans (by norm_num))
    · exact (Complex.abs_im_le_norm _).trans ((w.ddpsi_le hξ hp.2).trans (by norm_num))
  · have hy : |y| < 1 / 2 := hyl.trans_lt hℓ2
    have hf := w.forcing_small hd hψ0 hy hr.1 (by linarith [hr.2])
    have e : d + |y| + r = (d + r) + |y| := by ring
    rw [e] at hf
    refine hf.trans ?_
    exact quartic_of_forcing hP (by linarith [hr.1]) (by linarith [hr.2]) hr.1 hr.2 hlam
  · simp only [Yw, Complex.ofReal_zero, hψ0]; simp
  · simp only [Ywy, Complex.ofReal_zero]; exact hψ'0

end NormWindow

end Untwisting
