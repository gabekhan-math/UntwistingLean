import Mathlib
import UntwistingLean.WindowMin
import UntwistingLean.CutSlice

/-!
# `lem:lin` on a window, assembled

The true gap `g(h) = |ψ(y*, h)|` at the persisting minimum is predicted by
`d - ∫ χ (Q_e - d)/s² Φ_h`, the form used by `window_lemma` (`NormWindow.gap_full`):
(a) `min_persist` (gap vs `m(h) = -Im ψ(0, h)`), (b)+(c) `NormWindow.lin` (`m(h)` vs
`d - ∫ W̃ Φ_h`), and `integral_Phi_far` (`W̃ = χ(Q_e - d)/s²` on `|s| < ℓ/2`, both `O(1/s)` beyond).
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `Q_e` at time `0` (as in `no_fast_opening`, for `ψ = ψ(·, 0)`). -/
noncomputable def Qw (s : ℝ) : ℝ :=
  Qeψ (fun y : ℝ => w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (fun y : ℝ => pξ w.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) s

lemma Qw_eq (s : ℝ) : w.Qw s = s * ((w.Ywy s 0 - w.Ywy (-s) 0) / 2) - (w.Yw s 0 + w.Yw (-s) 0) / 2 :=
  rfl

set_option maxHeartbeats 16000000 in
/-- **`lem:lin` on a window**: the persisting minimum's gap at time `h` against
`d - ∫ χ(Q_e - d)/s² Φ_h`. `Ea` is the error of (a), `Elin` that of (b)+(c), and the last term
the far-field comparison. Also: `χ(Q_e - d)/s² Φ_h` is integrable. -/
theorem gap_full {d b h ℓ ρ lam C₁ C₂ : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hh : 0 < h)
    (hhT : h < w.T / 2) (hℓ : 0 < ℓ) (hℓ2 : ℓ < 1 / 2) (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hcχ'' : Continuous χ'') (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hC₁b : ∀ y, |χ' y| ≤ C₁) (hC₂b : ∀ y, |χ'' y| ≤ C₂)
    (hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0) (hχone : ∀ y, |y| ≤ ℓ / 2 → χ y = 1)
    (hχout : ∀ y, ℓ < |y| → χ y = 0)
    (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) (hψ'0 : pξ w.ψ (0, 0) = (b : ℂ))
    (hs1 : 48 * ρ + 12 / w.T * h ≤ b / 2)
    (hs2 : 48 * (6 / w.T * (d + ρ + h)) ≤ b ^ 2 / 8)
    (hs3 : 12 * (6 / w.T) * (d + h) / b ≤ ρ) :
    Integrable (fun s => χ s * (w.Qw s - d) / s ^ 2 * Phi h s) ∧
    ∃ ys : ℝ, |ys| ≤ 12 * (6 / w.T) * (d + h) / b ∧
      (star (w.ψ (ys, h)) * pξ w.ψ (ys, h)).re = 0 ∧
      (∀ y : ℝ, |y| ≤ ρ → (star (w.ψ (y, h)) * pξ w.ψ (y, h)).re = 0 → y = ys) ∧
      |‖w.ψ (ys, h)‖ - (d - ∫ s, χ s * (w.Qw s - d) / s ^ 2 * Phi h s)|
        ≤ 2 / b * (48 * (6 / w.T * (d + ρ + h)) * (12 * (6 / w.T) * (d + h) / b)
            + 6 / w.T * h * (12 / w.T * h)
            + 6 / w.T * (d + h) * (48 * (12 * (6 / w.T) * (d + h) / b) + 12 / w.T * h))
          + h * ((3000 * h + 4 * (6 / w.T) ^ 3 * (d + h) ^ 3 + 6 * (6 / w.T) ^ 2 * (d + h) ^ 2 * lam)
            + 5 * (6 * (6 / w.T) ^ 2 * (d + h) ^ 2 / lam
              + (2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) * lam) * h
            + 250 * ((2 * (6 / w.T) ^ 3 + 6 * (6 / w.T) ^ 2) / lam) * h ^ 2
            + (C₂ + 2 * C₁) * 250 * (√2 * exp (-(ℓ ^ 2 / (32 * h)))))
          + 2 * h * (2 * (2 * (48 * (C₁ + 1)) / ℓ + 4 * (48 + d) / ℓ ^ 2))
            * (√2 * exp (-(ℓ ^ 2 / (32 * h)))) := by
  have hT := w.T_pos
  have hmem0 : ∀ y : ℝ, |y| < 1 / 2 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly w.T := fun y hy =>
    w.mem_real hy le_rfl (by linarith)
  -- (a) and (b)+(c)
  obtain ⟨ys, hys, hcrit, huniq, hA⟩ := w.min_persist hd hb hh.le hhT hρ hρ2 hψ0 hψ'0 hs1 hs2 hs3
  have hψ'0im : (pξ w.ψ (0, 0)).im = 0 := by rw [hψ'0]; simp
  have hL := w.lin hd hh hhT hℓ hℓ2 hlam hC₁ hC₂ hχ hχ' hcχ'' hχ0 hχ1 hC₁b hC₂b hχin
    (hχone 0 (by rw [abs_zero]; linarith)) hχout hψ0 hψ'0im
  -- the cut profile at time `0`
  have hcut := cut_slice (ℓ' := 1 / 2) (B := 48) hℓ2 hC₁ hC₂ (by norm_num) hχ hχ' hχ0 hχ1 hC₁b
    hC₂b hχout (Y₀ := fun s => w.Yw s 0) (Y₁ := fun s => w.Ywy s 0)
    (Y₂ := fun s => (pξ (pξ w.ψ) ((s : ℂ), ((0 : ℝ) : ℂ))).im)
    (fun y hy => w.hasDerivAt_Y_x (hmem0 y hy)) (fun y hy => w.hasDerivAt_Yx_x (hmem0 y hy))
    (fun y hy => by
      have hp := hmem0 y hy
      have hξ : ‖(y : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      refine ⟨(Complex.abs_im_le_norm _).trans ((w.W2ψ _ hp).trans (by norm_num)),
        (Complex.abs_im_le_norm _).trans ((w.dpsi_le hξ hp.2).trans (by norm_num)),
        (Complex.abs_im_le_norm _).trans (w.ddpsi_le hξ hp.2)⟩)
  obtain ⟨cd1, cd2, cb⟩ := hcut
  -- the two weights
  set W₁ : ℝ → ℝ := fun s => ((s * cutYy χ χ' w.Yw w.Ywy s 0 - cutY χ w.Yw s 0
      + ((-s) * cutYy χ χ' w.Yw w.Ywy (-s) 0 - cutY χ w.Yw (-s) 0)) / 2 - d) / s ^ 2
  set W₂ : ℝ → ℝ := fun s => χ s * (w.Qw s - d) / s ^ 2
  have hY0 : (fun s => w.Yw s 0) 0 = -d := by
    simp only [Yw, Complex.ofReal_zero, hψ0]; simp
  have hside := futuregap_side (d := d) hh (Y₀ := fun s => χ s * w.Yw s 0)
    (Y₁ := fun s => χ' s * w.Yw s 0 + χ s * w.Ywy s 0)
    (Y₂ := fun s => χ'' s * w.Yw s 0 + 2 * (χ' s * w.Ywy s 0) + χ s * (pξ (pξ w.ψ) ((s : ℂ), ((0 : ℝ) : ℂ))).im)
    cd1 cd2 (fun s => (cb s).1) (fun s => (cb s).2.2)
    (by rw [hχone 0 (by rw [abs_zero]; linarith), one_mul]; exact hY0)
    (by
      rw [(hχin 0 (by rw [abs_zero]; linarith)).1, hχone 0 (by rw [abs_zero]; linarith), zero_mul,
        one_mul, zero_add]
      simp only [Ywy, Complex.ofReal_zero]; exact hψ'0im)
  have hW₁i : Integrable (fun s => W₁ s * Phi h s) := hside.1
  -- continuity of `χ (Q_e - d)` (it vanishes near `|s| > ℓ`)
  have hn2c : Continuous fun s => χ s * (w.Qw s - d) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : |s| < 1 / 2
    · have hs' : |-s| < 1 / 2 := by rwa [abs_neg]
      have c1 := (w.hasDerivAt_Y_x (hmem0 s hs)).continuousAt
      have c2 := (w.hasDerivAt_Yx_x (hmem0 s hs)).continuousAt
      have c3 : ContinuousAt (fun y => w.Yw (-y) 0) s :=
        ((w.hasDerivAt_Y_x (hmem0 (-s) hs')).continuousAt).comp continuous_neg.continuousAt
      have c4 : ContinuousAt (fun y => w.Ywy (-y) 0) s :=
        ((w.hasDerivAt_Yx_x (hmem0 (-s) hs')).continuousAt).comp continuous_neg.continuousAt
      have hQ : ContinuousAt w.Qw s := by
        have : w.Qw = fun y => y * ((w.Ywy y 0 - w.Ywy (-y) 0) / 2) - (w.Yw y 0 + w.Yw (-y) 0) / 2 :=
          funext w.Qw_eq
        rw [this]
        exact (continuousAt_id.mul ((c2.sub c4).div_const 2)).sub ((c1.add c3).div_const 2)
      exact (hχ s).continuousAt.mul (hQ.sub continuousAt_const)
    · push Not at hs
      have hsℓ : ℓ < |s| := by linarith
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(far_open ℓ).mem_nhds hsℓ] with z hz
      rw [hχout z hz, zero_mul]
  have hn1c : Continuous fun s => (s * cutYy χ χ' w.Yw w.Ywy s 0 - cutY χ w.Yw s 0
      + ((-s) * cutYy χ χ' w.Yw w.Ywy (-s) 0 - cutY χ w.Yw (-s) 0)) / 2 - d := by
    have k1 : Continuous fun s => cutY χ w.Yw s 0 :=
      continuous_iff_continuousAt.2 fun s => (cd1 s).continuousAt
    have k2 : Continuous fun s => cutYy χ χ' w.Yw w.Ywy s 0 :=
      continuous_iff_continuousAt.2 fun s => (cd2 s).continuousAt
    exact ((((continuous_id.mul k2).sub k1).add ((continuous_neg.mul (k2.comp continuous_neg)).sub
      (k1.comp continuous_neg))).div_const 2).sub continuous_const
  -- the far-field bound
  set X := 48 * (C₁ + 1)
  set Z := 48 + d
  have hX : 0 ≤ X := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hnear : ∀ s, |s| < ℓ / 2 → W₁ s = W₂ s := by
    intro s hs
    have hs' : |-s| < ℓ / 2 := by rwa [abs_neg]
    obtain ⟨e1, -⟩ := hχin s hs
    obtain ⟨e2, -⟩ := hχin (-s) hs'
    have e3 := hχone s hs.le
    have e4 := hχone (-s) hs'.le
    simp only [W₁, W₂, cutY, cutYy, e1, e2, e3, e4, w.Qw_eq]
    ring
  have hfar1 : ∀ s, ℓ / 2 ≤ |s| → |W₁ s| ≤ 2 * X / ℓ + 4 * Z / ℓ ^ 2 := by
    intro s hs
    refine abs_div_sq_le hℓ hs hX hZ ?_
    obtain ⟨a1, a2, -⟩ := cb s
    obtain ⟨b1, b2, -⟩ := cb (-s)
    have : |(s * cutYy χ χ' w.Yw w.Ywy s 0 - cutY χ w.Yw s 0
        + ((-s) * cutYy χ χ' w.Yw w.Ywy (-s) 0 - cutY χ w.Yw (-s) 0)) / 2 - d|
        ≤ (|s| * ((C₁ + 1) * 48) + 48 + |s| * ((C₁ + 1) * 48) + 48) / 2 + d := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_two, abs_of_nonneg hd]
      gcongr
      refine (abs_add_le _ _).trans ?_
      have t1 := abs_sub (s * cutYy χ χ' w.Yw w.Ywy s 0) (cutY χ w.Yw s 0)
      have t2 := abs_sub ((-s) * cutYy χ χ' w.Yw w.Ywy (-s) 0) (cutY χ w.Yw (-s) 0)
      rw [abs_mul] at t1 t2
      rw [abs_neg] at t2
      have u1 := mul_le_mul_of_nonneg_left a2 (abs_nonneg s)
      have u2 := mul_le_mul_of_nonneg_left b2 (abs_nonneg s)
      simp only [cutY, cutYy] at t1 t2 u1 u2 a1 b1 ⊢
      linarith
    simp only [X, Z]; linarith
  have hfar2 : ∀ s, ℓ / 2 ≤ |s| → |W₂ s| ≤ 2 * X / ℓ + 4 * Z / ℓ ^ 2 := by
    intro s hs
    refine abs_div_sq_le hℓ hs hX hZ ?_
    by_cases hsl : |s| ≤ ℓ
    · have hs2 : |s| < 1 / 2 := hsl.trans_lt hℓ2
      have hs2' : |-s| < 1 / 2 := by rwa [abs_neg]
      have hp := hmem0 s hs2
      have hp' := hmem0 (-s) hs2'
      have hξ : ‖(s : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      have hξ' : ‖((-s : ℝ) : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      have y1 : |w.Yw s 0| ≤ 3 := (Complex.abs_im_le_norm _).trans (w.W2ψ _ hp)
      have y2 : |w.Yw (-s) 0| ≤ 3 := (Complex.abs_im_le_norm _).trans (w.W2ψ _ hp')
      have y3 : |w.Ywy s 0| ≤ 6 := (Complex.abs_im_le_norm _).trans (w.dpsi_le hξ hp.2)
      have y4 : |w.Ywy (-s) 0| ≤ 6 := (Complex.abs_im_le_norm _).trans (w.dpsi_le hξ' hp'.2)
      have c0 : |χ s| ≤ 1 := by rw [abs_of_nonneg (hχ0 s)]; exact hχ1 s
      have hQ : |w.Qw s - d| ≤ |s| * 6 + 3 + d := by
        rw [w.Qw_eq]
        have := abs_sub (s * ((w.Ywy s 0 - w.Ywy (-s) 0) / 2) - (w.Yw s 0 + w.Yw (-s) 0) / 2) d
        have h1 := abs_sub (s * ((w.Ywy s 0 - w.Ywy (-s) 0) / 2)) ((w.Yw s 0 + w.Yw (-s) 0) / 2)
        rw [abs_mul, abs_div, abs_div, abs_two] at h1
        have h2 := abs_sub (w.Ywy s 0) (w.Ywy (-s) 0)
        have h3 := abs_add_le (w.Yw s 0) (w.Yw (-s) 0)
        have h4 : |s| * (|w.Ywy s 0 - w.Ywy (-s) 0| / 2) ≤ |s| * 6 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
        rw [abs_of_nonneg hd] at this
        linarith
      rw [abs_mul]
      calc |χ s| * |w.Qw s - d| ≤ 1 * (|s| * 6 + 3 + d) :=
            mul_le_mul c0 hQ (abs_nonneg _) zero_le_one
        _ ≤ |s| * X + Z := by
            simp only [X, Z]
            have := abs_nonneg s
            nlinarith
    · push Not at hsl
      rw [hχout s hsl, zero_mul, abs_zero]; positivity
  have hdiff : ∀ s, |W₁ s - W₂ s| ≤ 2 * (2 * X / ℓ + 4 * Z / ℓ ^ 2) := by
    intro s
    by_cases hs : |s| < ℓ / 2
    · rw [hnear s hs, sub_self, abs_zero]; positivity
    · push Not at hs
      have := abs_sub (W₁ s) (W₂ s)
      linarith [hfar1 s hs, hfar2 s hs]
  -- integrability of `W₂ Φ_h`
  have hW₂i : Integrable (fun s => W₂ s * Phi h s) := by
    have hm : AEStronglyMeasurable fun s => W₁ s - W₂ s :=
      ((hn1c.measurable.div (measurable_id.pow_const 2)).sub
        (hn2c.measurable.div (measurable_id.pow_const 2))).aestronglyMeasurable
    have hb' : Integrable fun s => (W₁ s - W₂ s) * Phi h s :=
      (integrable_Phi hh).bdd_mul hm (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]; exact hdiff s)
    refine (hW₁i.sub hb').congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  have hcmp := integral_Phi_far (C := 2 * (2 * X / ℓ + 4 * Z / ℓ ^ 2)) hh hℓ.le (by positivity)
    hW₁i hW₂i hnear
    (fun s hs => (abs_sub _ _).trans (by linarith [hfar1 s hs, hfar2 s hs]))
  refine ⟨hW₂i, ys, hys, hcrit, huniq, ?_⟩
  -- the triangle inequality
  have tri : |‖w.ψ (ys, h)‖ - (d - ∫ s, W₂ s * Phi h s)|
      ≤ |‖w.ψ (ys, h)‖ - -w.Yw 0 h| + |-w.Yw 0 h - (d - ∫ s, W₁ s * Phi h s)|
        + |(∫ s, W₁ s * Phi h s) - ∫ s, W₂ s * Phi h s| := by
    have := abs_add_le (‖w.ψ (ys, h)‖ - -w.Yw 0 h) (-w.Yw 0 h - (d - ∫ s, W₁ s * Phi h s))
    have := abs_add_le (‖w.ψ (ys, h)‖ - -w.Yw 0 h + (-w.Yw 0 h - (d - ∫ s, W₁ s * Phi h s)))
      ((∫ s, W₂ s * Phi h s) - ∫ s, W₁ s * Phi h s)
    rw [abs_sub_comm ((∫ s, W₁ s * Phi h s)) (∫ s, W₂ s * Phi h s)]
    calc _ = |‖w.ψ (ys, h)‖ - -w.Yw 0 h + (-w.Yw 0 h - (d - ∫ s, W₁ s * Phi h s))
          + ((∫ s, W₂ s * Phi h s) - ∫ s, W₁ s * Phi h s)| := by ring_nf
      _ ≤ _ := by linarith
  have hL' : |-w.Yw 0 h - (d - ∫ s, W₁ s * Phi h s)| ≤ _ := hL
  linarith

end NormWindow

end Untwisting
