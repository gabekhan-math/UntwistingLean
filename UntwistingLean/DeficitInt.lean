import UntwistingLean.DeficitUnits2

/-!
# Integrability of the arc integrands

For `|s| < λ` the arclength functions `ψa, ψa₁, ψa₂` at the near-miss time are rescalings of the
recentred window's slices (`slice_eq`), hence continuous, with `ψa ≠ 0` and positive twist
(W4). So `iiInt ψa ψa₁` and `dirA` are continuous on every `[-a, a]`, `a < λ`, hence interval
integrable (`iiInt_integrable`, `dirA_integrable`).
-/

open Set Metric Filter Topology Real

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

lemma lamR_pos : 0 < NormWindow.lamR := by rw [NormWindow.lamR]; norm_num

lemma mem_win {s : ℝ} (hs : |s| < NormWindow.lamR) :
    (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly D.window.T := by
  have hl := lamR_pos
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl,
      div_lt_one hl]; exact hs
  · rw [Complex.ofReal_zero]; exact mem_ball_self D.window.T_pos

omit D in
lemma abs_div_lt {s : ℝ} (hs : |s| < NormWindow.lamR) : |s / NormWindow.lamR| < 1 := by
  have hl := lamR_pos
  rw [abs_div, abs_of_pos hl, div_lt_one hl]; exact hs

omit D in
lemma mul_div_lam (s : ℝ) : NormWindow.lamR * (s / NormWindow.lamR) = s := by
  field_simp [lamR_pos.ne']

/-- The arclength functions as rescaled window slices. -/
lemma ψa_eq {s : ℝ} (hs : |s| < NormWindow.lamR) :
    D.ψa s = ((NormWindow.lamR : ℂ) * D.c0)⁻¹ * D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∧
    D.ψa1 s = ((NormWindow.lamR : ℂ) ^ 2 * D.c0)⁻¹
      * pξ D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∧
    D.ψa2 s = ((NormWindow.lamR : ℂ) ^ 3 * D.c0)⁻¹
      * pξ (pξ D.window.ψ) (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := D.slice_eq (abs_div_lt hs)
  have hl : (NormWindow.lamR : ℂ) ≠ 0 := by exact_mod_cast lamR_pos.ne'
  have hc := D.c0_ne
  simp only [scl, mul_div_lam, Complex.ofReal_pow, pow_one] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; field_simp
  · rw [h2]; field_simp
  · rw [h3]; field_simp

lemma cont_slice {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Upoly D.window.T)) :
    ContinuousOn (fun s : ℝ => F (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)))
      (Ioo (-NormWindow.lamR) NormWindow.lamR) := by
  intro s hs
  have hs' : |s| < NormWindow.lamR := abs_lt.2 hs
  have hc : ContinuousAt (fun s : ℝ => (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) s := by
    fun_prop
  exact (ContinuousAt.comp (g := F)
    (f := fun s : ℝ => (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ))) (x := s)
    (hF _ (D.mem_win hs')).continuousAt hc).continuousWithinAt

lemma cont_ψa : ContinuousOn D.ψa (Ioo (-NormWindow.lamR) NormWindow.lamR) := by
  refine ContinuousOn.congr (f := fun s : ℝ => ((NormWindow.lamR : ℂ) * D.c0)⁻¹
    * D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)))
    (continuousOn_const.mul (D.cont_slice D.window.aψ)) fun s hs => ?_
  exact (D.ψa_eq (abs_lt.2 hs)).1

lemma cont_ψa1 : ContinuousOn D.ψa1 (Ioo (-NormWindow.lamR) NormWindow.lamR) := by
  refine ContinuousOn.congr (f := fun s : ℝ => ((NormWindow.lamR : ℂ) ^ 2 * D.c0)⁻¹
    * pξ D.window.ψ (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)))
    (continuousOn_const.mul (D.cont_slice (analyticOnNhd_pξ D.window.aψ))) fun s hs => ?_
  exact (D.ψa_eq (abs_lt.2 hs)).2.1

lemma cont_ψa2 : ContinuousOn D.ψa2 (Ioo (-NormWindow.lamR) NormWindow.lamR) := by
  refine ContinuousOn.congr (f := fun s : ℝ => ((NormWindow.lamR : ℂ) ^ 3 * D.c0)⁻¹
    * pξ (pξ D.window.ψ) (((s / NormWindow.lamR : ℝ) : ℂ), ((0 : ℝ) : ℂ)))
    (continuousOn_const.mul (D.cont_slice (analyticOnNhd_pξ (analyticOnNhd_pξ D.window.aψ))))
    fun s hs => ?_
  exact (D.ψa_eq (abs_lt.2 hs)).2.2

/-- Twistedness along the arc. -/
lemma twist_a {s : ℝ} (hs : |s| < NormWindow.lamR) :
    D.ψa s ≠ 0 ∧ 0 < (star (D.ψa s) * D.ψa1 s).im := by
  have hl := lamR_pos
  obtain ⟨hW0, hWζ⟩ := D.window.W4 (s / NormWindow.lamR) 0 (D.mem_win hs)
  obtain ⟨hs1, hs2, -⟩ := D.slice_eq (abs_div_lt hs)
  rw [hs1] at hW0
  rw [hs1, hs2, star_scl D.hc0, Complex.im_ofReal_mul, mul_div_lam] at hWζ
  refine ⟨fun h => hW0 ?_, ?_⟩
  · simp [scl, mul_div_lam, h]
  · have : 0 < NormWindow.lamR ^ (1 + 2) := by positivity
    exact (pos_iff_pos_of_mul_pos hWζ).1 this

lemma iiInt_integrable {a : ℝ} (ha0 : 0 ≤ a) (ha : a < NormWindow.lamR) :
    IntervalIntegrable (iiInt D.ψa D.ψa1) MeasureTheory.volume (-a) a := by
  have hsub : Icc (-a) a ⊆ Ioo (-NormWindow.lamR) NormWindow.lamR := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith)]
  exact iiInt_continuousOn (D.cont_ψa.mono hsub) (D.cont_ψa1.mono hsub)
    (fun s hs => (D.twist_a (abs_lt.2 (hsub hs))).1) (fun s hs => (D.twist_a (abs_lt.2 (hsub hs))).2)

lemma dirA_integrable {a : ℝ} (ha0 : 0 ≤ a) (ha : a < NormWindow.lamR) :
    IntervalIntegrable D.dirA MeasureTheory.volume (-a) a := by
  have hsub : Icc (-a) a ⊆ Ioo (-NormWindow.lamR) NormWindow.lamR := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith)]
  have h0 := D.cont_ψa.mono hsub
  have h1 := D.cont_ψa1.mono hsub
  have h2 := D.cont_ψa2.mono hsub
  have hne : ∀ s ∈ Icc (-a) a, ‖D.ψa s‖ ≠ 0 := fun s hs =>
    norm_ne_zero_iff.2 (D.twist_a (abs_lt.2 (hsub hs))).1
  have hk : ContinuousOn (fun s => ‖D.ψa s‖) (Icc (-a) a) := continuous_norm.comp_continuousOn h0
  have hz1 : ContinuousOn (fun s => (star (D.ψa s) * D.ψa1 s).im) (Icc (-a) a) :=
    Complex.continuous_im.comp_continuousOn ((continuous_star.comp_continuousOn h0).mul h1)
  have hz1r : ContinuousOn (fun s => (star (D.ψa s) * D.ψa1 s).re) (Icc (-a) a) :=
    Complex.continuous_re.comp_continuousOn ((continuous_star.comp_continuousOn h0).mul h1)
  have hz2 : ContinuousOn (fun s => (star (D.ψa s) * D.ψa2 s).im) (Icc (-a) a) :=
    Complex.continuous_im.comp_continuousOn ((continuous_star.comp_continuousOn h0).mul h2)
  have htau : ContinuousOn (tauW D.ψa D.ψa1) (Icc (-a) a) := by
    unfold tauW
    exact hz1.div (hk.pow 2) fun s hs => pow_ne_zero 2 (hne s hs)
  have htau' : ContinuousOn (tauW' D.ψa D.ψa1 D.ψa2) (Icc (-a) a) := by
    unfold tauW'
    exact ((hz2.mul (hk.pow 2)).sub (hz1.mul (continuousOn_const.mul hz1r))).div
      ((hk.pow 2).pow 2) fun s hs => pow_ne_zero 2 (pow_ne_zero 2 (hne s hs))
  have htne : ∀ s ∈ Icc (-a) a, tauW D.ψa D.ψa1 s ≠ 0 := fun s hs => by
    unfold tauW
    exact (div_pos (D.twist_a (abs_lt.2 (hsub hs))).2
      (pow_pos (norm_pos_iff.2 (D.twist_a (abs_lt.2 (hsub hs))).1) 2)).ne'
  unfold dirA
  exact hk.mul ((htau'.div htau htne).pow 2)

end RecData

end Untwisting
