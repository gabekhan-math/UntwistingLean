import UntwistingLean.FlowIntrinsic
import UntwistingLean.CentreArc
import UntwistingLean.DeficitNM

/-!
# Monotone arcs and cores of near-misses, in real units (Step 3 on the flow, part (D))

At a near-miss of the flow read in a recentred window (`c₀ = -i d/ψ`, a critical point of `κ`),
the centre of the recentred window is in normal form with gap `d = λκ/ε` and slope
`b = λ²(w/ε)|ψ_s|` (`center_normal`). `CentreArc.lean` then gives, in real units, with
`ρ_A = wλ b/192` the radius of the charging arc:
* `κ(·, r)` is strictly increasing in the distance to the near-miss on the arclength ball of radius
  `ρ_A` (`real_monotone`);
* the dissipation `∫ κτ² ds` over that ball is at most `40 |ψ_s|` (`real_arc_dissipation`);
* the doubled core, the ball of radius `2κ/|ψ_s|`, dissipates at least `1.5 |ψ_s|` (`real_core`).
-/

open Set Metric Real

namespace Untwisting

/-- The dissipation density `κτ²`. -/
noncomputable def OmegaFlow.dissN (Φ : OmegaFlow) (x r : ℝ) : ℝ := Φ.κ x r * Φ.τ x r ^ 2

lemma OmegaFlow.continuous_dissN (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Continuous fun x => Φ.dissN x r :=
  (Φ.slice_cont Φ.hcκ hr).mul ((Φ.slice_cont Φ.hcτ hr).pow 2)

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ) (D : RecData P.window)

lemma lam_y {y : ℝ} (hy : |y| < 1) : |NormWindow.lamR * y| < NormWindow.lamR := by
  have hl := RecData.lamR_pos
  rw [abs_mul, abs_of_pos hl]
  calc NormWindow.lamR * |y| < NormWindow.lamR * 1 := mul_lt_mul_of_pos_left hy hl
    _ = _ := mul_one _

/-- The recentred window's centre slice in real units: `|ψ'| = λκ/ε`. -/
lemma f0_norm {y : ℝ} (hy : |y| < 1) :
    ‖D.window.f0 y‖ = NormWindow.lamR * (Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D) / P.ε) := by
  have hl := RecData.lamR_pos
  rw [NormWindow.f0, (D.slice_eq hy).1, norm_scl D.hc0 hl, P.kappa_rec D (lam_y hy), pow_one]
  field_simp [P.hε.ne']

/-- The recentred window's centre slice in real units: `Im(ψ̄'ψ'_ξ) = λ³(w/ε²)κ²τ`. -/
lemma f01_im {y : ℝ} (hy : |y| < 1) :
    (star (D.window.f0 y) * D.window.f1 y).im
      = NormWindow.lamR ^ 3 * (P.w / P.ε ^ 2 * (Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D) ^ 2
        * Φ.τ (P.xr D (NormWindow.lamR * y)) (P.tr D))) := by
  obtain ⟨h1, h2, -⟩ := D.slice_eq hy
  rw [NormWindow.f0, NormWindow.f1, h1, h2, star_scl D.hc0, Complex.im_ofReal_mul]
  have hz := P.zeta_rec D (lam_y hy)
  have := P.hε; have := P.hw
  have hz' : (star (D.ψa (NormWindow.lamR * y)) * D.ψa1 (NormWindow.lamR * y)).im
      = P.w / P.ε ^ 2 * (Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D) ^ 2
        * Φ.τ (P.xr D (NormWindow.lamR * y)) (P.tr D)) := by
    rw [hz]; field_simp
  rw [hz']

/-- The dissipation integrand of the slice is `λ³(w²/ε)κτ²`. -/
lemma f0_diss {y : ℝ} (hy : |y| < 1) :
    (star (D.window.f0 y) * D.window.f1 y).im ^ 2 / ‖D.window.f0 y‖ ^ 3
      = NormWindow.lamR ^ 3 * (P.w ^ 2 / P.ε * Φ.dissN (P.xr D (NormWindow.lamR * y)) (P.tr D)) := by
  rw [P.f01_im D hy, P.f0_norm D hy, OmegaFlow.dissN]
  have := P.hε; have := P.hw; have := RecData.lamR_pos
  have := Φ.hκ (P.xr D (NormWindow.lamR * y)) (P.tr D) (P.tr_mem D)
  field_simp

/-- Integrals of the slice's dissipation over `[-a, a]` are `λ²(w/ε)` times the real dissipation over
the arclength ball of radius `wλa`. -/
lemma diss_integral {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    ∫ y in (-a)..a, (star (D.window.f0 y) * D.window.f1 y).im ^ 2 / ‖D.window.f0 y‖ ^ 3
      = NormWindow.lamR ^ 2 * (P.w / P.ε)
        * Φ.locInt (fun x => Φ.dissN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * (NormWindow.lamR * a)) := by
  have hl := RecData.lamR_pos
  have hε := P.hε
  have hw := P.hw
  have hmem : ∀ y ∈ uIcc (-a) a, |y| < 1 := fun y hy => by
    rw [mem_uIcc] at hy
    refine abs_lt.2 ⟨?_, ?_⟩ <;> rcases hy with h | h <;> linarith [h.1, h.2]
  rw [intervalIntegral.integral_congr (g := fun y => NormWindow.lamR ^ 3 * (P.w ^ 2 / P.ε
      * Φ.dissN (P.xr D (NormWindow.lamR * y)) (P.tr D))) fun y hy => P.f0_diss D (hmem y hy),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s => Φ.dissN (P.xr D s) (P.tr D)) hl.ne',
    P.locInt_rec D (Φ.continuous_dissN (P.tr_mem D)) (by positivity)
      (by calc NormWindow.lamR * a < NormWindow.lamR * 1 := mul_lt_mul_of_pos_left ha hl
            _ = _ := mul_one _)]
  rw [mul_neg, smul_eq_mul]
  field_simp

/-- A critical point of `κ` is a critical point of `|ψ|` in the window. -/
lemma crit_window (hcrit : Φ.κs (P.xr D 0) (P.tr D) = 0) :
    (star (P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))) * pξ P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))).re = 0 := by
  have h0 : |(0 : ℝ)| < NormWindow.lamR := by rw [abs_zero]; exact RecData.lamR_pos
  have hre := P.re_rec D h0
  rw [hcrit, mul_zero, mul_zero] at hre
  have hg := P.g_rec D h0
  have e0 : D.ψa 0 = P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)) := by
    simp only [RecData.ψa, Complex.ofReal_zero, D.hφ0]
  have e1 : D.ψa1 0 = pξ P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)) * D.g ((0 : ℝ) : ℂ) := by
    simp only [RecData.ψa1, Complex.ofReal_zero, D.hφ0]
  rw [e0, e1, hg, ← mul_assoc, Complex.re_mul_ofReal] at hre
  have hν0 : 0 < Φ.ν (P.xr D 0) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D 0) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  rcases mul_eq_zero.1 hre with h | h
  · exact h
  · exfalso; have : 0 < Φ.ν (P.xr D 0) P.tc / Φ.ν (P.xr D 0) (P.tr D) := by positivity
    linarith

/-- **The normal form in real units**: gap `λκ/ε`, slope `λ²(w/ε)|ψ_s|`. -/
lemma normal_rec (hc : D.c0 = -Complex.I * (‖P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ)
      / P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    (hcrit : Φ.κs (P.xr D 0) (P.tr D) = 0) :
    D.window.ψ (0, 0) = -(((NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε) : ℝ) : ℂ) * Complex.I) ∧
      pξ D.window.ψ (0, 0)
        = ((NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := D.center_normal hc (P.crit_window D hcrit)
  rw [P.kappa_at D] at h1
  rw [P.pxi_at D, P.nu_at D] at h2
  refine ⟨h1, ?_⟩
  rw [h2]
  have hν0 : 0 < Φ.ν (P.xr D 0) P.tc := Φ.hν _ _ P.tc_mem
  have hν1 : 0 < Φ.ν (P.xr D 0) (P.tr D) := Φ.hν _ _ (P.tr_mem D)
  congr 1
  field_simp

variable (hc : D.c0 = -Complex.I * (‖P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ)
      / P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    (hcrit : Φ.κs (P.xr D 0) (P.tr D) = 0)
include hc hcrit

lemma gap_pos : 0 < NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε) := by
  have := RecData.lamR_pos; have := P.hε; have := Φ.hκ (P.xr D 0) (P.tr D) (P.tr_mem D)
  positivity

lemma slope'_pos : 0 < NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) := by
  have := RecData.lamR_pos; have := P.hε; have := P.hw
  have := Φ.slope_pos (x := P.xr D 0) (P.tr_mem D)
  positivity

lemma slope'_le : NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) ≤ 6 :=
  NormWindow.b_le (P.gap_pos D hc hcrit) (P.slope'_pos D hc hcrit) (P.normal_rec D hc hcrit).1
    (P.normal_rec D hc hcrit).2

/-- **The charging arc is monotone** (in the recentred coordinate `s = λy`, i.e. real arclength
over `w`): `κ` strictly increases away from the near-miss out to `λb/192`. -/
theorem real_monotone
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      < (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48)) :
    StrictMonoOn (fun y => Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D))
        (Icc 0 (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48))) ∧
      StrictAntiOn (fun y => Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D))
        (Icc (-(NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48))) 0) := by
  set b := NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
  have hb6 := P.slope'_le D hc hcrit
  obtain ⟨h1, h2, -⟩ := NormWindow.centre_monotone (P.gap_pos D hc hcrit) (P.slope'_pos D hc hcrit)
    (P.normal_rec D hc hcrit).1 (P.normal_rec D hc hcrit).2 hsmall
  have hy : ∀ y, |y| ≤ b / (4 * 48) → |y| < 1 := fun y hy => by
    have : b / (4 * 48) < 1 := by rw [div_lt_one (by norm_num)]; linarith
    linarith
  have hl := RecData.lamR_pos
  have hε := P.hε
  have e : ∀ y, |y| ≤ b / (4 * 48) → Φ.κ (P.xr D (NormWindow.lamR * y)) (P.tr D)
      = P.ε / NormWindow.lamR * ‖D.window.f0 y‖ := fun y hy' => by
    rw [P.f0_norm D (hy y hy')]; field_simp
  have hk : 0 < P.ε / NormWindow.lamR := by positivity
  refine ⟨fun y1 hy1 y2 hy2 h12 => ?_, fun y1 hy1 y2 hy2 h12 => ?_⟩
  · have a1 : |y1| ≤ b / (4 * 48) := abs_le.2 ⟨by linarith [hy1.1, hy1.2], hy1.2⟩
    have a2 : |y2| ≤ b / (4 * 48) := abs_le.2 ⟨by linarith [hy2.1, hy2.2], hy2.2⟩
    simp only
    rw [e y1 a1, e y2 a2]
    exact mul_lt_mul_of_pos_left (h1 hy1 hy2 h12) hk
  · have a1 : |y1| ≤ b / (4 * 48) := abs_le.2 ⟨hy1.1, by linarith [hy1.1, hy1.2]⟩
    have a2 : |y2| ≤ b / (4 * 48) := abs_le.2 ⟨hy2.1, by linarith [hy2.1, hy2.2]⟩
    simp only
    rw [e y1 a1, e y2 a2]
    exact mul_lt_mul_of_pos_left (h2 hy1 hy2 h12) hk

/-- **The dissipation on the charging arc is at most `40|ψ_s|`** (real units; the arc is the
arclength ball of radius `wλb/192`). -/
theorem real_arc_dissipation
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      ≤ (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48)) :
    Φ.locInt (fun x => Φ.dissN x (P.tr D)) (P.xr D 0) (P.tr D)
        (P.w * (NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
          / (4 * 48))))
      ≤ 40 * Φ.slope (P.xr D 0) (P.tr D) := by
  set b := NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) with hbdef
  have hb6 := P.slope'_le D hc hcrit
  have hb0 := P.slope'_pos D hc hcrit
  have h := NormWindow.centre_arc_dissipation (P.gap_pos D hc hcrit) hb0
    (P.normal_rec D hc hcrit).1 (P.normal_rec D hc hcrit).2 hsmall
  rw [P.diss_integral D (by positivity) (by rw [div_lt_one (by norm_num)]; linarith)] at h
  have hl := RecData.lamR_pos
  have hε := P.hε
  have hw := P.hw
  have hpos : 0 < NormWindow.lamR ^ 2 * (P.w / P.ε) := by positivity
  have e1 : 40 * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)))
      = NormWindow.lamR ^ 2 * (P.w / P.ε) * (40 * Φ.slope (P.xr D 0) (P.tr D)) := by ring
  rw [e1] at h
  exact le_of_mul_le_mul_left h hpos

/-- **The doubled core dissipates at least `1.5|ψ_s|`** (real units; the ball of radius
`2κ/|ψ_s|`). -/
theorem real_core
    (hd3 : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε) ≤ 3)
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      ≤ (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 4 / (10 ^ 5 * 48 ^ 2)) :
    1.5 * Φ.slope (P.xr D 0) (P.tr D)
      ≤ Φ.locInt (fun x => Φ.dissN x (P.tr D)) (P.xr D 0) (P.tr D)
          (2 * Φ.κ (P.xr D 0) (P.tr D) / Φ.slope (P.xr D 0) (P.tr D)) := by
  set d := NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε) with hddef
  set b := NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) with hbdef
  have hb6 := P.slope'_le D hc hcrit
  have hb0 := P.slope'_pos D hc hcrit
  have hd0 := P.gap_pos D hc hcrit
  have h := NormWindow.centre_core hd0 hb0 (P.normal_rec D hc hcrit).1 (P.normal_rec D hc hcrit).2
    hd3 hsmall
  have h2 : 2 * d / b < 1 := by
    have hb3 : b ^ 3 ≤ 216 := by nlinarith [pow_le_pow_left₀ hb0.le hb6 3]
    rw [div_lt_iff₀ hb0]
    have : d ≤ b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) := by
      calc d ≤ b ^ 4 / (10 ^ 5 * 48 ^ 2) := hsmall
        _ = b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) := by ring
    have : b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) ≤ b * (216 / (10 ^ 5 * 48 ^ 2)) :=
      mul_le_mul_of_nonneg_left (by gcongr) hb0.le
    nlinarith
  rw [P.diss_integral D (by positivity) h2] at h
  have hl := RecData.lamR_pos
  have hε := P.hε
  have hw := P.hw
  have hsl := Φ.slope_pos (x := P.xr D 0) (P.tr_mem D)
  have er : P.w * (NormWindow.lamR * (2 * d / b))
      = 2 * Φ.κ (P.xr D 0) (P.tr D) / Φ.slope (P.xr D 0) (P.tr D) := by
    rw [hddef, hbdef]; field_simp
  rw [er] at h
  have hpos : 0 < NormWindow.lamR ^ 2 * (P.w / P.ε) := by positivity
  have e1 : 1.5 * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)))
      = NormWindow.lamR ^ 2 * (P.w / P.ε) * (1.5 * Φ.slope (P.xr D 0) (P.tr D)) := by ring
  rw [e1] at h
  exact le_of_mul_le_mul_left h hpos

end FlowPatch

end Untwisting
