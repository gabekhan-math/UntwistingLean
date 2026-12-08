import UntwistingLean.IntrinsicReal

/-!
# `LevelZero` from the analytic core of thm:AN

`AnalyticCore Φ` is the analytic content of thm:AN: around every material point `x₀` and time
`t'` where `κ² ≤ M` on `[t₁ - 2/M, t₁ + 1/M]` (with `|t' - t₁| ≤ 1/(2M)`), there are functions
`ψ, ψ*, ν, ϖ`, holomorphic on `D(0, c₀M^{-1/2}) × D(t', c₀/M)` (coordinates: arclength `ξ` at
time `t'` from `x₀`, and time), with `ψ* = conj ψ(conj ·)`, `|ψ|, |ψ*| ≤ C₀M^{1/2}`,
`|ν - 1| ≤ 1/4`, which at real points are the flow's gauge-fixed Bishop-frame curvature, speed
ratio and gauge term:
`|ψ| = κ`, `Im(ψ̄ψ_ξ) = Nκ²τ` (the phase turns at rate `τ` in arclength), `ν = N`,
`ϖ = Im(ψ̄ψ_σ)/κ² - (2τκ_s/κ + τ_s)`, and `ϖ(0, ·) = 0` (the gauge).

`levelZero_of_core`: `AnalyticCore Φ → LevelZero Φ`. The complexified intrinsic system (W3) is
lem:intrinsic at real points (`IntrinsicReal.lean`) extended by the identity theorem; the real
structure (W1), the normalisations (W2), twistedness (W4) and the constants of lem:level0 are
derived here.
-/

open Set Metric Filter Topology Real

namespace Untwisting

/-- **The analytic core of thm:AN.** -/
def AnalyticCore (Φ : OmegaFlow) : Prop :=
  ∃ c0 C0 M0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M → ∀ x0 t1 t' : ℝ,
    0 ≤ t1 - 2 / M → t1 + 1 / M < Φ.ω →
    (∀ x, ∀ r ∈ Icc (t1 - 2 / M) (t1 + 1 / M), Φ.κ x r ^ 2 ≤ M) →
    |t' - t1| ≤ 1 / (2 * M) →
    ∃ ψ ψs ν ϖ : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M)) ∧
      AnalyticOnNhd ℂ ψs (ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M)) ∧
      AnalyticOnNhd ℂ ν (ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M)) ∧
      AnalyticOnNhd ℂ ϖ (ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M)) ∧
      (∀ p ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M),
        ψs p = starRingEnd ℂ (ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) ∧
        ‖ψ p‖ ≤ C0 * √M ∧ ‖ψs p‖ ≤ C0 * √M ∧ ‖ν p - 1‖ ≤ 1 / 4) ∧
      (∀ s t : ℝ, ((s : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M) →
        ‖ψ (s, t)‖ = Φ.κ (Φ.chart x0 t' s) t ∧
        (star (ψ (s, t)) * pξ ψ (s, t)).im
          = Φ.ν (Φ.chart x0 t' s) t / Φ.ν (Φ.chart x0 t' s) t'
            * (Φ.κ (Φ.chart x0 t' s) t ^ 2 * Φ.τ (Φ.chart x0 t' s) t) ∧
        ν (s, t) = ((Φ.ν (Φ.chart x0 t' s) t / Φ.ν (Φ.chart x0 t' s) t' : ℝ) : ℂ) ∧
        ϖ (s, t) = (((star (ψ (s, t)) * pσ ψ (s, t)).im / Φ.κ (Φ.chart x0 t' s) t ^ 2
          - (2 * Φ.τ (Φ.chart x0 t' s) t * (Φ.κs (Φ.chart x0 t' s) t / Φ.κ (Φ.chart x0 t' s) t)
            + Φ.τs (Φ.chart x0 t' s) t) : ℝ) : ℂ)) ∧
      (∀ t : ℝ, ((0 : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M) →
        ϖ (0, t) = 0)

lemma real_mem_ball {t t' r : ℝ} : (t : ℂ) ∈ ball (t' : ℂ) r ↔ |t - t'| < r := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Real points of the core polydisc have times in `(0, ω)`. -/
lemma core_time {Φ : OmegaFlow} {c0 M t1 t' t : ℝ} (hM : 0 < M) (hc : c0 ≤ 1 / 2)
    (h0 : 0 ≤ t1 - 2 / M) (h1 : t1 + 1 / M < Φ.ω) (ht' : |t' - t1| ≤ 1 / (2 * M))
    (ht : |t - t'| < c0 / M) : t ∈ Ioo 0 Φ.ω := by
  have e1 : c0 / M ≤ 1 / (2 * M) := by
    rw [div_le_div_iff₀ hM (by positivity)]; nlinarith
  have e2 : 1 / (2 * M) + 1 / (2 * M) = 1 / M := by field_simp; ring
  have h2M : 0 < 1 / M := by positivity
  have := abs_lt.1 ht
  have := abs_le.1 ht'
  have h2 : 2 / M = 2 * (1 / M) := by ring
  constructor <;> linarith

open Classical in
set_option maxHeartbeats 4000000 in
/-- **`LevelZero` from the analytic core.** -/
theorem levelZero_of_core {Φ : OmegaFlow} (hC : AnalyticCore Φ) : LevelZero Φ := by
  obtain ⟨c0, C0, M0, hc0, hc12, hM0, hcore⟩ := hC
  set a := max 1 (C0 / 3) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hCa : C0 ≤ 3 * a := by have := le_max_right 1 (C0 / 3); linarith
  set c1 := min c0 (1 / (7 * a)) with hc1
  have hc1p : 0 < c1 := lt_min hc0 (by positivity)
  have hc1c : c1 ≤ c0 := min_le_left _ _
  have hc1a : c1 ≤ 1 / (7 * a) := min_le_right _ _
  have hac1 : a * c1 ≤ 1 / 7 := by
    calc a * c1 ≤ a * (1 / (7 * a)) := mul_le_mul_of_nonneg_left hc1a ha0.le
      _ = 1 / 7 := by field_simp
  have hc1le : c1 ≤ 1 / 7 := by nlinarith
  refine ⟨c1, C0, max M0 2, hc1p, lt_max_of_lt_left hM0, fun M hM x0 t1 t' h0 h1 hκ ht' => ?_⟩
  have hM2 : (2 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by linarith
  have hsM : 0 < √M := Real.sqrt_pos.2 hMpos
  have hsq : √M ^ 2 = M := Real.sq_sqrt hMpos.le
  obtain ⟨ψ, ψs, ν, ϖ, aψ, aψs, aν, aϖ, hB, hI, hg⟩ :=
    hcore M (le_trans (le_max_left _ _) hM) x0 t1 t' h0 h1 hκ ht'
  set U := ball (0 : ℂ) (c0 / √M) ×ˢ ball (t' : ℂ) (c0 / M)
  set w := c1 / √M with hw
  have hw0 : 0 < w := by positivity
  set V := Ppoly 0 t' w 1
  have hw2 : w ^ 2 * 1 = c1 ^ 2 / M := by rw [hw, div_pow, hsq, mul_one]
  have hVU : V ⊆ U := by
    refine prod_mono (ball_subset_ball ?_) (ball_subset_ball ?_)
    · exact div_le_div_of_nonneg_right hc1c hsM.le
    · rw [hw2]
      exact div_le_div_of_nonneg_right (by nlinarith) hMpos.le
  have ht'mem : t' ∈ Ico 0 Φ.ω := by
    have := core_time (Φ := Φ) (c0 := c0) (t := t') hMpos hc12 h0 h1 ht' (by
      rw [sub_self, abs_zero]; positivity)
    exact ⟨this.1.le, this.2⟩
  have bψ : AnalyticOnNhd ℂ ψ V := aψ.mono hVU
  have bψs : AnalyticOnNhd ℂ ψs V := aψs.mono hVU
  have bν : AnalyticOnNhd ℂ ν V := aν.mono hVU
  have bϖ : AnalyticOnNhd ℂ ϖ V := aϖ.mono hVU
  have hR : RealCore Φ x0 t' V ψ ψs ν ϖ :=
    { ht' := ht'mem
      hU := isOpen_Ppoly _ _ _ _
      hUt := fun s t h => core_time hMpos hc12 h0 h1 ht' (real_mem_ball.1 (hVU h).2)
      aψ := aψ.mono hVU
      aψs := aψs.mono hVU
      aν := aν.mono hVU
      aϖ := aϖ.mono hVU
      hconj := fun p hp => (hB p (hVU hp)).1
      I1 := fun s t h => (hI s t (hVU h)).1
      I2 := fun s t h => (hI s t (hVU h)).2.1
      I3 := fun s t h => (hI s t (hVU h)).2.2.1
      I4 := fun s t h => (hI s t (hVU h)).2.2.2 }
  have hνne : ∀ p ∈ V, ν p ≠ 0 := fun p hp h => by
    have := (hB p (hVU hp)).2.2.2
    rw [h, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  have hη : (a * √M) ^ 2 * w ^ 2 = (a * c1) ^ 2 := by
    rw [hw, mul_pow, div_pow, hsq]; field_simp
  have hη7 : (a * c1) ^ 2 ≤ 1 / 49 := by
    have : 0 ≤ a * c1 := by positivity
    nlinarith
  -- the patch
  let P : Patch M :=
    { xc := 0, tc := t', ε := a * √M, w := w, T := 1, ψ := ψ, ψs := ψs, ν := ν, ϖ := ϖ
      hε := by positivity
      hw := hw0
      hΓ := hM2
      hη1 := by rw [hη]; linarith
      hT0 := by
        have hl : (1 : ℝ) / 2 ≤ Real.log M := by
          have := Real.one_sub_inv_le_log_of_pos hMpos
          have : M⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ hMpos (by norm_num)]; linarith
          linarith
        rw [div_le_one (by positivity)]; linarith
      hT1 := le_rfl
      hηT := by rw [mul_one, hη]; linarith
      aψ := aψ.mono hVU
      aψs := aψs.mono hVU
      aν := aν.mono hVU
      aϖ := aϖ.mono hVU
      W1ψ := fun p hp => (hB p (hVU hp)).1
      W1ν := fun x t h => by rw [hR.I3 x t h, Complex.ofReal_im]
      W1ϖ := fun x t h => by rw [hR.I4 x t h, Complex.ofReal_im]
      W2ψ := fun p hp => by
        have := (hB p (hVU hp)).2.1
        have : C0 * √M ≤ 3 * (a * √M) := by nlinarith
        linarith
      W2ψs := fun p hp => by
        have := (hB p (hVU hp)).2.2.1
        have : C0 * √M ≤ 3 * (a * √M) := by nlinarith
        linarith
      W2ν := fun x hx => by
        have key := disc_eq_zero (g := fun z => ν (z, t') - 1) (c := 0) (r := w)
          (fun z hz => ((aν.mono hVU) (z, t') ⟨hz, mem_ball_self (by positivity)⟩).comp
            (f := fun z' : ℂ => (z', (t' : ℂ))) (analyticAt_id.prod analyticAt_const) |>.sub
            analyticAt_const)
          (fun s hs => by
            have hmem : ((s : ℂ), (t' : ℂ)) ∈ V := ⟨by simpa using hs, mem_ball_self (by positivity)⟩
            show ν ((s : ℂ), (t' : ℂ)) - 1 = 0
            rw [hR.I3 s t' hmem, div_self (Φ.hν _ _ ht'mem).ne', Complex.ofReal_one, sub_self])
          x (by simpa using hx)
        exact sub_eq_zero.1 key
      W2ϖ := fun t ht => by
        have key := disc_eq_zero (g := fun τ => ϖ (0, τ)) (c := t') (r := w ^ 2 * 1)
          (fun τ hτ => ((aϖ.mono hVU) (0, τ) ⟨mem_ball_self hw0, hτ⟩).comp
            (f := fun τ' : ℂ => ((0 : ℂ), τ')) (analyticAt_const.prod analyticAt_id))
          (fun r hr => hg r (hVU ⟨mem_ball_self hw0, hr⟩)) t ht
        simpa using key
      W3ψ := by
        refine polydisc_eq (AnalyticOnNhd.pσ bψ) ?_ (fun s t h => hR.W3ψ_real h)
        intro p hp
        have hinv : AnalyticAt ℂ (fun q => (ν q)⁻¹) p := (bν p hp).inv (hνne p hp)
        have h1 := AnalyticOnNhd.pξ (AnalyticOnNhd.pξ bψ) p hp
        have h2 := AnalyticOnNhd.pξ bν p hp
        have h3 := AnalyticOnNhd.pξ bψ p hp
        exact (((hinv.pow 2).mul h1).sub (((hinv.pow 3).mul h2).mul h3)).add
          ((((bψ p hp).mul (bψs p hp)).add (analyticAt_const.mul (bϖ p hp))).mul (bψ p hp))
      W3ν := by
        refine polydisc_eq (AnalyticOnNhd.pσ bν) ?_ (fun s t h => hR.W3ν_real h)
        intro p hp
        exact (((bψ p hp).mul (bψs p hp)).mul (bν p hp)).neg
      W3ϖ := by
        refine polydisc_eq (AnalyticOnNhd.pξ bϖ) ?_ (fun s t h => hR.W3ϖ_real h)
        intro p hp
        have h3 := AnalyticOnNhd.pξ bψ p hp
        have h4 := AnalyticOnNhd.pξ bψs p hp
        have hnum := ((bψs p hp).mul h3).sub ((bψ p hp).mul h4)
        exact AnalyticAt.div hnum analyticAt_const (by simp)
      W4 := fun s t h => ⟨hR.psi_ne h, by
        rw [hR.I2 s t h]
        have := hR.N_pos h; have := hR.kappa_pos h
        have := Φ.hτ (Φ.chart x0 t' s) t (hR.time_mem h)
        positivity⟩ }
  have htime : 0 < t' - w ^ 2 * 1 ∧ t' + w ^ 2 * 1 < Φ.ω := by
    have hlt : w ^ 2 * 1 < c0 / M := by
      rw [hw2]
      apply div_lt_div_of_pos_right _ hMpos
      nlinarith
    have hA := core_time (Φ := Φ) (t := t' - w ^ 2 * 1) hMpos hc12 h0 h1 ht' (by
      rw [show t' - w ^ 2 * 1 - t' = -(w ^ 2 * 1) by ring, abs_neg, abs_of_pos (by positivity)]
      exact hlt)
    have hB' := core_time (Φ := Φ) (t := t' + w ^ 2 * 1) hMpos hc12 h0 h1 ht' (by
      rw [show t' + w ^ 2 * 1 - t' = w ^ 2 * 1 by ring, abs_of_pos (by positivity)]
      exact hlt)
    exact ⟨hA.1, hB'.2⟩
  let FP : FlowPatch Φ M :=
    { toPatch := P
      y := Φ.chart x0 t'
      hyd := fun ξ => OmegaFlow.hasDerivAt_chart ht'mem ξ
      htime := htime
      hκ := fun ξ t h => hR.I1 ξ t h
      hν := fun ξ t h => hR.I3 ξ t h
      hζ := fun ξ t h => hR.I2 ξ t h }
  exact ⟨FP, OmegaFlow.chart_zero ht'mem, rfl, rfl, rfl, rfl⟩

/-- **The untwisting theorem, from the analytic core of thm:AN.** No closed curve shortening flow
in `ℝ³` stays twisted (`κ, τ > 0`) up to its singular time, if its gauge-fixed Bishop-frame
curvature extends holomorphically as in thm:AN. -/
theorem false_of_AnalyticCore (Φ : OmegaFlow) (hC : AnalyticCore Φ) : False :=
  Φ.false_of_LevelZero (levelZero_of_core hC)

end Untwisting
