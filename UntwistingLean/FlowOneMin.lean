import UntwistingLean.FlowArc

/-!
# One near-miss at one time: pointwise ingredients (Step 3 on the flow, part (E))

At a point `x(s)` of a recentred window (`|s| < λ`), in real units:
* the real weighted-dissipation density is at most the window's (scale-`(ε, w)`) density plus the
  dissipation times the weight shift `Σ⁺`, `Σ = log(1/(ε²w))` (`IIden_le`);
* where `κ ≥ εη` (`0 < η ≤ 1`), the window density is at most the dissipation times
  `log 8 + 3 log(1/η)` (`iiN_le_of_ge`), because the normalised `u` is at most `8/κ̂³`;
* on the charging arc, `κ/ε ≥ (7/8) b̂ |s|`, `b̂ = (w/ε)|ψ_s|` (`real_lower`), so the points with
  `κ < εη` lie within `|s| < (8/7) η/b̂`;
* the recentred coordinate inverts real arclength (`xr_S`).
-/

open Set Metric Real

namespace Untwisting

/-- The real weighted-dissipation density `κτ²(log u - 2)⁺`. -/
noncomputable def OmegaFlow.IIden (Φ : OmegaFlow) (x r : ℝ) : ℝ :=
  Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0

/-- The real density exceeds the scale-`(ε, w)` density by at most the dissipation times `Σ⁺`. -/
lemma OmegaFlow.IIden_le (Φ : OmegaFlow) {ε w x r : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hr : r ∈ Ico 0 Φ.ω) :
    Φ.IIden x r ≤ Φ.iiN ε w x r + Φ.dissN x r * max (log (1 / (ε ^ 2 * w))) 0 := by
  have hκ := Φ.hκ x r hr
  have hτ := Φ.hτ x r hr
  unfold OmegaFlow.IIden OmegaFlow.iiN OmegaFlow.dissN
  have hlog : log (Φ.τ x r / Φ.κ x r ^ 2) = log (Φ.τ x r / Φ.κ x r ^ 2 * (ε ^ 2 * w))
      + log (1 / (ε ^ 2 * w)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  rw [hlog, ← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (by positivity)
  have := le_max_left (log (Φ.τ x r / Φ.κ x r ^ 2 * (ε ^ 2 * w)) - 2) 0
  have := le_max_left (log (1 / (ε ^ 2 * w))) 0
  linarith

/-- The `ENNReal` integral of `f` over the arclength ball of radius `ρ` about `x` at time `r`. -/
noncomputable def OmegaFlow.locE (Φ : OmegaFlow) (f : ℝ → ℝ) (x r ρ : ℝ) : ENNReal :=
  ∫⁻ x' in {x' | |Φ.S x' r - Φ.S x r| ≤ ρ}, ENNReal.ofReal (f x' * Φ.ν x' r)

lemma OmegaFlow.measurableSet_ball (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x ρ : ℝ) :
    MeasurableSet {x' | |Φ.S x' r - Φ.S x r| ≤ ρ} := by
  have hS : Continuous fun x' => Φ.S x' r :=
    continuous_iff_continuousAt.2 fun x' => (Φ.hxS x' r hr).continuousAt
  exact measurableSet_le ((hS.sub continuous_const).abs.measurable) measurable_const

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ) (D : RecData P.window)

/-- The arclength slope in a recentred window is at most `8`. -/
lemma psia1_le {s : ℝ} (hs : |s| < NormWindow.lamR) : ‖D.ψa1 s‖ ≤ 8 := by
  have hb := RecData.ball_of_lam hs
  have hp := D.φσ0_mem hb
  have hφ := D.φ_half hb
  have h1 : ‖pξ P.window.ψ (D.φ s, ((D.σ0 : ℝ) : ℂ))‖ ≤ 6 := P.window.dpsi_le hφ hp.2
  have h2 := (P.window.nu_bounds hp).1
  have hg : ‖D.g s‖ ≤ 4 / 3 := by
    rw [RecData.g_eq, norm_inv]
    calc ‖P.window.ν (D.φ s, D.σ0)‖⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 4 / 3 := by norm_num
  show ‖pξ P.window.ψ (D.φ s, D.σ0) * D.g s‖ ≤ 8
  rw [norm_mul]
  calc ‖pξ P.window.ψ (D.φ s, ((D.σ0 : ℝ) : ℂ))‖ * ‖D.g s‖ ≤ 6 * (4 / 3) :=
        mul_le_mul h1 hg (norm_nonneg _) (by norm_num)
    _ = 8 := by norm_num

/-- **Away from the bottom, the window weight is bounded**: if `κ ≥ εη` at `x(s)`, the scale-`(ε, w)`
density is at most `κτ² (log 8 + 3 log(1/η))`. -/
lemma iiN_le_of_ge {s η : ℝ} (hs : |s| < NormWindow.lamR) (hη : 0 < η) (hη1 : η ≤ 1)
    (hge : P.ε * η ≤ Φ.κ (P.xr D s) (P.tr D)) :
    Φ.iiN P.ε P.w (P.xr D s) (P.tr D)
      ≤ Φ.dissN (P.xr D s) (P.tr D) * (log 8 + 3 * log (1 / η)) := by
  have hε := P.hε
  have hw := P.hw
  have hr := P.tr_mem D
  have hz := P.zeta_rec D hs
  have hk := P.kappa_rec D hs
  set κ := Φ.κ (P.xr D s) (P.tr D)
  set τ := Φ.τ (P.xr D s) (P.tr D)
  have hκ : 0 < κ := Φ.hκ _ _ hr
  have hτ : 0 < τ := Φ.hτ _ _ hr
  -- `û = Im(ψ̄_a ψ_a')/κ̂⁴ ≤ 8/κ̂³`
  have hka : ‖D.ψa s‖ = κ / P.ε := by rw [hk]; field_simp
  have hIm : (star (D.ψa s) * D.ψa1 s).im ≤ κ / P.ε * 8 := by
    rw [← hka]
    calc (star (D.ψa s) * D.ψa1 s).im ≤ ‖star (D.ψa s) * D.ψa1 s‖ := Complex.im_le_norm _
      _ = ‖D.ψa s‖ * ‖D.ψa1 s‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖D.ψa s‖ * 8 := mul_le_mul_of_nonneg_left (P.psia1_le D hs) (norm_nonneg _)
  have hu : τ / κ ^ 2 * (P.ε ^ 2 * P.w) ≤ 8 / (κ / P.ε) ^ 3 := by
    have hzI : (star (D.ψa s) * D.ψa1 s).im = P.w / P.ε ^ 2 * (κ ^ 2 * τ) := by
      rw [hz]; field_simp
    have e : τ / κ ^ 2 * (P.ε ^ 2 * P.w) = (star (D.ψa s) * D.ψa1 s).im / (κ / P.ε) ^ 4 := by
      rw [hzI]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ (κ / P.ε) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right hIm h3
    have e2 : κ / P.ε * 8 * (κ / P.ε) ^ 3 = 8 * (κ / P.ε) ^ 4 := by ring
    linarith
  have hkη : η ≤ κ / P.ε := by rw [le_div_iff₀ hε]; linarith
  have hlog : log (τ / κ ^ 2 * (P.ε ^ 2 * P.w)) ≤ log 8 + 3 * log (1 / η) := by
    calc log (τ / κ ^ 2 * (P.ε ^ 2 * P.w)) ≤ log (8 / (κ / P.ε) ^ 3) :=
          Real.log_le_log (by positivity) hu
      _ ≤ log (8 / η ^ 3) := Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hη.le hkη 3))
      _ = log 8 + 3 * log (1 / η) := by
          rw [Real.log_div (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow]
          push_cast; ring
  unfold OmegaFlow.iiN OmegaFlow.dissN
  refine mul_le_mul_of_nonneg_left (max_le (by linarith) ?_) (by positivity)
  have : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
  linarith

/-- The recentred coordinate inverts real arclength at the recentred time. -/
lemma xr_S {x : ℝ} (hx : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| < P.w * NormWindow.lamR) :
    P.xr D ((Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w) = x := by
  have hw := P.hw
  have hs : |(Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w| < NormWindow.lamR := by
    rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]; linarith
  refine (Φ.strictMono_S (P.tr_mem D)).injective ?_
  show Φ.S (P.xr D _) (P.tr D) = Φ.S x (P.tr D)
  rw [P.S_rec D hs]
  field_simp
  ring

variable (hc : D.c0 = -Complex.I * (‖P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ)
      / P.window.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    (hcrit : Φ.κs (P.xr D 0) (P.tr D) = 0)
include hc hcrit

/-- **Linear growth on the charging arc**: `κ/ε ≥ (7/8) b̂ |s|` for `|s| ≤ λb/192`
(`b = λ²b̂`, `b̂ = (w/ε)|ψ_s|`). -/
theorem real_lower
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      < (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48))
    {s : ℝ} (hs : |s| ≤ NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε
      * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48))) :
    7 / 8 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) * |s|
      ≤ Φ.κ (P.xr D s) (P.tr D) / P.ε := by
  set b := NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) with hbdef
  have hb6 := P.slope'_le D hc hcrit
  have hl := RecData.lamR_pos
  obtain ⟨-, -, h3⟩ := NormWindow.centre_monotone (P.gap_pos D hc hcrit) (P.slope'_pos D hc hcrit)
    (P.normal_rec D hc hcrit).1 (P.normal_rec D hc hcrit).2 hsmall
  set y := s / NormWindow.lamR
  have hsy : s = NormWindow.lamR * y := by simp only [y]; field_simp
  have hy : |y| ≤ b / (4 * 48) := by
    simp only [y]; rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]; linarith
  have hy1 : |y| < 1 := by
    have : b / (4 * 48) < 1 := by rw [div_lt_one (by norm_num)]; linarith
    linarith
  have h := h3 y hy
  rw [P.f0_norm D hy1] at h
  rw [hsy, abs_mul, abs_of_pos hl]
  have e : 7 / 8 * b * |y| = NormWindow.lamR * (7 / 8 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
      * (NormWindow.lamR * |y|)) := by rw [hbdef]; ring
  rw [e] at h
  exact le_of_mul_le_mul_left h hl

omit hc hcrit in
/-- The arclength ball in a recentred window is `[x(-R), x(R)]`. -/
lemma ball_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R < NormWindow.lamR) :
    {x' | |Φ.S x' (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * R} = Icc (P.xr D (-R)) (P.xr D R) := by
  have hw := P.hw
  have hm := Φ.strictMono_S (P.tr_mem D)
  have hRa : |R| < NormWindow.lamR := by rwa [abs_of_nonneg hR0]
  have hRb : |-R| < NormWindow.lamR := by rwa [abs_neg, abs_of_nonneg hR0]
  have e1 := P.S_rec D hRa
  have e2 := P.S_rec D hRb
  ext x'
  simp only [mem_setOf_eq, mem_Icc, abs_le]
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

omit hc hcrit in
/-- For continuous nonnegative `f`, the `ENNReal` ball integral is the real one. -/
lemma locE_eq {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < NormWindow.lamR) :
    Φ.locE f (P.xr D 0) (P.tr D) (P.w * R)
      = ENNReal.ofReal (Φ.locInt f (P.xr D 0) (P.tr D) (P.w * R)) := by
  unfold OmegaFlow.locE OmegaFlow.locInt
  rw [P.ball_eq D hR0 hR]
  have hc : Continuous fun x => f x * Φ.ν x (P.tr D) := hf.mul (Φ.slice_cont Φ.hcν (P.tr_mem D))
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc)
    (Filter.Eventually.of_forall fun x => mul_nonneg (hf0 x) (Φ.hν x _ (P.tr_mem D)).le)]

omit hc hcrit in
lemma iiN_nonneg (x : ℝ) : 0 ≤ Φ.iiN P.ε P.w x (P.tr D) := by
  unfold OmegaFlow.iiN
  have := Φ.hκ x _ (P.tr_mem D); have := Φ.hτ x _ (P.tr_mem D)
  positivity

omit hc hcrit in
lemma dissN_nonneg (x : ℝ) : 0 ≤ Φ.dissN x (P.tr D) := by
  unfold OmegaFlow.dissN
  have := Φ.hκ x _ (P.tr_mem D)
  positivity

/-- **One near-miss at one time** (`prop:charged`, the weighted-dissipation side). Over its charging
arc `A` (the ball of radius `wλb/192`), the real weighted dissipation at super-flat points is at most
the window's weighted dissipation over the ball of the window's range `wR_I`
(`R_I = max(log(1/(λk)) k/b̂, 2η/b̂)`), plus `40|ψ_s|(log 8 + 3 log(1/η) + Σ⁺)`. Here `η` is the
normalised threshold, `k = κ/ε`, `b̂ = (w/ε)|ψ_s|`, `Σ = log(1/(ε²w))`. -/
theorem one_min_II {θ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      < (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48))
    {R : ℝ} (hRη : 2 * η / (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) ≤ R)
    (hR : R < NormWindow.lamR) :
    ∫⁻ x in {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)|
        ≤ P.w * (NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
          / (4 * 48)))},
        ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0) * Φ.ν x (P.tr D))
      ≤ ENNReal.ofReal (Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R))
        + ENNReal.ofReal ((log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0)
          * (40 * Φ.slope (P.xr D 0) (P.tr D))) := by
  set b := NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) with hbdef
  set bh := P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D) with hbh
  set ρ := NormWindow.lamR * (b / (4 * 48)) with hρ
  set A := {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * ρ}
  set B := {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * R}
  set K := log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0 with hK
  have hε := P.hε
  have hw := P.hw
  have hl := RecData.lamR_pos
  have hr := P.tr_mem D
  have hb6 := P.slope'_le D hc hcrit
  have hb0 := P.slope'_pos D hc hcrit
  have hbh0 : 0 < bh := by have := Φ.slope_pos (x := P.xr D 0) hr; positivity
  have hρl : ρ < NormWindow.lamR := by
    rw [hρ]
    calc NormWindow.lamR * (b / (4 * 48)) < NormWindow.lamR * 1 :=
          mul_lt_mul_of_pos_left (by rw [div_lt_one (by norm_num)]; linarith) hl
      _ = _ := mul_one _
  have hρ0 : 0 ≤ ρ := by positivity
  have hR0 : 0 ≤ R := le_trans (by positivity) hRη
  have hK0 : 0 ≤ K := by
    have : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
    have := le_max_right (log (1 / (P.ε ^ 2 * P.w))) 0
    rw [hK]; linarith
  -- pointwise
  have hpt : ∀ x ∈ A, ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0)
        * Φ.ν x (P.tr D))
      ≤ B.indicator (fun x => ENNReal.ofReal (Φ.iiN P.ε P.w x (P.tr D) * Φ.ν x (P.tr D))) x
        + ENNReal.ofReal (K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D))) := by
    intro x hx
    have hν := Φ.hν x _ hr
    have hd0 := P.dissN_nonneg D x
    have hi0 := P.iiN_nonneg D x
    split_ifs with hθ
    swap
    · rw [zero_mul, ENNReal.ofReal_zero]; exact zero_le
    have hII := Φ.IIden_le (x := x) hε hw hr
    -- the window coordinate of `x`
    have hxA : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * ρ := hx
    have hlt : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| < P.w * NormWindow.lamR :=
      lt_of_le_of_lt hxA (mul_lt_mul_of_pos_left hρl hw)
    set s := (Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w with hsdef
    have hxs : P.xr D s = x := P.xr_S D hlt
    have hs : |s| ≤ ρ := by rw [hsdef, abs_div, abs_of_pos hw, div_le_iff₀ hw]; linarith
    have hsl : |s| < NormWindow.lamR := lt_of_le_of_lt hs hρl
    by_cases hk : Φ.κ x (P.tr D) < P.ε * η
    · -- near the bottom: inside the window's range
      have hlow := P.real_lower D hc hcrit hsmall (s := s) hs
      rw [hxs] at hlow
      have hsη : |s| ≤ R := by
        have h1 : 7 / 8 * bh * |s| < η := by
          calc 7 / 8 * bh * |s| ≤ Φ.κ x (P.tr D) / P.ε := hlow
            _ < η := by rw [div_lt_iff₀ hε]; linarith
        have h2 : |s| ≤ 2 * η / bh := by
          rw [le_div_iff₀ hbh0]; nlinarith [abs_nonneg s]
        linarith
      have hxB : x ∈ B := by
        show |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * R
        have : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| = P.w * |s| := by
          rw [hsdef, abs_div, abs_of_pos hw]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_left hsη hw.le
      rw [Set.indicator_of_mem hxB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmK : max (log (1 / (P.ε ^ 2 * P.w))) 0 ≤ K := by
        have : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
        have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
        rw [hK]; linarith
      have h1 := mul_le_mul_of_nonneg_right hII hν.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmK hd0) hν.le
      have e1 : (Φ.iiN P.ε P.w x (P.tr D) + Φ.dissN x (P.tr D) * max (log (1 / (P.ε ^ 2 * P.w))) 0)
          * Φ.ν x (P.tr D) = Φ.iiN P.ε P.w x (P.tr D) * Φ.ν x (P.tr D)
            + Φ.dissN x (P.tr D) * max (log (1 / (P.ε ^ 2 * P.w))) 0 * Φ.ν x (P.tr D) := by ring
      have e2 : K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) = Φ.dissN x (P.tr D) * K * Φ.ν x (P.tr D) := by
        ring
      rw [e1] at h1
      rw [e2]
      linarith
    · -- away from the bottom: the weight is bounded
      push_neg at hk
      have hge := P.iiN_le_of_ge D hsl hη hη1 (by rw [hxs]; exact hk)
      rw [hxs] at hge
      refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      refine ENNReal.ofReal_le_ofReal ?_
      have e : K * Φ.dissN x (P.tr D) = Φ.dissN x (P.tr D) * (log 8 + 3 * log (1 / η))
          + Φ.dissN x (P.tr D) * max (log (1 / (P.ε ^ 2 * P.w))) 0 := by rw [hK]; ring
      have h3 : Φ.IIden x (P.tr D) ≤ K * Φ.dissN x (P.tr D) := by rw [e]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hν.le
      have e2 : K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) = K * Φ.dissN x (P.tr D) * Φ.ν x (P.tr D) := by
        ring
      rw [e2]; exact h4
  -- integrate
  have hmA := Φ.measurableSet_ball hr (P.xr D 0) (P.w * ρ)
  have hmB := Φ.measurableSet_ball hr (P.xr D 0) (P.w * R)
  have hcI : Continuous fun x => Φ.iiN P.ε P.w x (P.tr D) * Φ.ν x (P.tr D) :=
    (Φ.continuous_iiN hε hw hr).mul (Φ.slice_cont Φ.hcν hr)
  have hcD : Continuous fun x => K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) :=
    continuous_const.mul ((Φ.continuous_dissN hr).mul (Φ.slice_cont Φ.hcν hr))
  calc ∫⁻ x in A, ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0)
        * Φ.ν x (P.tr D))
      ≤ ∫⁻ x in A, (B.indicator (fun x => ENNReal.ofReal (Φ.iiN P.ε P.w x (P.tr D)
          * Φ.ν x (P.tr D))) x + ENNReal.ofReal (K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)))) :=
        MeasureTheory.setLIntegral_mono' hmA hpt
    _ = (∫⁻ x in A, B.indicator (fun x => ENNReal.ofReal (Φ.iiN P.ε P.w x (P.tr D)
          * Φ.ν x (P.tr D))) x)
        + ∫⁻ x in A, ENNReal.ofReal (K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D))) :=
        MeasureTheory.lintegral_add_left (hcI.measurable.ennreal_ofReal.indicator hmB) _
    _ ≤ Φ.locE (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R)
        + ENNReal.ofReal K * Φ.locE (fun x => Φ.dissN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * ρ) := by
        refine add_le_add ?_ (le_of_eq ?_)
        · calc ∫⁻ x in A, B.indicator (fun x => ENNReal.ofReal (Φ.iiN P.ε P.w x (P.tr D)
                * Φ.ν x (P.tr D))) x
              ≤ ∫⁻ x, B.indicator (fun x => ENNReal.ofReal (Φ.iiN P.ε P.w x (P.tr D)
                * Φ.ν x (P.tr D))) x := MeasureTheory.setLIntegral_le_lintegral _ _
            _ = _ := by rw [MeasureTheory.lintegral_indicator hmB]; rfl
        · unfold OmegaFlow.locE
          beta_reduce
          have hm : Measurable fun x => ENNReal.ofReal (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) :=
            ((Φ.continuous_dissN hr).mul (Φ.slice_cont Φ.hcν hr)).measurable.ennreal_ofReal
          rw [← MeasureTheory.lintegral_const_mul _ hm]
          refine MeasureTheory.lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul hK0]
    _ ≤ _ := by
        rw [P.locE_eq D (Φ.continuous_iiN hε hw hr) (P.iiN_nonneg D) hR0 hR,
          P.locE_eq D (Φ.continuous_dissN hr) (P.dissN_nonneg D) hρ0 hρl]
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
        have := P.real_arc_dissipation D hc hcrit hsmall.le
        rw [hρ, ← mul_div_assoc] at *
        convert this using 3

omit hc hcrit in
lemma dirN_nonneg (x : ℝ) : 0 ≤ Φ.dirN x (P.tr D) := by
  unfold OmegaFlow.dirN
  have := Φ.hκ x _ (P.tr_mem D)
  positivity

/-- **One near-miss at one time** (`prop:charged`, both sides). Let `R_I` be the window's `IIval`
range and `R_D` its `Dval` range (real radii `wR_I`, `wR_D`). Either the near-miss is a *deficit*,
`L|ψ_s| < I - D` with `I`, `D` the real local integrals over these balls, or it is not. In both
cases the real weighted dissipation at super-flat points of the charging arc is at most the local
Dirichlet term, plus `|ψ_s|(L + 40(log 8 + 3 log(1/η) + Σ⁺))`, plus `I` if it is a deficit. -/
theorem one_min {θ η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      < (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48))
    {R RD : ℝ} (hRη : 2 * η / (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D)) ≤ R)
    (hR : R < NormWindow.lamR) (hRD0 : 0 ≤ RD) (hRD : RD < NormWindow.lamR) (hL : 0 ≤ L) :
    ∫⁻ x in {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)|
        ≤ P.w * (NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
          / (4 * 48)))},
        ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0) * Φ.ν x (P.tr D))
      ≤ Φ.locE (fun x => Φ.dirN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * RD)
        + ENNReal.ofReal (Φ.slope (P.xr D 0) (P.tr D)
          * (L + 40 * (log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0)))
        + (if L * Φ.slope (P.xr D 0) (P.tr D)
              < Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R)
                - Φ.locInt (fun x => Φ.dirN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * RD)
            then ENNReal.ofReal (Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D)
              (P.w * R))
            else 0) := by
  have hr := P.tr_mem D
  have hsl := Φ.slope_pos (x := P.xr D 0) hr
  set K := log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
    have := le_max_right (log (1 / (P.ε ^ 2 * P.w))) 0
    rw [hK]; linarith
  have h1 := P.one_min_II D hc hcrit (θ := θ) hη hη1 hsmall hRη hR
  rw [← hK] at h1
  set I := Φ.locInt (fun x => Φ.iiN P.ε P.w x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * R)
  set Dd := Φ.locInt (fun x => Φ.dirN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * RD)
  have hDe : Φ.locE (fun x => Φ.dirN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * RD) = ENNReal.ofReal Dd :=
    P.locE_eq D (Φ.continuous_dirN hr) (P.dirN_nonneg D) hRD0 hRD
  rw [hDe]
  have hsplit : ENNReal.ofReal (Φ.slope (P.xr D 0) (P.tr D) * (L + 40 * K))
      = ENNReal.ofReal (L * Φ.slope (P.xr D 0) (P.tr D))
        + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hsplit]
  split_ifs with hdef
  · -- a deficit
    calc _ ≤ ENNReal.ofReal I + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D))) := h1
      _ ≤ _ := by
        calc ENNReal.ofReal I + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D)))
            ≤ (ENNReal.ofReal Dd + ENNReal.ofReal (L * Φ.slope (P.xr D 0) (P.tr D))
                + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D)))) + ENNReal.ofReal I := by
              rw [add_comm (ENNReal.ofReal I)]
              exact add_le_add (le_add_of_nonneg_left zero_le) le_rfl
          _ = _ := by ring
  · -- not a deficit: `I ≤ D + L|ψ_s|`
    push_neg at hdef
    have hI : ENNReal.ofReal I ≤ ENNReal.ofReal Dd + ENNReal.ofReal (L * Φ.slope (P.xr D 0) (P.tr D)) := by
      calc ENNReal.ofReal I ≤ ENNReal.ofReal (Dd + L * Φ.slope (P.xr D 0) (P.tr D)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := ENNReal.ofReal_add_le
    calc _ ≤ ENNReal.ofReal I + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D))) := h1
      _ ≤ ENNReal.ofReal Dd + ENNReal.ofReal (L * Φ.slope (P.xr D 0) (P.tr D))
          + ENNReal.ofReal (K * (40 * Φ.slope (P.xr D 0) (P.tr D))) := add_le_add hI le_rfl
      _ = _ := by rw [add_zero, add_assoc]

/-- **A near-miss above the normalised threshold**: if `κ ≥ εη` on the whole charging arc, the real
weighted dissipation there is at most `40|ψ_s|(log 8 + 3 log(1/η) + Σ⁺)` (no window integral). -/
theorem one_min_far {θ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsmall : NormWindow.lamR * (Φ.κ (P.xr D 0) (P.tr D) / P.ε)
      ≤ (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))) ^ 2 / (32 * 48))
    (hρl : NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
      / (4 * 48)) < NormWindow.lamR)
    (hfloor : ∀ s, |s| ≤ NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε
      * Φ.slope (P.xr D 0) (P.tr D)) / (4 * 48)) → P.ε * η ≤ Φ.κ (P.xr D s) (P.tr D)) :
    ∫⁻ x in {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)|
        ≤ P.w * (NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
          / (4 * 48)))},
        ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0) * Φ.ν x (P.tr D))
      ≤ ENNReal.ofReal ((log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0)
          * (40 * Φ.slope (P.xr D 0) (P.tr D))) := by
  set ρ := NormWindow.lamR * (NormWindow.lamR ^ 2 * (P.w / P.ε * Φ.slope (P.xr D 0) (P.tr D))
    / (4 * 48)) with hρ
  set K := log 8 + 3 * log (1 / η) + max (log (1 / (P.ε ^ 2 * P.w))) 0 with hK
  have hε := P.hε
  have hw := P.hw
  have hr := P.tr_mem D
  have hρ0 : 0 ≤ ρ := by
    have := Φ.slope_pos (x := P.xr D 0) hr; have := RecData.lamR_pos; rw [hρ]; positivity
  have hK0 : 0 ≤ K := by
    have : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    have : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
    have := le_max_right (log (1 / (P.ε ^ 2 * P.w))) 0
    rw [hK]; linarith
  set A := {x | |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * ρ}
  have hpt : ∀ x ∈ A, ENNReal.ofReal ((if Φ.κ x (P.tr D) < θ then Φ.IIden x (P.tr D) else 0)
      * Φ.ν x (P.tr D)) ≤ ENNReal.ofReal (K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D))) := by
    intro x hx
    have hν := Φ.hν x _ hr
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hθ
    swap; · rw [zero_mul]; have := P.dissN_nonneg D x; positivity
    have hxA : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| ≤ P.w * ρ := hx
    have hlt : |Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)| < P.w * NormWindow.lamR :=
      lt_of_le_of_lt hxA (mul_lt_mul_of_pos_left hρl hw)
    set s := (Φ.S x (P.tr D) - Φ.S (P.xr D 0) (P.tr D)) / P.w with hsdef
    have hxs : P.xr D s = x := P.xr_S D hlt
    have hs : |s| ≤ ρ := by rw [hsdef, abs_div, abs_of_pos hw, div_le_iff₀ hw]; linarith
    have hsl : |s| < NormWindow.lamR := lt_of_le_of_lt hs hρl
    have hge := P.iiN_le_of_ge D hsl hη hη1 (hfloor s hs)
    rw [hxs] at hge
    have hII := Φ.IIden_le (x := x) hε hw hr
    have e : K * Φ.dissN x (P.tr D) = Φ.dissN x (P.tr D) * (log 8 + 3 * log (1 / η))
        + Φ.dissN x (P.tr D) * max (log (1 / (P.ε ^ 2 * P.w))) 0 := by rw [hK]; ring
    have h3 : Φ.IIden x (P.tr D) ≤ K * Φ.dissN x (P.tr D) := by rw [e]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hν.le
    calc Φ.IIden x (P.tr D) * Φ.ν x (P.tr D) ≤ K * Φ.dissN x (P.tr D) * Φ.ν x (P.tr D) := h4
      _ = K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) := by ring
  have hmA := Φ.measurableSet_ball hr (P.xr D 0) (P.w * ρ)
  have hm : Measurable fun x => ENNReal.ofReal (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D)) :=
    ((Φ.continuous_dissN hr).mul (Φ.slice_cont Φ.hcν hr)).measurable.ennreal_ofReal
  calc _ ≤ ∫⁻ x in A, ENNReal.ofReal (K * (Φ.dissN x (P.tr D) * Φ.ν x (P.tr D))) :=
        MeasureTheory.setLIntegral_mono' hmA hpt
    _ = ENNReal.ofReal K * Φ.locE (fun x => Φ.dissN x (P.tr D)) (P.xr D 0) (P.tr D) (P.w * ρ) := by
        unfold OmegaFlow.locE
        beta_reduce
        rw [← MeasureTheory.lintegral_const_mul _ hm]
        refine MeasureTheory.lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul hK0]
    _ ≤ _ := by
        rw [P.locE_eq D (Φ.continuous_dissN hr) (P.dissN_nonneg D) hρ0 hρl,
          ← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
        have := P.real_arc_dissipation D hc hcrit hsmall
        rw [hρ, ← mul_div_assoc] at *
        convert this using 3

end FlowPatch

end Untwisting
