import UntwistingLean.WindowII

/-!
# The outer tail of the weighted dissipation (`lem:static` (i), second tail)

`II_window_static` bounds the weighted dissipation over `|y| ≤ R` with `R ≥ L d/b`, under
`96 L A² R² ≤ b²`, which fails for `R = 2θ/b` when `L = log(1/d)` is huge. Beyond `a = L d/b` the
weight is in fact `≤ 3 log(1/|y|) + 2 log⁺(1/b)`, with no `L`: there `d ≤ b|y|/96` and
`A|y| ≤ b/4` give `ζ/κ⁴ ≤ 1/(b²|y|³)`. So the outer tails `a ≤ |y| ≤ R₂` contribute at most
`(8192/343)(2b/L + (A²R₂²/b)(3/2 log(1/R₂) + 3/4 + log⁺(1/b)))` (`II_outer`), which is `≤ 3b/4` when
the second factor is `≤ b/100`; this is the paper's tail `pp(θ² log(1/θ))` at `R₂ = 2θ/b`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

/-- `∫_a^R t(3 log(1/t) + 2c) ≤ (3/2) R² log(1/R) + (3/4) R² + c R²` for `0 < a ≤ R ≤ 1`, `c ≥ 0`. -/
lemma integral_tlog {a R c : ℝ} (ha : 0 < a) (haR : a ≤ R) (hR1 : R ≤ 1) (hc : 0 ≤ c) :
    ∫ t in a..R, t * (3 * log (1 / t) + 2 * c)
      ≤ 3 / 2 * R ^ 2 * log (1 / R) + 3 / 4 * R ^ 2 + c * R ^ 2 := by
  set F : ℝ → ℝ := fun t => 3 / 2 * t ^ 2 * log (1 / t) + 3 / 4 * t ^ 2 + c * t ^ 2
  have hpos : ∀ t ∈ uIcc a R, 0 < t := fun t ht => by
    rw [uIcc_of_le haR] at ht; exact lt_of_lt_of_le ha ht.1
  have hF : ∀ t ∈ uIcc a R, HasDerivAt F (t * (3 * log (1 / t) + 2 * c)) t := by
    intro t ht
    have ht0 := hpos t ht
    have hl : HasDerivAt (fun t => log (1 / t)) (-(1 / t)) t := by
      have h0 := (Real.hasDerivAt_log ht0.ne').neg
      refine (h0.congr_deriv (by rw [one_div])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)
      show log (1 / s) = -log s
      rw [one_div, Real.log_inv]
    have := ((((hasDerivAt_pow 2 t).const_mul (3 / 2)).mul hl).add
      ((hasDerivAt_pow 2 t).const_mul (3 / 4))).add ((hasDerivAt_pow 2 t).const_mul c)
    convert this using 1
    field_simp; ring
  have hint : IntervalIntegrable (fun t => t * (3 * log (1 / t) + 2 * c)) volume a R := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 := hpos t ht
    exact (continuousAt_id.mul ((continuousAt_const.mul ((continuousAt_const.div continuousAt_id
      ht0.ne').log (one_div_pos.2 ht0).ne')).add continuousAt_const)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hF hint]
  have hFa : 0 ≤ F a := by
    have : 0 ≤ log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    simp only [F]; positivity
  simp only [F] at hFa ⊢
  linarith

set_option maxHeartbeats 4000000 in
/-- **The outer tails**: `∫_{|y| ≤ R₂} ≤ ∫_{|y| ≤ L d/b} + 3b/4`. -/
theorem II_outer {ψ ψ' ψ'' : ℝ → ℂ} {A b d R₂ : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hd1 : d ≤ 1) (hL96 : 96 ≤ log (1 / d)) (hε : A * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000)
    (hW : log (3.42 * (b + A / b)) ≤ log (1 / d))
    (haR : log (1 / d) * d / b ≤ R₂) (hRℓ : R₂ ≤ b / (4 * A)) (hR1 : R₂ ≤ 1)
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ))
    (hζ : ∀ y ∈ Icc (-R₂) R₂, 0 < (star (ψ y) * ψ' y).im)
    (hsmall : A ^ 2 * R₂ ^ 2 / b * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / b)) 0) ≤ b / 100) :
    ∫ y in (-R₂)..R₂, (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3
        * max (log ((star (ψ y) * ψ' y).im / ‖ψ y‖ ^ 4) - 2) 0
      ≤ (∫ y in (-(log (1 / d) * d / b))..(log (1 / d) * d / b), (star (ψ y) * ψ' y).im ^ 2
          / ‖ψ y‖ ^ 3 * max (log ((star (ψ y) * ψ' y).im / ‖ψ y‖ ^ 4) - 2) 0) + 3 / 4 * b := by
  set L := log (1 / d) with hLdef
  set lbi := max (log (1 / b)) 0
  set ℓ := b / (4 * A)
  set a := L * d / b
  set ζ : ℝ → ℝ := fun y => (star (ψ y) * ψ' y).im
  set w : ℝ → ℝ := fun y => ζ y ^ 2 / ‖ψ y‖ ^ 3 * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlbi0 : 0 ≤ lbi := le_max_right _ _
  have hAL3 : A * L ^ 3 * d ≤ b ^ 2 / 1000 := by
    rw [div_le_iff₀ (by positivity)] at hε; linarith
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hAd : A * d ≤ b ^ 2 / 1000 := by nlinarith [mul_pos hA hd]
  have hdb : d ≤ b ^ 2 / (32 * A) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have ha0 : 0 < a := by positivity
  have hmem : ∀ y, |y| ≤ R₂ → y ∈ Icc (-ℓ) ℓ := fun y hy => abs_le.1 (hy.trans hRℓ)
  have hκd : ∀ y, |y| ≤ R₂ → d ≤ ‖ψ y‖ := fun y hy =>
    (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy)).1
  set k : ℝ → ℝ := fun t => 4096 / 343 * (d ^ 2 / (b * t ^ 3) * (4 * L)
    + A ^ 2 / b * (t * (3 * log (1 / t) + 2 * lbi)))
  have htail : ∀ y, a ≤ |y| → |y| ≤ R₂ → w y ≤ k |y| := by
    intro y hya hyR
    have hy0 : 0 < |y| := lt_of_lt_of_le ha0 hya
    have hy1 : |y| ≤ 1 := hyR.trans hR1
    have hk78 := (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hyR)).2
    have hzu := arc_zeta_upper hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hyR)
    have hζpos : 0 < ζ y := hζ y (abs_le.1 hyR)
    have hκ0 : 0 < ‖ψ y‖ := lt_of_lt_of_le hd (hκd y hyR)
    have hy4 : y ^ 4 = |y| ^ 4 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hbyd : L * d ≤ b * |y| := by
      have := mul_le_mul_of_nonneg_left hya hb.le
      have e : b * a = L * d := by simp only [a]; field_simp
      linarith
    have hbyd' : d ≤ b * |y| / 96 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hAy : A * |y| ≤ b / 4 := by
      have : |y| ≤ ℓ := hyR.trans hRℓ
      have e : A * ℓ = b / 4 := by simp only [ℓ]; field_simp
      nlinarith
    -- the density
    have hdis : ζ y ^ 2 / ‖ψ y‖ ^ 3 ≤ 4096 / 343 * (d ^ 2 / (b * |y| ^ 3) + A ^ 2 * |y| / b) := by
      have hz2 : ζ y ^ 2 ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) := by
        have h' : ζ y ^ 2 ≤ (2 * b * (d + A * y ^ 2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzu 2
        nlinarith [sq_nonneg (d - A * y ^ 2)]
      calc ζ y ^ 2 / ‖ψ y‖ ^ 3 ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / ‖ψ y‖ ^ 3 :=
            div_le_div_of_nonneg_right hz2 (by positivity)
        _ ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / (7 / 8 * (b * |y|)) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hk78 3)
        _ = _ := by rw [hy4]; field_simp; ring
    -- the weight, `≤ 4L`
    have hbyd1 : d ≤ b * |y| := by nlinarith
    have hu : ζ y / ‖ψ y‖ ^ 4 ≤ exp (log (3.42 * (b + A / b)) + 3 * L) := by
      have e : exp (log (3.42 * (b + A / b)) + 3 * L) = 3.42 * (b + A / b) * (1 / d) ^ 3 := by
        rw [exp_add, exp_log (by positivity), show 3 * L = (3 : ℕ) * L by norm_num, exp_nat_mul,
          hLdef, exp_log (by positivity)]
      rw [e, div_le_iff₀ (by positivity)]
      have h4 : (7 / 8 * (b * |y|)) ^ 4 ≤ ‖ψ y‖ ^ 4 := pow_le_pow_left₀ (by positivity) hk78 4
      have hζ' : ζ y ≤ 2 * b * (d + A * y ^ 2) := (le_abs_self _).trans hzu
      have key : 2 * b * (d + A * y ^ 2)
          ≤ 3.42 * (b + A / b) * (1 / d) ^ 3 * (7 / 8 * (b * |y|)) ^ 4 := by
        have hd3 : 0 < d ^ 3 := by positivity
        rw [hy2]
        have eR : 3.42 * (b + A / b) * (1 / d) ^ 3 * (7 / 8 * (b * |y|)) ^ 4
            = 3.42 * (7 / 8) ^ 4 * ((b + A / b) * (b * |y|) ^ 4 / d ^ 3) := by field_simp
        rw [eR]
        have t1 : 2 * b * d ≤ 2 * (b * ((b * |y|) ^ 4 / d ^ 3)) := by
          have : d ≤ (b * |y|) ^ 4 / d ^ 3 := by
            rw [le_div_iff₀ hd3]
            have := pow_le_pow_left₀ hd.le hbyd1 4
            nlinarith [pow_pos hd 4]
          nlinarith
        have t2 : 2 * b * (A * |y| ^ 2) ≤ 2 * (A / b * ((b * |y|) ^ 4 / d ^ 3)) := by
          have : b ^ 2 * |y| ^ 2 ≤ (b * |y|) ^ 4 / d ^ 3 := by
            rw [le_div_iff₀ hd3]
            have hb2 : d ^ 2 ≤ (b * |y|) ^ 2 := pow_le_pow_left₀ hd.le hbyd1 2
            have : (b * |y|) ^ 2 * d ^ 3 ≤ (b * |y|) ^ 2 * (b * |y|) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc d ^ 3 = d ^ 2 * d := by ring
                _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
                _ ≤ (b * |y|) ^ 2 := by linarith
            nlinarith
          have : 2 * b * (A * |y| ^ 2) = 2 * (A / b) * (b ^ 2 * |y| ^ 2) := by field_simp
          rw [this]
          have hAb : 0 ≤ 2 * (A / b) := by positivity
          nlinarith
        have : (2 : ℝ) ≤ 3.42 * (7 / 8) ^ 4 := by norm_num
        have hX : 0 ≤ (b + A / b) * (b * |y|) ^ 4 / d ^ 3 := by positivity
        have e2 : (b + A / b) * (b * |y|) ^ 4 / d ^ 3
            = b * ((b * |y|) ^ 4 / d ^ 3) + A / b * ((b * |y|) ^ 4 / d ^ 3) := by ring
        nlinarith
      calc ζ y ≤ 2 * b * (d + A * y ^ 2) := hζ'
        _ ≤ 3.42 * (b + A / b) * (1 / d) ^ 3 * (7 / 8 * (b * |y|)) ^ 4 := key
        _ ≤ 3.42 * (b + A / b) * (1 / d) ^ 3 * ‖ψ y‖ ^ 4 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
    have hwt1 : max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 ≤ 4 * L := by
      have := (Real.log_le_iff_le_exp (by positivity)).2 hu
      exact max_le (by linarith) (by positivity)
    -- the weight, `≤ 3 log(1/|y|) + 2 log⁺(1/b)`
    have hwt2 : max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 ≤ 3 * log (1 / |y|) + 2 * lbi := by
      have hly : 0 ≤ log (1 / |y|) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
      refine max_le ?_ (by positivity)
      have hq : ζ y / ‖ψ y‖ ^ 4 ≤ 1 / (b ^ 2 * |y| ^ 3) := by
        have hζ' : ζ y ≤ 2 * b * (d + A * y ^ 2) := (le_abs_self _).trans hzu
        have hζ2 : ζ y ≤ 25 / 48 * b ^ 2 * |y| := by
          rw [hy2] at hζ'
          have : A * |y| ^ 2 ≤ b / 4 * |y| := by nlinarith
          nlinarith
        have h4 : (7 / 8 * (b * |y|)) ^ 4 ≤ ‖ψ y‖ ^ 4 := pow_le_pow_left₀ (by positivity) hk78 4
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ζ y * (b ^ 2 * |y| ^ 3) ≤ 25 / 48 * b ^ 2 * |y| * (b ^ 2 * |y| ^ 3) :=
          mul_le_mul_of_nonneg_right hζ2 (by positivity)
        have e : 25 / 48 * b ^ 2 * |y| * (b ^ 2 * |y| ^ 3) ≤ (7 / 8 * (b * |y|)) ^ 4 := by
          have : 0 ≤ b ^ 4 * |y| ^ 4 := by positivity
          nlinarith
        linarith
      have hlq : log (ζ y / ‖ψ y‖ ^ 4) ≤ 3 * log (1 / |y|) + 2 * log (1 / b) := by
        have := Real.log_le_log (by positivity) hq
        rw [show 1 / (b ^ 2 * |y| ^ 3) = (1 / b) ^ 2 * (1 / |y|) ^ 3 by field_simp,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith
      have : log (1 / b) ≤ lbi := le_max_left _ _
      linarith
    have hD1 : 0 ≤ d ^ 2 / (b * |y| ^ 3) := by positivity
    have hD2 : 0 ≤ A ^ 2 * |y| / b := by positivity
    have hwt0 : 0 ≤ max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 := le_max_right _ _
    calc w y = ζ y ^ 2 / ‖ψ y‖ ^ 3 * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 := rfl
      _ ≤ 4096 / 343 * (d ^ 2 / (b * |y| ^ 3) + A ^ 2 * |y| / b)
            * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 := mul_le_mul_of_nonneg_right hdis hwt0
      _ = 4096 / 343 * (d ^ 2 / (b * |y| ^ 3) * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0
            + A ^ 2 * |y| / b * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0) := by ring
      _ ≤ 4096 / 343 * (d ^ 2 / (b * |y| ^ 3) * (4 * L)
            + A ^ 2 * |y| / b * (3 * log (1 / |y|) + 2 * lbi)) := by gcongr
      _ = k |y| := by simp only [k]; ring
  -- continuity of `w` on `[-R₂, R₂]`
  have hRℓ' : Icc (-R₂) R₂ ⊆ Icc (-ℓ) ℓ := fun y hy => hmem y (abs_le.2 hy)
  have hψc : ContinuousOn ψ (Icc (-R₂) R₂) := fun y hy =>
    (h1 y (hRℓ' hy)).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (Icc (-R₂) R₂) := fun y hy =>
    (h2 y (hRℓ' hy)).continuousAt.continuousWithinAt
  have hζc : ContinuousOn ζ (Icc (-R₂) R₂) :=
    Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ'c)
  have hκne : ∀ y ∈ Icc (-R₂) R₂, ‖ψ y‖ ≠ 0 := fun y hy =>
    (lt_of_lt_of_le hd (hκd y (abs_le.2 hy))).ne'
  have hwc : ContinuousOn w (Icc (-R₂) R₂) := by
    have hq : ContinuousOn (fun y => ζ y / ‖ψ y‖ ^ 4) (Icc (-R₂) R₂) :=
      hζc.div (hψc.norm.pow 4) fun y hy => pow_ne_zero 4 (hκne y hy)
    have hlog : ContinuousOn (fun y => log (ζ y / ‖ψ y‖ ^ 4)) (Icc (-R₂) R₂) :=
      hq.log fun y hy => (div_pos (hζ y hy) (pow_pos (lt_of_lt_of_le hd (hκd y (abs_le.2 hy))) 4)).ne'
    have hmx : ContinuousOn (fun y => max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0) (Icc (-R₂) R₂) :=
      ContinuousOn.sup (hlog.sub continuousOn_const) continuousOn_const
    exact ((hζc.pow 2).div (hψc.norm.pow 3) fun y hy => pow_ne_zero 3 (hκne y hy)).mul hmx
  have hwi : ∀ u v, u ∈ Icc (-R₂) R₂ → v ∈ Icc (-R₂) R₂ → IntervalIntegrable w volume u v :=
    fun u v hu hv => (hwc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have m1 : -R₂ ∈ Icc (-R₂) R₂ := ⟨le_rfl, by linarith⟩
  have m2 : -a ∈ Icc (-R₂) R₂ := ⟨by linarith, by linarith⟩
  have m3 : a ∈ Icc (-R₂) R₂ := ⟨by linarith, haR⟩
  have m4 : R₂ ∈ Icc (-R₂) R₂ := ⟨by linarith, le_rfl⟩
  rw [← integral_add_adjacent_intervals (hwi _ _ m1 m2) (hwi _ _ m2 m4),
    ← integral_add_adjacent_intervals (hwi _ _ m2 m3) (hwi _ _ m3 m4)]
  -- the integral of `k`
  have hkc : ContinuousOn k (Icc a R₂) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    simp only [k]
    exact (continuousAt_const.mul (((continuousAt_const.div (continuousAt_const.mul
      (continuousAt_id.pow 3)) (mul_ne_zero hb.ne' (pow_ne_zero 3 ht0.ne'))).mul continuousAt_const).add
      (continuousAt_const.mul (continuousAt_id.mul ((continuousAt_const.mul
        ((continuousAt_const.div continuousAt_id ht0.ne').log (one_div_pos.2 ht0).ne')).add
          continuousAt_const))))).continuousWithinAt
  have hkI : ∫ t in a..R₂, k t ≤ 4096 / 343 * (2 * b / L + b / 100) := by
    have hint1 : IntervalIntegrable (fun t => d ^ 2 / (b * t ^ 3) * (4 * L)) volume a R₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le haR]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
        (mul_ne_zero hb.ne' (pow_ne_zero 3 ht0.ne'))).mul continuousAt_const).continuousWithinAt
    have hint2 : IntervalIntegrable (fun t => A ^ 2 / b * (t * (3 * log (1 / t) + 2 * lbi)))
        volume a R₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le haR]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      exact (continuousAt_const.mul (continuousAt_id.mul ((continuousAt_const.mul
        ((continuousAt_const.div continuousAt_id ht0.ne').log (one_div_pos.2 ht0).ne')).add
          continuousAt_const))).continuousWithinAt
    simp only [k]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have i1 := integral_outer' (A := 0) (d := d) hb ha0 haR
    simp only [zero_pow (two_ne_zero), zero_mul, zero_div, add_zero] at i1
    have e : d ^ 2 / (2 * b * a ^ 2) = b / (2 * L ^ 2) := by simp only [a]; field_simp
    rw [e] at i1
    have i2 := integral_tlog ha0 haR hR1 hlbi0
    have t1 : (∫ t in a..R₂, d ^ 2 / (b * t ^ 3)) * (4 * L) ≤ b / (2 * L ^ 2) * (4 * L) :=
      mul_le_mul_of_nonneg_right i1 (by positivity)
    have t1' : b / (2 * L ^ 2) * (4 * L) = 2 * b / L := by field_simp; ring
    have t2 : A ^ 2 / b * ∫ t in a..R₂, t * (3 * log (1 / t) + 2 * lbi)
        ≤ A ^ 2 / b * (3 / 2 * R₂ ^ 2 * log (1 / R₂) + 3 / 4 * R₂ ^ 2 + lbi * R₂ ^ 2) :=
      mul_le_mul_of_nonneg_left i2 (by positivity)
    have t2' : A ^ 2 / b * (3 / 2 * R₂ ^ 2 * log (1 / R₂) + 3 / 4 * R₂ ^ 2 + lbi * R₂ ^ 2)
        = A ^ 2 * R₂ ^ 2 / b * (3 / 2 * log (1 / R₂) + 3 / 4 + lbi) := by ring
    have : (∫ t in a..R₂, d ^ 2 / (b * t ^ 3)) * (4 * L)
        + A ^ 2 / b * ∫ t in a..R₂, t * (3 * log (1 / t) + 2 * lbi) ≤ 2 * b / L + b / 100 := by
      linarith
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hright : ∫ y in a..R₂, w y ≤ 4096 / 343 * (2 * b / L + b / 100) := by
    refine (integral_mono_on haR (hwi _ _ m3 m4) (hkc.intervalIntegrable_of_Icc haR) ?_).trans hkI
    intro y hy
    have hy0 : 0 ≤ y := ha0.le.trans hy.1
    have := htail y (by rw [abs_of_nonneg hy0]; exact hy.1) (by rw [abs_of_nonneg hy0]; exact hy.2)
    rwa [abs_of_nonneg hy0] at this
  have hleft : ∫ y in (-R₂)..(-a), w y ≤ 4096 / 343 * (2 * b / L + b / 100) := by
    have hk' : ContinuousOn (fun y => k (-y)) (Icc (-R₂) (-a)) :=
      hkc.comp continuousOn_neg fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine (integral_mono_on (by linarith) (hwi _ _ m1 m2) (hk'.intervalIntegrable_of_Icc
      (by linarith)) ?_).trans ?_
    · intro y hy
      have hy0 : y ≤ 0 := by linarith [hy.2]
      have := htail y (by rw [abs_of_nonpos hy0]; linarith [hy.2])
        (by rw [abs_of_nonpos hy0]; linarith [hy.1])
      rwa [abs_of_nonpos hy0] at this
    · rw [intervalIntegral.integral_comp_neg (fun y => k y), neg_neg, neg_neg]
      exact hkI
  have hbL : 2 * b / L ≤ b / 48 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  have : 2 * (4096 / 343 * (2 * b / L + b / 100)) ≤ 3 / 4 * b := by nlinarith
  linarith

end Untwisting
