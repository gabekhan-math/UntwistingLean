import Mathlib
import UntwistingLean.WindowArc

/-!
# The static bound on the weighted dissipation in a window (`lem:static` (i); Window Theorem (b))

In the normal form `ψ(0) = -id`, `ψ'(0) = b`, `|ψ''| ≤ A`, with `ζ = Im(ψ̄ψ') > 0` (twistedness),
`L = log(1/d)`, the weighted dissipation over `|y| ≤ R` satisfies
`∫ ζ²/κ³ (log(ζ/κ⁴) - 2)⁺ ≤ 6bL + 2b log⁺ b + 2b`
under explicit smallness conditions (which hold in the paper as `Γ → ∞`): `L ≥ 96`,
`A L³ d/b² ≤ 1/1000`, `log⁺ b ≤ L`, `log(3.42 (b + A/b)) ≤ L`, `L d/b ≤ R ≤ b/(4A)`,
`96 L A² R² ≤ b²`. Since `κ ≥ (7/8) b|y|` on the arc, the super-flat component `I^θ_q` lies in
`|y| < 2θ/b`, so with `R ≥ 2θ/b` this bounds `II_loc`.

* near zone `|y| ≤ L d/b`: `κ ≥ (1 - η)ρ`, `ζ ≤ (1 + η) bd` with `η = 2.1 A L² d/b²`, so the weight
  is `≤ 3L + log⁺ b` and `ζ²/κ³ ≤ (1 + 6η) b²d²/ρ³`, whose integral is `≤ 2b`;
* tail: `ζ²/κ³ ≤ (4096/343)(d²/(b|y|³) + A²|y|/b)` and the weight is `≤ 4L`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

/-- `∫_{-a}^{a} b²d²/ρ³ ≤ 2b`. -/
lemma integral_near_le {b d a : ℝ} (hb : 0 < b) (hd : 0 < d) (ha : 0 ≤ a) :
    ∫ y in (-a)..a, b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3 ≤ 2 * b := by
  have hpos : ∀ y : ℝ, 0 < b ^ 2 * y ^ 2 + d ^ 2 := fun y => by positivity
  have hS : ∀ y : ℝ, 0 < √(b ^ 2 * y ^ 2 + d ^ 2) := fun y => Real.sqrt_pos.mpr (hpos y)
  have hd' : ∀ y ∈ uIcc (-a) a,
      HasDerivAt (fun y => b ^ 2 * (y / √(b ^ 2 * y ^ 2 + d ^ 2)))
        (b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3) y := by
    intro y _
    have h3 : HasDerivAt (fun y => b ^ 2 * y ^ 2 + d ^ 2) (b ^ 2 * (2 * y)) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (b ^ 2)).add_const (d ^ 2)
      simpa using this
    have := ((hasDerivAt_id y).div (h3.sqrt (hpos y).ne') (hS y).ne').const_mul (b ^ 2)
    refine this.congr_deriv ?_
    have hS2 : √(b ^ 2 * y ^ 2 + d ^ 2) ^ 2 = b ^ 2 * y ^ 2 + d ^ 2 := Real.sq_sqrt (hpos y).le
    have := hS y
    simp only [id]
    field_simp
    rw [hS2]; ring
  have hcont : Continuous (fun y : ℝ => b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      (fun y => (pow_pos (hS y) 3).ne')
  rw [integral_eq_sub_of_hasDerivAt hd' (hcont.intervalIntegrable _ _)]
  have e : √(b ^ 2 * (-a) ^ 2 + d ^ 2) = √(b ^ 2 * a ^ 2 + d ^ 2) := by ring_nf
  rw [e]
  have hba : b * a ≤ √(b ^ 2 * a ^ 2 + d ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg d]
  have := hS a
  rw [show b ^ 2 * (a / √(b ^ 2 * a ^ 2 + d ^ 2)) - b ^ 2 * (-a / √(b ^ 2 * a ^ 2 + d ^ 2))
    = 2 * b * (b * a / √(b ^ 2 * a ^ 2 + d ^ 2)) by ring]
  have : b * a / √(b ^ 2 * a ^ 2 + d ^ 2) ≤ 1 := by rw [div_le_one this]; exact hba
  nlinarith

/-- The outer comparison integral on `[a, R]`. -/
lemma integral_outer' {A b d a R : ℝ} (hb : 0 < b) (ha : 0 < a) (haR : a ≤ R) :
    ∫ y in a..R, (d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b) ≤ d ^ 2 / (2 * b * a ^ 2) + A ^ 2 * R ^ 2 / (2 * b) := by
  have hpos : ∀ y ∈ uIcc a R, 0 < y := fun y hy => by
    rw [uIcc_of_le haR] at hy; exact lt_of_lt_of_le ha hy.1
  have hF : ∀ y ∈ uIcc a R, HasDerivAt
      (fun y => -(d ^ 2 / (2 * b * y ^ 2)) + A ^ 2 * y ^ 2 / (2 * b))
      (d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b) y := by
    intro y hy
    have hy0 := hpos y hy
    have h2 := ((hasDerivAt_const y (d ^ 2)).div ((hasDerivAt_pow 2 y).const_mul (2 * b))
      (by positivity)).neg
    have h3 := ((hasDerivAt_pow 2 y).const_mul (A ^ 2)).div_const (2 * b)
    refine (h2.add h3).congr_deriv ?_
    field_simp; ring
  have hcont : ContinuousOn (fun y => d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b) (uIcc a R) := by
    intro y hy
    have hy0 := hpos y hy
    exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
      (mul_ne_zero hb.ne' (pow_ne_zero 3 hy0.ne'))).add
      ((continuousAt_const.mul continuousAt_id).div_const _)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
  have : 0 ≤ d ^ 2 / (2 * b * R ^ 2) := by positivity
  have : 0 ≤ A ^ 2 * a ^ 2 / (2 * b) := by positivity
  linarith

set_option maxHeartbeats 4000000 in
/-- `lem:static` (i) in a window. -/
theorem II_window_static {ψ ψ' ψ'' : ℝ → ℂ} {A b d R : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hd1 : d ≤ 1) (hL96 : 96 ≤ log (1 / d)) (hε : A * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000)
    (hlb : max (log b) 0 ≤ log (1 / d)) (hW : log (3.42 * (b + A / b)) ≤ log (1 / d))
    (haR : log (1 / d) * d / b ≤ R) (hRℓ : R ≤ b / (4 * A))
    (hR : 96 * log (1 / d) * A ^ 2 * R ^ 2 ≤ b ^ 2)
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ))
    (hζ : ∀ y ∈ Icc (-R) R, 0 < (star (ψ y) * ψ' y).im) :
    ∫ y in (-R)..R, (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3
        * max (log ((star (ψ y) * ψ' y).im / ‖ψ y‖ ^ 4) - 2) 0
      ≤ 6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b := by
  set L := log (1 / d) with hLdef
  set lb := max (log b) 0
  set ℓ := b / (4 * A)
  set a := L * d / b
  set ζ : ℝ → ℝ := fun y => (star (ψ y) * ψ' y).im
  set w : ℝ → ℝ := fun y => ζ y ^ 2 / ‖ψ y‖ ^ 3 * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlb0 : 0 ≤ lb := le_max_right _ _
  have hlogb : log b ≤ lb := le_max_left _ _
  have hAL3 : A * L ^ 3 * d ≤ b ^ 2 / 1000 := by
    rw [div_le_iff₀ (by positivity)] at hε; linarith
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hAd : A * d ≤ b ^ 2 / 1000 := by nlinarith [mul_pos hA hd]
  have hdb : d ≤ b ^ 2 / (32 * A) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have ha0 : 0 < a := by positivity
  have haℓ : a ≤ ℓ := haR.trans hRℓ
  have hmem : ∀ y, |y| ≤ R → y ∈ Icc (-ℓ) ℓ := fun y hy =>
    abs_le.1 (hy.trans hRℓ)
  have hκd : ∀ y, |y| ≤ R → d ≤ ‖ψ y‖ := fun y hy =>
    (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy)).1
  -- `ε = A L² d / b²`
  set ε := A * L ^ 2 * d / b ^ 2
  have hε0 : 0 ≤ ε := by positivity
  have hεL : ε * L ≤ 1 / 1000 := by
    have : ε * L = A * L ^ 3 * d / b ^ 2 := by simp only [ε]; ring
    rw [this]; exact hε
  have hεs : ε ≤ 1 / 96000 := by
    have : ε * 96 ≤ ε * L := mul_le_mul_of_nonneg_left hL96 hε0
    linarith
  set η := 2.1 * ε
  have hη0 : 0 ≤ η := by positivity
  have hηs : η ≤ 1 / 40000 := by simp only [η]; linarith
  -- near zone
  have hnear : ∀ y ∈ Icc (-a) a,
      w y ≤ (1 + 6 * η) * (3 * L + lb) * (b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3) := by
    intro y hy
    have hya : |y| ≤ a := abs_le.2 hy
    have hyR : |y| ≤ R := hya.trans haR
    set ρ := √(b ^ 2 * y ^ 2 + d ^ 2)
    have hρd : d ≤ ρ := by rw [Real.le_sqrt hd.le (by positivity)]; nlinarith [sq_nonneg (b * y)]
    have hρ0 : 0 < ρ := lt_of_lt_of_le hd hρd
    have hby : b * |y| ≤ L * d := by
      have := mul_le_mul_of_nonneg_left hya hb.le
      simp only [a] at this; rwa [mul_div_cancel₀ _ hb.ne'] at this
    have hρL : ρ ≤ (L + 1) * d := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs y, mul_nonneg hb.le (abs_nonneg y)]
    -- `A y²/2 ≤ ε d/2`
    have hAy : A * y ^ 2 / 2 ≤ ε * d / 2 := by
      have : y ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hya 2
      have e : A * a ^ 2 = ε * d := by simp only [a, ε]; field_simp; try ring
      nlinarith
    have hT := normal_taylor (by positivity : (0 : ℝ) ≤ ℓ) h1 h2 hB hψ0 hψ'0 (hmem y hyR)
    have hk1 := norm_le_insert' (ψ y) (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ))
    have hk2 := norm_le_insert' (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)) (ψ y)
    rw [norm_model] at hk1 hk2
    rw [norm_sub_rev] at hk2
    have hερ : ε * d ≤ ε * ρ := mul_le_mul_of_nonneg_left hρd hε0
    have hηρ : ε / 2 * ρ ≤ η * ρ := mul_le_mul_of_nonneg_right (by simp only [η]; linarith) hρ0.le
    have hκlo : (1 - η) * ρ ≤ ‖ψ y‖ := by nlinarith
    have hκhi : ‖ψ y‖ ≤ (1 + η) * ρ := by nlinarith
    -- the twist density
    have hζd : |ζ y - b * d| ≤ η * (b * d) := by
      have hJ : ∀ t ∈ Icc (-a) a, t ∈ Icc (-ℓ) ℓ := fun t ht =>
        hmem t ((abs_le.2 ht).trans haR)
      have hbound : ∀ t ∈ Icc (-a) a, ‖(star (ψ t) * ψ'' t).im‖ ≤ A * ((1 + ε / 2) * ((L + 1) * d)) := by
        intro t ht
        have hta : |t| ≤ a := abs_le.2 ht
        have hT' := normal_taylor (by positivity : (0 : ℝ) ≤ ℓ) h1 h2 hB hψ0 hψ'0 (hJ t ht)
        have hk := norm_le_insert' (ψ t) (-((d : ℂ) * Complex.I) + (t : ℂ) * (b : ℂ))
        rw [norm_model] at hk
        have hρt : √(b ^ 2 * t ^ 2 + d ^ 2) ≤ (L + 1) * d := by
          have hbt : b * |t| ≤ L * d := by
            have := mul_le_mul_of_nonneg_left hta hb.le
            simp only [a] at this; rwa [mul_div_cancel₀ _ hb.ne'] at this
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [sq_abs t, mul_nonneg hb.le (abs_nonneg t)]
        have hAt : A * t ^ 2 / 2 ≤ ε * d / 2 := by
          have : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hta 2
          have e : A * a ^ 2 = ε * d := by simp only [a, ε]; field_simp; try ring
          nlinarith
        rw [Real.norm_eq_abs]
        calc |(star (ψ t) * ψ'' t).im| ≤ ‖star (ψ t) * ψ'' t‖ := Complex.abs_im_le_norm _
          _ = ‖ψ t‖ * ‖ψ'' t‖ := by rw [norm_mul, norm_star]
          _ ≤ ((1 + ε / 2) * ((L + 1) * d)) * A := by
              apply mul_le_mul _ (hB t (hJ t ht)) (norm_nonneg _) (by positivity)
              have : d ≤ (L + 1) * d := by nlinarith
              nlinarith
          _ = A * ((1 + ε / 2) * ((L + 1) * d)) := by ring
      have hmv := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ζ)
        (f' := fun t => (star (ψ t) * ψ'' t).im)
        (fun t ht => (hasDerivAt_zeta (h1 t (hJ t ht)) (h2 t (hJ t ht))).hasDerivWithinAt) hbound
        (⟨by linarith, ha0.le⟩ : (0 : ℝ) ∈ Icc (-a) a) hy
      have hζ0 : ζ 0 = b * d := by
        simp only [ζ, hψ0, hψ'0, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
          Complex.conj_I, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hζ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
      refine hmv.trans ?_
      have h3 : A * ((1 + ε / 2) * ((L + 1) * d)) * |y| ≤ A * ((1 + ε / 2) * ((L + 1) * d)) * a :=
        mul_le_mul_of_nonneg_left hya (by positivity)
      have e : A * ((1 + ε / 2) * ((L + 1) * d)) * a = ε * (1 + ε / 2) * (1 + 1 / L) * (b * d) := by
        simp only [a, ε]; field_simp; try ring
      have h4 : (1 + ε / 2) * (1 + 1 / L) ≤ 2.1 := by
        have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
        nlinarith
      have h5 : ε * (1 + ε / 2) * (1 + 1 / L) * (b * d) ≤ η * (b * d) := by
        have : ε * ((1 + ε / 2) * (1 + 1 / L)) ≤ ε * 2.1 := mul_le_mul_of_nonneg_left h4 hε0
        have hbd : 0 ≤ b * d := by positivity
        simp only [η]; nlinarith
      linarith
    have hζlo : (1 - η) * (b * d) ≤ ζ y := by linarith [(abs_le.1 hζd).1]
    have hζhi : ζ y ≤ (1 + η) * (b * d) := by linarith [(abs_le.1 hζd).2]
    have hζpos : 0 < ζ y := lt_of_lt_of_le (by nlinarith [mul_pos hb hd]) hζlo
    have hκ0 : 0 < ‖ψ y‖ := lt_of_lt_of_le hd (hκd y hyR)
    have hκ1 : 0 < (1 - η) * ρ := by nlinarith
    -- the weight
    have hu : ζ y / ‖ψ y‖ ^ 4 ≤ exp (2 + log b + 3 * L) := by
      have e : exp (2 + log b + 3 * L) = exp 2 * b * (1 / d) ^ 3 := by
        rw [exp_add, exp_add, exp_log hb, show 3 * L = (3 : ℕ) * L by norm_num, exp_nat_mul,
          hLdef, exp_log (by positivity)]
      rw [e, div_le_iff₀ (by positivity)]
      have h4 : ((1 - η) * ρ) ^ 4 ≤ ‖ψ y‖ ^ 4 := pow_le_pow_left₀ hκ1.le hκlo 4
      have h5 : ((1 - η) * d) ^ 4 ≤ ((1 - η) * ρ) ^ 4 :=
        pow_le_pow_left₀ (by nlinarith) (by nlinarith) 4
      have h6 : (1 + η) ≤ exp 2 * (1 - η) ^ 4 := by
        have : (2 : ℝ) + 1 ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
        have : (1 - 4 * η) ≤ (1 - η) ^ 4 := by nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]
        nlinarith
      calc ζ y ≤ (1 + η) * (b * d) := hζhi
        _ ≤ exp 2 * (1 - η) ^ 4 * (b * d) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = exp 2 * b * (1 / d) ^ 3 * ((1 - η) * d) ^ 4 := by field_simp; try ring
        _ ≤ exp 2 * b * (1 / d) ^ 3 * ‖ψ y‖ ^ 4 :=
            mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity)
    have hwt : max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 ≤ 3 * L + lb := by
      have := (Real.log_le_iff_le_exp (by positivity)).2 hu
      apply max_le (by linarith) (by positivity)
    -- the dissipation density
    have hdis : ζ y ^ 2 / ‖ψ y‖ ^ 3 ≤ (1 + 6 * η) * (b ^ 2 * d ^ 2 / ρ ^ 3) := by
      have h3 : ((1 - η) * ρ) ^ 3 ≤ ‖ψ y‖ ^ 3 := pow_le_pow_left₀ hκ1.le hκlo 3
      have h4 : ζ y ^ 2 ≤ ((1 + η) * (b * d)) ^ 2 := pow_le_pow_left₀ hζpos.le hζhi 2
      have h6 : (1 + η) ^ 2 ≤ (1 + 6 * η) * (1 - η) ^ 3 := by
        nlinarith [sq_nonneg η, mul_nonneg hη0 (sq_nonneg η)]
      calc ζ y ^ 2 / ‖ψ y‖ ^ 3 ≤ ((1 + η) * (b * d)) ^ 2 / ((1 - η) * ρ) ^ 3 :=
            div_le_div₀ (by positivity) h4 (by positivity) h3
        _ = (1 + η) ^ 2 / (1 - η) ^ 3 * (b ^ 2 * d ^ 2 / ρ ^ 3) := by field_simp; try ring
        _ ≤ (1 + 6 * η) * (b ^ 2 * d ^ 2 / ρ ^ 3) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_iff₀ (by nlinarith)]; exact h6
    calc w y = ζ y ^ 2 / ‖ψ y‖ ^ 3 * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 := rfl
      _ ≤ (1 + 6 * η) * (b ^ 2 * d ^ 2 / ρ ^ 3) * (3 * L + lb) :=
          mul_le_mul hdis hwt (le_max_right _ _) (by positivity)
      _ = _ := by ring
  -- tail
  set k : ℝ → ℝ := fun t => 4 * L * (4096 / 343 * (d ^ 2 / (b * t ^ 3) + A ^ 2 * t / b))
  have htail : ∀ y, a ≤ |y| → |y| ≤ R → w y ≤ k |y| := by
    intro y hya hyR
    have hy0 : 0 < |y| := lt_of_lt_of_le ha0 hya
    have hk78 := (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hyR)).2
    have hzu := arc_zeta_upper hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hyR)
    have hζpos : 0 < ζ y := hζ y (abs_le.1 hyR)
    have hκ0 : 0 < ‖ψ y‖ := lt_of_lt_of_le hd (hκd y hyR)
    have hy4 : y ^ 4 = |y| ^ 4 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hbyd : d ≤ b * |y| := by
      have := mul_le_mul_of_nonneg_left hya hb.le
      have e : b * a = L * d := by simp only [a]; field_simp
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
    -- the weight
    have hu : ζ y / ‖ψ y‖ ^ 4 ≤ exp (log (3.42 * (b + A / b)) + 3 * L) := by
      have e : exp (log (3.42 * (b + A / b)) + 3 * L) = 3.42 * (b + A / b) * (1 / d) ^ 3 := by
        rw [exp_add, exp_log (by positivity), show 3 * L = (3 : ℕ) * L by norm_num, exp_nat_mul,
          hLdef, exp_log (by positivity)]
      rw [e, div_le_iff₀ (by positivity)]
      have h4 : (7 / 8 * (b * |y|)) ^ 4 ≤ ‖ψ y‖ ^ 4 := pow_le_pow_left₀ (by positivity) hk78 4
      have hζ' : ζ y ≤ 2 * b * (d + A * y ^ 2) := (le_abs_self _).trans hzu
      -- `2b(d + Ay²) ≤ 3.42 (b + A/b)/d³ · (7/8)⁴ (b|y|)⁴`
      have hb4 : d ^ 4 ≤ (b * |y|) ^ 4 := pow_le_pow_left₀ hd.le hbyd 4
      have hb2 : d ^ 2 ≤ (b * |y|) ^ 2 := pow_le_pow_left₀ hd.le hbyd 2
      have key : 2 * b * (d + A * y ^ 2)
          ≤ 3.42 * (b + A / b) * (1 / d) ^ 3 * (7 / 8 * (b * |y|)) ^ 4 := by
        have hd3 : 0 < d ^ 3 := by positivity
        rw [hy2]
        have eR : 3.42 * (b + A / b) * (1 / d) ^ 3 * (7 / 8 * (b * |y|)) ^ 4
            = 3.42 * (7 / 8) ^ 4 * ((b + A / b) * (b * |y|) ^ 4 / d ^ 3) := by field_simp
        rw [eR]
        have t1 : 2 * b * d ≤ 2 * (b * ((b * |y|) ^ 4 / d ^ 3)) := by
          have : d ≤ (b * |y|) ^ 4 / d ^ 3 := by
            rw [le_div_iff₀ hd3]; nlinarith [pow_pos hd 4]
          nlinarith
        have t2 : 2 * b * (A * |y| ^ 2) ≤ 2 * (A / b * ((b * |y|) ^ 4 / d ^ 3)) := by
          have : b ^ 2 * |y| ^ 2 ≤ (b * |y|) ^ 4 / d ^ 3 := by
            rw [le_div_iff₀ hd3]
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
    have hwt : max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 ≤ 4 * L := by
      have := (Real.log_le_iff_le_exp (by positivity)).2 hu
      exact max_le (by linarith) (by positivity)
    calc w y = ζ y ^ 2 / ‖ψ y‖ ^ 3 * max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0 := rfl
      _ ≤ 4096 / 343 * (d ^ 2 / (b * |y| ^ 3) + A ^ 2 * |y| / b) * (4 * L) :=
          mul_le_mul hdis hwt (le_max_right _ _) (by positivity)
      _ = k |y| := by simp only [k]; ring
  -- continuity of `w` on `[-R, R]`
  have hRℓ' : Icc (-R) R ⊆ Icc (-ℓ) ℓ := fun y hy => hmem y (abs_le.2 hy)
  have hψc : ContinuousOn ψ (Icc (-R) R) := fun y hy => (h1 y (hRℓ' hy)).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (Icc (-R) R) := fun y hy => (h2 y (hRℓ' hy)).continuousAt.continuousWithinAt
  have hζc : ContinuousOn ζ (Icc (-R) R) := Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ'c)
  have hκne : ∀ y ∈ Icc (-R) R, ‖ψ y‖ ≠ 0 := fun y hy =>
    (lt_of_lt_of_le hd (hκd y (abs_le.2 hy))).ne'
  have hwc : ContinuousOn w (Icc (-R) R) := by
    have hq : ContinuousOn (fun y => ζ y / ‖ψ y‖ ^ 4) (Icc (-R) R) :=
      hζc.div (hψc.norm.pow 4) fun y hy => pow_ne_zero 4 (hκne y hy)
    have hlog : ContinuousOn (fun y => log (ζ y / ‖ψ y‖ ^ 4)) (Icc (-R) R) :=
      hq.log fun y hy => (div_pos (hζ y hy) (pow_pos (lt_of_lt_of_le hd (hκd y (abs_le.2 hy))) 4)).ne'
    have hmx : ContinuousOn (fun y => max (log (ζ y / ‖ψ y‖ ^ 4) - 2) 0) (Icc (-R) R) :=
      ContinuousOn.sup (hlog.sub continuousOn_const) continuousOn_const
    exact ((hζc.pow 2).div (hψc.norm.pow 3) fun y hy => pow_ne_zero 3 (hκne y hy)).mul hmx
  have hwi : ∀ u v, u ∈ Icc (-R) R → v ∈ Icc (-R) R → IntervalIntegrable w volume u v :=
    fun u v hu hv => (hwc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hR0 : 0 ≤ R := ha0.le.trans haR
  have m1 : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have m2 : -a ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have m3 : a ∈ Icc (-R) R := ⟨by linarith, haR⟩
  have m4 : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  rw [← integral_add_adjacent_intervals (hwi _ _ m1 m2) (hwi _ _ m2 m4),
    ← integral_add_adjacent_intervals (hwi _ _ m2 m3) (hwi _ _ m3 m4)]
  -- near zone integral
  have hnearI : ∫ y in (-a)..a, w y ≤ (1 + 6 * η) * (3 * L + lb) * (2 * b) := by
    have hpc : Continuous fun y : ℝ =>
        (1 + 6 * η) * (3 * L + lb) * (b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3) :=
      continuous_const.mul (continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
        (fun y => (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'))
    refine (integral_mono_on (by linarith) (hwi _ _ m2 m3) (hpc.intervalIntegrable _ _) hnear).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_near_le hb hd ha0.le) (by positivity)
  -- tails
  have hkc : ContinuousOn k (Icc a R) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    exact (continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.div
      (continuousAt_const.mul (continuousAt_id.pow 3)) (mul_ne_zero hb.ne' (pow_ne_zero 3 ht0.ne'))).add
      ((continuousAt_const.mul continuousAt_id).div_const _)))).continuousWithinAt
  have hkI : ∫ t in a..R, k t ≤ 4 * L * (4096 / 343 * (b / (2 * L ^ 2) + A ^ 2 * R ^ 2 / (2 * b))) := by
    simp only [k]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h := integral_outer' (A := A) (d := d) hb ha0 haR
    have e : d ^ 2 / (2 * b * a ^ 2) = b / (2 * L ^ 2) := by simp only [a]; field_simp
    rw [e] at h
    have : 0 ≤ 4 * L := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) this
  have hright : ∫ y in a..R, w y ≤ 4 * L * (4096 / 343 * (b / (2 * L ^ 2) + A ^ 2 * R ^ 2 / (2 * b))) := by
    refine (integral_mono_on haR (hwi _ _ m3 m4) (hkc.intervalIntegrable_of_Icc haR) ?_).trans hkI
    intro y hy
    have hy0 : 0 ≤ y := ha0.le.trans hy.1
    have := htail y (by rw [abs_of_nonneg hy0]; exact hy.1) (by rw [abs_of_nonneg hy0]; exact hy.2)
    rwa [abs_of_nonneg hy0] at this
  have hleft : ∫ y in (-R)..(-a), w y ≤ 4 * L * (4096 / 343 * (b / (2 * L ^ 2) + A ^ 2 * R ^ 2 / (2 * b))) := by
    have hk' : ContinuousOn (fun y => k (-y)) (Icc (-R) (-a)) :=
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
  -- the arithmetic
  have hc1 : 6 * η * (3 * L + lb) * (2 * b) ≤ b / 9 := by
    have : 3 * L + lb ≤ 4 * L := by linarith
    have h1' : 6 * η * (3 * L + lb) ≤ 6 * η * (4 * L) := mul_le_mul_of_nonneg_left this (by positivity)
    have h2' : 6 * η * (4 * L) = 50.4 * (ε * L) := by simp only [η]; ring
    have h3' : 6 * η * (3 * L + lb) * (2 * b) ≤ 50.4 * (ε * L) * (2 * b) :=
      mul_le_mul_of_nonneg_right (h1'.trans (le_of_eq h2')) (by positivity)
    have h4' : 50.4 * (ε * L) * (2 * b) ≤ 50.4 * (1 / 1000) * (2 * b) := by gcongr
    linarith
  have hc2 : 4 * L * (4096 / 343 * (b / (2 * L ^ 2))) ≤ b / 4 := by
    have e : 4 * L * (4096 / 343 * (b / (2 * L ^ 2))) = 8192 / 343 * b / L := by field_simp; ring
    rw [e, div_le_div_iff₀ hL0 (by norm_num)]
    nlinarith
  have hc3 : 4 * L * (4096 / 343 * (A ^ 2 * R ^ 2 / (2 * b))) ≤ b / 4 := by
    have e : 4 * L * (4096 / 343 * (A ^ 2 * R ^ 2 / (2 * b))) = 8192 / 343 * (L * A ^ 2 * R ^ 2) / b := by
      field_simp; ring
    rw [e, div_le_div_iff₀ hb (by norm_num)]
    nlinarith
  nlinarith

/-- On the monotone arc, `κ < θ` forces `|y| < 2θ/b`: the super-flat component lies in the range
of `II_window_static`. -/
lemma superflat_in_arc {ψ ψ' ψ'' : ℝ → ℂ} {A b d θ : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hdb : d ≤ b ^ 2 / (32 * A))
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ}
    (hy : y ∈ Icc (-(b / (4 * A))) (b / (4 * A))) (hθ : ‖ψ y‖ < θ) : |y| < 2 * θ / b := by
  have := (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 hy).2
  rw [lt_div_iff₀ hb]
  have hθ0 : 0 < θ := lt_of_le_of_lt (norm_nonneg _) hθ
  nlinarith [abs_nonneg y]

end Untwisting
