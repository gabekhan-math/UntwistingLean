import Mathlib

/-!
# Pointwise bounds for `lem:corebound` (i)

For real numbers `s`, `y = Y(s)` and `z = ζ(s) > 0` with `|y + d| ≤ s²/2` and `|z - d| ≤ s²/2`, the
integrand of `II_loc` is
`F = √(s² + y²) · (z/(s² + y²))² · (log(z/(s² + y²)²) - 2)⁺`,
that is, `κ τ² (log u - 2)⁺` with `κ² = s² + y²`, `τ = z/κ²`, `u = z/κ⁴`. With `L = log(1/d)`,
`L ≥ 11` and `L³ d ≤ 0.016`:
* near zone `|s| ≤ L d`: `F ≤ 3L · (1 + 6η) · d²/(s² + d²)^{3/2}`, with `η = L² d`;
* tail `L d ≤ |s| ≤ 1/2`: `F ≤ 3L · (2d²/|s|³ + |s|/2)`.
-/

open Real

namespace Untwisting

/-- The integrand of `II_loc`. -/
noncomputable def IIden (s y z : ℝ) : ℝ :=
  √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2 * max (log (z / (s ^ 2 + y ^ 2) ^ 2) - 2) 0

lemma IIden_nonneg (s y z : ℝ) : 0 ≤ IIden s y z := by
  unfold IIden
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (le_max_right _ _)

/-- The weight: if `u ≤ e²/d³` then `(log u - 2)⁺ ≤ 3 log(1/d)`. -/
lemma weight_le {u d : ℝ} (hu0 : 0 < u) (hd : 0 < d) (hd1 : d ≤ 1) (hu : u ≤ exp 2 / d ^ 3) :
    max (log u - 2) 0 ≤ 3 * log (1 / d) := by
  have hL : 0 ≤ log (1 / d) := log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  apply max_le _ (by linarith)
  have := log_le_log hu0 hu
  rw [log_div (exp_pos 2).ne' (by positivity), log_exp, log_pow] at this
  rw [one_div, log_inv]
  push_cast at this
  linarith

/-- `κ τ² = z²/K³` with `K = √(s² + y²)`. -/
lemma kappa_tau_sq {s y z : ℝ} (hK : 0 < s ^ 2 + y ^ 2) :
    √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2 = z ^ 2 / √(s ^ 2 + y ^ 2) ^ 3 := by
  have hS := Real.sqrt_pos.mpr hK
  have h2 : √(s ^ 2 + y ^ 2) ^ 2 = s ^ 2 + y ^ 2 := Real.sq_sqrt hK.le
  set K := √(s ^ 2 + y ^ 2)
  rw [← h2]
  field_simp

/-- `(1+η)² ≤ (1+6η)(1-η)³` for `0 ≤ η ≤ 0.0015`. -/
lemma const_bound {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 0.0015) :
    (1 + η) ^ 2 ≤ (1 + 6 * η) * (1 - η) ^ 3 := by
  have e : (1 + 6 * η) * (1 - η) ^ 3 - (1 + η) ^ 2 = η * (1 - 16 * η + 17 * η ^ 2 - 6 * η ^ 3) := by
    ring
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hη3 : η ^ 3 ≤ η ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - 16 * η + 17 * η ^ 2 - 6 * η ^ 3 := by nlinarith [sq_nonneg η]
  nlinarith [mul_nonneg h0 h2]

variable {d L s y z : ℝ}

/-- The near zone, with `η = L² d`. -/
lemma IIden_near {η : ℝ} (hd : 0 < d) (hLdef : L = log (1 / d)) (hL : 11 ≤ L)
    (hL3 : L ^ 3 * d ≤ 0.016) (hη : η = L ^ 2 * d)
    (hs : |s| ≤ L * d) (hy : |y + d| ≤ s ^ 2 / 2) (hz : |z - d| ≤ s ^ 2 / 2) (hz0 : 0 < z) :
    IIden s y z ≤ 3 * L * ((1 + 6 * η) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)) := by
  have hL0 : 0 < L := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hLη : L * η ≤ 0.016 := by rw [hη]; nlinarith
  have hη1 : η ≤ 0.0015 := by nlinarith
  have hd1 : d ≤ 1 := by
    have h1 : (1 : ℝ) ≤ L ^ 3 := by nlinarith
    nlinarith
  have hs2 : s ^ 2 ≤ η * d := by
    have : s ^ 2 ≤ (L * d) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [hη]; nlinarith
  have h1η : 0 < 1 - η := by linarith
  have hzu : z ≤ (1 + η) * d := by nlinarith [(abs_le.mp hz).2]
  have hyl : (1 - η) * d ≤ |y| := by
    have := abs_sub_abs_le_abs_sub (-d) y
    rw [abs_neg, abs_of_pos hd, show -d - y = -(y + d) by ring, abs_neg] at this
    nlinarith
  have hy2 : ((1 - η) * d) ^ 2 ≤ y ^ 2 := by
    calc ((1 - η) * d) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by positivity) hyl 2
      _ = y ^ 2 := sq_abs y
  have hpos : 0 < ((1 - η) * d) ^ 2 := by positivity
  have hK : 0 < s ^ 2 + y ^ 2 := by nlinarith [sq_nonneg s]
  have hKl : (1 - η) ^ 2 * (s ^ 2 + d ^ 2) ≤ s ^ 2 + y ^ 2 := by
    have : (1 - η) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s]
  have hS : 0 < √(s ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hKS : (1 - η) * √(s ^ 2 + d ^ 2) ≤ √(s ^ 2 + y ^ 2) := by
    rw [show (1 - η) * √(s ^ 2 + d ^ 2) = √((1 - η) ^ 2 * (s ^ 2 + d ^ 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h1η.le]]
    exact Real.sqrt_le_sqrt hKl
  -- the weight: `u ≤ (1+η) d / ((1-η) d)⁴ ≤ 3/d³ ≤ e²/d³`
  have hw : max (log (z / (s ^ 2 + y ^ 2) ^ 2) - 2) 0 ≤ 3 * L := by
    rw [hLdef]
    apply weight_le (by positivity) hd hd1
    have hK4 : ((1 - η) * d) ^ 4 ≤ (s ^ 2 + y ^ 2) ^ 2 := by
      have h1 : ((1 - η) * d) ^ 2 ≤ s ^ 2 + y ^ 2 := by nlinarith [sq_nonneg s]
      calc ((1 - η) * d) ^ 4 = (((1 - η) * d) ^ 2) ^ 2 := by ring
        _ ≤ (s ^ 2 + y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have he2 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp 2]
    have h4 : (0.99 : ℝ) ^ 4 ≤ (1 - η) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    calc z / (s ^ 2 + y ^ 2) ^ 2 ≤ (2 * d) / ((1 - η) * d) ^ 4 :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) hK4
      _ = 2 / ((1 - η) ^ 4 * d ^ 3) := by field_simp
      _ ≤ 3 / d ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) < d ^ 3 := by positivity
          nlinarith
      _ ≤ exp 2 / d ^ 3 := div_le_div_of_nonneg_right he2 (by positivity)
  -- `κ τ² ≤ (1+η)²/(1-η)³ · d²/S³ ≤ (1 + 6η) d²/S³`
  have hkt : √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2
      ≤ (1 + 6 * η) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) := by
    rw [kappa_tau_sq hK]
    have hz2 : z ^ 2 ≤ ((1 + η) * d) ^ 2 := pow_le_pow_left₀ hz0.le hzu 2
    have hK3 : ((1 - η) * √(s ^ 2 + d ^ 2)) ^ 3 ≤ √(s ^ 2 + y ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hKS 3
    have hc := const_bound hη0 hη1
    have hS3 : 0 < ((1 - η) * √(s ^ 2 + d ^ 2)) ^ 3 := by positivity
    calc z ^ 2 / √(s ^ 2 + y ^ 2) ^ 3 ≤ ((1 + η) * d) ^ 2 / ((1 - η) * √(s ^ 2 + d ^ 2)) ^ 3 :=
          div_le_div₀ (by positivity) hz2 hS3 hK3
      _ = (1 + η) ^ 2 / (1 - η) ^ 3 * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) := by field_simp
      _ ≤ (1 + 6 * η) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by positivity)]; exact hc
  unfold IIden
  calc √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2 * max (log (z / (s ^ 2 + y ^ 2) ^ 2) - 2) 0
      ≤ ((1 + 6 * η) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)) * (3 * L) :=
        mul_le_mul hkt hw (le_max_right _ _) (by positivity)
    _ = 3 * L * ((1 + 6 * η) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)) := by ring

/-- The tail. -/
lemma IIden_tail (hd : 0 < d) (hLdef : L = log (1 / d)) (hL : 11 ≤ L) (hL3 : L ^ 3 * d ≤ 0.016)
    (hs : L * d ≤ |s|) (hy : |y + d| ≤ s ^ 2 / 2) (hz : |z - d| ≤ s ^ 2 / 2) (hz0 : 0 < z) :
    IIden s y z ≤ 3 * L * (2 * d ^ 2 / |s| ^ 3 + |s| / 2) := by
  have hL3' : (11 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hd1 : d ≤ 1 := by nlinarith
  have hLd : 0 < L * d := by positivity
  have hs0 : 0 < |s| := hLd.trans_le hs
  have hss : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hK : 0 < s ^ 2 + y ^ 2 := by rw [hss]; positivity
  have hzu : z ≤ d + s ^ 2 / 2 := by linarith [(abs_le.mp hz).2]
  have hKs : |s| ≤ √(s ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg s), ← hss]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  -- the weight
  have hw : max (log (z / (s ^ 2 + y ^ 2) ^ 2) - 2) 0 ≤ 3 * L := by
    rw [hLdef]
    apply weight_le (by positivity) hd hd1
    have hs4 : (L * d) ^ 4 ≤ (s ^ 2 + y ^ 2) ^ 2 := by
      have : (L * d) ^ 2 ≤ s ^ 2 := by rw [hss]; exact pow_le_pow_left₀ hLd.le hs 2
      have h1 : (L * d) ^ 2 ≤ s ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith [mul_le_mul h1 h1 (by positivity) (by positivity)]
    have hs2 : (L * d) ^ 2 ≤ s ^ 2 := by rw [hss]; exact pow_le_pow_left₀ hLd.le hs 2
    have he2 := Real.add_one_le_exp 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `z ≤ d + s²/2 ≤ d + (s² + y²)/2`, and `(s² + y²) ≥ (Ld)² ≥ d²`
    have hsy : s ^ 2 ≤ s ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    have hdL : d ^ 2 ≤ (L * d) ^ 2 := by
      have : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg d]
    have hd2 : d ^ 2 ≤ s ^ 2 + y ^ 2 := by nlinarith
    have hz' : z * d ^ 3 ≤ 2 * (s ^ 2 + y ^ 2) ^ 2 := by
      -- `z d³ ≤ d⁴ + d³ (s²+y²)/2 ≤ (s²+y²)² + (s²+y²)²` using `d ≤ 1` and `d² ≤ s² + y²`
      have h1 : z * d ^ 3 ≤ (d + (s ^ 2 + y ^ 2) / 2) * d ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      have h2 : d ^ 4 ≤ (s ^ 2 + y ^ 2) ^ 2 := by nlinarith
      have h3 : d ^ 3 * (s ^ 2 + y ^ 2) ≤ (s ^ 2 + y ^ 2) ^ 2 := by
        have : d ^ 3 ≤ d ^ 2 := by nlinarith
        nlinarith
      nlinarith
    nlinarith [exp_pos 2, sq_nonneg (s ^ 2 + y ^ 2)]
  -- `κ τ² ≤ (d + s²/2)²/|s|³ ≤ 2d²/|s|³ + |s|/2`
  have hkt : √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2 ≤ 2 * d ^ 2 / |s| ^ 3 + |s| / 2 := by
    rw [kappa_tau_sq hK]
    have hz2 : z ^ 2 ≤ (d + s ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hz0.le hzu 2
    have hK3 : |s| ^ 3 ≤ √(s ^ 2 + y ^ 2) ^ 3 := pow_le_pow_left₀ hs0.le hKs 3
    calc z ^ 2 / √(s ^ 2 + y ^ 2) ^ 3 ≤ (d + s ^ 2 / 2) ^ 2 / |s| ^ 3 :=
          div_le_div₀ (by positivity) hz2 (by positivity) hK3
      _ ≤ (2 * d ^ 2 + s ^ 4 / 2) / |s| ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg (d - s ^ 2 / 2)]
      _ = 2 * d ^ 2 / |s| ^ 3 + |s| / 2 := by
          have h4 : |s| ^ 4 = s ^ 4 := by
            rw [pow_abs]; exact abs_of_nonneg (by positivity)
          rw [← h4]
          field_simp
  unfold IIden
  calc √(s ^ 2 + y ^ 2) * (z / (s ^ 2 + y ^ 2)) ^ 2 * max (log (z / (s ^ 2 + y ^ 2) ^ 2) - 2) 0
      ≤ (2 * d ^ 2 / |s| ^ 3 + |s| / 2) * (3 * L) :=
        mul_le_mul hkt hw (le_max_right _ _) (by positivity)
    _ = 3 * L * (2 * d ^ 2 / |s| ^ 3 + |s| / 2) := by ring

end Untwisting
