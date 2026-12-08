import Mathlib
import UntwistingLean.WindowCore

/-!
# Dissipation on the monotone arc (`lem:static` (iii) and (iv), first part; Window Theorem (b))

In the normal form `ψ(0) = -id`, `ψ'(0) = b`, with `|ψ''| ≤ A` and `d ≤ b²/(32A)`, the dissipation
on the monotone arc `|y| ≤ ℓ = b/(4A)` is `∫ ζ²/κ³ ≤ 40 b`.

* `arc_kappa_lower`: `κ ≥ d` and `κ ≥ (7/8) b |y|` on the arc (Taylor);
* `arc_zeta_upper`: `|ζ| ≤ 2b(d + A y²)` (integrating `|ζ'| ≤ A κ ≤ A(d + b|t| + A t²/2)` with the
  fencing theorem, on both sides);
* so `κτ² = ζ²/κ³ ≤ 8b²(d² + A²y⁴)/κ³`; on `|y| ≤ d/b` use `κ ≥ d`, beyond use `κ ≥ (7/8) b|y|`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

variable {ψ ψ' ψ'' : ℝ → ℂ} {A b d : ℝ}

/-- `|-id + by| = √(b²y² + d²)`. -/
lemma norm_model (b d y : ℝ) :
    ‖-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)‖ = √(b ^ 2 * y ^ 2 + d ^ 2) := by
  rw [← Complex.ofReal_mul, show -((d : ℂ) * Complex.I) + ((y * b : ℝ) : ℂ)
    = ⟨y * b, -d⟩ by apply Complex.ext <;> simp]
  rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; ring

/-- Taylor in the normal form. -/
lemma normal_taylor {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h1 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt ψ' (ψ'' y) y) (hB : ∀ y ∈ Icc (-ℓ) ℓ, ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ} (hy : y ∈ Icc (-ℓ) ℓ) :
    ‖ψ y - (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ))‖ ≤ A * y ^ 2 / 2 := by
  have h := taylor2 h1 h2 hB (⟨by linarith, hℓ⟩ : (0 : ℝ) ∈ Icc (-ℓ) ℓ) hy
  rw [hψ0, hψ'0, sub_zero] at h
  have e : ψ y - -((d : ℂ) * Complex.I) - ((y : ℝ) : ℂ) * (b : ℂ)
      = ψ y - (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)) := by ring
  rwa [e] at h

/-- On the monotone arc, `κ ≥ d` and `κ ≥ (7/8) b |y|`. -/
lemma arc_kappa_lower (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b ^ 2 / (32 * A))
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ}
    (hy : y ∈ Icc (-(b / (4 * A))) (b / (4 * A))) :
    d ≤ ‖ψ y‖ ∧ 7 / 8 * (b * |y|) ≤ ‖ψ y‖ := by
  have hT := normal_taylor (by positivity) h1 h2 hB hψ0 hψ'0 hy
  have hlow := norm_le_insert' (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)) (ψ y)
  rw [norm_model, norm_sub_rev] at hlow
  have hy' : |y| ≤ b / (4 * A) := abs_le.2 ⟨hy.1, hy.2⟩
  have hAy : A * |y| ≤ b / 4 := by
    have := mul_le_mul_of_nonneg_left hy' hA.le
    rwa [mul_div_assoc', mul_comm A b, mul_div_mul_right _ _ hA.ne'] at this
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  set ρ := √(b ^ 2 * y ^ 2 + d ^ 2)
  have hρ2 : ρ ^ 2 = b ^ 2 * y ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hρb : b * |y| ≤ ρ := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_abs y]
  have hρd : d ≤ ρ := by rw [Real.le_sqrt hd.le (by positivity)]; nlinarith [sq_nonneg (b * y)]
  have hrem : A * y ^ 2 / 2 ≤ b * |y| / 8 := by rw [hy2]; nlinarith [abs_nonneg y]
  constructor
  · -- `ρ - d ≥ b²y²/(2d + b|y|) ≥ A y²/2`
    have hρ0 : 0 < ρ := lt_of_lt_of_le hd hρd
    have key : A * y ^ 2 / 2 ≤ ρ - d := by
      have h1' : (ρ - d) * (ρ + d) = b ^ 2 * y ^ 2 := by nlinarith
      have h2' : ρ + d ≤ 2 * d + b * |y| := by
        have : ρ ≤ d + b * |y| := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [hy2, mul_nonneg (mul_nonneg hd.le hb.le) (abs_nonneg y)]
        linarith
      have hAd : A * d ≤ b ^ 2 / 32 := by rw [le_div_iff₀ (by positivity)] at hdb; nlinarith
      have h3 : A * y ^ 2 / 2 * (ρ + d) ≤ b ^ 2 * y ^ 2 := by
        have : A * (ρ + d) ≤ A * (2 * d + b * |y|) := mul_le_mul_of_nonneg_left h2' hA.le
        nlinarith [sq_nonneg y, abs_nonneg y]
      have hpd : 0 < ρ + d := by linarith
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_right h hpd
      nlinarith
    linarith
  · linarith

/-- `κ ≤ d + b|y| + A y²/2`. -/
lemma arc_kappa_upper {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hb : 0 < b) (hd : 0 < d)
    (h1 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt ψ' (ψ'' y) y) (hB : ∀ y ∈ Icc (-ℓ) ℓ, ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ} (hy : y ∈ Icc (-ℓ) ℓ) :
    ‖ψ y‖ ≤ d + b * |y| + A * y ^ 2 / 2 := by
  have hT := normal_taylor hℓ h1 h2 hB hψ0 hψ'0 hy
  have hup := norm_le_insert' (ψ y) (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ))
  rw [norm_model] at hup
  have : √(b ^ 2 * y ^ 2 + d ^ 2) ≤ d + b * |y| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs y, mul_nonneg (mul_nonneg hd.le hb.le) (abs_nonneg y)]
  linarith

/-- One side of the twist bound: `|ζ(y) - bd| ≤ A(d y + b y²/2 + A y³/6)` for `0 ≤ y ≤ ℓ`, for any
`φ` with `φ(0) = -id`, `φ'(0) = b`. -/
lemma zeta_dev_right {φ φ' φ'' : ℝ → ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) (hb : 0 < b)
    (hd : 0 < d) (h1 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt φ (φ' y) y)
    (h2 : ∀ y ∈ Icc (-ℓ) ℓ, HasDerivAt φ' (φ'' y) y) (hB : ∀ y ∈ Icc (-ℓ) ℓ, ‖φ'' y‖ ≤ A)
    (hφ0 : φ 0 = -((d : ℂ) * Complex.I)) (hφ'0 : φ' 0 = (b : ℂ)) {y : ℝ} (hy0 : 0 ≤ y)
    (hyℓ : y ≤ ℓ) :
    |(star (φ y) * φ' y).im - b * d| ≤ A * (d * y + b * y ^ 2 / 2 + A * y ^ 3 / 6) := by
  have hsub : Icc 0 y ⊆ Icc (-ℓ) ℓ := Icc_subset_Icc (by linarith) hyℓ
  have hζ0 : (star (φ 0) * φ' 0).im = b * d := by
    simp only [hφ0, hφ'0, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => (star (φ t) * φ' t).im - b * d) (f' := fun t => (star (φ t) * φ'' t).im)
    (B := fun t => A * (d * t + b * t ^ 2 / 2 + A * t ^ 3 / 6))
    (B' := fun t => A * (d + b * t + A * t ^ 2 / 2)) (a := 0) (b := y)
    (fun t ht => ((hasDerivAt_zeta (h1 t (hsub ht)) (h2 t (hsub ht))).sub_const _).continuousAt
      |>.continuousWithinAt)
    (fun t ht => ((hasDerivAt_zeta (h1 t (hsub (Ico_subset_Icc_self ht)))
      (h2 t (hsub (Ico_subset_Icc_self ht)))).sub_const _).hasDerivWithinAt)
    (by
      show ‖(star (φ 0) * φ' 0).im - b * d‖ ≤ A * (d * 0 + b * 0 ^ 2 / 2 + A * 0 ^ 3 / 6)
      rw [hζ0, sub_self, norm_zero]; simp)
    (fun t => by
      have := ((((hasDerivAt_id' t).const_mul d).add (((hasDerivAt_pow 2 t).const_mul b).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul A).div_const 6)).const_mul A
      refine this.congr_deriv ?_
      push_cast; ring)
    (fun t ht => by
      have htI := hsub (Ico_subset_Icc_self ht)
      rw [Real.norm_eq_abs]
      calc |(star (φ t) * φ'' t).im| ≤ ‖star (φ t) * φ'' t‖ := Complex.abs_im_le_norm _
        _ = ‖φ t‖ * ‖φ'' t‖ := by rw [norm_mul, norm_star]
        _ ≤ (d + b * |t| + A * t ^ 2 / 2) * A :=
            mul_le_mul (arc_kappa_upper hℓ hb hd h1 h2 hB hφ0 hφ'0 htI) (hB t htI) (norm_nonneg _)
              (by positivity)
        _ = A * (d + b * t + A * t ^ 2 / 2) := by rw [abs_of_nonneg ht.1]; ring)
  have := key ⟨hy0, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

/-- The twist bound on the arc: `|ζ| ≤ 2b(d + A y²)`. -/
lemma arc_zeta_upper (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b ^ 2 / (32 * A))
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ}
    (hy : y ∈ Icc (-(b / (4 * A))) (b / (4 * A))) :
    |(star (ψ y) * ψ' y).im| ≤ 2 * b * (d + A * y ^ 2) := by
  set ℓ := b / (4 * A)
  have hℓ : 0 ≤ ℓ := by positivity
  -- the deviation bound at `|y|`
  have hdev : |(star (ψ y) * ψ' y).im - b * d|
      ≤ A * (d * |y| + b * |y| ^ 2 / 2 + A * |y| ^ 3 / 6) := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]; exact zeta_dev_right hℓ hA.le hb hd h1 h2 hB hψ0 hψ'0 hy0 hy.2
    · -- reflect: `φ(t) = -conj(ψ(-t))` keeps the normal form and reflects `ζ`
      have hmem : ∀ t ∈ Icc (-ℓ) ℓ, -t ∈ Icc (-ℓ) ℓ := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      set φ : ℝ → ℂ := fun t => -star (ψ (-t))
      set φ' : ℝ → ℂ := fun t => star (ψ' (-t))
      set φ'' : ℝ → ℂ := fun t => -star (ψ'' (-t))
      have k1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt φ (φ' t) t := fun t ht => by
        have := (((h1 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).star).neg
        refine this.congr_deriv ?_
        simp [φ']
      have k2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt φ' (φ'' t) t := fun t ht => by
        have := ((h2 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).star
        refine this.congr_deriv ?_
        simp [φ'']
      have k3 : ∀ t ∈ Icc (-ℓ) ℓ, ‖φ'' t‖ ≤ A := fun t ht => by
        simp only [φ'', norm_neg, norm_star]; exact hB (-t) (hmem t ht)
      have k4 : φ 0 = -((d : ℂ) * Complex.I) := by
        simp only [φ, neg_zero, hψ0, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      have k5 : φ' 0 = (b : ℂ) := by simp [φ', hψ'0]
      have := zeta_dev_right hℓ hA.le hb hd k1 k2 k3 k4 k5 (by linarith : 0 ≤ -y)
        (by linarith [hy.1])
      have e : (star (φ (-y)) * φ' (-y)).im = (star (ψ y) * ψ' y).im := by
        simp only [φ, φ', neg_neg, Complex.star_def, map_neg, Complex.conj_conj, neg_mul,
          Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [e] at this
      rw [abs_of_nonpos hy0]
      exact this
  have hy' : |y| ≤ ℓ := abs_le.2 ⟨hy.1, hy.2⟩
  have hAy : A * |y| ≤ b / 4 := by
    have := mul_le_mul_of_nonneg_left hy' hA.le
    simp only [ℓ] at this; rw [mul_div_assoc', mul_comm A b, mul_div_mul_right _ _ hA.ne'] at this
    exact this
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hAd : A * d * |y| ≤ b * d / 4 := by nlinarith [abs_nonneg y]
  have hAAy : A * (A * |y| ^ 3 / 6) ≤ A * b * |y| ^ 2 / 24 := by
    have := mul_le_mul_of_nonneg_right hAy (by positivity : (0 : ℝ) ≤ A * |y| ^ 2)
    have e1 : A * (A * |y| ^ 3 / 6) = A * |y| * (A * |y| ^ 2) / 6 := by ring
    have e2 : b / 4 * (A * |y| ^ 2) / 6 = A * b * |y| ^ 2 / 24 := by ring
    rw [e1]; linarith
  have := abs_sub_abs_le_abs_sub (star (ψ y) * ψ' y).im (b * d)
  rw [abs_of_pos (by positivity : 0 < b * d)] at this
  rw [hy2]
  nlinarith [sq_nonneg |y|, mul_pos hA hb]

/-- The outer comparison function and its integral. -/
lemma integral_outer {A b d : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (hdl : d / b ≤ b / (4 * A)) :
    ∫ y in (d / b)..(b / (4 * A)), (d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b) ≤ b / 2 + b / 32 := by
  have hpos : ∀ y ∈ uIcc (d / b) (b / (4 * A)), 0 < y := fun y hy => by
    rw [uIcc_of_le hdl] at hy; exact lt_of_lt_of_le (by positivity) hy.1
  have hF : ∀ y ∈ uIcc (d / b) (b / (4 * A)), HasDerivAt
      (fun y => -(d ^ 2 / (2 * b * y ^ 2)) + A ^ 2 * y ^ 2 / (2 * b))
      (d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b) y := by
    intro y hy
    have hy0 := hpos y hy
    have h2 := ((hasDerivAt_const y (d ^ 2)).div ((hasDerivAt_pow 2 y).const_mul (2 * b))
      (by positivity)).neg
    have h3 := ((hasDerivAt_pow 2 y).const_mul (A ^ 2)).div_const (2 * b)
    refine (h2.add h3).congr_deriv ?_
    field_simp; ring
  have hcont : ContinuousOn (fun y => d ^ 2 / (b * y ^ 3) + A ^ 2 * y / b)
      (uIcc (d / b) (b / (4 * A))) := by
    intro y hy
    have hy0 := hpos y hy
    exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
      (mul_ne_zero hb.ne' (pow_ne_zero 3 hy0.ne'))).add
      ((continuousAt_const.mul continuousAt_id).div_const _)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
  have e1 : d ^ 2 / (2 * b * (d / b) ^ 2) = b / 2 := by field_simp; try ring
  have e2 : A ^ 2 * (b / (4 * A)) ^ 2 / (2 * b) = b / 32 := by field_simp; try ring
  rw [e1, e2]
  have : 0 ≤ d ^ 2 / (2 * b * (b / (4 * A)) ^ 2) := by positivity
  have : 0 ≤ A ^ 2 * (d / b) ^ 2 / (2 * b) := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- `lem:static` (iii)/(iv): the dissipation on the monotone arc is at most `40 b`. -/
theorem arc_dissipation (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b ^ 2 / (32 * A))
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) :
    ∫ y in (-(b / (4 * A)))..(b / (4 * A)), (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3 ≤ 40 * b := by
  set ℓ := b / (4 * A)
  set g : ℝ → ℝ := fun y => (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3
  set c := d / b
  have hAd : A * d ≤ b ^ 2 / 32 := by rw [le_div_iff₀ (by positivity)] at hdb; nlinarith
  have hc0 : 0 < c := by positivity
  have hcℓ : c ≤ ℓ := by
    simp only [c, ℓ]; rw [div_le_div_iff₀ hb (by positivity)]; nlinarith
  have hmem : ∀ y, |y| ≤ ℓ → y ∈ Icc (-ℓ) ℓ := fun y hy => abs_le.1 hy
  -- pointwise
  have hζ2 : ∀ y, |y| ≤ ℓ → (star (ψ y) * ψ' y).im ^ 2 ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) :=
    fun y hy => by
      have h := arc_zeta_upper hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy)
      have h' : (star (ψ y) * ψ' y).im ^ 2 ≤ (2 * b * (d + A * y ^ 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_nonneg (d - A * y ^ 2)]
  have hκpos : ∀ y, |y| ≤ ℓ → 0 < ‖ψ y‖ := fun y hy =>
    lt_of_lt_of_le hd (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy)).1
  have hmid : ∀ y ∈ Icc (-c) c, g y ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / d ^ 3 := by
    intro y hy
    have hy' : |y| ≤ ℓ := (abs_le.2 hy).trans hcℓ
    have hk := (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy')).1
    calc g y ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / ‖ψ y‖ ^ 3 :=
          div_le_div_of_nonneg_right (hζ2 y hy') (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hd.le hk 3)
  set k : ℝ → ℝ := fun t => 4096 / 343 * (d ^ 2 / (b * t ^ 3) + A ^ 2 * t / b)
  have hout : ∀ y, c ≤ |y| → |y| ≤ ℓ → g y ≤ k |y| := by
    intro y hc hy
    have hk := (arc_kappa_lower hA hb hd hdb h1 h2 hB hψ0 hψ'0 (hmem y hy)).2
    have hy0 : 0 < |y| := lt_of_lt_of_le hc0 hc
    have hy4 : y ^ 4 = |y| ^ 4 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]
    calc g y ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / ‖ψ y‖ ^ 3 :=
          div_le_div_of_nonneg_right (hζ2 y hy) (by positivity)
      _ ≤ 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / (7 / 8 * (b * |y|)) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hk 3)
      _ = k |y| := by simp only [k]; rw [hy4]; field_simp; ring
  -- continuity
  have hgc : ContinuousOn g (Icc (-ℓ) ℓ) := by
    have hψc : ContinuousOn ψ (Icc (-ℓ) ℓ) := fun y hy => (h1 y hy).continuousAt.continuousWithinAt
    have hψ'c : ContinuousOn ψ' (Icc (-ℓ) ℓ) := fun y hy => (h2 y hy).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ (hψc.norm.pow 3) fun y hy =>
      (pow_pos (hκpos y (abs_le.2 hy)) 3).ne'
    exact (Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ'c)).pow 2
  have hgi : ∀ a a', a ∈ Icc (-ℓ) ℓ → a' ∈ Icc (-ℓ) ℓ → IntervalIntegrable g volume a a' :=
    fun a a' ha ha' => (hgc.mono (uIcc_subset_Icc ha ha')).intervalIntegrable
  have hℓ0 : 0 ≤ ℓ := by positivity
  have m1 : -ℓ ∈ Icc (-ℓ) ℓ := ⟨le_rfl, by linarith⟩
  have m2 : -c ∈ Icc (-ℓ) ℓ := ⟨by linarith, by linarith⟩
  have m3 : c ∈ Icc (-ℓ) ℓ := ⟨by linarith, hcℓ⟩
  have m4 : ℓ ∈ Icc (-ℓ) ℓ := ⟨by linarith, le_rfl⟩
  rw [← integral_add_adjacent_intervals (hgi _ _ m1 m2) (hgi _ _ m2 m4),
    ← integral_add_adjacent_intervals (hgi _ _ m2 m3) (hgi _ _ m3 m4)]
  -- the middle piece
  have hmidI : ∫ y in (-c)..c, g y ≤ 16 * b + b / 64 := by
    have hpc : Continuous fun y : ℝ => 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / d ^ 3 := by fun_prop
    refine (integral_mono_on (by linarith) (hgi _ _ m2 m3) (hpc.intervalIntegrable _ _) hmid).trans ?_
    have e : ∫ y in (-c)..c, 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / d ^ 3
        = 16 * b + 16 / 5 * (A * d) ^ 2 / b ^ 3 := by
      have : (fun y : ℝ => 8 * b ^ 2 * (d ^ 2 + A ^ 2 * y ^ 4) / d ^ 3)
          = fun y => 8 * b ^ 2 / d + 8 * b ^ 2 * A ^ 2 / d ^ 3 * y ^ 4 := by
        funext y; field_simp
      rw [this, integral_add intervalIntegrable_const ((continuous_pow 4).intervalIntegrable _ _ |>.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      simp only [c, smul_eq_mul]
      field_simp
      have hb5 : b ^ 5 * b⁻¹ ^ 5 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow]
      linear_combination (d ^ 5 * A ^ 2 * 80) * hb5
    rw [e]
    have : (A * d) ^ 2 ≤ (b ^ 2 / 32) ^ 2 := pow_le_pow_left₀ (by positivity) hAd 2
    have : 16 / 5 * (A * d) ^ 2 / b ^ 3 ≤ b / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_pos hb 4]
    linarith
  -- the outer pieces
  have hkc : ContinuousOn k (Icc c ℓ) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    exact (continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.mul
      (continuousAt_id.pow 3)) (mul_ne_zero hb.ne' (pow_ne_zero 3 ht0.ne'))).add
      ((continuousAt_const.mul continuousAt_id).div_const _))).continuousWithinAt
  have hkI : ∫ t in c..ℓ, k t ≤ 4096 / 343 * (b / 2 + b / 32) := by
    simp only [k]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_outer hA hb hd hcℓ) (by norm_num)
  have hright : ∫ y in c..ℓ, g y ≤ 4096 / 343 * (b / 2 + b / 32) := by
    refine (integral_mono_on hcℓ (hgi _ _ m3 m4) (hkc.intervalIntegrable_of_Icc hcℓ) ?_).trans hkI
    intro y hy
    have hy0 : 0 ≤ y := hc0.le.trans hy.1
    have := hout y (by rw [abs_of_nonneg hy0]; exact hy.1) (by rw [abs_of_nonneg hy0]; exact hy.2)
    rwa [abs_of_nonneg hy0] at this
  have hleft : ∫ y in (-ℓ)..(-c), g y ≤ 4096 / 343 * (b / 2 + b / 32) := by
    have hk' : ContinuousOn (fun y => k (-y)) (Icc (-ℓ) (-c)) :=
      hkc.comp continuousOn_neg fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine (integral_mono_on (by linarith) (hgi _ _ m1 m2) (hk'.intervalIntegrable_of_Icc
      (by linarith)) ?_).trans ?_
    · intro y hy
      have hy0 : y ≤ 0 := by linarith [hy.2]
      have := hout y (by rw [abs_of_nonpos hy0]; linarith [hy.2])
        (by rw [abs_of_nonpos hy0]; linarith [hy.1])
      rwa [abs_of_nonpos hy0] at this
    · rw [intervalIntegral.integral_comp_neg (fun y => k y), neg_neg, neg_neg]
      exact hkI
  have : 4096 / 343 * (b / 2 + b / 32) ≤ 6.35 * b := by nlinarith
  linarith

end Untwisting
