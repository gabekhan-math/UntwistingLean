import Mathlib
import UntwistingLean.MonotoneArc
import UntwistingLean.Constants

/-!
# The doubled core dissipates (`lem:static` (iv), second part; Window Theorem (b))

In the normal form `ψ(0) = -id`, `ψ'(0) = b` (arclength `y` from the minimum, frame rotated), with
`|ψ''| ≤ A`, `d ≤ 3` and `d ≤ b⁴/(10⁵ A²)`, the doubled core `|y| ≤ 2d/b` dissipates
`∫ κτ² = ∫ ζ²/κ³ ≥ 1.5 b`, where `ζ = Im(ψ̄ ψ')` is the twist density.

As in the paper: `A d/b² ≤ 0.0055`; Taylor gives `|ψ - (-id + by)| ≤ 0.011 d`, so
`0.989 ρ ≤ κ ≤ 1.011 ρ` with `ρ = √(b²y² + d²)`; `|ζ'| = |Im(ψ̄ ψ'')| ≤ A κ` gives
`|ζ - bd| ≤ 0.025 bd`; so `κτ² ≥ 0.919 b²d²/ρ³`, which integrates to `0.919 · 4b/√5 ≥ 1.64 b`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

/-- `∫_{-2d/b}^{2d/b} b²d²/(b²y²+d²)^{3/2} dy = 4b/√5`. -/
lemma integral_core_window {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∫ y in (-(2 * d / b))..(2 * d / b), b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3
      = 4 * b / √5 := by
  have hpos : ∀ y : ℝ, 0 < b ^ 2 * y ^ 2 + d ^ 2 := fun y => by positivity
  have hS : ∀ y : ℝ, 0 < √(b ^ 2 * y ^ 2 + d ^ 2) := fun y => Real.sqrt_pos.mpr (hpos y)
  have hd' : ∀ y ∈ uIcc (-(2 * d / b)) (2 * d / b),
      HasDerivAt (fun y => b ^ 2 * (y / √(b ^ 2 * y ^ 2 + d ^ 2)))
        (b ^ 2 * d ^ 2 / √(b ^ 2 * y ^ 2 + d ^ 2) ^ 3) y := by
    intro y _
    have h3 : HasDerivAt (fun y => b ^ 2 * y ^ 2 + d ^ 2) (b ^ 2 * (2 * y)) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (b ^ 2)).add_const (d ^ 2)
      simpa using this
    have h4 := h3.sqrt (hpos y).ne'
    have := ((hasDerivAt_id y).div h4 (hS y).ne').const_mul (b ^ 2)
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
  have e : ∀ y : ℝ, y = 2 * d / b ∨ y = -(2 * d / b) → √(b ^ 2 * y ^ 2 + d ^ 2) = d * √5 := by
    intro y hy
    have : b ^ 2 * y ^ 2 + d ^ 2 = d ^ 2 * 5 := by
      rcases hy with rfl | rfl <;> field_simp <;> ring
    rw [this, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [e _ (Or.inl rfl), e _ (Or.inr rfl)]
  have : 0 < √5 := by positivity
  field_simp
  ring

/-- `ζ = Im(ψ̄ ψ')` has derivative `Im(ψ̄ ψ'')`. -/
lemma hasDerivAt_zeta {ψ ψ' ψ'' : ℝ → ℂ} {s : ℝ} (h1 : HasDerivAt ψ (ψ' s) s)
    (h2 : HasDerivAt ψ' (ψ'' s) s) :
    HasDerivAt (fun t => (star (ψ t) * ψ' t).im) ((star (ψ s) * ψ'' s).im) s := by
  have hm := h1.star.mul h2
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hm
  refine (this.congr_deriv ?_)
  simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 2000000 in
/-- `lem:static` (iv): the doubled core dissipates at least `1.5 b`. -/
theorem core_dissipation_window {ψ ψ' ψ'' : ℝ → ℂ} {A b d : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hd : 0 < d) (hd3 : d ≤ 3) (hsmall : d ≤ b ^ 4 / (10 ^ 5 * A ^ 2))
    (h1 : ∀ y ∈ Icc (-(2 * d / b)) (2 * d / b), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(2 * d / b)) (2 * d / b), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(2 * d / b)) (2 * d / b), ‖ψ'' y‖ ≤ A)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) :
    1.5 * b ≤ ∫ y in (-(2 * d / b))..(2 * d / b), (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3 := by
  set c := 2 * d / b
  set J := Icc (-c) c
  have hc : 0 < c := by positivity
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hc.le⟩
  -- `ε = A d / b² ≤ 0.0055`
  set ε := A * d / b ^ 2
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ 0.0055 := by
    have h1' : ε ^ 2 ≤ 3 / 10 ^ 5 := by
      have : ε ^ 2 = d * (A ^ 2 * d / b ^ 4) := by simp only [ε]; field_simp
      rw [this]
      have h2' : A ^ 2 * d / b ^ 4 ≤ 1 / 10 ^ 5 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hsmall; nlinarith
      have : d * (A ^ 2 * d / b ^ 4) ≤ 3 * (1 / 10 ^ 5) :=
        mul_le_mul hd3 h2' (by positivity) (by norm_num)
      linarith
    by_contra h
    push Not at h
    have := mul_lt_mul'' h h (by norm_num) (by norm_num)
    nlinarith
  -- the model `ρ = |-id + by|`
  set ρ : ℝ → ℝ := fun y => √(b ^ 2 * y ^ 2 + d ^ 2)
  have hρd : ∀ y, d ≤ ρ y := fun y => by
    simp only [ρ]; rw [Real.le_sqrt hd.le (by positivity)]; nlinarith [sq_nonneg (b * y)]
  have hρn : ∀ y : ℝ, ‖-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)‖ = ρ y := fun y => by
    simp only [ρ]
    rw [← Complex.ofReal_mul, show -((d : ℂ) * Complex.I) + ((y * b : ℝ) : ℂ)
      = ⟨y * b, -d⟩ by apply Complex.ext <;> simp]
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; ring
  have hρ5 : ∀ y ∈ J, ρ y ≤ √5 * d := fun y hy => by
    simp only [ρ]
    rw [show √5 * d = √(5 * d ^ 2) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd.le]]
    apply Real.sqrt_le_sqrt
    have : |y| ≤ c := abs_le.2 ⟨hy.1, hy.2⟩
    have : b * |y| ≤ 2 * d := by
      have := mul_le_mul_of_nonneg_left this hb.le; simp only [c] at this; field_simp at this; linarith
    have : (b * y) ^ 2 ≤ (2 * d) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hb]; exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  -- Taylor: `|ψ - (-id + by)| ≤ 0.011 d`
  have hT : ∀ y ∈ J, ‖ψ y - (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ))‖ ≤ 0.011 * d := by
    intro y hy
    have h := taylor2 h1 h2 hB h0J hy
    rw [hψ0, hψ'0, sub_zero] at h
    have e : ψ y - -((d : ℂ) * Complex.I) - ((y : ℝ) : ℂ) * (b : ℂ)
        = ψ y - (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)) := by ring
    rw [e] at h
    refine h.trans ?_
    have hy2 : y ^ 2 ≤ c ^ 2 := by
      have h3 : |y| ≤ c := abs_le.2 ⟨hy.1, hy.2⟩
      have h4 := pow_le_pow_left₀ (abs_nonneg y) h3 2
      rwa [sq_abs] at h4
    have : A * y ^ 2 / 2 ≤ A * c ^ 2 / 2 := by gcongr
    have e2 : A * c ^ 2 / 2 = 2 * ε * d := by simp only [c, ε]; field_simp
    nlinarith
  have hκhi : ∀ y ∈ J, ‖ψ y‖ ≤ 1.011 * ρ y := fun y hy => by
    have := norm_le_insert' (ψ y) (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ))
    rw [hρn] at this
    linarith [hT y hy, hρd y]
  have hκlo : ∀ y ∈ J, 0.989 * ρ y ≤ ‖ψ y‖ := fun y hy => by
    have := norm_le_insert' (-((d : ℂ) * Complex.I) + (y : ℂ) * (b : ℂ)) (ψ y)
    rw [hρn, norm_sub_rev] at this
    linarith [hT y hy, hρd y]
  -- the twist density: `|ζ - bd| ≤ 0.025 bd`
  set ζ : ℝ → ℝ := fun y => (star (ψ y) * ψ' y).im
  have hζ0 : ζ 0 = b * d := by
    simp only [ζ, hψ0, hψ'0, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hζd : ∀ y ∈ J, ‖(star (ψ y) * ψ'' y).im‖ ≤ 2.27 * A * d := fun y hy => by
    rw [Real.norm_eq_abs]
    calc |(star (ψ y) * ψ'' y).im| ≤ ‖star (ψ y) * ψ'' y‖ := Complex.abs_im_le_norm _
      _ = ‖ψ y‖ * ‖ψ'' y‖ := by rw [norm_mul, norm_star]
      _ ≤ (1.011 * (√5 * d)) * A := mul_le_mul ((hκhi y hy).trans (by nlinarith [hρ5 y hy]))
          (hB y hy) (norm_nonneg _) (by positivity)
      _ ≤ 2.27 * A * d := by
          have h5 : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hdA : 0 < d * A := by positivity
          nlinarith [mul_lt_mul_of_pos_right h5 hdA]
  have hζ : ∀ y ∈ J, |ζ y - b * d| ≤ 0.025 * (b * d) := fun y hy => by
    have h := (convex_Icc (-c) c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ζ)
      (f' := fun y => (star (ψ y) * ψ'' y).im)
      (fun t ht => (hasDerivAt_zeta (h1 t ht) (h2 t ht)).hasDerivWithinAt) hζd h0J hy
    rw [hζ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have hy' : |y| ≤ c := abs_le.2 ⟨hy.1, hy.2⟩
    refine h.trans ?_
    have : 2.27 * A * d * |y| ≤ 2.27 * A * d * c := mul_le_mul_of_nonneg_left hy' (by positivity)
    have e : 2.27 * A * d * c = 4.54 * ε * (b * d) := by simp only [c, ε]; field_simp; ring
    have : 4.54 * ε * (b * d) ≤ 4.54 * 0.0055 * (b * d) := by gcongr
    nlinarith [mul_pos hb hd]
  -- the pointwise comparison
  have hpt : ∀ y ∈ J, 0.919 * (b ^ 2 * d ^ 2 / ρ y ^ 3) ≤ ζ y ^ 2 / ‖ψ y‖ ^ 3 := by
    intro y hy
    have hρ0 : 0 < ρ y := lt_of_lt_of_le hd (hρd y)
    have hζl : 0.975 * (b * d) ≤ ζ y := by linarith [(abs_le.1 (hζ y hy)).1]
    have hn : (0.975 * (b * d)) ^ 2 ≤ ζ y ^ 2 := pow_le_pow_left₀ (by positivity) hζl 2
    have hκ0 : 0 < ‖ψ y‖ := lt_of_lt_of_le (by positivity) (hκlo y hy)
    have hk3 : ‖ψ y‖ ^ 3 ≤ (1.011 * ρ y) ^ 3 := pow_le_pow_left₀ hκ0.le (hκhi y hy) 3
    calc 0.919 * (b ^ 2 * d ^ 2 / ρ y ^ 3) ≤ (0.975 : ℝ) ^ 2 / 1.011 ^ 3 * (b ^ 2 * d ^ 2 / ρ y ^ 3) :=
          mul_le_mul_of_nonneg_right core_ratio_const (by positivity)
      _ = (0.975 * (b * d)) ^ 2 / (1.011 * ρ y) ^ 3 := by field_simp
      _ ≤ ζ y ^ 2 / (1.011 * ρ y) ^ 3 := div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ ζ y ^ 2 / ‖ψ y‖ ^ 3 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hk3
  -- integrate
  have hab : -c ≤ c := by linarith
  have hψc : ContinuousOn ψ J := fun y hy => (h1 y hy).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' J := fun y hy => (h2 y hy).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun y => ζ y ^ 2 / ‖ψ y‖ ^ 3) J := by
    refine ContinuousOn.div ?_ (hψc.norm.pow 3) fun y hy =>
      (pow_pos (lt_of_lt_of_le (by positivity) (hκlo y hy)) 3).ne'
    exact (Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ'c)).pow 2
  have hmodel : Continuous (fun y : ℝ => 0.919 * (b ^ 2 * d ^ 2 / ρ y ^ 3)) :=
    continuous_const.mul (continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      (fun y => (pow_pos (lt_of_lt_of_le hd (hρd y)) 3).ne'))
  have hmono := intervalIntegral.integral_mono_on hab (hmodel.intervalIntegrable (μ := volume) _ _)
    (hcont.intervalIntegrable_of_Icc hab) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hI := integral_core_window hb hd
  simp only [ρ] at hmono
  rw [hI] at hmono
  have := core_dissipation_const
  calc 1.5 * b ≤ 1.64 * b := by nlinarith
    _ ≤ 0.919 * (4 / √5) * b := mul_le_mul_of_nonneg_right this hb.le
    _ = 0.919 * (4 * b / √5) := by ring
    _ ≤ _ := hmono

end Untwisting
