import Mathlib
import UntwistingLean.Duhamel

/-!
# The Duhamel error bound

If the forcing satisfies `|f(y, r)| ≤ A₀ + A₂ y² + A₄ y⁴`, then
`|u(0, h) - ∫ G_h u(·, 0)| ≤ h (A₀ + 5 A₂ h + 250 A₄ h²)`.
This is the form of `lem:lin` (b): the paper's `|𝒩| ≤ pp[(d+|y|+h)³ + …]` is bounded by an even
polynomial of degree 4 by AM-GM, and the Gaussian moments `E[y²] ≤ 5ς`, `E[y⁴] ≤ 250ς²` (crude;
the exact values are `2ς` and `12ς²`) turn it into `pp(h^{5/2} + h² d + h d²)` up to the choice of
the AM-GM weights.
-/

open MeasureTheory Real Set Filter Topology
open scoped Interval

namespace Untwisting

lemma pow4_gauss_pt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    s ^ 4 * exp (-a * s ^ 2) ≤ 64 / (exp 1 ^ 2 * a ^ 2) * exp (-(a / 2) * s ^ 2) := by
  have h1 := sq_le_exp_half (a := a / 4) (s := s) (by positivity)
  have h0 : 0 ≤ s ^ 2 := sq_nonneg s
  have h2 : s ^ 4 ≤ (2 / (exp 1 * (a / 4))) ^ 2 * exp (a / 4 / 2 * s ^ 2 + a / 4 / 2 * s ^ 2) := by
    rw [exp_add, show s ^ 4 = (s ^ 2) ^ 2 by ring, ← sq, ← mul_pow]
    exact pow_le_pow_left₀ h0 h1 2
  have hc : (2 / (exp 1 * (a / 4))) ^ 2 = 64 / (exp 1 ^ 2 * a ^ 2) := by field_simp; norm_num
  rw [hc] at h2
  have hE : exp (a / 4 / 2 * s ^ 2 + a / 4 / 2 * s ^ 2) * exp (-a * s ^ 2)
      ≤ exp (-(a / 2) * s ^ 2) := by
    rw [← exp_add]; apply exp_le_exp.2; nlinarith
  calc s ^ 4 * exp (-a * s ^ 2)
      ≤ 64 / (exp 1 ^ 2 * a ^ 2) * exp (a / 4 / 2 * s ^ 2 + a / 4 / 2 * s ^ 2) * exp (-a * s ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ ≤ 64 / (exp 1 ^ 2 * a ^ 2) * exp (-(a / 2) * s ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hE (by positivity)

lemma sqrt_ratio {ς : ℝ} (hς : 0 < ς) :
    √(π / (1 / (4 * ς) / 2)) / √(4 * π * ς) = √2 := by
  have : π / (1 / (4 * ς) / 2) = 2 * (4 * π * ς) := by field_simp
  rw [this, Real.sqrt_mul (by norm_num), mul_div_assoc,
    div_self (Real.sqrt_pos.2 (by positivity)).ne', mul_one]

lemma sqrt_two_le : √2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma integrable_heat_sq {ς : ℝ} (hς : 0 < ς) : Integrable (fun y => heatKernel ς y * y ^ 2) := by
  refine ((gauss_sq_integrable (by positivity : 0 < 1 / (4 * ς))).div_const
    (√(4 * π * ς))).congr (Eventually.of_forall fun y => ?_)
  simp only [heatKernel]; ring

lemma heat_moment2 {ς : ℝ} (hς : 0 < ς) : ∫ y, heatKernel ς y * y ^ 2 ≤ 5 * ς := by
  have e : (fun y => heatKernel ς y * y ^ 2)
      = fun y => (y ^ 2 * exp (-(1 / (4 * ς)) * y ^ 2)) / √(4 * π * ς) := by
    funext y; simp only [heatKernel]; ring
  rw [e, integral_div]
  have hb := gauss_sq_le (by positivity : 0 < 1 / (4 * ς))
  have hR : 0 < √(4 * π * ς) := Real.sqrt_pos.2 (by positivity)
  calc (∫ y, y ^ 2 * exp (-(1 / (4 * ς)) * y ^ 2)) / √(4 * π * ς)
      ≤ 2 / (exp 1 * (1 / (4 * ς))) * √(π / (1 / (4 * ς) / 2)) / √(4 * π * ς) :=
        div_le_div_of_nonneg_right hb hR.le
    _ = 8 * ς / exp 1 * √2 := by
        rw [mul_div_assoc, sqrt_ratio hς]; field_simp; ring
    _ ≤ 5 * ς := by
        have he := Real.exp_one_gt_d9
        have := sqrt_two_le
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg 2]

lemma integrable_heat_pow4 {ς : ℝ} (hς : 0 < ς) : Integrable (fun y => heatKernel ς y * y ^ 4) := by
  set a := 1 / (4 * ς)
  have ha : 0 < a := by positivity
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul
    (64 / (exp 1 ^ 2 * a ^ 2))).div_const (√(4 * π * ς))).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · exact ((continuous_heatKernel ς).mul (continuous_pow 4)).aestronglyMeasurable
  · have hR : 0 < √(4 * π * ς) := Real.sqrt_pos.2 (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg ς y) (by positivity))]
    simp only [heatKernel]
    rw [div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (pow4_gauss_pt ha y) hR.le

lemma heat_moment4 {ς : ℝ} (hς : 0 < ς) : ∫ y, heatKernel ς y * y ^ 4 ≤ 250 * ς ^ 2 := by
  set a := 1 / (4 * ς)
  have ha : 0 < a := by positivity
  have hR : 0 < √(4 * π * ς) := Real.sqrt_pos.2 (by positivity)
  have hmaj : Integrable (fun y => 64 / (exp 1 ^ 2 * a ^ 2) * exp (-(a / 2) * y ^ 2)
      / √(4 * π * ς)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _).div_const _
  have hle : ∫ y, heatKernel ς y * y ^ 4
      ≤ ∫ y, 64 / (exp 1 ^ 2 * a ^ 2) * exp (-(a / 2) * y ^ 2) / √(4 * π * ς) := by
    refine integral_mono (integrable_heat_pow4 hς) hmaj fun y => ?_
    simp only [heatKernel]
    rw [div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (pow4_gauss_pt ha y) hR.le
  refine hle.trans ?_
  rw [integral_div, integral_const_mul, integral_gaussian]
  have : √(π / (a / 2)) / √(4 * π * ς) = √2 := sqrt_ratio hς
  calc 64 / (exp 1 ^ 2 * a ^ 2) * √(π / (a / 2)) / √(4 * π * ς)
      = 1024 * ς ^ 2 / exp 1 ^ 2 * √2 := by
        rw [mul_div_assoc, this]; simp only [a]; field_simp; ring
    _ ≤ 250 * ς ^ 2 := by
        have he := Real.exp_one_gt_d9
        have := sqrt_two_le
        have he2 : 7 ≤ exp 1 ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hς2 : 0 < ς ^ 2 := by positivity
        nlinarith [Real.sqrt_nonneg 2]

lemma heatKernel_zero (y : ℝ) : heatKernel 0 y = 0 := by simp [heatKernel]

set_option maxHeartbeats 4000000 in
/-- The Duhamel error bound for a forcing bounded by an even quartic. -/
theorem duhamel_bound {h B A₀ A₂ A₄ : ℝ} (hh : 0 < h) (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂) (hA₄ : 0 ≤ A₄)
    {u uy uyy f : ℝ → ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => u y r) (uy y r) y)
    (huy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => uy y r) (uyy y r) y)
    (hut : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => u y r) (uyy y r + f y r) r)
    (hcu : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 h))
    (hcf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |u y r| ≤ B ∧ |uy y r| ≤ B ∧ |uyy y r| ≤ B ∧ |f y r| ≤ B)
    (hf : ∀ y, ∀ r ∈ Icc 0 h, |f y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4) :
    |u 0 h - ∫ y, heatKernel h y * u y 0| ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2) := by
  rw [duhamel hh hu huy hut hcu hcf hB, add_sub_cancel_left]
  set K := A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ r ∈ Ι (0 : ℝ) h, ‖∫ y, heatKernel (h - r) y * f y r‖ ≤ K := by
    intro r hr
    rw [uIoc_of_le hh.le] at hr
    rcases eq_or_lt_of_le hr.2 with hrh | hrh
    · simp [hrh, heatKernel_zero, hK]
    set ς := h - r
    have hς : 0 < ς := sub_pos.2 hrh
    have hςh : ς ≤ h := by simp only [ς]; linarith [hr.1]
    have hrI : r ∈ Icc 0 h := ⟨hr.1.le, hr.2⟩
    have iG := integrable_heatKernel hς
    have i2 := integrable_heat_sq hς
    have i4 := integrable_heat_pow4 hς
    have hmaj : Integrable (fun y => A₀ * heatKernel ς y + A₂ * (heatKernel ς y * y ^ 2)
        + A₄ * (heatKernel ς y * y ^ 4)) :=
      ((iG.const_mul A₀).add (i2.const_mul A₂)).add (i4.const_mul A₄)
    refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg ς y)]
      have := mul_le_mul_of_nonneg_left (hf y r hrI) (heatKernel_nonneg ς y)
      linarith
    · rw [integral_add (f := fun y => A₀ * heatKernel ς y + A₂ * (heatKernel ς y * y ^ 2))
          (g := fun y => A₄ * (heatKernel ς y * y ^ 4))
          ((iG.const_mul A₀).add (i2.const_mul A₂)) (i4.const_mul A₄),
        integral_add (f := fun y => A₀ * heatKernel ς y) (g := fun y => A₂ * (heatKernel ς y * y ^ 2))
          (iG.const_mul A₀) (i2.const_mul A₂), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_heatKernel hς, mul_one]
      have m2 := mul_le_mul_of_nonneg_left (heat_moment2 hς) hA₂
      have m4 := mul_le_mul_of_nonneg_left (heat_moment4 hς) hA₄
      have : ς ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hς.le hςh 2
      have : A₂ * (5 * ς) ≤ 5 * A₂ * h := by nlinarith
      have : A₄ * (250 * ς ^ 2) ≤ 250 * A₄ * h ^ 2 := by nlinarith
      simp only [K]; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at this
  linarith

/-- `lem:lin` (b)+(c) for a forced heat equation, without cutoff: if `Y_t = Y_yy + 𝒩` with
`|𝒩| ≤ A₀ + A₂ y² + A₄ y⁴`, and `Y(0,0) = -d`, `Y_y(0,0) = 0`, then the gap `-Y(0,h)` is predicted
by `d - ∫ W Φ_h` to within `h (A₀ + 5 A₂ h + 250 A₄ h²)`. -/
theorem gap_prediction {d h B A₀ A₂ A₄ : ℝ} (hh : 0 < h) (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂)
    (hA₄ : 0 ≤ A₄) {Y Yy Yyy N : ℝ → ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Y y r) (Yy y r) y)
    (hYy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yy y r) (Yyy y r) y)
    (hYt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Y y r) (Yyy y r + N y r) r)
    (hcY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 h))
    (hcN : ContinuousOn (Function.uncurry N) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |Y y r| ≤ B ∧ |Yy y r| ≤ B ∧ |Yyy y r| ≤ B ∧ |N y r| ≤ B)
    (hN : ∀ y, ∀ r ∈ Icc 0 h, |N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4)
    (hY0 : Y 0 0 = -d) (hY'0 : Yy 0 0 = 0)
    (hWΦ : Integrable (fun s => ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s))
    (hinf : Tendsto (fun s => Phi h s * (((Y s 0 + Y (-s) 0) / 2 + d) / s)) atTop (𝓝 0)) :
    |-Y 0 h - (d - ∫ s, ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s)| ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hGY : Integrable (fun s => heatKernel h s * Y s 0) :=
    integrable_kernel_mul (integrable_heatKernel hh)
      (continuous_iff_continuousAt.2 fun y => (hY 0 h0 y).continuousAt).aestronglyMeasurable
      fun y => (hB y 0 h0).1
  rw [← futuregap hh (hY 0 h0) hY0 hY'0 hGY hWΦ hinf, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  exact duhamel_bound hh hA₀ hA₂ hA₄ hY hYy hYt hcY hcN hB hN

end Untwisting
