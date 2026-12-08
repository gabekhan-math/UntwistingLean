import Mathlib
import UntwistingLean.DuhamelBound

/-!
# The cutoff in `lem:lin`

With an even cutoff `χ` (`= 1` on `|y| ≤ ℓ/2`, `= 0` beyond `ℓ`), `Ỹ = χ Y` solves
`Ỹ_t = Ỹ_yy + (χ N - χ'' Y - 2 χ' Y_y)`, and the cutoff terms live on `|y| ≥ ℓ/2`, where the heat
kernel is exponentially small: `∫_{|y| ≥ ℓ/2} G_ς ≤ √2 e^{-ℓ²/(32ς)}` (`heat_tail`).
So the gap prediction holds for `Ỹ` with the extra error `h √2 E e^{-ℓ²/(32h)}`, where `E` bounds
the cutoff terms (`gap_prediction_cut`).
-/

open MeasureTheory Real Set Filter Topology
open scoped Interval

namespace Untwisting

/-- The far set `|y| ≥ ℓ/2`. -/
def farSet (ℓ : ℝ) : Set ℝ := {y | ℓ / 2 ≤ |y|}

lemma measurableSet_farSet (ℓ : ℝ) : MeasurableSet (farSet ℓ) :=
  measurableSet_le measurable_const continuous_abs.measurable

lemma heat_far_pt {ς ℓ : ℝ} (hς : 0 < ς) (hℓ : 0 ≤ ℓ) (y : ℝ) :
    heatKernel ς y * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y
      ≤ exp (-(ℓ ^ 2 / (32 * ς))) * (exp (-(1 / (4 * ς) / 2) * y ^ 2) / √(4 * π * ς)) := by
  by_cases hy : y ∈ farSet ℓ
  · rw [indicator_of_mem hy, mul_one]
    unfold heatKernel
    rw [← mul_div_assoc, ← exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply exp_le_exp.2
    have hy' : (ℓ / 2) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (by positivity) hy 2
    have : ℓ ^ 2 / (32 * ς) ≤ y ^ 2 * (1 / (8 * ς)) := by
      rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
    have e : -(1 / (4 * ς)) * y ^ 2 = -(y ^ 2 * (1 / (8 * ς))) - (1 / (4 * ς) / 2) * y ^ 2 := by
      field_simp; ring
    rw [e]; linarith
  · rw [indicator_of_notMem hy, mul_zero]; positivity

lemma integrable_heat_far {ς ℓ : ℝ} (hς : 0 < ς) :
    Integrable (fun y => heatKernel ς y * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y) :=
  integrable_kernel_mul (integrable_heatKernel hς)
    ((measurable_const.indicator (measurableSet_farSet ℓ)).aestronglyMeasurable)
    (fun y => by
      by_cases hy : y ∈ farSet ℓ
      · rw [indicator_of_mem hy, abs_one]
      · rw [indicator_of_notMem hy, abs_zero]; norm_num)

/-- The Gaussian tail: `∫_{|y| ≥ ℓ/2} G_ς ≤ √2 e^{-ℓ²/(32ς)}`. -/
lemma heat_tail {ς ℓ : ℝ} (hς : 0 < ς) (hℓ : 0 ≤ ℓ) :
    ∫ y, heatKernel ς y * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y
      ≤ √2 * exp (-(ℓ ^ 2 / (32 * ς))) := by
  have hmaj : Integrable (fun y => exp (-(ℓ ^ 2 / (32 * ς)))
      * (exp (-(1 / (4 * ς) / 2) * y ^ 2) / √(4 * π * ς))) :=
    ((integrable_exp_neg_mul_sq (by positivity)).div_const _).const_mul _
  refine (integral_mono (integrable_heat_far hς) hmaj (heat_far_pt hς hℓ)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_div, integral_gaussian, sqrt_ratio hς]; ring

lemma integral_lin4 {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    (h₃ : Integrable f₃) (h₄ : Integrable f₄) (a b c e : ℝ) :
    ∫ y, (a * f₁ y + b * f₂ y + c * f₃ y + e * f₄ y)
      = a * (∫ y, f₁ y) + b * (∫ y, f₂ y) + c * (∫ y, f₃ y) + e * ∫ y, f₄ y := by
  rw [integral_add (f := fun y => a * f₁ y + b * f₂ y + c * f₃ y) (g := fun y => e * f₄ y)
      (((h₁.const_mul a).add (h₂.const_mul b)).add (h₃.const_mul c)) (h₄.const_mul e),
    integral_add (f := fun y => a * f₁ y + b * f₂ y) (g := fun y => c * f₃ y)
      ((h₁.const_mul a).add (h₂.const_mul b)) (h₃.const_mul c),
    integral_add (f := fun y => a * f₁ y) (g := fun y => b * f₂ y) (h₁.const_mul a)
      (h₂.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

set_option maxHeartbeats 4000000 in
/-- The forcing bound at one time: quartic plus a far term. -/
lemma heat_forcing_bound {ς ℓ A₀ A₂ A₄ E : ℝ} (hς : 0 < ς) (hℓ : 0 ≤ ℓ) (hA₂ : 0 ≤ A₂) (hA₄ : 0 ≤ A₄)
    (hE : 0 ≤ E) {g : ℝ → ℝ}
    (hg : ∀ y, |g y| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4
      + E * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y) :
    ‖∫ y, heatKernel ς y * g y‖
      ≤ A₀ + 5 * A₂ * ς + 250 * A₄ * ς ^ 2 + E * (√2 * exp (-(ℓ ^ 2 / (32 * ς)))) := by
  have iG := integrable_heatKernel hς
  have i2 := integrable_heat_sq hς
  have i4 := integrable_heat_pow4 hς
  have iF := integrable_heat_far (ℓ := ℓ) hς
  have hmaj : Integrable (fun y => A₀ * heatKernel ς y + A₂ * (heatKernel ς y * y ^ 2)
      + A₄ * (heatKernel ς y * y ^ 4) + E * (heatKernel ς y * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y)) :=
    (((iG.const_mul A₀).add (i2.const_mul A₂)).add (i4.const_mul A₄)).add (iF.const_mul E)
  refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg ς y)]
    have := mul_le_mul_of_nonneg_left (hg y) (heatKernel_nonneg ς y)
    linarith
  · have hval := integral_lin4 iG i2 i4 iF A₀ A₂ A₄ E
    beta_reduce at hval
    rw [hval, integral_heatKernel hς, mul_one]
    have m2 := mul_le_mul_of_nonneg_left (heat_moment2 hς) hA₂
    have m4 := mul_le_mul_of_nonneg_left (heat_moment4 hς) hA₄
    have mt := mul_le_mul_of_nonneg_left (heat_tail hς hℓ) hE
    linarith

set_option maxHeartbeats 4000000 in
/-- The Duhamel error bound for a forcing bounded by a quartic plus a far term. -/
theorem duhamel_bound_cut {h B ℓ A₀ A₂ A₄ E : ℝ} (hh : 0 < h) (hℓ : 0 ≤ ℓ) (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂)
    (hA₄ : 0 ≤ A₄) (hE : 0 ≤ E) {u uy uyy f : ℝ → ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => u y r) (uy y r) y)
    (huy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => uy y r) (uyy y r) y)
    (hut : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => u y r) (uyy y r + f y r) r)
    (hcu : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 h))
    (hcf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |u y r| ≤ B ∧ |uy y r| ≤ B ∧ |uyy y r| ≤ B ∧ |f y r| ≤ B)
    (hf : ∀ y, ∀ r ∈ Icc 0 h, |f y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4
      + E * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y) :
    |u 0 h - ∫ y, heatKernel h y * u y 0|
      ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2 + E * (√2 * exp (-(ℓ ^ 2 / (32 * h))))) := by
  rw [duhamel hh hu huy hut hcu hcf hB, add_sub_cancel_left]
  set K := A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2 + E * (√2 * exp (-(ℓ ^ 2 / (32 * h))))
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
    refine (heat_forcing_bound hς hℓ hA₂ hA₄ hE (fun y => hf y r hrI)).trans ?_
    have : ς ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hς.le hςh 2
    have hexp : exp (-(ℓ ^ 2 / (32 * ς))) ≤ exp (-(ℓ ^ 2 / (32 * h))) := by
      apply exp_le_exp.2; apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg ℓ) (by positivity) (by linarith)
    have : E * (√2 * exp (-(ℓ ^ 2 / (32 * ς)))) ≤ E * (√2 * exp (-(ℓ ^ 2 / (32 * h)))) := by
      gcongr
    have : A₂ * ς ≤ A₂ * h := mul_le_mul_of_nonneg_left hςh hA₂
    have : A₄ * ς ^ 2 ≤ A₄ * h ^ 2 := mul_le_mul_of_nonneg_left (by assumption) hA₄
    simp only [K]; nlinarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at this
  linarith

/-- The gap prediction for a forcing bounded by a quartic plus a far term. -/
theorem gap_prediction_far {d h B ℓ A₀ A₂ A₄ E : ℝ} (hh : 0 < h) (hℓ : 0 ≤ ℓ) (hA₀ : 0 ≤ A₀)
    (hA₂ : 0 ≤ A₂) (hA₄ : 0 ≤ A₄) (hE : 0 ≤ E) {Y Yy Yyy N : ℝ → ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Y y r) (Yy y r) y)
    (hYy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yy y r) (Yyy y r) y)
    (hYt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Y y r) (Yyy y r + N y r) r)
    (hcY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 h))
    (hcN : ContinuousOn (Function.uncurry N) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |Y y r| ≤ B ∧ |Yy y r| ≤ B ∧ |Yyy y r| ≤ B ∧ |N y r| ≤ B)
    (hN : ∀ y, ∀ r ∈ Icc 0 h, |N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4
      + E * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y)
    (hY0 : Y 0 0 = -d) (hY'0 : Yy 0 0 = 0)
    (hWΦ : Integrable (fun s => ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s))
    (hinf : Tendsto (fun s => Phi h s * (((Y s 0 + Y (-s) 0) / 2 + d) / s)) atTop (𝓝 0)) :
    |-Y 0 h - (d - ∫ s, ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s)|
      ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2 + E * (√2 * exp (-(ℓ ^ 2 / (32 * h))))) := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hGY : Integrable (fun s => heatKernel h s * Y s 0) :=
    integrable_kernel_mul (integrable_heatKernel hh)
      (continuous_iff_continuousAt.2 fun y => (hY 0 h0 y).continuousAt).aestronglyMeasurable
      fun y => (hB y 0 h0).1
  rw [← futuregap hh (hY 0 h0) hY0 hY'0 hGY hWΦ hinf, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  exact duhamel_bound_cut hh hℓ hA₀ hA₂ hA₄ hE hY hYy hYt hcY hcN hB hN

/-- `Ỹ = χ Y`. -/
def cutY (χ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (y r : ℝ) : ℝ := χ y * Y y r

/-- `Ỹ_y = χ' Y + χ Y_y`. -/
def cutYy (χ χ' : ℝ → ℝ) (Y Yy : ℝ → ℝ → ℝ) (y r : ℝ) : ℝ := χ' y * Y y r + χ y * Yy y r

set_option maxHeartbeats 4000000 in
/-- `lem:lin` (b)+(c) with the cutoff: the gap `-Y(0, h)` is predicted by `d - ∫ W̃ Φ_h`, where `W̃`
is built from `Ỹ = χ Y` at time `0`, to within
`h (A₀ + 5A₂h + 250A₄h² + (C₂ + 2C₁) B √2 e^{-ℓ²/(32h)})`. The forcing bound on `N` is needed
only on `|y| ≤ ℓ`. -/
theorem gap_prediction_cut {d h B ℓ A₀ A₂ A₄ C₁ C₂ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (hA₀ : 0 ≤ A₀)
    (hA₂ : 0 ≤ A₂) (hA₄ : 0 ≤ A₄) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hcχ'' : Continuous χ'') (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hC₁b : ∀ y, |χ' y| ≤ C₁) (hC₂b : ∀ y, |χ'' y| ≤ C₂)
    (hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0) (hχc : χ 0 = 1)
    (hχout : ∀ y, ℓ < |y| → χ y = 0)
    {Y Yy Yyy N : ℝ → ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Y y r) (Yy y r) y)
    (hYy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yy y r) (Yyy y r) y)
    (hYt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Y y r) (Yyy y r + N y r) r)
    (hcY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 h))
    (hcYy : ContinuousOn (Function.uncurry Yy) (univ ×ˢ Icc 0 h))
    (hcN : ContinuousOn (Function.uncurry N) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |Y y r| ≤ B ∧ |Yy y r| ≤ B ∧ |Yyy y r| ≤ B ∧ |N y r| ≤ B)
    (hN : ∀ y, ∀ r ∈ Icc 0 h, |y| ≤ ℓ → |N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4)
    (hY0 : Y 0 0 = -d) (hY'0 : Yy 0 0 = 0)
    (hWΦ : Integrable (fun s => ((s * cutYy χ χ' Y Yy s 0 - cutY χ Y s 0
      + ((-s) * cutYy χ χ' Y Yy (-s) 0 - cutY χ Y (-s) 0)) / 2 - d) / s ^ 2 * Phi h s))
    (hinf : Tendsto (fun s => Phi h s * (((cutY χ Y s 0 + cutY χ Y (-s) 0) / 2 + d) / s))
      atTop (𝓝 0)) :
    |-Y 0 h - (d - ∫ s, ((s * cutYy χ χ' Y Yy s 0 - cutY χ Y s 0
      + ((-s) * cutYy χ χ' Y Yy (-s) 0 - cutY χ Y (-s) 0)) / 2 - d) / s ^ 2 * Phi h s)|
      ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2
        + (C₂ + 2 * C₁) * B * (√2 * exp (-(ℓ ^ 2 / (32 * h))))) := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 h0).1
  set Yt := cutY χ Y
  set Yty := cutYy χ χ' Y Yy
  set Ytyy : ℝ → ℝ → ℝ := fun y r => χ'' y * Y y r + 2 * (χ' y * Yy y r) + χ y * Yyy y r
  set f : ℝ → ℝ → ℝ := fun y r => χ y * N y r - χ'' y * Y y r - 2 * (χ' y * Yy y r)
  have hcχ : Continuous χ := continuous_iff_continuousAt.2 fun y => (hχ y).continuousAt
  have hcχ' : Continuous χ' := continuous_iff_continuousAt.2 fun y => (hχ' y).continuousAt
  have hd1 : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yt y r) (Yty y r) y := fun r hr y =>
    (hχ y).mul (hY r hr y)
  have hd2 : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yty y r) (Ytyy y r) y := fun r hr y => by
    have := ((hχ' y).mul (hY r hr y)).add ((hχ y).mul (hYy r hr y))
    exact this.congr_deriv (by simp only [Ytyy]; ring)
  have hdt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Yt y r) (Ytyy y r + f y r) r :=
    fun r hr y => by
      have := (hYt r hr y).const_mul (χ y)
      exact this.congr_deriv (by simp only [Ytyy, f]; ring)
  have hfst : ∀ g : ℝ → ℝ, Continuous g →
      ContinuousOn (fun p : ℝ × ℝ => g p.1) (univ ×ˢ Icc 0 h) := fun g hg =>
    (hg.comp continuous_fst).continuousOn
  have hcYt : ContinuousOn (Function.uncurry Yt) (univ ×ˢ Icc 0 h) :=
    (hfst χ hcχ).mul hcY
  have hcf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 h) :=
    (((hfst χ hcχ).mul hcN).sub ((hfst χ'' hcχ'').mul hcY)).sub
      (continuousOn_const.mul ((hfst χ' hcχ').mul hcYy))
  -- uniform bounds
  set B' := (C₂ + 2 * C₁ + 2) * B
  have hB' : ∀ y, ∀ r ∈ Icc 0 h, |Yt y r| ≤ B' ∧ |Yty y r| ≤ B' ∧ |Ytyy y r| ≤ B' ∧ |f y r| ≤ B' := by
    intro y r hr
    obtain ⟨b1, b2, b3, b4⟩ := hB y r hr
    have c0 : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ0 y)]; exact hχ1 y
    have p1 : |χ y * Y y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Y y r)]
    have p2 : |χ' y * Y y r| ≤ C₁ * B := by rw [abs_mul]; exact mul_le_mul (hC₁b y) b1 (abs_nonneg _) hC₁
    have p3 : |χ y * Yy y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Yy y r)]
    have p4 : |χ'' y * Y y r| ≤ C₂ * B := by rw [abs_mul]; exact mul_le_mul (hC₂b y) b1 (abs_nonneg _) hC₂
    have p5 : |χ' y * Yy y r| ≤ C₁ * B := by rw [abs_mul]; exact mul_le_mul (hC₁b y) b2 (abs_nonneg _) hC₁
    have p6 : |χ y * Yyy y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Yyy y r)]
    have p7 : |χ y * N y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (N y r)]
    have hCB : 0 ≤ C₁ * B := mul_nonneg hC₁ hB0
    have hCB2 : 0 ≤ C₂ * B := mul_nonneg hC₂ hB0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Yt, cutY, B']; nlinarith
    · simp only [Yty, cutYy, B']
      have := abs_add_le (χ' y * Y y r) (χ y * Yy y r); nlinarith
    · simp only [Ytyy, B']
      have h1 := abs_add_le (χ'' y * Y y r + 2 * (χ' y * Yy y r)) (χ y * Yyy y r)
      have h2 := abs_add_le (χ'' y * Y y r) (2 * (χ' y * Yy y r))
      rw [abs_mul (2 : ℝ), abs_two] at h2
      nlinarith
    · simp only [f, B']
      have h1 := abs_sub (χ y * N y r - χ'' y * Y y r) (2 * (χ' y * Yy y r))
      have h2 := abs_sub (χ y * N y r) (χ'' y * Y y r)
      rw [abs_mul (2 : ℝ), abs_two] at h1
      nlinarith
  -- the forcing bound
  have hE : 0 ≤ (C₂ + 2 * C₁) * B := by positivity
  have hf : ∀ y, ∀ r ∈ Icc 0 h, |f y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4
      + (C₂ + 2 * C₁) * B * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y := by
    intro y r hr
    obtain ⟨b1, b2, -, -⟩ := hB y r hr
    have hq : 0 ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4 := by positivity
    have hcut : |χ'' y * Y y r + 2 * (χ' y * Yy y r)| ≤ (C₂ + 2 * C₁) * B := by
      have h2 := abs_add_le (χ'' y * Y y r) (2 * (χ' y * Yy y r))
      rw [abs_mul (2 : ℝ), abs_two, abs_mul, abs_mul] at h2
      have := mul_le_mul (hC₂b y) b1 (abs_nonneg _) hC₂
      have := mul_le_mul (hC₁b y) b2 (abs_nonneg _) hC₁
      nlinarith
    have hfe : f y r = χ y * N y r - (χ'' y * Y y r + 2 * (χ' y * Yy y r)) := by
      simp only [f]; ring
    have c0 : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ0 y)]; exact hχ1 y
    by_cases hyl : |y| ≤ ℓ
    · have hNy := hN y r hr hyl
      have p7 : |χ y * N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg (N y r)]
      by_cases hyf : y ∈ farSet ℓ
      · rw [indicator_of_mem hyf, mul_one, hfe]
        have := abs_sub (χ y * N y r) (χ'' y * Y y r + 2 * (χ' y * Yy y r))
        linarith
      · rw [indicator_of_notMem hyf, mul_zero, add_zero, hfe]
        have hlt : |y| < ℓ / 2 := lt_of_not_ge hyf
        obtain ⟨e1, e2⟩ := hχin y hlt
        rw [e1, e2]; simpa using p7
    · have hyf : y ∈ farSet ℓ := by
        show ℓ / 2 ≤ |y|; push Not at hyl; linarith
      rw [indicator_of_mem hyf, mul_one, hfe, hχout y (by push Not at hyl; exact hyl), zero_mul,
        zero_sub, abs_neg]
      linarith
  -- the normal form of `Ỹ`
  have hYt0 : Yt 0 0 = -d := by simp only [Yt, cutY, hχc, one_mul, hY0]
  have hYty0 : Yty 0 0 = 0 := by
    have := (hχin 0 (by rw [abs_zero]; linarith)).1
    simp only [Yty, cutYy, this, zero_mul, hχc, one_mul, hY'0, add_zero]
  have hYth : Yt 0 h = Y 0 h := by simp only [Yt, cutY, hχc, one_mul]
  rw [← hYth]
  exact gap_prediction_far hh hℓ.le hA₀ hA₂ hA₄ hE hd1 hd2 hdt hcYt hcf hB' hf hYt0 hYty0 hWΦ hinf

lemma Phi_eq_heatKernel {h : ℝ} (hh : 0 < h) (s : ℝ) : Phi h s = 2 * h * heatKernel h s := by
  unfold Phi heatKernel
  have hπ : 0 < π := pi_pos
  rw [Real.sqrt_div hh.le, show (4 : ℝ) * π * h = 2 ^ 2 * (π * h) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hπ.le]
  have : 0 < √h := Real.sqrt_pos.mpr hh
  have : 0 < √π := Real.sqrt_pos.mpr hπ
  have hsq : √h ^ 2 = h := Real.sq_sqrt hh.le
  field_simp
  nlinarith [hsq]

/-- Two weights that agree near `0` and differ by at most `C` on `|s| ≥ ℓ/2` give the same
`∫ W Φ_h` up to `2h √2 C e^{-ℓ²/(32h)}`. -/
lemma integral_Phi_far {h ℓ C : ℝ} (hh : 0 < h) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) {W₁ W₂ : ℝ → ℝ}
    (hi₁ : Integrable (fun s => W₁ s * Phi h s)) (hi₂ : Integrable (fun s => W₂ s * Phi h s))
    (hnear : ∀ s, |s| < ℓ / 2 → W₁ s = W₂ s) (hfar : ∀ s, ℓ / 2 ≤ |s| → |W₁ s - W₂ s| ≤ C) :
    |(∫ s, W₁ s * Phi h s) - ∫ s, W₂ s * Phi h s|
      ≤ 2 * h * C * (√2 * exp (-(ℓ ^ 2 / (32 * h)))) := by
  rw [← integral_sub hi₁ hi₂]
  have hmaj : Integrable (fun s => 2 * h * C * (heatKernel h s * (farSet ℓ).indicator (fun _ => (1 : ℝ)) s)) :=
    (integrable_heat_far hh).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun s => ?_)).trans ?_
  · have hK : 0 ≤ 2 * h * heatKernel h s := mul_nonneg (by positivity) (heatKernel_nonneg h s)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, Phi_eq_heatKernel hh, abs_of_nonneg hK]
    by_cases hs : s ∈ farSet ℓ
    · rw [indicator_of_mem hs, mul_one]
      have := mul_le_mul_of_nonneg_right (hfar s hs) hK
      linarith
    · rw [indicator_of_notMem hs, hnear s (lt_of_not_ge hs), sub_self, abs_zero]
      simp
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (heat_tail hh hℓ) (by positivity)

/-- The gap predictions `hi1`, `hi2` of `window_lemma` from the gap prediction (`lem:lin`): if the
predicted value is within `d/10` of the gap and the gap is in `(0, 2d]`, then
`d - ∫ W Φ_h ≤ (2 + 1/10) d` and `-(1/10) d ≤ d - ∫ W Φ_h`. -/
lemma window_inputs {g d P : ℝ} (hg0 : 0 < g) (hg : g ≤ 2 * d) (hP : |g - P| ≤ d / 10) :
    P ≤ (2 + 1 / 10) * d ∧ -(1 / 10) * d ≤ P := by
  have := abs_le.1 hP
  constructor <;> linarith

end Untwisting
