import Mathlib
import UntwistingLean.CoreBound

/-!
# The doubled core dissipates (`lem:corebound` (ii))

In the linear model with the normal form `Y(0) = -d`, `Y_s(0) = 0`, `|Y_ss| ≤ 1` on `|s| ≤ 1/2`, and
`d ≤ 1/1000`: `∫_{|s| ≤ 2d} κ τ² ds ≥ 3/2`, where `κ = √(s² + Y²)` and `τ = ζ/κ²`, `ζ = s Y_s - Y`.

On `|s| ≤ 2d` the mean value bounds give `|Y + d|, |ζ - d| ≤ 4d²`, so `κ τ² = ζ²/κ³` is within the
factor `(1-η)²/(1+η)³`, `η = 4d`, of the model value `d²/(s²+d²)^{3/2}`, whose integral is `4/√5`.
(The paper has `d ≤ 10⁻⁵` and gets `1.76`.)
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

variable {d : ℝ} {Y Y' Y'' : ℝ → ℝ}

/-- The mean value bounds of the normal form, on `|s| ≤ 1/2`. -/
lemma normal_form_bounds
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0) (s : ℝ) (hs : |s| ≤ 1 / 2) :
    |Y s + d| ≤ s ^ 2 ∧ |(s * Y' s - Y s) - d| ≤ s ^ 2 := by
  have hseg : ∀ x ∈ uIcc 0 s, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro x hx
    have := (abs_le_of_mem_uIcc hx).trans hs
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hY'x : ∀ x ∈ uIcc 0 s, |Y' x| ≤ |s| := by
    intro x hx
    have hxs := abs_le_of_mem_uIcc hx
    have hx2 : |x| ≤ 1 / 2 := hxs.trans hs
    have := mvt_segment (f := Y') (f' := Y'') (C := 1) hx2 hY'
      (fun y hy => hY'' y (by
        have := (abs_le_of_mem_uIcc hy).trans hx2
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩))
    rw [hY'0, sub_zero, one_mul] at this
    exact this.trans hxs
  have hsq : |s| * |s| = s ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  constructor
  · have := mvt_segment (f := Y) (f' := Y') (C := |s|) hs hY hY'x
    rw [hY0, sub_neg_eq_add] at this
    linarith
  · have hζd : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        HasDerivAt (fun x => x * Y' x - Y x) (x * Y'' x) x := by
      intro x hx
      exact (((hasDerivAt_id' x).mul (hY' x hx)).sub (hY x hx)).congr_deriv (by ring)
    have := mvt_segment (f := fun x => x * Y' x - Y x) (f' := fun x => x * Y'' x) (C := |s|)
      hs hζd (fun x hx => by
        rw [abs_mul]
        calc |x| * |Y'' x| ≤ |s| * 1 :=
              mul_le_mul (abs_le_of_mem_uIcc hx) (hY'' x (hseg x hx)) (abs_nonneg _) (abs_nonneg _)
          _ = |s| := mul_one _)
    simp only [zero_mul, hY0, zero_sub, neg_neg] at this
    linarith

/-- `∫_{-2d}^{2d} d²/(s²+d²)^{3/2} ds = 4/√5`. -/
lemma integral_core_model (hd : 0 < d) :
    ∫ s in (-(2 * d))..(2 * d), d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3 = 4 / √5 := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + d ^ 2 := fun s => by positivity
  have hS : ∀ s : ℝ, 0 < √(s ^ 2 + d ^ 2) := fun s => Real.sqrt_pos.mpr (hpos s)
  have hd' : ∀ s ∈ uIcc (-(2 * d)) (2 * d),
      HasDerivAt (fun s => s / √(s ^ 2 + d ^ 2)) (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) s := by
    intro s _
    have h3 : HasDerivAt (fun y => y ^ 2 + d ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (d ^ 2)
    have h4 := h3.sqrt (hpos s).ne'
    have := (hasDerivAt_id s).div h4 (hS s).ne'
    refine this.congr_deriv ?_
    have hS2 : √(s ^ 2 + d ^ 2) ^ 2 = s ^ 2 + d ^ 2 := Real.sq_sqrt (hpos s).le
    have := hS s
    simp only [id]
    field_simp
    rw [hS2]; ring
  have hcont : Continuous (fun s : ℝ => d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      (fun s => (pow_pos (hS s) 3).ne')
  rw [integral_eq_sub_of_hasDerivAt hd' (hcont.intervalIntegrable _ _)]
  have e : ∀ x : ℝ, x = 2 * d ∨ x = -(2 * d) → √(x ^ 2 + d ^ 2) = d * √5 := by
    intro x hx
    have : x ^ 2 + d ^ 2 = d ^ 2 * 5 := by rcases hx with rfl | rfl <;> ring
    rw [this, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [e _ (Or.inl rfl), e _ (Or.inr rfl)]
  have : 0 < √5 := by positivity
  field_simp
  ring

/-- The pointwise comparison on the doubled core, for real numbers `y = Y(s)`, `z = ζ(s)`. -/
lemma core_pointwise {d s y z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 1000) (hs : |s| ≤ 2 * d)
    (hy : |y + d| ≤ s ^ 2) (hz : |z - d| ≤ s ^ 2) :
    (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) ≤
      √(s ^ 2 + y ^ 2) * (z / √(s ^ 2 + y ^ 2) ^ 2) ^ 2 := by
  have hs2 : s ^ 2 ≤ 4 * d * d := by
    have : s ^ 2 ≤ (2 * d) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith
  have hzl : (1 - 4 * d) * d ≤ z := by nlinarith [(abs_le.mp hz).1]
  have hyu : |y| ≤ (1 + 4 * d) * d := by
    have := abs_sub_abs_le_abs_sub y (-d)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hd] at this
    nlinarith
  have hyl : (1 - 4 * d) * d ≤ |y| := by
    have := abs_sub_abs_le_abs_sub (-d) y
    rw [abs_neg, abs_of_pos hd, show -d - y = -(y + d) by ring, abs_neg] at this
    nlinarith
  have hS : 0 < √(s ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hy0 : 0 < |y| := lt_of_lt_of_le (by nlinarith) hyl
  have hK0 : 0 < √(s ^ 2 + y ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < y ^ 2 := by rw [← sq_abs]; positivity
    positivity
  have hKS : √(s ^ 2 + y ^ 2) ≤ (1 + 4 * d) * √(s ^ 2 + d ^ 2) := by
    rw [show (1 + 4 * d) * √(s ^ 2 + d ^ 2) = √((1 + 4 * d) ^ 2 * (s ^ 2 + d ^ 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have : y ^ 2 ≤ ((1 + 4 * d) * d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyu 2
    nlinarith
  have hval : √(s ^ 2 + y ^ 2) * (z / √(s ^ 2 + y ^ 2) ^ 2) ^ 2 = z ^ 2 / √(s ^ 2 + y ^ 2) ^ 3 := by
    field_simp
  rw [hval]
  have hz0 : 0 ≤ (1 - 4 * d) * d := by nlinarith
  have hnum : ((1 - 4 * d) * d) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hz0 hzl 2
  have hden : √(s ^ 2 + y ^ 2) ^ 3 ≤ ((1 + 4 * d) * √(s ^ 2 + d ^ 2)) ^ 3 :=
    pow_le_pow_left₀ hK0.le hKS 3
  calc (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)
      = ((1 - 4 * d) * d) ^ 2 / ((1 + 4 * d) * √(s ^ 2 + d ^ 2)) ^ 3 := by field_simp
    _ ≤ z ^ 2 / ((1 + 4 * d) * √(s ^ 2 + d ^ 2)) ^ 3 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ z ^ 2 / √(s ^ 2 + y ^ 2) ^ 3 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-- `lem:corebound` (ii). -/
theorem core_dissipation (hd : 0 < d) (hd1 : d ≤ 1 / 1000)
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0) :
    3 / 2 ≤ ∫ s in (-(2 * d))..(2 * d),
      √(s ^ 2 + Y s ^ 2) * ((s * Y' s - Y s) / √(s ^ 2 + Y s ^ 2) ^ 2) ^ 2 := by
  have hab : -(2 * d) ≤ 2 * d := by linarith
  have hmem : ∀ s ∈ Icc (-(2 * d)) (2 * d), |s| ≤ 2 * d := fun s hs => abs_le.mpr ⟨hs.1, hs.2⟩
  have hhalf : ∀ s ∈ Icc (-(2 * d)) (2 * d), |s| ≤ 1 / 2 := fun s hs => (hmem s hs).trans (by linarith)
  have hIcc : ∀ s ∈ Icc (-(2 * d)) (2 * d), s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro s hs; constructor <;> linarith [hs.1, hs.2]
  have hpt : ∀ s ∈ Icc (-(2 * d)) (2 * d),
      (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) ≤
      √(s ^ 2 + Y s ^ 2) * ((s * Y' s - Y s) / √(s ^ 2 + Y s ^ 2) ^ 2) ^ 2 := by
    intro s hs
    obtain ⟨hYb, hζb⟩ := normal_form_bounds hY hY' hY'' hY0 hY'0 s (hhalf s hs)
    exact core_pointwise hd hd1 (hmem s hs) hYb hζb
  -- continuity of the integrand on the doubled core
  have hYc : ContinuousOn Y (Icc (-(2 * d)) (2 * d)) :=
    fun x hx => (hY x (hIcc x hx)).continuousAt.continuousWithinAt
  have hY'c : ContinuousOn Y' (Icc (-(2 * d)) (2 * d)) :=
    fun x hx => (hY' x (hIcc x hx)).continuousAt.continuousWithinAt
  have hK : ContinuousOn (fun s => √(s ^ 2 + Y s ^ 2)) (Icc (-(2 * d)) (2 * d)) :=
    ((continuousOn_id.pow 2).add (hYc.pow 2)).sqrt
  have hKne : ∀ s ∈ Icc (-(2 * d)) (2 * d), √(s ^ 2 + Y s ^ 2) ^ 2 ≠ 0 := by
    intro s hs
    obtain ⟨hYb, _⟩ := normal_form_bounds hY hY' hY'' hY0 hY'0 s (hhalf s hs)
    have hs2 : s ^ 2 ≤ 4 * d * d := by
      have : s ^ 2 ≤ (2 * d) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmem s hs) 2
      nlinarith
    have h1 := abs_sub_abs_le_abs_sub (-d) (Y s)
    rw [abs_neg, abs_of_pos hd, show -d - Y s = -(Y s + d) by ring, abs_neg] at h1
    have h2 : 0 < |Y s| := by nlinarith
    have : 0 < Y s ^ 2 := by rw [← sq_abs]; positivity
    exact (pow_pos (Real.sqrt_pos.mpr (by positivity)) 2).ne'
  have hcont : ContinuousOn (fun s => √(s ^ 2 + Y s ^ 2) * ((s * Y' s - Y s)
      / √(s ^ 2 + Y s ^ 2) ^ 2) ^ 2) (Icc (-(2 * d)) (2 * d)) :=
    hK.mul ((((continuousOn_id.mul hY'c).sub hYc).div (hK.pow 2) hKne).pow 2)
  have hmodel : Continuous (fun s : ℝ => (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 *
      (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)) :=
    continuous_const.mul (continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      (fun s => (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'))
  have hmono := intervalIntegral.integral_mono_on hab (hmodel.intervalIntegrable (μ := volume) _ _)
    (hcont.intervalIntegrable_of_Icc hab) hpt
  rw [intervalIntegral.integral_const_mul, integral_core_model hd] at hmono
  -- `c · 4/√5 ≥ 3/2`
  have hc : (98 / 100 : ℝ) ≤ (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ d := hd.le
    nlinarith [sq_nonneg d, mul_nonneg this (sq_nonneg d)]
  have h5 : √5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5' : 0 < √5 := by positivity
  have : (3 / 2 : ℝ) ≤ 98 / 100 * (4 / √5) := by
    rw [mul_div_assoc', le_div_iff₀ h5']; nlinarith
  calc (3 / 2 : ℝ) ≤ 98 / 100 * (4 / √5) := this
    _ ≤ (1 - 4 * d) ^ 2 / (1 + 4 * d) ^ 3 * (4 / √5) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := hmono

end Untwisting
