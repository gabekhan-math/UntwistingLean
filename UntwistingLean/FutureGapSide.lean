import Mathlib
import UntwistingLean.DuhamelCut

/-!
# The side conditions of the future-gap formula

For bounded `Y₀` with bounded second derivative, `Y₀(0) = -d`, `Y₀'(0) = 0`:
`Q = sY₀' - Y₀` has `Q' = s Y₀''`, so the even part satisfies `|Q_e(s) - d| ≤ M s²`, and
`W = (Q_e - d)/s²` is bounded by `M`. Hence `W Φ_h` is integrable, and
`Φ_h (Y_e + d)/s → 0` at `+∞` (`futuregap_side`). These were the hypotheses `hWΦ`, `hinf`.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

lemma integrable_Phi {h : ℝ} (hh : 0 < h) : Integrable (Phi h) :=
  ((integrable_heatKernel hh).const_mul (2 * h)).congr
    (Eventually.of_forall fun s => (Phi_eq_heatKernel hh s).symm)

lemma Phi_le {h : ℝ} (hh : 0 < h) (s : ℝ) : Phi h s ≤ √(h / π) := by
  unfold Phi
  have : rexp (-(1 / (4 * h)) * s ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 1 / (4 * h) * s ^ 2 := by positivity
    linarith
  calc √(h / π) * rexp (-(1 / (4 * h)) * s ^ 2) ≤ √(h / π) * 1 :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = √(h / π) := mul_one _

lemma Phi_nonneg (h s : ℝ) : 0 ≤ Phi h s := by unfold Phi; positivity

theorem futuregap_side {d h B M : ℝ} (hh : 0 < h) {Y₀ Y₁ Y₂ : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt Y₀ (Y₁ s) s) (h2 : ∀ s, HasDerivAt Y₁ (Y₂ s) s)
    (hB : ∀ s, |Y₀ s| ≤ B) (hM : ∀ s, |Y₂ s| ≤ M) (hY0 : Y₀ 0 = -d) (hY'0 : Y₁ 0 = 0) :
    Integrable (fun s => ((s * Y₁ s - Y₀ s + ((-s) * Y₁ (-s) - Y₀ (-s))) / 2 - d) / s ^ 2
      * Phi h s) ∧
    Tendsto (fun s => Phi h s * (((Y₀ s + Y₀ (-s)) / 2 + d) / s)) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set q : ℝ → ℝ := fun s => (s * Y₁ s - Y₀ s + ((-s) * Y₁ (-s) - Y₀ (-s))) / 2 - d
  have hq : ∀ s, HasDerivAt q (s * ((Y₂ s + Y₂ (-s)) / 2)) s := by
    intro s
    have a := ((hasDerivAt_id' s).mul (h2 s)).sub (h1 s)
    have b0 : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id' s).neg
    have b1 := (h1 (-s)).comp s b0
    have b2 := (h2 (-s)).comp s b0
    have b := (b0.mul b2).sub b1
    have := ((a.add b).div_const 2).sub_const d
    convert this using 1
    · funext x; simp only [q, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    · simp only [Function.comp_apply]; ring
  have hq0 : q 0 = 0 := by simp only [q, neg_zero, zero_mul, hY0]; ring
  have hqb : ∀ s, |q s| ≤ M * s ^ 2 := by
    intro s
    have hd : ∀ t ∈ uIcc 0 s, HasDerivWithinAt q (t * ((Y₂ t + Y₂ (-t)) / 2)) (uIcc 0 s) t :=
      fun t _ => (hq t).hasDerivWithinAt
    have hbd : ∀ t ∈ uIcc 0 s, ‖t * ((Y₂ t + Y₂ (-t)) / 2)‖ ≤ M * |s| := by
      intro t ht
      have ht' : |t| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [uIcc_of_le h] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h]; exact ht.2
        · rw [uIcc_of_ge h] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
      rw [Real.norm_eq_abs, abs_mul]
      have : |(Y₂ t + Y₂ (-t)) / 2| ≤ M := by
        rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
        linarith [abs_add_le (Y₂ t) (Y₂ (-t)), hM t, hM (-t)]
      calc |t| * |(Y₂ t + Y₂ (-t)) / 2| ≤ |s| * M :=
            mul_le_mul ht' this (abs_nonneg _) (abs_nonneg _)
        _ = M * |s| := mul_comm _ _
    have := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd left_mem_uIcc
      right_mem_uIcc
    rw [hq0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    calc |q s| ≤ M * |s| * |s| := this
      _ = M * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hW : ∀ s, |q s / s ^ 2| ≤ M := by
    intro s
    rcases eq_or_ne s 0 with hs | hs
    · rw [hs]; simp [hM0]
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), div_le_iff₀ (by positivity)]
      exact hqb s
  have hcY₀ : Continuous Y₀ := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have hcY₁ : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun s => (hq s).continuousAt
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun s => q s / s ^ 2) :=
      (hqc.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    exact (integrable_Phi hh).bdd_mul hmeas
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hW s)
  · set K := √(h / π) * (B + |d|)
    have hlim : Tendsto (fun s : ℝ => K / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Phi_nonneg h s), abs_div, abs_of_pos hs]
    have hnum : |(Y₀ s + Y₀ (-s)) / 2 + d| ≤ B + |d| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      have := abs_add_le (Y₀ s) (Y₀ (-s))
      linarith [hB s, hB (-s)]
    calc Phi h s * (|(Y₀ s + Y₀ (-s)) / 2 + d| / s) ≤ √(h / π) * ((B + |d|) / s) := by
          apply mul_le_mul (Phi_le hh s) _ (by positivity) (Real.sqrt_nonneg _)
          exact div_le_div_of_nonneg_right hnum hs.le
      _ = K / s := by simp only [K]; ring

end Untwisting
