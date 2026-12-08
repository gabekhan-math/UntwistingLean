import Mathlib
import UntwistingLean.ModelWindow

/-!
# The window lemma (`lem:window`)

Given the gap predictions of `lem:lin` at `h` and `e²h` (as hypotheses, with `δ = 1/10`), the
parity lower bound on `Q_e` near the minimum, and a bound `C_Q` for `|Q_e| + d` on the arc, some
`y` with `√h ≤ |y| ≤ e√h` has `Q_e(y) < 20d`. This is `lemma:modelwindow` with
`W = χ (Q_e - d)/y²` and the paper's piecewise error `E`.

* `gauss_sq_le`: `∫ s² e^{-as²} ≤ (2/(ea)) √(2π/a)` (from `s² ≤ (2/(ea)) e^{as²/2}`);
* `window_lemma`: the statement, with the smallness of `∫ E k` as an explicit hypothesis.
-/

open MeasureTheory Real Set

namespace Untwisting

lemma sq_le_exp_half {a s : ℝ} (ha : 0 < a) : s ^ 2 ≤ 2 / (exp 1 * a) * exp (a / 2 * s ^ 2) := by
  have h := add_one_le_exp (a / 2 * s ^ 2 - 1)
  have e : exp (a / 2 * s ^ 2 - 1) = exp (a / 2 * s ^ 2) / exp 1 := by rw [exp_sub]
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : a / 2 * s ^ 2 ≤ exp (a / 2 * s ^ 2) / exp 1 := by linarith
  rw [le_div_iff₀ (exp_pos 1)] at this
  nlinarith [exp_pos 1]

lemma gauss_sq_pt {a s : ℝ} (ha : 0 < a) :
    s ^ 2 * exp (-a * s ^ 2) ≤ 2 / (exp 1 * a) * exp (-(a / 2) * s ^ 2) := by
  have h := sq_le_exp_half (s := s) ha
  have e : exp (-(a / 2) * s ^ 2) = exp (a / 2 * s ^ 2) * exp (-a * s ^ 2) := by
    rw [← exp_add]; ring_nf
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

lemma gauss_sq_integrable {a : ℝ} (ha : 0 < a) : Integrable (fun s : ℝ => s ^ 2 * exp (-a * s ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul (2 / (exp 1 * a))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := gauss_sq_pt (s := s) ha
  simpa [neg_mul] using this

lemma gauss_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, s ^ 2 * exp (-a * s ^ 2) ≤ 2 / (exp 1 * a) * √(π / (a / 2)) := by
  rw [← integral_gaussian (a / 2), ← integral_const_mul]
  exact integral_mono (gauss_sq_integrable ha)
    ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _)
    fun s => by have := gauss_sq_pt (s := s) ha; simpa [neg_mul] using this

set_option maxHeartbeats 4000000 in
/-- `lem:window`. -/
theorem window_lemma {Qe χ : ℝ → ℝ} {d h b A A₃ ℓ CQ : ℝ} (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    (hA : 0 ≤ A) (hA₃ : 0 ≤ A₃) (hℓ : 0 < ℓ) (hCQ0 : 0 ≤ CQ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1) (hχin : ∀ s, |s| ≤ ℓ / 2 → χ s = 1)
    (hχout : ∀ s, ℓ < |s| → χ s = 0) (hwin : exp 1 * √h ≤ ℓ / 2)
    (hpar : ∀ s, |s| ≤ ℓ / 2 → -(1 / 2 * d * A₃ * s ^ 2 + A * A₃ * s ^ 4) / b ≤ Qe s)
    (hQ : ∀ s, |s| ≤ ℓ → |Qe s| + d ≤ CQ)
    (hW1 : Integrable (fun s => χ s * (Qe s - d) / s ^ 2 * exp (-(1 / (4 * h)) * s ^ 2)))
    (hW2 : Integrable (fun s => χ s * (Qe s - d) / s ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * s ^ 2)))
    (hi1 : d - ∫ s, χ s * (Qe s - d) / s ^ 2 * Phi h s ≤ (2 + 1 / 10) * d)
    (hi2 : -(1 / 10) * d ≤ d - ∫ s, χ s * (Qe s - d) / s ^ 2 * Phi (exp 2 * h) s)
    (hsmall : (1 / 2 * d * A₃ * √(π / (1 / (4 * (exp 2 * h))))
        + A * A₃ * (2 / (exp 1 * (1 / (4 * (exp 2 * h)))) * √(π / (1 / (4 * (exp 2 * h)) / 2)))) / b
        + 4 * CQ / ℓ ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (ℓ / 2) ^ 2) * (2 * ℓ)
        ≤ 1 / 10 * d * √(π / h)) :
    ∃ s, √h ≤ |s| ∧ |s| ≤ exp 1 * √h ∧ Qe s < 20 * d := by
  set a := 1 / (4 * (exp 2 * h))
  have ha : 0 < a := by positivity
  set G : ℝ → ℝ := fun s => exp (-a * s ^ 2)
  set E : ℝ → ℝ := fun s => if |s| ≤ ℓ / 2 then (1 / 2 * d * A₃ + A * A₃ * s ^ 2) / b
    else if |s| ≤ ℓ then 4 * CQ / ℓ ^ 2 else 0
  have hE0 : ∀ s, 0 ≤ E s := fun s => by
    simp only [E]; split_ifs <;> positivity
  have hwkG : ∀ s, wk h s ≤ G s := fun s => by
    simp only [wk, G, a]; linarith [exp_pos (-(1 / (4 * h)) * s ^ 2)]
  have hGc : ∀ s, ℓ / 2 < |s| → G s ≤ exp (-a * (ℓ / 2) ^ 2) := fun s hs => by
    simp only [G]
    apply exp_le_exp.2
    have : (ℓ / 2) ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (by positivity) hs.le 2
    nlinarith
  -- the majorants of `E k`
  set F₁ : ℝ → ℝ := fun s => (1 / 2 * d * A₃ + A * A₃ * s ^ 2) / b * G s
  set c₂ := 4 * CQ / ℓ ^ 2 * exp (-a * (ℓ / 2) ^ 2)
  set F₂ : ℝ → ℝ := (Icc (-ℓ) ℓ).indicator fun _ => c₂
  have hEk_pt : ∀ s, E s * wk h s ≤ F₁ s + F₂ s := by
    intro s
    have hwk0 := wk_nonneg hh s
    have hF₁0 : 0 ≤ F₁ s := by simp only [F₁, G]; positivity
    have hF₂0 : 0 ≤ F₂ s := by
      simp only [F₂]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
    simp only [E]
    split_ifs with h1 h2
    · calc (1 / 2 * d * A₃ + A * A₃ * s ^ 2) / b * wk h s ≤ F₁ s :=
            mul_le_mul_of_nonneg_left (hwkG s) (by positivity)
        _ ≤ F₁ s + F₂ s := by linarith
    · have hmem : s ∈ Icc (-ℓ) ℓ := abs_le.1 h2
      have : F₂ s = c₂ := by simp only [F₂]; rw [indicator_of_mem hmem]
      calc 4 * CQ / ℓ ^ 2 * wk h s ≤ 4 * CQ / ℓ ^ 2 * exp (-a * (ℓ / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left ((hwkG s).trans (hGc s (by linarith))) (by positivity)
        _ = F₂ s := this.symm
        _ ≤ F₁ s + F₂ s := by linarith
    · simp only [zero_mul]; linarith
  have hF₁i : Integrable F₁ := by
    have h1 := (integrable_exp_neg_mul_sq ha).const_mul (1 / 2 * d * A₃ / b)
    have h2 := (gauss_sq_integrable ha).const_mul (A * A₃ / b)
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [F₁, G, Pi.add_apply]; ring
  have hF₂i : Integrable F₂ :=
    (continuous_const.integrableOn_Icc (a := -ℓ) (b := ℓ)).integrable_indicator measurableSet_Icc
  have hEm : Measurable E := by
    simp only [E]
    refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) (by fun_prop)
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const)
  have hwkc : Continuous (wk h) := by unfold wk; fun_prop
  have hEint : Integrable (fun s => E s * wk h s) := by
    refine (hF₁i.add hF₂i).mono' ((hEm.mul hwkc.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hE0 s) (wk_nonneg hh s))]
    exact hEk_pt s
  have hEk : ∫ s, E s * wk h s ≤ 1 / 10 * d * √(π / h) := by
    refine (integral_mono hEint (hF₁i.add hF₂i) hEk_pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hF₁i hF₂i]
    have iF₁ : ∫ s, F₁ s = (1 / 2 * d * A₃ * (∫ s, G s) + A * A₃ * (∫ s, s ^ 2 * G s)) / b := by
      have : F₁ = fun s => (1 / 2 * d * A₃ / b) * G s + (A * A₃ / b) * (s ^ 2 * G s) := by
        funext s; simp only [F₁]; ring
      rw [this, integral_add ((integrable_exp_neg_mul_sq ha).const_mul _)
        ((gauss_sq_integrable ha).const_mul _), integral_const_mul, integral_const_mul]
      ring
    have iG : ∫ s, G s = √(π / a) := integral_gaussian a
    have iG2 : ∫ s, s ^ 2 * G s ≤ 2 / (exp 1 * a) * √(π / (a / 2)) := gauss_sq_le ha
    have iF₂ : ∫ s, F₂ s = c₂ * (2 * ℓ) := by
      simp only [F₂]
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [iF₁, iG, iF₂]
    have : (1 / 2 * d * A₃ * √(π / a) + A * A₃ * (∫ s, s ^ 2 * G s)) / b
        ≤ (1 / 2 * d * A₃ * √(π / a) + A * A₃ * (2 / (exp 1 * a) * √(π / (a / 2)))) / b := by
      apply div_le_div_of_nonneg_right _ hb.le
      have := mul_le_mul_of_nonneg_left iG2 (by positivity : 0 ≤ A * A₃)
      linarith
    simp only [c₂] at *
    linarith
  -- `W ≥ -(1 + 1/10) d/s² - E`
  have hWE : ∀ s ≠ 0, -(1 + 1 / 10) * d / s ^ 2 - E s ≤ χ s * (Qe s - d) / s ^ 2 := by
    intro s hs
    have hs2 : 0 < s ^ 2 := by positivity
    simp only [E]
    split_ifs with h1 h2
    · rw [hχin s h1, one_mul]
      have hp := hpar s h1
      rw [neg_div] at hp
      have e : (-(1 + 1 / 10) * d / s ^ 2 - (1 / 2 * d * A₃ + A * A₃ * s ^ 2) / b)
          = (-(1 + 1 / 10) * d - (1 / 2 * d * A₃ * s ^ 2 + A * A₃ * s ^ 4) / b) / s ^ 2 := by
        field_simp
      rw [e, div_le_div_iff_of_pos_right hs2]
      have : 0 ≤ 1 / 10 * d := by positivity
      linarith
    · have hQs := hQ s h2
      have hχs := hχ1 s
      have hχs0 := hχ0 s
      have hlow : -CQ ≤ Qe s - d := by linarith [neg_abs_le (Qe s)]
      have h3 : -CQ / s ^ 2 ≤ χ s * (Qe s - d) / s ^ 2 := by
        apply div_le_div_of_nonneg_right _ hs2.le
        nlinarith
      have h4 : -(4 * CQ / ℓ ^ 2) ≤ -CQ / s ^ 2 := by
        have : (ℓ / 2) ^ 2 < s ^ 2 := by
          rw [← sq_abs s]; exact pow_lt_pow_left₀ (by push Not at h1; exact h1) (by positivity) two_ne_zero
        rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hs2 (by positivity)]
        nlinarith
      have : -(1 + 1 / 10) * d / s ^ 2 ≤ 0 := by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity)
      linarith
    · push Not at h2
      rw [hχout s h2, zero_mul, zero_div]
      have : -(1 + 1 / 10) * d / s ^ 2 ≤ 0 := by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity)
      linarith
  obtain ⟨s, hs1, hs2, hW⟩ := modelwindow hd hh (by norm_num) (by norm_num) hW1 hW2
    (by simpa using hi1) (by simpa using hi2) hE0 hEint (by simpa using hEk) hWE
  refine ⟨s, hs1, hs2, ?_⟩
  have hs0 : 0 < s ^ 2 := by
    have : 0 < |s| := lt_of_lt_of_le (Real.sqrt_pos.2 hh) hs1
    rw [← sq_abs]; exact pow_pos this 2
  rw [hχin s (hs2.trans hwin), one_mul, div_lt_div_iff_of_pos_right hs0] at hW
  linarith

end Untwisting
