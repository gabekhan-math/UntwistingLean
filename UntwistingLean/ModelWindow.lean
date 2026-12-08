import Mathlib
import UntwistingLean.WindowKernel
import UntwistingLean.KernelBound

/-!
# No large rise (`lem:modelwindow`)

Let `d, h > 0`, `0 ≤ δ ≤ 1/10`, `Φ_{h'}(s) = √(h'/π) e^{-s²/4h'}` and `g̃(h') = d - ∫ W Φ_{h'}`.
Suppose
(i)  `-δd ≤ g̃(h') ≤ (2+δ)d` for `h' = h` and `h' = e²h`;
(ii) `W ≥ -(1+δ)d/s² - E` (for `s ≠ 0`), where `E ≥ 0` and `∫ E k ≤ δ d √(π/h)`.
Then `W(s) < 19d/s²` at some `s` with `√h ≤ |s| ≤ e√h`.

Here `k(s) = e^{-s²/4e²h} - e^{-s²/4h}` is the window kernel. Polynomial growth of `W` is replaced
by the integrability that the proof uses.

The proof is the paper's, with one change: the positive and negative parts of `W` are not
separated. Instead `W k` is bounded below pointwise by
`φ = 20d (k/s²) 1_window - (1+δ)d k/s² - E k`.
-/

open MeasureTheory Real Set

namespace Untwisting

/-- `Φ_h(s) = √(h/π) e^{-s²/4h}`. -/
noncomputable def Phi (h s : ℝ) : ℝ := √(h / π) * exp (-(1 / (4 * h)) * s ^ 2)

/-- `∫_p^q s⁻² ds = 1/p - 1/q` on an interval avoiding `0`. -/
lemma integral_inv_sq_Icc {p q : ℝ} (hpq : p ≤ q) (h0 : ∀ s ∈ Icc p q, s ≠ 0) :
    ∫ s in Icc p q, 1 / s ^ 2 = 1 / p - 1 / q := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  have hd : ∀ s ∈ uIcc p q, HasDerivAt (fun s : ℝ => -s⁻¹) (1 / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hpq] at hs
    have := (hasDerivAt_inv (h0 s hs)).fun_neg
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [one_div]; ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun s hs => pow_ne_zero 2 (h0 s hs))

/-- The window kernel `k(s) = e^{-s²/4e²h} - e^{-s²/4h}`. -/
noncomputable def wk (h s : ℝ) : ℝ :=
  exp (-(1 / (4 * (exp 2 * h))) * s ^ 2) - exp (-(1 / (4 * h)) * s ^ 2)

/-- The window `√h ≤ |s| ≤ e√h`. -/
def window (h : ℝ) : Set ℝ := {s | √h ≤ |s| ∧ |s| ≤ exp 1 * √h}

lemma window_measurable (h : ℝ) : MeasurableSet (window h) := by
  unfold window
  exact (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

section kernel

variable {h : ℝ} (hh : 0 < h)
include hh

lemma exp_two_eq : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num

lemma wk_exps : 1 / (4 * (exp 2 * h)) ≤ 1 / (4 * h) ∧ 0 < 1 / (4 * (exp 2 * h)) := by
  obtain ⟨he1, _⟩ := exp_two_bounds
  exact ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith), by positivity⟩

lemma wk_nonneg (s : ℝ) : 0 ≤ wk h s := by
  unfold wk
  have := (wk_exps hh).1
  have : -(1 / (4 * h)) * s ^ 2 ≤ -(1 / (4 * (exp 2 * h))) * s ^ 2 := by nlinarith [sq_nonneg s]
  linarith [exp_le_exp.mpr this]

lemma wk_div_integrable : Integrable (fun s => wk h s / s ^ 2) := by
  obtain ⟨hab, ha⟩ := wk_exps hh
  set a := 1 / (4 * (exp 2 * h))
  set b := 1 / (4 * h)
  refine ((integrable_exp_neg_mul_sq ha).const_mul (b - a)).mono' ?_
    (Filter.Eventually.of_forall fun s => ?_)
  · exact ((by unfold wk; fun_prop : Continuous (wk h)).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (wk_nonneg hh s) (sq_nonneg s))]
    rcases eq_or_ne s 0 with rfl | hs
    · rw [show (0 : ℝ) ^ 2 = 0 by norm_num, div_zero]
      exact mul_nonneg (by linarith) (exp_pos _).le
    · rw [div_le_iff₀ (by positivity)]
      have hsplit : exp (-b * s ^ 2) = exp (-a * s ^ 2) * exp (-((b - a) * s ^ 2)) := by
        rw [← exp_add]; ring_nf
      show exp (-a * s ^ 2) - exp (-b * s ^ 2) ≤ (b - a) * exp (-a * s ^ 2) * s ^ 2
      rw [hsplit]
      have h1 := add_one_le_exp (-((b - a) * s ^ 2))
      have h2 := exp_pos (-a * s ^ 2)
      have h3 : exp (-a * s ^ 2) * (1 - exp (-((b - a) * s ^ 2)))
          ≤ exp (-a * s ^ 2) * ((b - a) * s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h2.le
      calc exp (-a * s ^ 2) - exp (-a * s ^ 2) * exp (-((b - a) * s ^ 2))
          = exp (-a * s ^ 2) * (1 - exp (-((b - a) * s ^ 2))) := by ring
        _ ≤ exp (-a * s ^ 2) * ((b - a) * s ^ 2) := h3
        _ = (b - a) * exp (-a * s ^ 2) * s ^ 2 := by ring

lemma wk_div_integral : √h * ∫ s, wk h s / s ^ 2 = √π * (1 - 1 / exp 1) := by
  obtain ⟨hab, ha⟩ := wk_exps hh
  have hr : 0 < √h := Real.sqrt_pos.mpr hh
  have he0 : 0 < exp 1 := exp_pos 1
  unfold wk
  rw [integral_kernel_div_sq ha hab]
  have hsqb : √(1 / (4 * h)) = 1 / (2 * √h) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqa : √(1 / (4 * (exp 2 * h))) = 1 / (2 * (exp 1 * √h)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (by positivity), exp_two_eq hh, Real.sqrt_sq he0.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqb, hsqa]
  field_simp

lemma wk_ge (s : ℝ) (h1 : √h ≤ |s|) (h2 : |s| ≤ exp 1 * √h) : 17 / 100 ≤ wk h s := by
  have hr2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hr : 0 < √h := Real.sqrt_pos.mpr hh
  have hu1 : 1 ≤ s ^ 2 / h := by
    rw [le_div_iff₀ hh, one_mul, hs2, ← hr2]; nlinarith
  have hu2 : s ^ 2 / h ≤ exp 2 := by
    rw [div_le_iff₀ hh, hs2, ← hr2, exp_two_eq hh]; nlinarith [abs_nonneg s]
  have := kernel_min hu1 hu2
  unfold wk
  convert this using 3 <;> field_simp

lemma wk_window : 17 / 100 * (2 * (1 / √h - 1 / (exp 1 * √h))) ≤ ∫ s in window h, wk h s / s ^ 2 := by
  set r := √h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have her : r ≤ exp 1 * r := by have := Real.exp_one_gt_d9; nlinarith
  have hwin : window h = Icc (-(exp 1 * r)) (-r) ∪ Icc r (exp 1 * r) := by
    ext s
    simp only [window, mem_setOf_eq, mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_abs'.mp h1 with h | h
      · left; exact ⟨by linarith [(abs_le.mp h2).1], h⟩
      · right; exact ⟨h, (abs_le.mp h2).2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_neg (by linarith)]; constructor <;> linarith
      · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have hint := wk_div_integrable hh
  have side : ∀ p q : ℝ, p ≤ q → (∀ s ∈ Icc p q, r ≤ |s| ∧ |s| ≤ exp 1 * r) →
      (∀ s ∈ Icc p q, s ≠ 0) →
      17 / 100 * (1 / p - 1 / q) ≤ ∫ s in Icc p q, wk h s / s ^ 2 := by
    intro p q hpq hmem h0
    rw [← integral_inv_sq_Icc hpq h0, ← integral_const_mul]
    apply setIntegral_mono_on _ hint.integrableOn measurableSet_Icc
    · intro s hs
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (wk_ge hh s (hmem s hs).1 (hmem s hs).2) (sq_nonneg s)
    · apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
        (fun s hs => pow_ne_zero 2 (h0 s hs)))
  rw [hwin, setIntegral_union (by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]) measurableSet_Icc
    hint.integrableOn hint.integrableOn]
  have hneg := side (-(exp 1 * r)) (-r) (by linarith) (fun s hs => by
      rw [abs_of_neg (by linarith [hs.2])]; constructor <;> linarith [hs.1, hs.2])
    (fun s hs => by linarith [hs.2])
  have hpos := side r (exp 1 * r) her (fun s hs => by
      rw [abs_of_pos (by linarith [hs.1])]; exact ⟨hs.1, hs.2⟩)
    (fun s hs => by linarith [hs.1])
  have e1 : 1 / -(exp 1 * r) - 1 / -r = 1 / r - 1 / (exp 1 * r) := by
    rw [div_neg, div_neg]; ring
  rw [e1] at hneg
  linarith

end kernel

/-- `lem:modelwindow`. Here `(i)` is used in the two directions the proof needs:
`g̃(h) ≤ (2+δ)d` and `g̃(e²h) ≥ -δd`. -/
theorem modelwindow {d h δ : ℝ} {W E : ℝ → ℝ} (hd : 0 < d) (hh : 0 < h) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 10)
    (hW1 : Integrable (fun s => W s * exp (-(1 / (4 * h)) * s ^ 2)))
    (hW2 : Integrable (fun s => W s * exp (-(1 / (4 * (exp 2 * h))) * s ^ 2)))
    (hi1 : d - ∫ s, W s * Phi h s ≤ (2 + δ) * d)
    (hi2 : -δ * d ≤ d - ∫ s, W s * Phi (exp 2 * h) s)
    (hE0 : ∀ s, 0 ≤ E s) (hEint : Integrable (fun s => E s * wk h s))
    (hEk : ∫ s, E s * wk h s ≤ δ * d * √(π / h))
    (hWE : ∀ s ≠ 0, -(1 + δ) * d / s ^ 2 - E s ≤ W s) :
    ∃ s, √h ≤ |s| ∧ |s| ≤ exp 1 * √h ∧ W s < 19 * d / s ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hr : 0 < √h := Real.sqrt_pos.mpr hh
  have hP : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have he0 : 0 < exp 1 := exp_pos 1
  -- the two Gaussian averages of `W`
  have hPhi1 : ∫ s, W s * Phi h s = √h / √π * ∫ s, W s * exp (-(1 / (4 * h)) * s ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext s; simp only [Phi]; rw [Real.sqrt_div hh.le π]; ring
  have hq2 : √(exp 2 * h / π) = exp 1 * (√h / √π) := by
    rw [Real.sqrt_div (by positivity) π, Real.sqrt_mul (by positivity), exp_two_eq hh,
      Real.sqrt_sq he0.le]; ring
  have hPhi2 : ∫ s, W s * Phi (exp 2 * h) s
      = exp 1 * (√h / √π) * ∫ s, W s * exp (-(1 / (4 * (exp 2 * h))) * s ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext s; simp only [Phi]; rw [hq2]; ring
  set A1 := ∫ s, W s * exp (-(1 / (4 * h)) * s ^ 2)
  set A2 := ∫ s, W s * exp (-(1 / (4 * (exp 2 * h))) * s ^ 2)
  rw [hPhi1] at hi1
  rw [hPhi2] at hi2
  have hA1 : -(√h * A1) ≤ (1 + δ) * d * √π := by
    have : √h / √π * A1 * √π = √h * A1 := by field_simp
    nlinarith
  have hA2 : exp 1 * (√h * A2) ≤ (1 + δ) * d * √π := by
    have : exp 1 * (√h / √π) * A2 * √π = exp 1 * (√h * A2) := by field_simp
    nlinarith
  -- `∫ W k = A2 - A1`
  have hWk_int : Integrable (fun s => W s * wk h s) := by
    refine (hW2.sub hW1).congr (Filter.Eventually.of_forall fun s => ?_)
    show _ = W s * (exp (-(1 / (4 * (exp 2 * h))) * s ^ 2) - exp (-(1 / (4 * h)) * s ^ 2))
    simp only [Pi.sub_apply]; ring
  have hWk : ∫ s, W s * wk h s = A2 - A1 := by
    rw [← integral_sub hW2 hW1]; congr 1; ext s; simp only [wk]; ring
  -- the pointwise lower bound `φ ≤ W k`
  have hkdiv := wk_div_integrable hh
  have hwm := window_measurable h
  have hφ : ∀ s, 20 * d * (window h).indicator (fun s => wk h s / s ^ 2) s
      - (1 + δ) * d * (wk h s / s ^ 2) - E s * wk h s ≤ W s * wk h s := by
    intro s
    have hk := wk_nonneg hh s
    have hEk0 : 0 ≤ E s * wk h s := mul_nonneg (hE0 s) hk
    have hks : 0 ≤ wk h s / s ^ 2 := div_nonneg hk (sq_nonneg s)
    by_cases hs : s ∈ window h
    · rw [indicator_of_mem hs]
      have hW := hcon s hs.1 hs.2
      have h19 : 19 * d * (wk h s / s ^ 2) ≤ W s * wk h s := by
        have := mul_le_mul_of_nonneg_right hW hk
        calc 19 * d * (wk h s / s ^ 2) = 19 * d / s ^ 2 * wk h s := by ring
          _ ≤ W s * wk h s := this
      nlinarith [mul_nonneg hδ0 (mul_nonneg hd.le hks)]
    · rw [indicator_of_notMem hs]
      rcases eq_or_ne s 0 with rfl | hs0
      · simp [wk]
      · have := mul_le_mul_of_nonneg_right (hWE s hs0) hk
        have e : (-(1 + δ) * d / s ^ 2 - E s) * wk h s
            = -((1 + δ) * d * (wk h s / s ^ 2)) - E s * wk h s := by ring
        linarith
  have hφ_int : Integrable (fun s => 20 * d * (window h).indicator (fun s => wk h s / s ^ 2) s
      - (1 + δ) * d * (wk h s / s ^ 2) - E s * wk h s) :=
    (((hkdiv.indicator hwm).const_mul (20 * d)).sub (hkdiv.const_mul ((1 + δ) * d))).sub hEint
  have hmono := integral_mono hφ_int hWk_int hφ
  have hφ_eq : ∫ s, (20 * d * (window h).indicator (fun s => wk h s / s ^ 2) s
      - (1 + δ) * d * (wk h s / s ^ 2) - E s * wk h s)
      = 20 * d * (∫ s in window h, wk h s / s ^ 2) - (1 + δ) * d * (∫ s, wk h s / s ^ 2)
        - ∫ s, E s * wk h s := by
    have i1 : Integrable (fun s => 20 * d * (window h).indicator (fun s => wk h s / s ^ 2) s) :=
      (hkdiv.indicator hwm).const_mul (20 * d)
    have i2 : Integrable (fun s => (1 + δ) * d * (wk h s / s ^ 2)) := hkdiv.const_mul ((1 + δ) * d)
    have i12 : Integrable (fun s => 20 * d * (window h).indicator (fun s => wk h s / s ^ 2) s
        - (1 + δ) * d * (wk h s / s ^ 2)) := i1.sub i2
    rw [integral_sub i12 hEint, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, integral_indicator hwm]
  rw [hφ_eq, hWk] at hmono
  set J := ∫ s, wk h s / s ^ 2
  set Jw := ∫ s in window h, wk h s / s ^ 2
  set X := ∫ s, E s * wk h s
  -- multiply through by `√h`
  have hJ : √h * J = √π * (1 - 1 / exp 1) := wk_div_integral hh
  have hJw : 17 / 100 * (2 * (1 - 1 / exp 1)) ≤ √h * Jw := by
    have := mul_le_mul_of_nonneg_left (wk_window hh) hr.le
    calc 17 / 100 * (2 * (1 - 1 / exp 1))
        = √h * (17 / 100 * (2 * (1 / √h - 1 / (exp 1 * √h)))) := by field_simp
      _ ≤ √h * Jw := this
  have hX : √h * X ≤ δ * d * √π := by
    have h1 : X ≤ δ * d * (√π / √h) := by rw [← Real.sqrt_div pi_pos.le h]; exact hEk
    calc √h * X ≤ √h * (δ * d * (√π / √h)) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = δ * d * √π := by field_simp
  have hA2' : √h * A2 ≤ (1 + δ) * d * √π * (1 / exp 1) := by
    rw [mul_one_div, le_div_iff₀ he0]; linarith
  have hm := mul_le_mul_of_nonneg_left hmono hr.le
  have e2 : √h * (20 * d * Jw - (1 + δ) * d * J - X)
      = 20 * d * (√h * Jw) - (1 + δ) * d * (√h * J) - √h * X := by ring
  rw [e2, hJ] at hm
  have hexp : 1 / exp 1 < 0.36788 := by
    rw [div_lt_iff₀ he0]; have := Real.exp_one_gt_d9; linarith
  have hPb : √π < 1.7725 := by
    rw [Real.sqrt_lt' (by norm_num)]; have := Real.pi_lt_d4; linarith
  have h1 : 20 * d * (17 / 100 * (2 * (1 - 1 / exp 1))) ≤ 20 * d * (√h * Jw) :=
    mul_le_mul_of_nonneg_left hJw (by positivity)
  -- `d (6.8 (1 - 1/e) - √π (2 + 3δ)) ≤ 0`, but the bracket is positive
  have key : d * (6.8 * (1 - 1 / exp 1)) ≤ d * (√π * (2 + 3 * δ)) := by
    have : √h * (A2 - A1) ≤ (1 + δ) * d * √π * (1 / exp 1) + (1 + δ) * d * √π := by
      rw [mul_sub]; linarith
    nlinarith
  have hbr : √π * (2 + 3 * δ) < 6.8 * (1 - 1 / exp 1) := by nlinarith
  nlinarith

end Untwisting
