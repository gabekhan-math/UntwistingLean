import Mathlib
import UntwistingLean.CrossingBand
import UntwistingLean.Constants

/-!
# `prop:crossing`: a strongly curved tantrix carries little total curvature

Step 7 of the paper: sum the band bound `crossing_band` over the bands
`B_j = {2^j V ≤ v < 2^{j+1} V}`. At a fixed time only finitely many bands are non-empty (`v` is
bounded on one period). With `X = 1 + log⁺(M t V) + L₀/√t` and `V ≥ 1`:
`∫_{v ≥ V} κ log v ds ≤ 68 (C₁ + C₂) (1 + log V) X / √V`.
-/

open MeasureTheory Set intervalIntegral Real

namespace Untwisting

/-- `Σ_{j<J} (j+1)² r^j ≤ (1+r)/(1-r)³` for `0 ≤ r < 1`. -/
lemma sum_sq_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ 2 * r ^ j ≤ (1 + r) / (1 - r) ^ 3 := by
  -- closed form: `(1-r)³ Σ = 1 + r - r^J ((J+1)² - (2J²+2J-1) r + J² r²)`
  have key : ∀ J : ℕ, (1 - r) ^ 3 * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ 2 * r ^ j
      = 1 + r - r ^ J * (((J : ℝ) + 1) ^ 2 - (2 * (J : ℝ) ^ 2 + 2 * J - 1) * r + (J : ℝ) ^ 2 * r ^ 2) := by
    intro J
    induction J with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hpos : 0 < (1 - r) ^ 3 := by have : 0 < 1 - r := by linarith
                                    positivity
  rw [le_div_iff₀ hpos, mul_comm, key]
  have hq : 0 ≤ ((J : ℝ) + 1) ^ 2 - (2 * (J : ℝ) ^ 2 + 2 * J - 1) * r + (J : ℝ) ^ 2 * r ^ 2 := by
    have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
    nlinarith [sq_nonneg ((J : ℝ) * r - (J + 1)), sq_nonneg (1 - r), mul_nonneg hJ hr0,
      mul_nonneg (mul_nonneg hJ hJ) (sub_nonneg.mpr hr1.le)]
  nlinarith [pow_nonneg hr0 J, mul_nonneg (pow_nonneg hr0 J) hq]

/-- `½ log₂⁺(M t 2^j V/84) ≤ j + log⁺(M t V)`. -/
lemma half_logb_le {y : ℝ} (hy : 0 < y) (j : ℕ) :
    max (Real.logb 2 (y * 2 ^ j / 84)) 0 / 2 ≤ j + max (Real.log y) 0 := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : Real.logb 2 (y * 2 ^ j / 84) = Real.log y / Real.log 2 + j - Real.logb 2 84 := by
    rw [Real.logb, Real.log_div (by positivity) (by norm_num), Real.log_mul hy.ne' (by positivity),
      Real.log_pow, Real.logb]
    field_simp
  have h84 : 0 ≤ Real.logb 2 84 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [e]
  rcases le_or_gt 0 (Real.log y) with hl | hl
  · rw [max_eq_left hl]
    have : Real.log y / Real.log 2 ≤ 2 * Real.log y := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have := max_le (a := Real.log y / Real.log 2 + j - Real.logb 2 84) (b := 0) (c := 2 * Real.log y + j)
      (by linarith) (by linarith)
    linarith
  · rw [max_eq_right hl.le]
    have : Real.log y / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hl.le (by linarith)
    have := max_le (a := Real.log y / Real.log 2 + j - Real.logb 2 84) (b := 0) (c := (j : ℝ))
      (by linarith) hj
    linarith

set_option maxHeartbeats 1000000 in
/-- `prop:crossing`. -/
theorem crossing (Φ : CurveFlow) {x₀ t V M L₀ K₀ : ℝ} (ht0 : 0 < t) (htT : t ≤ Φ.T) (hV : 1 ≤ V)
    (hK₀ : 1 / 4032 ≤ K₀) (hM : ∀ x, Φ.κ x t ^ 2 ≤ M) (hL₀ : Φ.L t ≤ L₀)
    (hLmono : ∀ r ≤ t, Φ.L t ≤ Φ.L r) (hKK₀ : ∀ r ∈ Icc 0 t, Φ.K x₀ r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r = Φ.K x₀ r₁ - Φ.K x₀ r₂) :
    ∫ x in {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ Φ.τ x t / Φ.κ x t},
        Φ.κ x t * Real.log (Φ.τ x t / Φ.κ x t) * Φ.ν x t
      ≤ 68 * (C₁ K₀ + C₂ K₀) * (1 + Real.log V)
          * (1 + max (Real.log (M * t * V)) 0 + L₀ / √t) / √V := by
  have hV0 : 0 < V := by linarith
  have hsV : 0 < √V := Real.sqrt_pos.mpr hV0
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hMpos : 0 < M := lt_of_lt_of_le (pow_pos (Φ.hκ x₀ t) 2) (hM x₀)
  have hLt : 0 < Φ.L t := by
    have := Φ.integral_ν x₀ t
    rw [← this]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Φ.hcν.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x _ => Φ.hν x t) (by linarith)
  have hL0 : 0 ≤ L₀ / √t := div_nonneg (hLt.le.trans hL₀) (Real.sqrt_nonneg _)
  have hK₀pos : 0 < K₀ := by linarith
  have hC₁ : 0 ≤ C₁ K₀ := by rw [C₁]; positivity
  have hC₂ : 0 ≤ C₂ K₀ := by rw [C₂]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + max (Real.log (M * t * V)) 0 + L₀ / √t := ⟨_, rfl⟩
  have hX1 : 1 + max (Real.log (M * t * V)) 0 ≤ X := by rw [hX]; linarith
  have hX2 : 1 + L₀ / √t ≤ X := by rw [hX]; linarith [le_max_right (Real.log (M * t * V)) 0]
  have hX0 : 0 ≤ X := by linarith
  set v : ℝ → ℝ := fun x => Φ.τ x t / Φ.κ x t
  have ec : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (f · t) :=
    fun hf => hf.comp (continuous_id.prodMk continuous_const)
  have hcv : Continuous v := (ec Φ.hcτ).div (ec Φ.hcκ) (fun x => (Φ.hκ x t).ne')
  set g : ℝ → ℝ := fun x => Φ.κ x t * Φ.ν x t
  have hcg : Continuous g := (ec Φ.hcκ).mul (ec Φ.hcν)
  have hg0 : ∀ x, 0 ≤ g x := fun x => (mul_pos (Φ.hκ x t) (Φ.hν x t)).le
  -- finitely many bands
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x₀) (b := x₀ + 1)).exists_bound_of_continuousOn
    hcv.continuousOn
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (B / V) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hV0] at hJ
  set Sv := {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ Φ.τ x t / Φ.κ x t}
  have hSvm : MeasurableSet Sv :=
    measurableSet_Ioc.inter (measurableSet_le measurable_const hcv.measurable)
  have hBjm : ∀ j : ℕ, MeasurableSet (band Φ x₀ t (2 ^ j * V)) := fun j =>
    measurableSet_Ioc.inter ((measurableSet_le measurable_const hcv.measurable).inter
      (measurableSet_lt hcv.measurable measurable_const))
  have hBjD : ∀ j : ℕ, band Φ x₀ t (2 ^ j * V) ⊆ Icc x₀ (x₀ + 1) := fun j x hx =>
    Ioc_subset_Icc_self hx.1
  set c : ℕ → ℝ := fun j => ((j : ℝ) + 1) * (1 + Real.log V)
  have hc0 : ∀ j, 0 ≤ c j := fun j => by simp only [c]; positivity
  -- pointwise bound
  have hpt : ∀ x, Sv.indicator (fun x => Φ.κ x t * Real.log (v x) * Φ.ν x t) x
      ≤ ∑ j ∈ Finset.range J, c j * (band Φ x₀ t (2 ^ j * V)).indicator g x := by
    intro x
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, c j * (band Φ x₀ t (2 ^ j * V)).indicator g x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc0 j) (indicator_nonneg (fun x _ => hg0 x) x)
    by_cases hx : x ∈ Sv
    · rw [indicator_of_mem hx]
      have hvB : v x < 2 ^ J * V := lt_of_le_of_lt
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x (Ioc_subset_Icc_self hx.1))) hJ
      have hex : ∃ j, v x < 2 ^ (j + 1) * V := ⟨J, by
        calc v x < 2 ^ J * V := hvB
          _ ≤ 2 ^ (J + 1) * V := by gcongr <;> norm_num⟩
      set j := Nat.find hex
      have hj1 : v x < 2 ^ (j + 1) * V := Nat.find_spec hex
      have hj2 : 2 ^ j * V ≤ v x := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · rw [h0, pow_zero, one_mul]; exact hx.2
        · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
          push Not at h
          have e : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
          rw [e] at h
          exact h
      have hjJ : j < J := by
        by_contra hjJ
        push Not at hjJ
        have : 2 ^ J * V ≤ 2 ^ j * V := by gcongr; norm_num
        linarith
      have hxj : x ∈ band Φ x₀ t (2 ^ j * V) := ⟨hx.1, hj2, by rw [pow_succ] at hj1; linarith⟩
      -- `log v ≤ (j+1)(1 + log V)` on the band
      have hlog : Real.log (v x) ≤ c j := by
        have hv0 : 0 < v x := lt_of_lt_of_le hV0 hx.2
        have h1 : Real.log (v x) ≤ Real.log (2 ^ (j + 1) * V) := Real.log_le_log hv0 hj1.le
        rw [Real.log_mul (by positivity) hV0.ne', Real.log_pow] at h1
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
        simp only [c]; push_cast at h1
        nlinarith
      have := Finset.single_le_sum (f := fun j => c j * (band Φ x₀ t (2 ^ j * V)).indicator g x)
        (fun j _ => mul_nonneg (hc0 j) (indicator_nonneg (fun x _ => hg0 x) x))
        (Finset.mem_range.mpr hjJ)
      simp only [indicator_of_mem hxj] at this
      have hgx := hg0 x
      calc Φ.κ x t * Real.log (v x) * Φ.ν x t = Real.log (v x) * g x := by simp only [g]; ring
        _ ≤ c j * g x := mul_le_mul_of_nonneg_right hlog hgx
        _ ≤ _ := this
    · rw [indicator_of_notMem hx]; exact hsum0
  have hint : ∀ j, Integrable ((band Φ x₀ t (2 ^ j * V)).indicator g) := fun j =>
    (hcg.integrableOn_Icc.mono_set (hBjD j)).integrable_indicator (hBjm j)
  have hstep : ∫ x in Sv, Φ.κ x t * Real.log (v x) * Φ.ν x t
      ≤ ∑ j ∈ Finset.range J, c j * ∫ x in band Φ x₀ t (2 ^ j * V), g x := by
    rw [← MeasureTheory.integral_indicator hSvm]
    simp_rw [← MeasureTheory.integral_indicator (hBjm _), ← MeasureTheory.integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hint j).const_mul (c j)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      (integrable_finsetSum _ fun j _ => (hint j).const_mul (c j))
      (Filter.Eventually.of_forall hpt)
    by_cases hx : x ∈ Sv
    · rw [indicator_of_mem hx]
      have hv1 : 1 ≤ v x := hV.trans hx.2
      exact mul_nonneg (mul_nonneg (Φ.hκ x t).le (Real.log_nonneg hv1)) (Φ.hν x t).le
    · rw [indicator_of_notMem hx]; rfl
  -- each band
  set r := (√2)⁻¹
  have hband : ∀ j : ℕ, c j * ∫ x in band Φ x₀ t (2 ^ j * V), g x
      ≤ (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V * (((j : ℝ) + 1) ^ 2 * r ^ j) := by
    intro j
    have hb := crossing_band Φ (V := 2 ^ j * V) (M := M) (L₀ := L₀) ht0 htT (by positivity) hK₀ hM hL₀
      hLmono hKK₀ hF2
    have hsq : √(2 ^ j * V) = √2 ^ j * √V := by
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      rw [show (2 : ℝ) ^ j = (√2 ^ j) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
      exact Real.sqrt_sq (by positivity)
    have hlg := half_logb_le (y := M * t * V) (by positivity) j
    rw [show M * t * (2 ^ j * V) / 84 = M * t * V * 2 ^ j / 84 by ring] at hb
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    -- the numerator is at most `(C₁ + C₂)(j+1) X`
    have hnum : C₁ K₀ * (1 + max (Real.logb 2 (M * t * V * 2 ^ j / 84)) 0 / 2)
        + C₂ K₀ * (1 + L₀ / √t) ≤ (C₁ K₀ + C₂ K₀) * (((j : ℝ) + 1) * X) := by
      have h1 : 1 + max (Real.logb 2 (M * t * V * 2 ^ j / 84)) 0 / 2 ≤ ((j : ℝ) + 1) * X := by
        have hl := le_max_right (Real.log (M * t * V)) 0
        have := mul_nonneg hj0 (sub_nonneg.mpr hX1)
        have := mul_nonneg hj0 hl
        nlinarith
      have h2 : 1 + L₀ / √t ≤ ((j : ℝ) + 1) * X := by
        have := mul_nonneg hj0 hX0
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hC₁, mul_le_mul_of_nonneg_left h2 hC₂]
    have hr : r ^ j * √2 ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have hsj : 0 < √2 ^ j := by positivity
    calc c j * ∫ x in band Φ x₀ t (2 ^ j * V), g x
        ≤ c j * ((C₁ K₀ * (1 + max (Real.logb 2 (M * t * V * 2 ^ j / 84)) 0 / 2)
            + C₂ K₀ * (1 + L₀ / √t)) / √(2 ^ j * V)) := mul_le_mul_of_nonneg_left hb (hc0 j)
      _ ≤ c j * ((C₁ K₀ + C₂ K₀) * (((j : ℝ) + 1) * X) / (√2 ^ j * √V)) := by
          rw [hsq]; gcongr
      _ = (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V * (((j : ℝ) + 1) ^ 2 * r ^ j) := by
          rw [show r ^ j = (√2 ^ j)⁻¹ from inv_pow _ _]
          simp only [c]
          field_simp
  -- summing
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsum := sum_sq_geom_le hr0 hr1 J
  have h68 := crossing_sum_const
  have hpre : 0 ≤ (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V := by positivity
  calc ∫ x in Sv, Φ.κ x t * Real.log (Φ.τ x t / Φ.κ x t) * Φ.ν x t
      ≤ ∑ j ∈ Finset.range J, c j * ∫ x in band Φ x₀ t (2 ^ j * V), g x := hstep
    _ ≤ ∑ j ∈ Finset.range J,
          (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V * (((j : ℝ) + 1) ^ 2 * r ^ j) :=
        Finset.sum_le_sum fun j _ => hband j
    _ = (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V
          * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ 2 * r ^ j := by rw [Finset.mul_sum]
    _ ≤ (C₁ K₀ + C₂ K₀) * (1 + Real.log V) * X / √V * 68 :=
        mul_le_mul_of_nonneg_left (hsum.trans h68.le) hpre
    _ = _ := by rw [hX]; ring

end Untwisting
