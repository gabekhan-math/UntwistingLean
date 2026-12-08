import Mathlib

/-!
# The entropy drop at one record time (`lem:closing`, Steps 1–3 and 5)

The curve at a record time is parametrised by arclength on `[0, L]`; `κ > 0` is its curvature and
`v = τ/κ > 0` the geodesic curvature of its tantrix. The entropy is
`E = ∫ κ log v - ∫ κ log κ` (the tantrix half minus the curvature half).

* `curvature_half` (Step 1): a plateau (`lem:record`) makes `∫ κ log κ` large;
* `tantrix_half` (Step 3): for any threshold `V ≥ 1`,
  `∫ κ log v ≤ K₀ log V + ∫_{v ≥ V} κ log v`, and the last term is what `prop:crossing` bounds;
* `entropy_drop_slice` (Step 5): with the entropy inequality `E ≥ E₀ + 𝒟 - II` of
  `lem:entropy`, these give a lower bound for `II - 𝒟`.

Step 4, the choice `V = m^{1/(336 K₀)}` and the decay of the crossing error, is in
`EntropyDropAsymptotics.lean`.
-/

open MeasureTheory Set Real

namespace Untwisting

/-- `x log x ≥ -1/e` for `x > 0`. -/
lemma mul_log_ge_neg_inv_exp {x : ℝ} (hx : 0 < x) : -exp (-1) ≤ x * log x := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < exp (-1) / x)
  rw [log_div (exp_pos _).ne' hx.ne', log_exp] at h
  have : -1 - log x ≤ exp (-1) / x - 1 := h
  have h2 : -log x ≤ exp (-1) / x := by linarith
  rw [le_div_iff₀ hx] at h2
  linarith

variable {L : ℝ} {κ v : ℝ → ℝ}

/-- Step 1 of `lem:closing`: if `κ ≥ √m/2` on a set `A` of total curvature at least `1/84`
(the plateau of `lem:record`) and `m ≥ 4`, then `∫ κ log κ ≥ (1/84) log(√m/2) - L/e`. -/
theorem curvature_half {m : ℝ} {A : Set ℝ} (hL : 0 ≤ L) (hm : 4 ≤ m)
    (hκ : ∀ x ∈ Icc 0 L, 0 < κ x) (hA : A ⊆ Icc 0 L) (hAm : MeasurableSet A)
    (hplat : ∀ x ∈ A, Real.sqrt m / 2 ≤ κ x) (hAK : 1 / 84 ≤ ∫ x in A, κ x)
    (hint : IntegrableOn (fun x => κ x * log (κ x)) (Icc 0 L))
    (hintκ : IntegrableOn κ (Icc 0 L)) :
    1 / 84 * log (Real.sqrt m / 2) - L * exp (-1) ≤ ∫ x in Icc 0 L, κ x * log (κ x) := by
  have hsq : 1 ≤ Real.sqrt m / 2 := by
    rw [le_div_iff₀ (by norm_num), one_mul, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hlog : 0 ≤ log (Real.sqrt m / 2) := log_nonneg hsq
  -- split `[0, L]` into the plateau and the rest
  have hsplit : Icc 0 L = A ∪ (Icc 0 L \ A) := (union_sdiff_cancel hA).symm
  rw [hsplit, setIntegral_union disjoint_sdiff_right (measurableSet_Icc.diff hAm)
    (hint.mono_set hA) (hint.mono_set sdiff_subset)]
  -- on the plateau, `κ log κ ≥ κ log(√m/2)`
  have h1 : log (Real.sqrt m / 2) * (1 / 84) ≤ ∫ x in A, κ x * log (κ x) := by
    calc log (Real.sqrt m / 2) * (1 / 84) ≤ log (Real.sqrt m / 2) * ∫ x in A, κ x :=
          mul_le_mul_of_nonneg_left hAK hlog
      _ = ∫ x in A, κ x * log (Real.sqrt m / 2) := by
          rw [integral_mul_const]; ring
      _ ≤ ∫ x in A, κ x * log (κ x) := by
          apply setIntegral_mono_on ((hintκ.mono_set hA).mul_const _) (hint.mono_set hA) hAm
          intro x hx
          have hκx := hκ x (hA hx)
          exact mul_le_mul_of_nonneg_left
            (log_le_log (by linarith) (hplat x hx)) hκx.le
  -- off the plateau, `κ log κ ≥ -1/e` on a set of length at most `L`
  have h2 : -(L * exp (-1)) ≤ ∫ x in Icc 0 L \ A, κ x * log (κ x) := by
    have hvol : volume.real (Icc 0 L \ A) ≤ L := by
      calc volume.real (Icc 0 L \ A) ≤ volume.real (Icc 0 L) :=
            measureReal_mono sdiff_subset (by simp)
        _ = L := by simp [hL]
    calc -(L * exp (-1)) ≤ -(volume.real (Icc 0 L \ A) * exp (-1)) := by
          have := exp_pos (-1); nlinarith
      _ = ∫ x in Icc 0 L \ A, -exp (-1) := by
          rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in Icc 0 L \ A, κ x * log (κ x) := by
          apply setIntegral_mono_on
            (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne)
            (hint.mono_set sdiff_subset) (measurableSet_Icc.diff hAm)
          intro x hx
          exact mul_log_ge_neg_inv_exp (hκ x hx.1)
  linarith

/-- Step 3 of `lem:closing`: for `V ≥ 1`, `∫ κ log v ≤ K₀ log V + ∫_{v ≥ V} κ log v`. -/
theorem tantrix_half {K₀ V : ℝ} (hV : 1 ≤ V) (hκ : ∀ x ∈ Icc 0 L, 0 < κ x)
    (hv : ∀ x ∈ Icc 0 L, 0 < v x) (hvm : Measurable v)
    (hK : ∫ x in Icc 0 L, κ x ≤ K₀)
    (hint : IntegrableOn (fun x => κ x * log (v x)) (Icc 0 L))
    (hintκ : IntegrableOn κ (Icc 0 L)) :
    ∫ x in Icc 0 L, κ x * log (v x)
      ≤ K₀ * log V + ∫ x in Icc 0 L ∩ {x | V ≤ v x}, κ x * log (v x) := by
  have hlogV : 0 ≤ log V := log_nonneg hV
  have hmeas : MeasurableSet {x | V ≤ v x} := measurableSet_le measurable_const hvm
  set S := Icc 0 L ∩ {x | V ≤ v x}
  set T := Icc 0 L \ {x | V ≤ v x}
  have hsplit : Icc 0 L = T ∪ S := by
    ext x; by_cases h : V ≤ v x <;> simp [T, S]
  have hTm : MeasurableSet T := measurableSet_Icc.diff hmeas
  have hSm : MeasurableSet S := measurableSet_Icc.inter hmeas
  rw [hsplit, setIntegral_union (by
      rw [Set.disjoint_left]; intro x hxT hxS; exact hxT.2 hxS.2) hSm
    (hint.mono_set (by simp [T, sdiff_subset])) (hint.mono_set inter_subset_left)]
  -- below the threshold, `κ log v ≤ κ log V`
  have hT : ∫ x in T, κ x * log (v x) ≤ K₀ * log V := by
    calc ∫ x in T, κ x * log (v x) ≤ ∫ x in T, κ x * log V := by
          apply setIntegral_mono_on (hint.mono_set sdiff_subset)
            ((hintκ.mono_set sdiff_subset).mul_const _) hTm
          intro x hx
          have hvx : v x < V := not_le.mp hx.2
          exact mul_le_mul_of_nonneg_left (log_le_log (hv x hx.1) hvx.le) (hκ x hx.1).le
      _ = (∫ x in T, κ x) * log V := integral_mul_const _ _
      _ ≤ (∫ x in Icc 0 L, κ x) * log V := by
          apply mul_le_mul_of_nonneg_right _ hlogV
          apply setIntegral_mono_set hintκ
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using (hκ x hx).le
          · exact Filter.Eventually.of_forall (fun x (hx : x ∈ T) => hx.1)
      _ ≤ K₀ * log V := mul_le_mul_of_nonneg_right hK hlogV
  linarith

/-- Step 5 of `lem:closing` at one record time. With `E = ∫ κ log v - ∫ κ log κ`, the entropy
inequality `E ≥ E₀ + 𝒟 - II` (`lem:entropy`), the plateau, the bound `∫ κ ≤ K₀`, and
`∫_{v ≥ V} κ log v ≤ X` (`prop:crossing`), we get
`II - 𝒟 ≥ (1/84) log(√m/2) - L/e - K₀ log V - X + E₀`. -/
theorem entropy_drop_slice {m K₀ V X E₀ II D : ℝ} {A : Set ℝ} (hL : 0 ≤ L) (hm : 4 ≤ m)
    (hV : 1 ≤ V) (hκ : ∀ x ∈ Icc 0 L, 0 < κ x) (hv : ∀ x ∈ Icc 0 L, 0 < v x)
    (hvm : Measurable v) (hA : A ⊆ Icc 0 L) (hAm : MeasurableSet A)
    (hplat : ∀ x ∈ A, Real.sqrt m / 2 ≤ κ x) (hAK : 1 / 84 ≤ ∫ x in A, κ x)
    (hK : ∫ x in Icc 0 L, κ x ≤ K₀)
    (hintv : IntegrableOn (fun x => κ x * log (v x)) (Icc 0 L))
    (hintk : IntegrableOn (fun x => κ x * log (κ x)) (Icc 0 L))
    (hintκ : IntegrableOn κ (Icc 0 L))
    (hcross : ∫ x in Icc 0 L ∩ {x | V ≤ v x}, κ x * log (v x) ≤ X)
    (hent : E₀ + D - II ≤ (∫ x in Icc 0 L, κ x * log (v x)) - ∫ x in Icc 0 L, κ x * log (κ x)) :
    1 / 84 * log (Real.sqrt m / 2) - L * exp (-1) - K₀ * log V - X + E₀ ≤ II - D := by
  have h1 := curvature_half hL hm hκ hA hAm hplat hAK hintk hintκ
  have h2 := tantrix_half hV hκ hv hvm hK hintv hintκ
  linarith

end Untwisting
