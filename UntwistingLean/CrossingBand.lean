import Mathlib
import UntwistingLean.CrossingCover

/-!
# Step 1 of `prop:crossing`: one band `{V ≤ v < 2V}`, split by curvature

`CurveFlow` bundles the closed-curve model used in Steps 2–6: a `1`-periodic material coordinate,
arclength `S` with `S(x + n) = S(x) + n L`, the evolution facts (F1)–(F4) and `prop:arc`.

`crossing_band` is the band bound `eq:band` of the paper:
`∫_{V ≤ v < 2V} κ ds ≤ (C₁ (1 + ½ log₂⁺(M t V/84)) + C₂ (1 + L₀/√t))/√V`,
with `C₁ = 16136 √84 (A_* + 4) K₀`, `C₂ = √84 (1 + 2(A_* + 8))`, `A_* = √(8064 K₀)`.
-/

open MeasureTheory Set intervalIntegral Real
open scoped ENNReal

namespace Untwisting

/-- The closed-curve flow model of `prop:crossing`, up to the time `T`. Time derivatives are only
required on `(0, T)`, and `prop:arc` only at times `≤ T`. The pointwise-in-time fields are stated for
all times: a flow on `[0, T]` satisfies them after freezing time outside `[0, T]`
(`r ↦ f(x, min (max r 0) T)`), which keeps continuity, positivity, periodicity, spatial derivatives,
(F3) and (F4). -/
structure CurveFlow where
  T : ℝ
  S : ℝ → ℝ → ℝ
  St : ℝ → ℝ → ℝ
  ν : ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ
  κs : ℝ → ℝ → ℝ
  κss : ℝ → ℝ → ℝ
  τ : ℝ → ℝ → ℝ
  L : ℝ → ℝ
  hcS : Continuous (Function.uncurry S)
  hcSt : Continuous (Function.uncurry St)
  hcν : Continuous (Function.uncurry ν)
  hcκ : Continuous (Function.uncurry κ)
  hcκs : Continuous (Function.uncurry κs)
  hcκss : Continuous (Function.uncurry κss)
  hcτ : Continuous (Function.uncurry τ)
  hν : ∀ x r, 0 < ν x r
  hκ : ∀ x r, 0 < κ x r
  hper : ∀ x r (n : ℤ), κ (x + n) r = κ x r ∧ ν (x + n) r = ν x r ∧ τ (x + n) r = τ x r
  hSper : ∀ x r (n : ℤ), S (x + n) r = S x r + n * L r
  hxS : ∀ x r, HasDerivAt (fun x => S x r) (ν x r) x
  htS : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => S x r) (St x r) r
  hxκ : ∀ x r, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x
  hxκs : ∀ x r, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x
  hF12 : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => κ x r * ν x r)
    ((κss x r - κ x r * τ x r ^ 2) * ν x r) r
  hF3 : ∀ r t', r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|
  hF4 : ∀ q x r, (S x r - S q r) * (St x r - St q r) ≤ 0
  harc : ∀ y t' Lm, 0 < Lm → 1 / 8 * Lm⁻¹ ^ 2 ≤ t' → t' ≤ T →
    (∀ r ∈ Icc (t' - 1 / 8 * Lm⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < Lm⁻¹ → κ x r ≤ Lm) →
    |κs y t'| ≤ 42 * Lm ^ 2 ∧ κ y t' * τ y t' ≤ 42 * Lm ^ 2

namespace CurveFlow

variable (Φ : CurveFlow)

/-- Total curvature `K(r)` over one period. -/
noncomputable def K (x₀ r : ℝ) : ℝ := ∫ x in x₀..x₀ + 1, Φ.κ x r * Φ.ν x r

/-- Length of the curve: `∫ ν` over one period is `L`. -/
lemma integral_ν (x₀ r : ℝ) : ∫ x in x₀..x₀ + 1, Φ.ν x r = Φ.L r := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => Φ.hxS x r)
    ((Φ.hcν.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
  have := Φ.hSper x₀ r 1
  push_cast at this
  rw [this]; ring

end CurveFlow

/-- The number of dyadic scales `k_i = 2^i k_*` with `k_i ≤ √M` is at most `1 + log₂⁺(√M/k_*)`. -/
lemma dyadic_count {z : ℝ} (hz : 0 < z) :
    z < 2 ^ (⌊Real.logb 2 z⌋₊ + 1) ∧ ((⌊Real.logb 2 z⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + max (Real.logb 2 z) 0 := by
  constructor
  · rcases le_or_gt 0 (Real.logb 2 z) with h | h
    · have h1 := Nat.lt_floor_add_one (Real.logb 2 z)
      calc z = 2 ^ Real.logb 2 z := (Real.rpow_logb (by norm_num) (by norm_num) hz).symm
        _ < 2 ^ ((⌊Real.logb 2 z⌋₊ + 1 : ℕ) : ℝ) := by
            apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num); push_cast; exact h1
        _ = 2 ^ (⌊Real.logb 2 z⌋₊ + 1) := Real.rpow_natCast _ _
    · have hz1 : z < 1 := by
        rwa [Real.logb_neg_iff (by norm_num) hz] at h
      calc z < 1 := hz1
        _ ≤ 2 ^ (⌊Real.logb 2 z⌋₊ + 1) := one_le_pow₀ (by norm_num)
  · push_cast
    rcases le_or_gt 0 (Real.logb 2 z) with h | h
    · rw [max_eq_left h]; linarith [Nat.floor_le h]
    · rw [Nat.floor_eq_zero.mpr (by linarith), max_eq_right h.le]; simp

/-- The constants of the band bound. -/
noncomputable def C₁ (K₀ : ℝ) : ℝ := 16136 * √84 * (√(8064 * K₀) + 4) * K₀
noncomputable def C₂ (K₀ : ℝ) : ℝ := √84 * (1 + 2 * (√(8064 * K₀) + 8))

/-- The band `{V ≤ v < 2V}` in one period, `v = τ/κ`. -/
def band (Φ : CurveFlow) (x₀ t V : ℝ) : Set ℝ :=
  {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ Φ.τ x t / Φ.κ x t ∧ Φ.τ x t / Φ.κ x t < 2 * V}

set_option maxHeartbeats 1000000 in
/-- Steps 1–6 of `prop:crossing`: the band bound `eq:band`. -/
theorem crossing_band (Φ : CurveFlow) {x₀ t V M L₀ K₀ : ℝ} (ht0 : 0 < t) (htT : t ≤ Φ.T) (hV : 0 < V)
    (hK₀ : 1 / 4032 ≤ K₀) (hM : ∀ x, Φ.κ x t ^ 2 ≤ M) (hL₀ : Φ.L t ≤ L₀)
    (hLmono : ∀ r ≤ t, Φ.L t ≤ Φ.L r) (hKK₀ : ∀ r ∈ Icc 0 t, Φ.K x₀ r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r = Φ.K x₀ r₁ - Φ.K x₀ r₂) :
    ∫ x in band Φ x₀ t V, Φ.κ x t * Φ.ν x t
      ≤ (C₁ K₀ * (1 + max (Real.logb 2 (M * t * V / 84)) 0 / 2) + C₂ K₀ * (1 + L₀ / √t)) / √V := by
  obtain ⟨A, hA⟩ : ∃ A, A = √(8064 * K₀) := ⟨_, rfl⟩
  have hK₀pos : 0 < K₀ := by linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have hLt : 0 < Φ.L t := by
    have := Φ.integral_ν x₀ t
    rw [← this]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Φ.hcν.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x _ => Φ.hν x t) (by linarith)
  have hsV : 0 < √V := Real.sqrt_pos.mpr hV
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  have h84 : 0 < √84 := by positivity
  -- the smallest curvature scale
  obtain ⟨kst, hkst⟩ : ∃ k, k = max (√(84 / (t * V))) (2 * √84 * (A + 8) / (Φ.L t * √V)) :=
    ⟨_, rfl⟩
  have hk1 : √(84 / (t * V)) ≤ kst := hkst ▸ le_max_left _ _
  have hk2 : 2 * √84 * (A + 8) / (Φ.L t * √V) ≤ kst := hkst ▸ le_max_right _ _
  have hkpos : 0 < kst := lt_of_lt_of_le (by positivity) hk1
  have hk1' : √84 / (√t * √V) ≤ kst := by
    rw [show √84 / (√t * √V) = √(84 / (t * V)) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul ht0.le]]; exact hk1
  -- the curvature is at most `√M`
  have hMpos : 0 < M := lt_of_lt_of_le (pow_pos (Φ.hκ x₀ t) 2) (hM x₀)
  have hκM : ∀ x, Φ.κ x t ≤ √M := fun x =>
    Real.le_sqrt_of_sq_le (hM x) |>.trans le_rfl
  obtain ⟨hzI, hIcount⟩ := dyadic_count (z := √M / kst) (by positivity)
  set I := ⌊Real.logb 2 (√M / kst)⌋₊ + 1
  -- the pieces
  have ec : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (f · t) :=
    fun hf => hf.comp (continuous_id.prodMk continuous_const)
  set g : ℝ → ℝ := fun x => Φ.κ x t * Φ.ν x t
  have hcg : Continuous g := (ec Φ.hcκ).mul (ec Φ.hcν)
  have hg0 : ∀ x, 0 ≤ g x := fun x => (mul_pos (Φ.hκ x t) (Φ.hν x t)).le
  have hcv : Continuous fun x => Φ.τ x t / Φ.κ x t :=
    (ec Φ.hcτ).div (ec Φ.hcκ) (fun x => (Φ.hκ x t).ne')
  have hBm : MeasurableSet (band Φ x₀ t V) :=
    measurableSet_Ioc.inter ((measurableSet_le measurable_const hcv.measurable).inter
      (measurableSet_lt hcv.measurable measurable_const))
  set B0 := band Φ x₀ t V ∩ {x | Φ.κ x t < kst}
  set Si : ℕ → Set ℝ := fun i => band Φ x₀ t V ∩ {x | 2 ^ i * kst ≤ Φ.κ x t ∧ Φ.κ x t ≤ 2 * (2 ^ i * kst)}
  have hB0m : MeasurableSet B0 := hBm.inter (measurableSet_lt (ec Φ.hcκ).measurable measurable_const)
  have hSim : ∀ i, MeasurableSet (Si i) := fun i => hBm.inter
    ((measurableSet_le measurable_const (ec Φ.hcκ).measurable).inter
      (measurableSet_le (ec Φ.hcκ).measurable measurable_const))
  have hBD : band Φ x₀ t V ⊆ Icc x₀ (x₀ + 1) := fun x hx => Ioc_subset_Icc_self hx.1
  have hint : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ band Φ x₀ t V → Integrable (E.indicator g) :=
    fun hE hEB => (hcg.integrableOn_Icc.mono_set (hEB.trans hBD)).integrable_indicator hE
  -- pointwise: the band is covered by `B0` and the `S_i`, `i < I`
  have hpt : ∀ x, (band Φ x₀ t V).indicator g x
      ≤ B0.indicator g x + ∑ i ∈ Finset.range I, (Si i).indicator g x := by
    intro x
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range I, (Si i).indicator g x :=
      Finset.sum_nonneg fun i _ => indicator_nonneg (fun x _ => hg0 x) x
    by_cases hx : x ∈ band Φ x₀ t V
    · rw [indicator_of_mem hx]
      by_cases hsmall : Φ.κ x t < kst
      · rw [indicator_of_mem (show x ∈ B0 from ⟨hx, hsmall⟩)]; linarith
      · push Not at hsmall
        have hex : ∃ i, Φ.κ x t < 2 ^ (i + 1) * kst := ⟨I - 1, by
          have : I - 1 + 1 = I := Nat.sub_add_cancel (Nat.succ_pos _)
          rw [this]
          calc Φ.κ x t ≤ √M := hκM x
            _ < 2 ^ I * kst := by rw [div_lt_iff₀ hkpos] at hzI; exact hzI⟩
        set i := Nat.find hex
        have hi1 : Φ.κ x t < 2 ^ (i + 1) * kst := Nat.find_spec hex
        have hi2 : 2 ^ i * kst ≤ Φ.κ x t := by
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · rw [h0, pow_zero, one_mul]; exact hsmall
          · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
            push Not at h
            have e : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
            rw [e] at h
            exact h
        have hiI : i < I := by
          have : i ≤ I - 1 := Nat.find_min' hex (by
            have : I - 1 + 1 = I := Nat.sub_add_cancel (Nat.succ_pos _)
            rw [this]
            calc Φ.κ x t ≤ √M := hκM x
              _ < 2 ^ I * kst := by rw [div_lt_iff₀ hkpos] at hzI; exact hzI)
          omega
        have hxi : x ∈ Si i := ⟨hx, hi2, by rw [pow_succ] at hi1; linarith⟩
        have := Finset.single_le_sum (f := fun i => (Si i).indicator g x)
          (fun j _ => indicator_nonneg (fun x _ => hg0 x) x) (Finset.mem_range.mpr hiI)
        simp only [indicator_of_mem hxi] at this
        linarith [indicator_nonneg (fun x _ => hg0 x) x (s := B0)]
    · rw [indicator_of_notMem hx]
      linarith [indicator_nonneg (fun x _ => hg0 x) x (s := B0)]
  have hsplit : ∫ x in band Φ x₀ t V, g x ≤ (∫ x in B0, g x) + ∑ i ∈ Finset.range I, ∫ x in Si i, g x := by
    rw [← MeasureTheory.integral_indicator hBm, ← MeasureTheory.integral_indicator hB0m]
    simp_rw [← MeasureTheory.integral_indicator (hSim _)]
    rw [← integral_finsetSum _ fun i _ => hint (hSim i) inter_subset_left,
      ← integral_add (hint hB0m inter_subset_left)
        (integrable_finsetSum _ fun i _ => hint (hSim i) inter_subset_left)]
    exact integral_mono (hint hBm subset_rfl) ((hint hB0m inter_subset_left).add
      (integrable_finsetSum _ fun i _ => hint (hSim i) inter_subset_left)) hpt
  -- small curvature: `∫_{B0} κ ν ≤ k_* L(t)`
  have hsmall : ∫ x in B0, g x ≤ kst * Φ.L t := by
    have hνint : IntegrableOn (Φ.ν · t) (Ioc x₀ (x₀ + 1)) :=
      (ec Φ.hcν).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc ∫ x in B0, g x ≤ ∫ x in B0, kst * Φ.ν x t := by
          refine setIntegral_mono_on (hcg.integrableOn_Icc.mono_set (inter_subset_left.trans hBD))
            (((ec Φ.hcν).const_mul kst).integrableOn_Icc.mono_set (inter_subset_left.trans hBD))
            hB0m fun x hx => ?_
          exact mul_le_mul_of_nonneg_right hx.2.le (Φ.hν x t).le
      _ = kst * ∫ x in B0, Φ.ν x t := integral_const_mul _ _
      _ ≤ kst * ∫ x in Ioc x₀ (x₀ + 1), Φ.ν x t := by
          refine mul_le_mul_of_nonneg_left ?_ hkpos.le
          exact setIntegral_mono_set hνint
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ => (Φ.hν x t).le)
            (Filter.Eventually.of_forall fun x (hx : x ∈ B0) => (hx.1.1 : x ∈ Ioc x₀ (x₀ + 1)))
      _ = kst * Φ.L t := by
          rw [← intervalIntegral.integral_of_le (by linarith), Φ.integral_ν]
  have hsmall' : kst * Φ.L t ≤ C₂ K₀ * (1 + L₀ / √t) / √V := by
    have h1 : kst ≤ √84 / (√t * √V) + 2 * √84 * (A + 8) / (Φ.L t * √V) := by
      rw [hkst]
      have e : √(84 / (t * V)) = √84 / (√t * √V) := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul ht0.le]
      rw [e]; exact max_le (by linarith [show 0 ≤ 2 * √84 * (A + 8) / (Φ.L t * √V) by positivity])
        (by linarith [show 0 ≤ √84 / (√t * √V) by positivity])
    have h2 : kst * Φ.L t ≤ (√84 * L₀ / √t + 2 * √84 * (A + 8)) / √V := by
      calc kst * Φ.L t ≤ (√84 / (√t * √V) + 2 * √84 * (A + 8) / (Φ.L t * √V)) * Φ.L t :=
            mul_le_mul_of_nonneg_right h1 hLt.le
        _ = (√84 * Φ.L t / √t + 2 * √84 * (A + 8)) / √V := by field_simp
        _ ≤ (√84 * L₀ / √t + 2 * √84 * (A + 8)) / √V := by gcongr
    refine h2.trans ?_
    rw [C₂, ← hA]
    gcongr
    have hL0 : 0 ≤ L₀ / √t := div_nonneg (hLt.le.trans hL₀) hst.le
    have : √84 * L₀ / √t = √84 * (L₀ / √t) := by ring
    rw [this]
    nlinarith [mul_nonneg h84.le hL0, mul_nonneg (mul_nonneg h84.le hA0.le) hL0]
  -- each dyadic piece: `crossing_scale`
  have hpiece : ∀ i, ∫ x in Si i, g x ≤ C₁ K₀ / √V := by
    intro i
    set k := 2 ^ i * kst
    have hk : 0 < k := by positivity
    have hkk : kst ≤ k := le_mul_of_one_le_left hkpos.le (one_le_pow₀ (by norm_num))
    have hΛ : (k * √(V / 84)) = k * √V / √84 := by
      rw [Real.sqrt_div' _ (by norm_num)]; ring
    have hΛpos : 0 < k * √(V / 84) := by positivity
    -- `Λ⁻² ≤ t`
    have hkt : 84 ≤ k ^ 2 * t * V := by
      have h1 : √84 ≤ k * (√t * √V) := (div_le_iff₀ (by positivity)).mp (hk1'.trans hkk)
      have h2 := pow_le_pow_left₀ h84.le h1 2
      calc (84 : ℝ) = √84 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ (k * (√t * √V)) ^ 2 := h2
        _ = k ^ 2 * √t ^ 2 * √V ^ 2 := by ring
        _ = k ^ 2 * t * V := by rw [Real.sq_sqrt ht0.le, Real.sq_sqrt hV.le]
    have hΛt : (k * √(V / 84))⁻¹ ^ 2 ≤ t := by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (k ^ 2 * (V / 84))⁻¹ = 84 / (k ^ 2 * V) by field_simp, div_le_iff₀ (by positivity)]
      linarith
    -- `2R < L(r)` on the window of times
    have hRL : 2 * (√(8064 * K₀) * (k * √(V / 84))⁻¹) < Φ.L t := by
      rw [← hA, hΛ]
      have : 2 * √84 * (A + 8) / (Φ.L t * √V) ≤ k := hk2.trans hkk
      rw [div_le_iff₀ (by positivity)] at this
      rw [inv_div, show 2 * (A * (√84 / (k * √V))) = 2 * A * √84 / (k * √V) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hA0 h84]
    have hwin : ∀ r ∈ Icc (t - (k * √(V / 84))⁻¹ ^ 2) t, r ∈ Icc 0 t := fun r hr =>
      ⟨by linarith [hr.1], hr.2⟩
    have := crossing_scale (S := Φ.S) (St := Φ.St) (ν := Φ.ν) (κ := Φ.κ) (κs := Φ.κs)
      (κss := Φ.κss) (τ := Φ.τ) (Qf := fun x r => Φ.κ x r * Φ.τ x r) (L := Φ.L)
      (A := Si i) (t := t) (k := k) (V := V) (K₀ := K₀) (x₀ := x₀) hk hV (hSim i)
      (fun x hx => hx.1.1) (fun x hx => hx.2)
      (fun x hx => by
        have hκx : 0 < Φ.κ x t := Φ.hκ x t
        have hv := hx.1.2.1
        have hkx := hx.2.1
        have e : Φ.κ x t * Φ.τ x t = Φ.κ x t ^ 2 * (Φ.τ x t / Φ.κ x t) := by field_simp
        show k ^ 2 * V ≤ Φ.κ x t * Φ.τ x t
        rw [e]
        exact mul_le_mul (pow_le_pow_left₀ hk.le hkx 2) hv hV.le (by positivity))
      hΛt hK₀ Φ.hcS Φ.hcSt Φ.hcν Φ.hcκ Φ.hcκs Φ.hcκss Φ.hcτ Φ.hν Φ.hκ Φ.hper Φ.hSper Φ.hxS
      (fun x r hr => Φ.htS x r ⟨hr.1, hr.2.trans_le htT⟩) Φ.hxκ Φ.hxκs
      (fun x r hr => Φ.hF12 x r ⟨hr.1, hr.2.trans_le htT⟩) Φ.hF3 Φ.hF4
      (fun y t' Lm h1 h2 h3 => Φ.harc y t' Lm h1 h2 (h3.trans htT))
      (fun r hr => lt_of_lt_of_le hRL (hLmono r hr.2))
      (fun r hr => hKK₀ r (hwin r hr))
      (hF2 _ _ (hwin _ ⟨le_rfl, by linarith [sq_nonneg (k * √(V / 84))⁻¹]⟩).1
        (by linarith [sq_nonneg (k * √(V / 84))⁻¹]) le_rfl)
    rw [C₁]
    exact this
  -- adding up
  have hcount : (I : ℝ) ≤ 1 + max (Real.logb 2 (M * t * V / 84)) 0 / 2 := by
    refine hIcount.trans ?_
    have hz : √M / kst ≤ √(M * t * V / 84) := by
      rw [div_le_iff₀ hkpos]
      calc √M = √(M * t * V / 84) * (√84 / (√t * √V)) := by
            rw [show M * t * V / 84 = M * (t * V) / 84 by ring, Real.sqrt_div' _ (by norm_num),
              Real.sqrt_mul hMpos.le, Real.sqrt_mul ht0.le]
            field_simp
        _ ≤ √(M * t * V / 84) * kst := by gcongr
    have hlog : Real.logb 2 (√M / kst) ≤ Real.logb 2 (M * t * V / 84) / 2 := by
      calc Real.logb 2 (√M / kst) ≤ Real.logb 2 (√(M * t * V / 84)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hz
        _ = Real.logb 2 (M * t * V / 84) / 2 := by
            rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]; ring
    have : max (Real.logb 2 (√M / kst)) 0 ≤ max (Real.logb 2 (M * t * V / 84)) 0 / 2 := by
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2), zero_div]
      exact max_le_max hlog le_rfl
    linarith
  calc ∫ x in band Φ x₀ t V, Φ.κ x t * Φ.ν x t
      ≤ (∫ x in B0, g x) + ∑ i ∈ Finset.range I, ∫ x in Si i, g x := hsplit
    _ ≤ C₂ K₀ * (1 + L₀ / √t) / √V + ∑ i ∈ Finset.range I, C₁ K₀ / √V :=
        add_le_add (hsmall.trans hsmall') (Finset.sum_le_sum fun i _ => hpiece i)
    _ = C₂ K₀ * (1 + L₀ / √t) / √V + I * (C₁ K₀ / √V) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ C₂ K₀ * (1 + L₀ / √t) / √V
          + (1 + max (Real.logb 2 (M * t * V / 84)) 0 / 2) * (C₁ K₀ / √V) := by
        gcongr
        rw [C₁]; positivity
    _ = _ := by ring

end Untwisting
