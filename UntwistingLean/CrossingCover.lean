import Mathlib
import UntwistingLean.PeriodicSum
import UntwistingLean.CrossingPacking

/-!
# Step 2 of `prop:crossing` on the closed curve: the covering bound with circular distance

At a fixed time, in a `1`-periodic material coordinate with arclength `S` (`S' = ν > 0`,
`S(x + n) = S(x) + n L`): if `A` lies in one period, `0 ≤ κ ≤ 2k` on `A`, and every subset of `A`
whose points are `Δ` apart along the curve (circular distance) has at most `N` points, then
`∫_A κ ν dx ≤ 4 k Δ N`. A maximal separated set covers `A` by arcs of radius `Δ`, and each arc,
seen inside one period, has `ν`-measure at most `2Δ` (`periodic_hull_le`).
-/

open MeasureTheory Set intervalIntegral Real
open scoped ENNReal

namespace Untwisting

/-- An arc of radius `Δ` has arclength `2Δ`. -/
lemma lintegral_arc {S ν : ℝ → ℝ} {L Δ p : ℝ} (hS : ∀ x, HasDerivAt S (ν x) x)
    (hν : ∀ x, 0 < ν x) (hcν : Continuous ν) (hL : 0 < L)
    (hSper : ∀ x (n : ℤ), S (x + n) = S x + n * L) (hΔ : 0 < Δ) :
    ∫⁻ x in {x | |S x - S p| < Δ}, ENNReal.ofReal (ν x) = ENNReal.ofReal (2 * Δ) := by
  have hcS : Continuous S := continuous_iff_continuousAt.mpr fun x => (hS x).continuousAt
  have hmono : StrictMono S := strictMono_of_deriv_pos (fun x => by rw [(hS x).deriv]; exact hν x)
  obtain ⟨a, ha⟩ := exists_S_eq (S := fun x _ => S x) (L := fun _ => L) (r := 0) hcS hL
    (fun x n => hSper x n) (S p - Δ)
  obtain ⟨b, hb⟩ := exists_S_eq (S := fun x _ => S x) (L := fun _ => L) (r := 0) hcS hL
    (fun x n => hSper x n) (S p + Δ)
  have hab : a ≤ b := hmono.le_iff_le.mp (by rw [ha, hb]; linarith)
  have hset : {x | |S x - S p| < Δ} = Ioo a b := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hmono.lt_iff_lt.mp (by rw [ha]; linarith), hmono.lt_iff_lt.mp (by rw [hb]; linarith)⟩
    · rintro ⟨h1, h2⟩
      have h3 := hmono h1
      have h4 := hmono h2
      rw [ha] at h3; rw [hb] at h4
      constructor <;> linarith
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal (hcν.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ => (hν x).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_eq_sub_of_hasDerivAt (fun x _ => hS x) (hcν.intervalIntegrable _ _), ha, hb]
  ring_nf

theorem circular_cover {S κ ν : ℝ → ℝ} {L Δ k Nr x₀ : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hAD : A ⊆ Ioc x₀ (x₀ + 1)) (hS : ∀ x, HasDerivAt S (ν x) x) (hν : ∀ x, 0 < ν x)
    (hcν : Continuous ν) (hcκ : Continuous κ) (hνper : ∀ x (n : ℤ), ν (x + n) = ν x)
    (hSper : ∀ x (n : ℤ), S (x + n) = S x + n * L) (hL : 0 < L) (hΔ : 0 < Δ) (hk : 0 ≤ k)
    (hκ0 : ∀ x ∈ A, 0 ≤ κ x) (hκk : ∀ x ∈ A, κ x ≤ 2 * k)
    (hpack : ∀ F : Finset ℝ, ↑F ⊆ A →
      (∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → ∀ m : ℤ, Δ ≤ |S p - S p' + m * L|) → (F.card : ℝ) ≤ Nr) :
    ∫ x in A, κ x * ν x ≤ 4 * k * Δ * Nr := by
  -- a maximal separated subset of `A`
  set Sep : Finset ℝ → Prop := fun F => ↑F ⊆ A ∧
    ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → ∀ m : ℤ, Δ ≤ |S p - S p' + m * L|
  set Cards := {n : ℕ | ∃ F, Sep F ∧ F.card = n}
  have h0 : 0 ∈ Cards := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove Cards := by
    refine ⟨⌊Nr⌋₊, fun n ⟨F, hF, hn⟩ => ?_⟩
    rw [← hn]; exact Nat.le_floor (hpack F hF.1 hF.2)
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  -- every point of `A` is within `Δ` of `F`, in the circular sense
  have hnear : ∀ x ∈ A, ∃ p ∈ F, ∃ n : ℤ, |S x + n * L - S p| < Δ := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact ⟨x, hxF, 0, by simp [hΔ]⟩
    by_contra hno
    push Not at hno
    have hsep' : Sep (insert x F) := by
      refine ⟨by rw [Finset.coe_insert]; exact insert_subset hx hF.1, ?_⟩
      intro p hp p' hp' hne m
      rw [Finset.mem_insert] at hp hp'
      rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
      · exact absurd rfl hne
      · have := hno p' hp' m
        rwa [show S p + m * L - S p' = S p - S p' + m * L by ring] at this
      · have := hno p hp (-m)
        rw [show S p' + ((-m : ℤ) : ℝ) * L - S p = -(S p - S p' + m * L) by push_cast; ring,
          abs_neg] at this
        exact this
      · exact hF.2 p hp p' hp' hne m
    have hmem : (insert x F).card ∈ Cards := ⟨_, hsep', rfl⟩
    have := le_csSup hbdd hmem
    rw [Finset.card_insert_of_notMem hxF, ← hcard] at this
    omega
  -- the covering in `ℝ≥0∞`
  set I : ℝ → Set ℝ := fun p => {y | |S y - S p| < Δ}
  have hIm : ∀ p, MeasurableSet (I p) := fun p =>
    measurableSet_lt (((continuous_iff_continuousAt.mpr fun x => (hS x).continuousAt).sub
      continuous_const).abs).measurable measurable_const
  have hcover : A ⊆ ⋃ p : F, Ioc x₀ (x₀ + 1) ∩ {y : ℝ | ∃ n : ℤ, y + (n : ℝ) ∈ I p} := by
    intro x hx
    obtain ⟨p, hp, n, hn⟩ := hnear x hx
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, hAD hx, n, ?_⟩
    simp only [I, mem_ofPred_eq, hSper]; exact hn
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (2 * k) * ENNReal.ofReal (ν x)
  have hgper : ∀ x (n : ℤ), g (x + n) = g x := fun x n => by simp only [g, hνper]
  have hlin : ∫⁻ x in A, ENNReal.ofReal (κ x * ν x) ≤ F.card * (ENNReal.ofReal (2 * k) *
      ENNReal.ofReal (2 * Δ)) := by
    calc ∫⁻ x in A, ENNReal.ofReal (κ x * ν x) ≤ ∫⁻ x in A, g x := by
          apply setLIntegral_mono (measurable_const.mul hcν.measurable.ennreal_ofReal)
          intro x hx
          show ENNReal.ofReal (κ x * ν x) ≤ ENNReal.ofReal (2 * k) * ENNReal.ofReal (ν x)
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hκk x hx) (hν x).le)
      _ ≤ ∫⁻ x in ⋃ p : F, Ioc x₀ (x₀ + 1) ∩ {y : ℝ | ∃ n : ℤ, y + (n : ℝ) ∈ I p}, g x :=
          lintegral_mono_set hcover
      _ ≤ ∑' p : F, ∫⁻ x in Ioc x₀ (x₀ + 1) ∩ {y : ℝ | ∃ n : ℤ, y + (n : ℝ) ∈ I p}, g x :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' p : F, ∫⁻ x in I p, g x :=
          tsum_le_tsum fun p => periodic_hull_le (I p) (hIm p) hgper
      _ = ∑' _ : F, ENNReal.ofReal (2 * k) * ENNReal.ofReal (2 * Δ) := by
          refine tsum_congr fun p => ?_
          simp only [g]
          rw [lintegral_const_mul _ hcν.measurable.ennreal_ofReal]
          rw [lintegral_arc hS hν hcν hL hSper hΔ]
      _ = F.card * (ENNReal.ofReal (2 * k) * ENNReal.ofReal (2 * Δ)) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  -- back to `ℝ`
  have hint : IntegrableOn (fun x => κ x * ν x) A :=
    ((hcκ.mul hcν).integrableOn_Icc (a := x₀) (b := x₀ + 1)).mono_set (hAD.trans Ioc_subset_Icc_self)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hA fun x hx =>
    mul_nonneg (hκ0 x hx) (hν x).le) hint.aestronglyMeasurable]
  have hfin : (F.card : ℝ≥0∞) * (ENNReal.ofReal (2 * k) * ENNReal.ofReal (2 * Δ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)
  calc (∫⁻ x in A, ENNReal.ofReal (κ x * ν x)).toReal
      ≤ ((F.card : ℝ≥0∞) * (ENNReal.ofReal (2 * k) * ENNReal.ofReal (2 * Δ))).toReal :=
        ENNReal.toReal_mono hfin hlin
    _ = F.card * (2 * k * (2 * Δ)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast]
    _ ≤ Nr * (2 * k * (2 * Δ)) := mul_le_mul_of_nonneg_right (hpack F hF.1 hF.2) (by positivity)
    _ = 4 * k * Δ * Nr := by ring

variable {S St ν κ κs κss τ Qf : ℝ → ℝ → ℝ} {L : ℝ → ℝ}

/-- Step 6 of `prop:crossing`: one curvature scale. If `k ≤ κ ≤ 2k` and `κτ ≥ k² V` on `A` (one
period, time `t`), and `Λ₀ = k √(V/84)` satisfies the hypotheses of `crossing_packing`, then
`∫_A κ ds ≤ C₁/√V` with `C₁ = 16136 √84 (A_* + 4) K₀`, `A_* = √(8064 K₀)`. -/
theorem crossing_scale {A : Set ℝ} {t k V K₀ x₀ : ℝ} (hk : 0 < k) (hV : 0 < V)
    (hA : MeasurableSet A) (hAD : A ⊆ Ioc x₀ (x₀ + 1))
    (hAk : ∀ x ∈ A, k ≤ κ x t ∧ κ x t ≤ 2 * k) (hAQ : ∀ x ∈ A, k ^ 2 * V ≤ Qf x t)
    (ht : (k * √(V / 84))⁻¹ ^ 2 ≤ t) (hK₀ : 1 / 4032 ≤ K₀)
    (hcS : Continuous (Function.uncurry S)) (hcSt : Continuous (Function.uncurry St))
    (hcν : Continuous (Function.uncurry ν)) (hcκ : Continuous (Function.uncurry κ))
    (hcκs : Continuous (Function.uncurry κs)) (hcκss : Continuous (Function.uncurry κss))
    (hcτ : Continuous (Function.uncurry τ))
    (hν : ∀ x r, 0 < ν x r) (hκ : ∀ x r, 0 < κ x r)
    (hper : ∀ x r (n : ℤ), κ (x + n) r = κ x r ∧ ν (x + n) r = ν x r ∧ τ (x + n) r = τ x r)
    (hSper : ∀ x r (n : ℤ), S (x + n) r = S x r + n * L r)
    (hxS : ∀ x r, HasDerivAt (fun x => S x r) (ν x r) x)
    (htS : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => S x r) (St x r) r)
    (hxκ : ∀ x r, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x)
    (hxκs : ∀ x r, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x)
    (hF12 : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => κ x r * ν x r)
      ((κss x r - κ x r * τ x r ^ 2) * ν x r) r)
    (hF3 : ∀ r t', r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|)
    (hF4 : ∀ q x r, (S x r - S q r) * (St x r - St q r) ≤ 0)
    (harc : ∀ y t' L, 0 < L → 1 / 8 * L⁻¹ ^ 2 ≤ t' → t' ≤ t →
      (∀ r ∈ Icc (t' - 1 / 8 * L⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < L⁻¹ → κ x r ≤ L) →
      |κs y t'| ≤ 42 * L ^ 2 ∧ Qf y t' ≤ 42 * L ^ 2)
    (hL : ∀ r ∈ Icc (t - (k * √(V / 84))⁻¹ ^ 2) t,
      2 * (√(8064 * K₀) * (k * √(V / 84))⁻¹) < L r)
    (hKK₀ : ∀ r ∈ Icc (t - (k * √(V / 84))⁻¹ ^ 2) t, ∫ x in x₀..x₀ + 1, κ x r * ν x r ≤ K₀)
    (hF2 : ∫ r in (t - (k * √(V / 84))⁻¹ ^ 2)..t, ∫ x in x₀..x₀ + 1, κ x r * τ x r ^ 2 * ν x r
      = (∫ x in x₀..x₀ + 1, κ x (t - (k * √(V / 84))⁻¹ ^ 2) * ν x (t - (k * √(V / 84))⁻¹ ^ 2))
        - ∫ x in x₀..x₀ + 1, κ x t * ν x t) :
    ∫ x in A, κ x t * ν x t ≤ 16136 * √84 * (√(8064 * K₀) + 4) * K₀ / √V := by
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, Λ₀ = k * √(V / 84) := ⟨_, rfl⟩
  rw [← hΛ₀] at ht hL hKK₀ hF2
  have hΛpos : 0 < Λ₀ := by rw [hΛ₀]; positivity
  have hΛsq : 84 * Λ₀ ^ 2 = k ^ 2 * V := by
    rw [hΛ₀, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hK₀pos : 0 < K₀ := by linarith
  have hLt : 0 < L t := by
    have := hL t ⟨by linarith [sq_nonneg Λ₀⁻¹], le_rfl⟩
    have : 0 < √(8064 * K₀) * Λ₀⁻¹ := by positivity
    linarith
  have hcov := circular_cover (S := (S · t)) (κ := (κ · t)) (ν := (ν · t)) (L := L t)
    (Δ := 2 * (√(8064 * K₀) * Λ₀⁻¹ + 4 * Λ₀⁻¹)) (k := k) (Nr := 2017 * K₀) (x₀ := x₀) hA hAD
    (hxS · t) (hν · t) (hcν.comp (continuous_id.prodMk continuous_const))
    (hcκ.comp (continuous_id.prodMk continuous_const)) (fun x n => (hper x t n).2.1)
    (fun x n => hSper x t n) hLt (by positivity) hk.le
    (fun x _ => (hκ x t).le) (fun x hx => (hAk x hx).2)
    (fun F hF hsep => crossing_packing F hΛpos ht hK₀ hcS hcSt hcν hcκ hcκs hcκss hcτ hν hκ hper
      hSper hxS htS hxκ hxκs hF12 hF3 hF4 harc hL hKK₀ hF2
      (fun p hp => by rw [hΛsq]; exact hAQ p (hF hp)) hsep)
  refine hcov.trans (le_of_eq ?_)
  -- `4 k Δ₀ = 8 √84 (A_* + 4)/√V`
  have hsV : √(V / 84) = √V / √84 := Real.sqrt_div' V (by norm_num : (0 : ℝ) ≤ 84)
  have h84 : 0 < √84 := by positivity
  have hVs : 0 < √V := Real.sqrt_pos.mpr hV
  rw [hΛ₀, hsV]
  field_simp
  ring

end Untwisting
