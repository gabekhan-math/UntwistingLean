import Mathlib

/-!
# Integrals over windows on a closed curve

The closed curve is modelled in a material coordinate `x ∈ ℝ` in which everything is `1`-periodic;
one period is `D = (x₀, x₀ + 1]`. For a periodic `f ≥ 0`:

* `setLIntegral_periodic`: `∫_A f = Σ_n ∫_{(A - n) ∩ D} f`;
* `sum_windows_le`: if the translates `W_i - n` (`i ∈ F`, `n ∈ ℤ`) are pairwise disjoint, then
  `Σ_i ∫_{W_i} f ≤ ∫_D f` (disjoint windows carry at most the total);
* `periodic_hull_le`: `∫_{D ∩ (I + ℤ)} f ≤ ∫_I f` (a point's neighbourhood, seen in one period).
-/

open MeasureTheory Set
open scoped ENNReal

namespace Untwisting

variable {f : ℝ → ℝ≥0∞} {x₀ : ℝ}

/-- The pieces `A ∩ (D + n)` partition `A`. -/
lemma existsUnique_shift (x x₀ : ℝ) : ∃! n : ℤ, x - n ∈ Ioc x₀ (x₀ + 1) := by
  refine ⟨⌈x - x₀⌉ - 1, ?_, ?_⟩
  · have h1 := Int.le_ceil (x - x₀)
    have h2 := Int.ceil_lt_add_one (x - x₀)
    push_cast
    constructor <;> linarith
  · intro n hn
    have h1 : x - x₀ - 1 ≤ n := by linarith [hn.2]
    have h2 : (n : ℝ) < x - x₀ := by linarith [hn.1]
    have : ⌈x - x₀⌉ = n + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    omega

theorem setLIntegral_periodic (hf : ∀ x (n : ℤ), f (x + n) = f x) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ∫⁻ x in A, f x = ∑' n : ℤ, ∫⁻ y in {y : ℝ | y + (n : ℝ) ∈ A} ∩ Ioc x₀ (x₀ + 1), f y := by
  -- split `A` along the translates of `D`
  have hcover : A = ⋃ n : ℤ, A ∩ {x : ℝ | x - (n : ℝ) ∈ Ioc x₀ (x₀ + 1)} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx => ⟨_, hx, (existsUnique_shift x x₀).exists.choose_spec⟩,
      fun ⟨_, hx, _⟩ => hx⟩
  have hmeas : ∀ n : ℤ, MeasurableSet (A ∩ {x : ℝ | x - (n : ℝ) ∈ Ioc x₀ (x₀ + 1)}) := fun n =>
    hA.inter (measurableSet_Ioc.preimage (measurable_id.sub_const _))
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => A ∩ {x : ℝ | x - (n : ℝ) ∈ Ioc x₀ (x₀ + 1)}) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hnm ((existsUnique_shift x x₀).unique hx.2 hx'.2)
  conv_lhs => rw [hcover]
  rw [lintegral_iUnion hmeas hdisj]
  refine tsum_congr fun n => ?_
  -- translate each piece back to `D`
  have hBn : MeasurableSet ({y : ℝ | y + (n : ℝ) ∈ A} ∩ Ioc x₀ (x₀ + 1)) :=
    (hA.preimage (measurable_id.add_const _)).inter measurableSet_Ioc
  rw [← lintegral_indicator (hmeas n), ← lintegral_add_right_eq_self _ (n : ℝ),
    ← lintegral_indicator hBn]
  congr 1
  funext y
  simp only [indicator, hf]
  congr 1
  apply propext
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩

/-- Disjoint windows carry at most the total over one period. -/
theorem sum_windows_le {ι : Type*} (F : Finset ι) (W : ι → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (hf : ∀ x (n : ℤ), f (x + n) = f x)
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, ∀ n m : ℤ, (i, n) ≠ (j, m) →
      Disjoint {y : ℝ | y + (n : ℝ) ∈ W i} {y : ℝ | y + (m : ℝ) ∈ W j}) :
    ∑ i ∈ F, ∫⁻ x in W i, f x ≤ ∫⁻ x in Ioc x₀ (x₀ + 1), f x := by
  set B : F × ℤ → Set ℝ := fun p => {y : ℝ | y + (p.2 : ℝ) ∈ W p.1} ∩ Ioc x₀ (x₀ + 1)
  have hB : ∀ p, MeasurableSet (B p) := fun p =>
    ((hW _).preimage (measurable_id.add_const _)).inter measurableSet_Ioc
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro p q hpq
    have hne : ((p.1 : ι), p.2) ≠ ((q.1 : ι), q.2) := by
      intro h
      apply hpq
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    exact (hdisj p.1 p.1.2 q.1 q.1.2 p.2 q.2 hne).mono inter_subset_left inter_subset_left
  calc ∑ i ∈ F, ∫⁻ x in W i, f x
      = ∑' i : F, ∑' n : ℤ, ∫⁻ y in B (i, n), f y := by
        rw [← Finset.tsum_subtype F (fun i => ∫⁻ x in W i, f x)]
        exact tsum_congr fun i => setLIntegral_periodic hf (W i) (hW i)
    _ = ∑' p : F × ℤ, ∫⁻ y in B p, f y := (tsum_prod (f := fun i n => ∫⁻ y in B (i, n), f y)).symm
    _ = ∫⁻ y in ⋃ p, B p, f y := (lintegral_iUnion hB hBd _).symm
    _ ≤ ∫⁻ x in Ioc x₀ (x₀ + 1), f x :=
        lintegral_mono_set (iUnion_subset fun _ => inter_subset_right)

/-- The part of one period that lies in some translate of `I` carries at most `∫_I f`. -/
theorem periodic_hull_le (I : Set ℝ) (hI : MeasurableSet I) (hf : ∀ x (n : ℤ), f (x + n) = f x) :
    ∫⁻ y in Ioc x₀ (x₀ + 1) ∩ {y : ℝ | ∃ n : ℤ, y + (n : ℝ) ∈ I}, f y ≤ ∫⁻ x in I, f x := by
  rw [setLIntegral_periodic (x₀ := x₀) hf I hI]
  have : Ioc x₀ (x₀ + 1) ∩ {y : ℝ | ∃ n : ℤ, y + (n : ℝ) ∈ I}
      = ⋃ n : ℤ, {y : ℝ | y + (n : ℝ) ∈ I} ∩ Ioc x₀ (x₀ + 1) := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]; tauto
  rw [this]
  exact lintegral_iUnion_le _ _

end Untwisting
