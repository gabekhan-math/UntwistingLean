import Mathlib
import UntwistingLean.DuhamelLocal

/-!
# The cut profile at one time

For `Ỹ = χ Y₀` with `Y₀` known only on `|y| < ℓ'` (`ℓ < ℓ'`), the cut functions are
differentiable on all of `ℝ` with global bounds (`cut_slice`), and a weight `n(s)/s²` whose
numerator is `O(|s|X + Z)` is `O(X/ℓ + Z/ℓ²)` on `|s| ≥ ℓ/2` (`abs_div_sq_le`).
-/

open Set Filter Topology

namespace Untwisting

theorem cut_slice {ℓ ℓ' C₁ C₂ B : ℝ} (hℓ' : ℓ < ℓ') (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB0 : 0 ≤ B)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) (hC₁b : ∀ y, |χ' y| ≤ C₁)
    (hC₂b : ∀ y, |χ'' y| ≤ C₂) (hχout : ∀ y, ℓ < |y| → χ y = 0)
    {Y₀ Y₁ Y₂ : ℝ → ℝ} (h1 : ∀ y, |y| < ℓ' → HasDerivAt Y₀ (Y₁ y) y)
    (h2 : ∀ y, |y| < ℓ' → HasDerivAt Y₁ (Y₂ y) y)
    (hB : ∀ y, |y| < ℓ' → |Y₀ y| ≤ B ∧ |Y₁ y| ≤ B ∧ |Y₂ y| ≤ B) :
    (∀ y, HasDerivAt (fun y => χ y * Y₀ y) (χ' y * Y₀ y + χ y * Y₁ y) y) ∧
    (∀ y, HasDerivAt (fun y => χ' y * Y₀ y + χ y * Y₁ y)
      (χ'' y * Y₀ y + 2 * (χ' y * Y₁ y) + χ y * Y₂ y) y) ∧
    (∀ y, |χ y * Y₀ y| ≤ B ∧ |χ' y * Y₀ y + χ y * Y₁ y| ≤ (C₁ + 1) * B ∧
      |χ'' y * Y₀ y + 2 * (χ' y * Y₁ y) + χ y * Y₂ y| ≤ (C₂ + 2 * C₁ + 1) * B) := by
  have hvan := fun y (hy : ℓ < |y|) => chi_vanish hχ hχ' hχout hy
  have hfar0 : ∀ y, ℓ < |y| → χ y * Y₀ y = 0 ∧ χ' y * Y₀ y + χ y * Y₁ y = 0 ∧
      χ'' y * Y₀ y + 2 * (χ' y * Y₁ y) + χ y * Y₂ y = 0 := by
    intro y hy
    obtain ⟨e1, e2⟩ := hvan y hy
    rw [hχout y hy, e1, e2]; simp
  have hnb : ∀ y, ℓ' ≤ |y| → {z : ℝ | ℓ < |z|} ∈ 𝓝 y := fun y hy =>
    (far_open ℓ).mem_nhds (hℓ'.trans_le hy)
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · by_cases hy : |y| < ℓ'
    · exact (hχ y).mul (h1 y hy)
    · push Not at hy
      rw [(hfar0 y (hℓ'.trans_le hy)).2.1]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hnb y hy) fun z hz => (hfar0 z hz).1)
  · by_cases hy : |y| < ℓ'
    · have := ((hχ' y).mul (h1 y hy)).add ((hχ y).mul (h2 y hy))
      exact this.congr_deriv (by ring)
    · push Not at hy
      rw [(hfar0 y (hℓ'.trans_le hy)).2.2]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hnb y hy) fun z hz => (hfar0 z hz).2.1)
  · by_cases hy : |y| < ℓ'
    · obtain ⟨b1, b2, b3⟩ := hB y hy
      have c0 : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ0 y)]; exact hχ1 y
      have p1 : |χ y * Y₀ y| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Y₀ y)]
      have p2 : |χ' y * Y₀ y| ≤ C₁ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₁b y) b1 (abs_nonneg _) hC₁
      have p3 : |χ y * Y₁ y| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Y₁ y)]
      have p4 : |χ'' y * Y₀ y| ≤ C₂ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₂b y) b1 (abs_nonneg _) hC₂
      have p5 : |χ' y * Y₁ y| ≤ C₁ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₁b y) b2 (abs_nonneg _) hC₁
      have p6 : |χ y * Y₂ y| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Y₂ y)]
      refine ⟨p1, ?_, ?_⟩
      · have := abs_add_le (χ' y * Y₀ y) (χ y * Y₁ y); nlinarith
      · have h1 := abs_add_le (χ'' y * Y₀ y + 2 * (χ' y * Y₁ y)) (χ y * Y₂ y)
        have h2 := abs_add_le (χ'' y * Y₀ y) (2 * (χ' y * Y₁ y))
        rw [abs_mul (2 : ℝ), abs_two] at h2
        nlinarith
    · push Not at hy
      obtain ⟨e1, e2, e3⟩ := hfar0 y (hℓ'.trans_le hy)
      rw [e1, e2, e3, abs_zero]
      exact ⟨hB0, by positivity, by positivity⟩

/-- A weight `n/s²` with `|n| ≤ |s| X + Z` is at most `2X/ℓ + 4Z/ℓ²` on `|s| ≥ ℓ/2`. -/
lemma abs_div_sq_le {n s X Z ℓ : ℝ} (hℓ : 0 < ℓ) (hs : ℓ / 2 ≤ |s|) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hn : |n| ≤ |s| * X + Z) : |n / s ^ 2| ≤ 2 * X / ℓ + 4 * Z / ℓ ^ 2 := by
  have hs0 : 0 < |s| := lt_of_lt_of_le (by positivity) hs
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  rw [abs_div, abs_of_nonneg (sq_nonneg s), hs2, div_le_iff₀ (by positivity)]
  have h1 : 2 * X / ℓ * |s| ^ 2 ≥ |s| * X := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hℓ]
    nlinarith [mul_nonneg (mul_nonneg hX hs0.le) (by linarith : 0 ≤ 2 * |s| - ℓ)]
  have h2 : 4 * Z / ℓ ^ 2 * |s| ^ 2 ≥ Z := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : ℓ ^ 2 ≤ 4 * |s| ^ 2 := by nlinarith
    nlinarith
  nlinarith

end Untwisting
