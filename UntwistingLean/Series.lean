import Mathlib

/-!
# Series bounds for the deep levels

The sums over zoom levels in Part 3 of `sec:proof` are of the form `∑_{n ≥ n₀} (A + Bn) xⁿ` with
`x = 48/M̄ ≤ 1/2`. These lemmas bound them.
-/

open Filter Topology

namespace Untwisting

/-- For `0 ≤ x ≤ 1/2` and `A, B ≥ 0`: `∑ (A + Bk) xᵏ` converges and is at most `2A + 2B`. -/
lemma affine_geom {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Summable (fun k : ℕ => (A + B * k) * x ^ k) ∧
      ∑' k : ℕ, (A + B * k) * x ^ k ≤ 2 * A + 2 * B := by
  have hx1 : x < 1 := by linarith
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have s1 : Summable (fun k : ℕ => x ^ k) := summable_geometric_of_lt_one hx0 hx1
  have s2 : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hn)
  have hs : Summable (fun k : ℕ => (A + B * k) * x ^ k) := by
    have := (s1.mul_left A).add (s2.mul_left B)
    convert this using 1
    funext k; ring
  refine ⟨hs, ?_⟩
  have e : ∑' k : ℕ, (A + B * k) * x ^ k = A * ∑' k : ℕ, x ^ k + B * ∑' k : ℕ, (k : ℝ) * x ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left A).tsum_add (s2.mul_left B)]
    congr 1; funext k; ring
  rw [e, tsum_geometric_of_lt_one hx0 hx1, tsum_coe_mul_geometric_of_norm_lt_one hn]
  have h1 : 1 / (1 - x) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : x / (1 - x) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have := mul_le_mul_of_nonneg_left h1 hA
  have := mul_le_mul_of_nonneg_left h2 hB
  rw [← one_div] at *
  linarith

/-- A tail bound. If `0 ≤ u n` for all `n`, and `u n ≤ c (A + B n) xⁿ` for `n ≥ n₀`, then `u` is
summable and `∑ u ≤ ∑_{n<n₀} u n + 2c xⁿ⁰ (A + B n₀ + B)`. -/
lemma tail_bound {u : ℕ → ℝ} {A B c x : ℝ} (n₀ : ℕ) (hu0 : ∀ n, 0 ≤ u n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hu : ∀ n, n₀ ≤ n → u n ≤ c * (A + B * n) * x ^ n) :
    Summable u ∧
      ∑' n, u n ≤ ∑ n ∈ Finset.range n₀, u n + 2 * c * x ^ n₀ * (A + B * n₀ + B) := by
  obtain ⟨hs, hle⟩ := affine_geom (A := A + B * n₀) (B := B) (by positivity) hB hx0 hx
  have hshift : ∀ k : ℕ, u (k + n₀) ≤ c * x ^ n₀ * ((A + B * n₀ + B * k) * x ^ k) := by
    intro k
    have := hu (k + n₀) (by omega)
    calc u (k + n₀) ≤ c * (A + B * ((k + n₀ : ℕ) : ℝ)) * x ^ (k + n₀) := this
      _ = c * x ^ n₀ * ((A + B * n₀ + B * k) * x ^ k) := by push_cast; ring
  have hsum_shift : Summable (fun k => u (k + n₀)) :=
    Summable.of_nonneg_of_le (fun k => hu0 _) hshift (hs.mul_left _)
  have hsu : Summable u := (summable_nat_add_iff n₀).mp hsum_shift
  refine ⟨hsu, ?_⟩
  rw [← hsu.sum_add_tsum_nat_add n₀]
  have : ∑' k, u (k + n₀) ≤ c * x ^ n₀ * (2 * (A + B * n₀) + 2 * B) := by
    calc ∑' k, u (k + n₀) ≤ ∑' k : ℕ, c * x ^ n₀ * ((A + B * n₀ + B * k) * x ^ k) :=
          hsum_shift.tsum_le_tsum hshift (hs.mul_left _)
      _ = c * x ^ n₀ * ∑' k : ℕ, (A + B * n₀ + B * k) * x ^ k := tsum_mul_left
      _ ≤ c * x ^ n₀ * (2 * (A + B * n₀) + 2 * B) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

end Untwisting
