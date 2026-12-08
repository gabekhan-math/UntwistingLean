import Mathlib
import UntwistingLean.EntropyDrop

/-!
# The entropy drop: choosing the threshold (`lem:closing`, Step 4)

With `V = m^c`, `c = 1/(336 K₀)`, the main term `K₀ log V` is `(1/336) log m`, and the crossing
error of `prop:crossing`,
`C_× (1 + log V)(1 + log⁺(m t V) + L₀/√t)/√V`, is at most `1` once `m` is large, uniformly for
`t ≤ ω` and `L₀/√t ≤ B`. Combined with `entropy_drop_slice`, this gives `lem:closing`:
`II - 𝒟 ≥ (1/336) log m - C`.
-/

open Real Filter Topology Asymptotics

namespace Untwisting

/-- The crossing error at curvature scale `m`, with `t` replaced by its upper bound `ω` and
`L₀/√t` by its upper bound `B`. Here `log⁺ x = max 0 (log x)`. -/
noncomputable def crossErr (Cx c B ω m : ℝ) : ℝ :=
  Cx * (1 + log (m ^ c)) * (1 + max 0 (log (m * ω * m ^ c)) + B) / Real.sqrt (m ^ c)

/-- The crossing error is at most `1` for large `m`. -/
lemma crossErr_eventually_le {Cx c B ω : ℝ} (hCx : 0 ≤ Cx) (hc : 0 < c) (hB : 0 ≤ B)
    (hω : 0 < ω) : ∀ᶠ m in atTop, crossErr Cx c B ω m ≤ 1 := by
  set K := Cx * (1 + c) * (2 + c + |log ω| + B)
  have hK : 0 ≤ K := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by positivity : 0 < c / 2)).bound
    (by positivity : (0 : ℝ) < 1 / (K + 1))
  filter_upwards [hlo, eventually_ge_atTop (exp 1)] with m hm hme
  have hm0 : 0 < m := lt_of_lt_of_le (exp_pos 1) hme
  set L := log m
  have hL : 1 ≤ L := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hme
  have hpow : 0 < m ^ (c / 2) := rpow_pos_of_pos hm0 _
  rw [rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_pos hpow] at hm
  -- rewrite the pieces of the error in terms of `L`
  have e1 : log (m ^ c) = c * L := log_rpow hm0 c
  have e2 : log (m * ω * m ^ c) = L + log ω + c * L := by
    rw [log_mul (by positivity) (by positivity), log_mul hm0.ne' hω.ne', e1]
  have e3 : Real.sqrt (m ^ c) = m ^ (c / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul hm0.le]; ring_nf
  unfold crossErr
  rw [e1, e2, e3, div_le_one hpow]
  -- the numerator is at most `K L²`
  have hmax : max 0 (L + log ω + c * L) ≤ (1 + c) * L + |log ω| := by
    apply max_le (by have := abs_nonneg (log ω); nlinarith)
    have := le_abs_self (log ω); linarith
  have hnum : Cx * (1 + c * L) * (1 + max 0 (L + log ω + c * L) + B) ≤ K * L ^ 2 := by
    have h1 : 1 + c * L ≤ (1 + c) * L := by nlinarith
    have h2 : 1 + max 0 (L + log ω + c * L) + B ≤ (2 + c + |log ω| + B) * L := by
      have := abs_nonneg (log ω); nlinarith
    have h3 : 0 ≤ 1 + c * L := by positivity
    have h4 : 0 ≤ 1 + max 0 (L + log ω + c * L) + B := by
      have := le_max_left 0 (L + log ω + c * L); linarith
    calc Cx * (1 + c * L) * (1 + max 0 (L + log ω + c * L) + B)
        ≤ Cx * ((1 + c) * L) * ((2 + c + |log ω| + B) * L) := by gcongr
      _ = K * L ^ 2 := by simp only [K]; ring
  -- and `L² ≤ m^{c/2}/(K+1)`
  have : K * L ^ 2 ≤ m ^ (c / 2) := by
    calc K * L ^ 2 ≤ K * (1 / (K + 1) * m ^ (c / 2)) := mul_le_mul_of_nonneg_left hm hK
      _ = K / (K + 1) * m ^ (c / 2) := by ring
      _ ≤ 1 * m ^ (c / 2) := by
          apply mul_le_mul_of_nonneg_right _ hpow.le
          rw [div_le_one (by positivity)]; linarith
      _ = m ^ (c / 2) := one_mul _
  linarith

/-- `lem:closing`. Suppose that at each record time, with `m = M̄_t` and the threshold
`V = m^{1/(336 K₀)}`, the slice inequality of `entropy_drop_slice` holds, with length
`L ≤ L₀` and crossing term `X` at most the crossing error. Then `II - 𝒟 ≥ (1/336) log m - C`
for all large `m`, with `C = (log 2)/84 + L₀/e + 1 - E₀`. -/
theorem entropy_drop {K₀ Cx B ω L₀ E₀ : ℝ} (hK₀ : 0 < K₀) (hCx : 0 ≤ Cx) (hB : 0 ≤ B)
    (hω : 0 < ω) :
    ∀ᶠ m in atTop, ∀ II D X L : ℝ, L ≤ L₀ →
      X ≤ crossErr Cx (1 / (336 * K₀)) B ω m →
      1 / 84 * log (Real.sqrt m / 2) - L * exp (-1) - K₀ * log (m ^ (1 / (336 * K₀))) - X + E₀
        ≤ II - D →
      1 / 336 * log m - (log 2 / 84 + L₀ * exp (-1) + 1 - E₀) ≤ II - D := by
  filter_upwards [crossErr_eventually_le hCx (by positivity : 0 < 1 / (336 * K₀)) hB hω,
    eventually_gt_atTop 0] with m hm hm0 II D X L hL hX hslice
  have e1 : log (Real.sqrt m / 2) = log m / 2 - log 2 := by
    rw [log_div (by positivity) (by norm_num), log_sqrt hm0.le]
  have e2 : K₀ * log (m ^ (1 / (336 * K₀))) = log m / 336 := by
    rw [log_rpow hm0]; field_simp
  rw [e1, e2] at hslice
  have := mul_le_mul_of_nonneg_right hL (exp_pos (-1)).le
  linarith

end Untwisting
