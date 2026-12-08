import Mathlib

/-!
# Dissipation at points that are not super-flat (`lem:budget`)

* `weight_not_superflat` (Step 2): if `κτ ≤ 42 M̄` (from `prop:arc`) and `κ ≥ θ = (8M̄)^{-N}`, with
  `M̄ ≥ 8`, then `log u = log(κτ) + 3 log(1/κ) ≤ (1 + 6N) log M̄ + 4`.
* `budget_little_o` (Steps 3–4): if for every `r₁` the part of `II` at points that are not
  super-flat is eventually at most `A(r₁) + Θ(r₁)(c log M̄ + 4)`, and the dissipation tail
  `Θ(r₁) ≥ 0` can be made arbitrarily small, then that part is `o(log M̄)`.
  This is the `budget` field of `AccountingBase`.
-/

open Real Filter Topology

namespace Untwisting

/-- Step 2 of `lem:budget`: the weight at a point that is not super-flat. -/
theorem weight_not_superflat {κ τ M N : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hM : 8 ≤ M) (hN : 0 ≤ N)
    (hkt : κ * τ ≤ 42 * M) (hθ : (8 * M) ^ (-N) ≤ κ) :
    log (τ / κ ^ 2) ≤ (1 + 6 * N) * log M + 4 := by
  have hM0 : 0 < M := by linarith
  have hlogM : log 8 ≤ log M := log_le_log (by norm_num) hM
  -- `log u = log(κτ) + 3 log(1/κ)`
  have e : log (τ / κ ^ 2) = log (κ * τ) + 3 * log (1 / κ) := by
    rw [log_div hτ.ne' (by positivity), log_mul hκ.ne' hτ.ne', log_pow, one_div, log_inv]
    push_cast; ring
  rw [e]
  -- `log(κτ) ≤ log 42 + log M ≤ 4 + log M`
  have h1 : log (κ * τ) ≤ log 42 + log M := by
    rw [← log_mul (by norm_num) hM0.ne']; exact log_le_log (by positivity) hkt
  have h42 : log 42 < 4 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h4 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [h4]
    have : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  -- `log(1/κ) ≤ N log(8M) ≤ 2N log M`
  have h2 : log (1 / κ) ≤ N * log (8 * M) := by
    have := log_le_log (by positivity) hθ
    rw [log_rpow (by positivity)] at this
    rw [one_div, log_inv]; linarith
  have h3 : log (8 * M) ≤ 2 * log M := by
    rw [log_mul (by norm_num) hM0.ne']; linarith
  have h4 : N * log (8 * M) ≤ N * (2 * log M) := mul_le_mul_of_nonneg_left h3 hN
  nlinarith

/-- Steps 3–4 of `lem:budget`: the limit argument. -/
theorem budget_little_o {II : ℕ → ℝ} {M : ℕ → ℝ} {A Θ : ℝ → ℝ} {R : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : Tendsto M atTop atTop)
    (hsplit : ∀ r₁ ∈ R, ∀ᶠ j in atTop, II j ≤ A r₁ + Θ r₁ * (c * log (M j) + 4))
    (hΘ0 : ∀ r₁ ∈ R, 0 ≤ Θ r₁) (htail : ∀ η > 0, ∃ r₁ ∈ R, Θ r₁ ≤ η) :
    ∀ ε > 0, ∀ᶠ j in atTop, II j ≤ ε * log (M j) := by
  intro ε hε
  obtain ⟨r₁, hr₁, hΘ⟩ := htail (ε / (2 * (c + 1))) (by positivity)
  have hlog : Tendsto (fun j => log (M j)) atTop atTop := tendsto_log_atTop.comp hM
  have hbig : ∀ᶠ j in atTop, 2 * (|A r₁| + 4 * Θ r₁) / ε ≤ log (M j) :=
    hlog.eventually_ge_atTop _
  filter_upwards [hsplit r₁ hr₁, hbig, hlog.eventually_ge_atTop 0] with j hj hb hl
  have hΘ' := hΘ0 r₁ hr₁
  -- `Θ c log M ≤ (ε/2) log M` and `A + 4Θ ≤ (ε/2) log M`
  have h1 : Θ r₁ * (c * log (M j)) ≤ ε / 2 * log (M j) := by
    have : Θ r₁ * c ≤ ε / 2 := by
      calc Θ r₁ * c ≤ ε / (2 * (c + 1)) * c := mul_le_mul_of_nonneg_right hΘ hc
        _ ≤ ε / (2 * (c + 1)) * (c + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    nlinarith
  have h2 : |A r₁| + 4 * Θ r₁ ≤ ε / 2 * log (M j) := by
    rw [div_le_iff₀ hε] at hb; linarith
  nlinarith [le_abs_self (A r₁)]

end Untwisting
