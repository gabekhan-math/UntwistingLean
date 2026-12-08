import Mathlib
import UntwistingLean.Series

/-!
# The final assembly (`sec:proof`)

This file checks Parts 2–3 of the proof of `thm:main` in `untwisting-v5.tex`: given the estimates
proved in the paper, stated below as the fields of `Accounting`, the flow cannot stay twisted.

The quantities are indexed by a sequence of record times `t_j → ω`, with `M j = M̄ = 8 M̄_{t_j}`.
They are treated as abstract real numbers. Each field is one inequality that the paper proves,
named after its `\label`:

* `split`: Part 2, the splitting of `II - 𝒟` into the part that is not super-flat, the charged
  minima at each level `n`, and the leftover points at each level `n`;
* `budget`: `lem:budget`, `II^≥ = o(log M̄)`;
* `charged`: `prop:charged`, the bound for the charged minima of own level `n`;
* `slopes_i`, `slopes_ii`: `lem:slopes` (i) and (ii);
* `rare`: the total of the deficit terms of `prop:charged`, using `prop:deficit`;
* `left_low`, `leftover`: `lem:hyst` (leftover points have own level `≥ n_*`) and `lem:leftover`;
* `closing`: `lem:closing`, the entropy drop `II - 𝒟 ≥ (1/336) log M̄_t - C`.

The conditions on the constants are those of `tab:constants` that Part 3 uses:
`n₁ ≥ P₁ + 3`, `n_* ≥ J + N₀' + 4`, and `N > 2C₅ + 2p + 4`, where `M̄^p` is the polynomial
factor `𝔭` in the deficit bound.
-/

open Filter Topology

namespace Untwisting

/-- Everything in `Accounting` except `lem:budget` and the entropy drop `lem:closing`. -/
structure AccountingCore where
  /-- constants (`tab:constants`) -/
  (J N N₀' P₁ C₅ p C₆ Cs Cl : ℝ)
  (n₁ nstar : ℕ)
  hJ : 0 ≤ J
  hN : 0 ≤ N
  hN₀' : 0 ≤ N₀'
  hC₆ : 0 ≤ C₆
  hCs : 0 ≤ Cs
  hCl : 0 ≤ Cl
  hn₁ : P₁ + 3 ≤ n₁
  hnstar : J + N₀' + 4 ≤ nstar
  hNrare : 2 * C₅ + 2 * p + 4 < N
  /-- `M j = M̄` at the `j`-th record time -/
  M : ℕ → ℝ
  hM : Tendsto M atTop atTop
  (II D IIge Θ : ℕ → ℝ)
  /-- the dissipation tail `Θ(r_θ) → 0` -/
  hΘ : Tendsto Θ atTop (𝓝 0)
  /-- charged minima, leftover points, the `B_n` of `prop:charged` and the deficit terms,
  at record time `j` and level `n` -/
  (Ch Lf B Def : ℕ → ℕ → ℝ)
  split : ∀ j, II j - D j ≤ IIge j + ∑' n, Ch j n + ∑' n, Lf j n
  hCh_summable : ∀ j, Summable (Ch j)
  charged : ∀ j n, Ch j n ≤ C₆ * (N + n * J) * Real.log (M j) * B j n + Def j n
  hB0 : ∀ j n, 0 ≤ B j n
  slopes_i : ∀ j, ∑ n ∈ Finset.range n₁, B j n ≤ 2 / 3 * Θ j
  slopes_ii : ∀ j n, n₁ ≤ n → B j n ≤ Cs * M j ^ (P₁ + 3 / 2) * (48 / M j) ^ n
  hDef0 : ∀ j n, 0 ≤ Def j n
  hDef_summable : ∀ j, Summable (Def j)
  rare : ∀ j, ∑' n, Def j n ≤ 2 * M j ^ p * N ^ 2 * M j ^ (C₅ - N / 2)
  hLf0 : ∀ j n, 0 ≤ Lf j n
  left_low : ∀ j n, n < nstar → Lf j n = 0
  leftover : ∀ j n, nstar ≤ n →
    Lf j n ≤ Cl * (J + N₀' + n * J) * Real.log (M j) * M j ^ (J + N₀' + 3 / 2) * (48 / M j) ^ n

/-- Everything in `Accounting` except the entropy drop `lem:closing`. -/
structure AccountingBase extends AccountingCore where
  budget : ∀ ε > 0, ∀ᶠ j in atTop, IIge j ≤ ε * Real.log (M j)

/-- The full data of `sec:proof`: the base estimates and the entropy drop `lem:closing`. -/
structure Accounting extends AccountingBase where
  closing : ∃ C, ∀ᶠ j in atTop, Real.log (M j / 8) / 336 - C ≤ II j - D j

/-- `M^a (48/M)ⁿ ≤ 48ⁿ M^{-b}` when `a ≤ n - b` and `M ≥ 1`. -/
lemma rpow_geom_le {M a b : ℝ} {n : ℕ} (hM : 1 ≤ M) (h : a ≤ n - b) :
    M ^ a * (48 / M) ^ n ≤ 48 ^ n * M ^ (-b) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ^ a ≤ M ^ ((n : ℝ) - b) := Real.rpow_le_rpow_of_exponent_le hM h
  rw [Real.rpow_sub hM0, Real.rpow_natCast] at h1
  have hMn : 0 < M ^ n := pow_pos hM0 n
  rw [div_pow, Real.rpow_neg hM0.le]
  calc M ^ a * (48 ^ n / M ^ n) ≤ M ^ n / M ^ b * (48 ^ n / M ^ n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 48 ^ n * (M ^ b)⁻¹ := by field_simp

namespace Accounting

variable (A : Accounting)

/-- Part 3 at one record time: `II - 𝒟` is bounded by the non-super-flat part, an absorbed term,
and three terms that are negative powers of `M̄` (up to `log M̄`). -/
theorem part3 (j : ℕ) (hMj : 96 ≤ A.M j) :
    A.II j - A.D j ≤ A.IIge j
      + A.C₆ * (A.N + A.n₁ * A.J) * Real.log (A.M j) * (2 / 3 * A.Θ j)
      + 2 * (A.C₆ * Real.log (A.M j) * A.Cs) * 48 ^ A.n₁ * A.M j ^ (-(3 / 2 : ℝ))
          * (A.N + A.J * A.n₁ + A.J)
      + 2 * A.N ^ 2 * A.M j ^ (-(2 : ℝ))
      + 2 * (A.Cl * Real.log (A.M j)) * 48 ^ A.nstar * A.M j ^ (-(5 / 2 : ℝ))
          * (A.J + A.N₀' + A.J * A.nstar + A.J) := by
  set M := A.M j
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  set x := 48 / M
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
  have hJ := A.hJ
  have hN := A.hN
  -- the charged minima
  set u : ℕ → ℝ := fun n => A.C₆ * (A.N + n * A.J) * Real.log M * A.B j n
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    have := A.hB0 j n; have := A.hC₆; simp only [u]; positivity
  obtain ⟨hus, hut⟩ := tail_bound (u := u) (A := A.N) (B := A.J)
    (c := A.C₆ * Real.log M * (A.Cs * M ^ (A.P₁ + 3 / 2))) (x := x) A.n₁ hu0 hN hJ
    (by have := A.hC₆; have := A.hCs; positivity) hx0 hx
    (fun n hn => by
      have h := A.slopes_ii j n hn
      have hc : 0 ≤ A.C₆ * (A.N + n * A.J) * Real.log M := by have := A.hC₆; positivity
      calc u n ≤ A.C₆ * (A.N + n * A.J) * Real.log M * (A.Cs * M ^ (A.P₁ + 3 / 2) * x ^ n) :=
            mul_le_mul_of_nonneg_left h hc
        _ = _ := by ring)
  have hhead : ∑ n ∈ Finset.range A.n₁, u n
      ≤ A.C₆ * (A.N + A.n₁ * A.J) * Real.log M * (2 / 3 * A.Θ j) := by
    have hc : 0 ≤ A.C₆ * (A.N + A.n₁ * A.J) * Real.log M := by have := A.hC₆; positivity
    calc ∑ n ∈ Finset.range A.n₁, u n
        ≤ ∑ n ∈ Finset.range A.n₁, A.C₆ * (A.N + A.n₁ * A.J) * Real.log M * A.B j n := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' : (n : ℝ) ≤ A.n₁ := by exact_mod_cast (Finset.mem_range.mp hn).le
          have := A.hB0 j n; have := A.hC₆
          simp only [u]
          gcongr
      _ = A.C₆ * (A.N + A.n₁ * A.J) * Real.log M * ∑ n ∈ Finset.range A.n₁, A.B j n := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (A.slopes_i j) hc
  have htail : M ^ (A.P₁ + 3 / 2) * x ^ A.n₁ ≤ 48 ^ A.n₁ * M ^ (-(3 / 2 : ℝ)) :=
    rpow_geom_le hM1 (by have := A.hn₁; linarith)
  have hCh : ∑' n, A.Ch j n ≤ ∑' n, u n + ∑' n, A.Def j n := by
    rw [← hus.tsum_add (A.hDef_summable j)]
    exact (A.hCh_summable j).tsum_le_tsum (fun n => A.charged j n)
      (hus.add (A.hDef_summable j))
  have hrare : ∑' n, A.Def j n ≤ 2 * A.N ^ 2 * M ^ (-(2 : ℝ)) := by
    refine (A.rare j).trans ?_
    have h1 : M ^ A.p * M ^ (A.C₅ - A.N / 2) ≤ M ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by have := A.hNrare; linarith)
    nlinarith [sq_nonneg A.N]
  -- the leftover points
  obtain ⟨_, hLt⟩ := tail_bound (u := A.Lf j) (A := A.J + A.N₀') (B := A.J)
    (c := A.Cl * Real.log M * M ^ (A.J + A.N₀' + 3 / 2)) (x := x) A.nstar (A.hLf0 j)
    (by have := A.hN₀'; linarith) hJ (by have := A.hCl; positivity) hx0 hx
    (fun n hn => by
      have h := A.leftover j n hn
      calc A.Lf j n ≤ _ := h
        _ = _ := by ring)
  have hLhead : ∑ n ∈ Finset.range A.nstar, A.Lf j n = 0 :=
    Finset.sum_eq_zero (fun n hn => A.left_low j n (Finset.mem_range.mp hn))
  have hLtail : M ^ (A.J + A.N₀' + 3 / 2) * x ^ A.nstar ≤ 48 ^ A.nstar * M ^ (-(5 / 2 : ℝ)) :=
    rpow_geom_le hM1 (by have := A.hnstar; linarith)
  -- combine
  have hc1 : 0 ≤ A.C₆ * Real.log M * A.Cs := by have := A.hC₆; have := A.hCs; positivity
  have hc2 : 0 ≤ A.Cl * Real.log M := by have := A.hCl; positivity
  have k1 : 0 ≤ A.N + A.J * A.n₁ + A.J := by positivity
  have k2 : 0 ≤ A.J + A.N₀' + A.J * A.nstar + A.J := by have := A.hN₀'; positivity
  have e1 : 2 * (A.C₆ * Real.log M * (A.Cs * M ^ (A.P₁ + 3 / 2))) * x ^ A.n₁
      * (A.N + A.J * A.n₁ + A.J)
      = 2 * (A.C₆ * Real.log M * A.Cs) * (M ^ (A.P₁ + 3 / 2) * x ^ A.n₁)
      * (A.N + A.J * A.n₁ + A.J) := by ring
  have e2 : 2 * (A.Cl * Real.log M * M ^ (A.J + A.N₀' + 3 / 2)) * x ^ A.nstar
      * (A.J + A.N₀' + A.J * A.nstar + A.J)
      = 2 * (A.Cl * Real.log M) * (M ^ (A.J + A.N₀' + 3 / 2) * x ^ A.nstar)
      * (A.J + A.N₀' + A.J * A.nstar + A.J) := by ring
  have b1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * (A.C₆ * Real.log M * A.Cs))) k1
  have b2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLtail (by positivity : 0 ≤ 2 * (A.Cl * Real.log M))) k2
  have := A.split j
  linarith

/-- The contradiction: the flow cannot stay twisted. -/
theorem false (A : Accounting) : False := by
  obtain ⟨C, hclose⟩ := A.closing
  have hM := A.hM
  have hlogM : Tendsto (fun j => Real.log (A.M j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  -- each error term is eventually small
  set K₁ := A.C₆ * (A.N + A.n₁ * A.J)
  have hK₁ : 0 ≤ K₁ := by have := A.hC₆; have := A.hN; have := A.hJ; positivity
  have hΘsmall : ∀ᶠ j in atTop, K₁ * (2 / 3 * A.Θ j) ≤ 1 / 4000 := by
    have : Tendsto (fun j => K₁ * (2 / 3 * A.Θ j)) atTop (𝓝 0) := by
      simpa using (A.hΘ.const_mul (2 / 3)).const_mul K₁
    exact this.eventually (ge_mem_nhds (by norm_num))
  -- `log M · M^{-s} → 0` for `s > 0`
  have hlo : ∀ s : ℝ, 0 < s → Tendsto (fun j => Real.log (A.M j) * A.M j ^ (-s)) atTop (𝓝 0) := by
    intro s hs
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ s) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
    refine (h1.comp hM).congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with j hj
    simp only [Function.comp, Real.rpow_neg hj.le, div_eq_mul_inv]
  set K₂ := 2 * (A.C₆ * A.Cs) * 48 ^ A.n₁ * (A.N + A.J * A.n₁ + A.J)
  set K₃ := 2 * A.Cl * 48 ^ A.nstar * (A.J + A.N₀' + A.J * A.nstar + A.J)
  have h3 : ∀ᶠ j in atTop, K₂ * (Real.log (A.M j) * A.M j ^ (-(3 / 2 : ℝ))) ≤ 1 / 3 := by
    have := (hlo (3 / 2) (by norm_num)).const_mul K₂
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h5 : ∀ᶠ j in atTop, K₃ * (Real.log (A.M j) * A.M j ^ (-(5 / 2 : ℝ))) ≤ 1 / 3 := by
    have := (hlo (5 / 2) (by norm_num)).const_mul K₃
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h4 : ∀ᶠ j in atTop, 2 * A.N ^ 2 * A.M j ^ (-(2 : ℝ)) ≤ 1 / 3 := by
    have : Tendsto (fun j => 2 * A.N ^ 2 * A.M j ^ (-(2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hM).const_mul
        (2 * A.N ^ 2)
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hbig : ∀ᶠ j in atTop, (4000 * (2 + |C| + Real.log 8 / 336)) ≤ Real.log (A.M j) :=
    hlogM.eventually_ge_atTop _
  obtain ⟨j, hj96, hjc, hjb, hjΘ, hj3, hj4, hj5, hjbig⟩ :=
    ((hM.eventually_ge_atTop 96).and (hclose.and ((A.budget (1 / 4000) (by norm_num)).and
      (hΘsmall.and (h3.and (h4.and (h5.and hbig))))))).exists
  have hP := A.part3 j hj96
  have hM0 : 0 < A.M j := by linarith
  have hlog0 : 0 ≤ Real.log (A.M j) := Real.log_nonneg (by linarith)
  rw [Real.log_div hM0.ne' (by norm_num)] at hjc
  have eΘ : A.C₆ * (A.N + A.n₁ * A.J) * Real.log (A.M j) * (2 / 3 * A.Θ j)
      = Real.log (A.M j) * (K₁ * (2 / 3 * A.Θ j)) := by ring
  have e3 : 2 * (A.C₆ * Real.log (A.M j) * A.Cs) * 48 ^ A.n₁ * A.M j ^ (-(3 / 2 : ℝ))
      * (A.N + A.J * A.n₁ + A.J) = K₂ * (Real.log (A.M j) * A.M j ^ (-(3 / 2 : ℝ))) := by ring
  have e5 : 2 * (A.Cl * Real.log (A.M j)) * 48 ^ A.nstar * A.M j ^ (-(5 / 2 : ℝ))
      * (A.J + A.N₀' + A.J * A.nstar + A.J)
      = K₃ * (Real.log (A.M j) * A.M j ^ (-(5 / 2 : ℝ))) := by ring
  rw [eΘ, e3, e5] at hP
  have := mul_le_mul_of_nonneg_left hjΘ hlog0
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hC : C ≤ |C| := le_abs_self C
  have hC0 : 0 ≤ |C| := abs_nonneg C
  linarith

end Accounting

end Untwisting
