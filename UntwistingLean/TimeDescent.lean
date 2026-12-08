import Mathlib

/-!
# Descent in time (`lem:time`)

The one-variable core of `lem:time`. Let `f` (the time slice `σ ↦ ψ(z, σ)` at a fixed point `z`) be
holomorphic on `D(t, T)` with `|f| ≤ 3ε`, and suppose its time derivatives at `t` obey the Nagumo
bounds of `thm:nagumo` up to order `m₀`, `|f^{(l)}(t)| ≤ ε' A^l (2l)! (2/w)^{2l}`, where
`6ε ≤ ε' 2^{m₀}`. Then `|f| ≤ 3ε'` on `|σ - t| ≤ min(T/2, w²/(32 A m₀))`.

Head (`l ≤ m₀`): `(2l)!/l! ≤ (2l)^l ≤ (2m₀)^l`, so the `l`-th Taylor term is at most
`ε' (8 A m₀ |σ - t|/w²)^l ≤ ε' 4^{-l}`. Tail (`l > m₀`): Cauchy in time on every radius `r < T`
(and the limit `r → T`) gives `|f^{(l)}(t)| ≤ 3ε l!/T^l`, so the tail is at most `3ε 2^{-m₀} ≤ ε'/2`.
-/

open Metric Complex Nat Filter Topology

namespace Untwisting

/-- `(2l)! ≤ l! (2l)^l`. -/
lemma two_mul_factorial_le (l : ℕ) : ((2 * l)! : ℝ) ≤ l ! * (2 * l : ℝ) ^ l := by
  have h := Nat.factorial_mul_descFactorial (show l ≤ 2 * l by omega)
  rw [show 2 * l - l = l by omega] at h
  have h2 := Nat.descFactorial_le_pow (2 * l) l
  rw [← h]
  push_cast
  exact_mod_cast Nat.mul_le_mul_left _ h2

/-- Cauchy's estimate on the open disc: `|f| ≤ B` on `D(t, T)` gives `|f^{(n)}(t)| ≤ n! B / T^n`. -/
lemma norm_iteratedDeriv_le_ball {f : ℂ → ℂ} {t : ℂ} {T B : ℝ} (hT : 0 < T)
    (hf : DifferentiableOn ℂ f (ball t T)) (hb : ∀ σ ∈ ball t T, ‖f σ‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n f t‖ * T ^ n ≤ n ! * B := by
  have hr : ∀ r, 0 < r → r < T → ‖iteratedDeriv n f t‖ * r ^ n ≤ n ! * B := by
    intro r hr0 hrT
    have hd : DiffContOnCl ℂ f (ball t r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr0.ne']
      exact hf.mono (closedBall_subset_ball hrT)
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0 hd
      (fun w hw => hb w (sphere_subset_ball hrT hw))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hcont : Tendsto (fun r : ℝ => ‖iteratedDeriv n f t‖ * r ^ n) (𝓝[<] T)
      (𝓝 (‖iteratedDeriv n f t‖ * T ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto T).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  have hpos : ∀ᶠ r in 𝓝[<] T, 0 < r := (lt_mem_nhds hT).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin] with r hr0 hrT
  exact hr r hr0 hrT

/-- **lem:time** (one-variable core). -/
theorem time_descent {f : ℂ → ℂ} {t σ : ℂ} {T w ε ε' A : ℝ} {m₀ : ℕ} (hT : 0 < T) (hw : 0 < w)
    (hε' : 0 ≤ ε') (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (ball t T)) (hb : ∀ s ∈ ball t T, ‖f s‖ ≤ 3 * ε)
    (hm : 6 * ε ≤ ε' * 2 ^ m₀)
    (hN : ∀ l ≤ m₀, ‖iteratedDeriv l f t‖ ≤ ε' * A ^ l * (2 * l)! * (2 / w) ^ (2 * l))
    (hσT : ‖σ - t‖ ≤ T / 2) (hσw : ‖σ - t‖ * (32 * A * m₀) ≤ w ^ 2) :
    ‖f σ‖ ≤ 3 * ε' := by
  have hσb : σ ∈ ball t T := by rw [mem_ball, dist_eq_norm]; linarith
  have hε : 0 ≤ ε := by
    have := hb t (mem_ball_self hT); linarith [norm_nonneg (f t)]
  have hTs := Complex.hasSum_taylorSeries_on_ball hf hσb
  set a : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ • (σ - t) ^ n • iteratedDeriv n f t
  set r := ‖σ - t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hna : ∀ n, ‖a n‖ = r ^ n * ‖iteratedDeriv n f t‖ / n ! := by
    intro n
    simp only [a, norm_smul, norm_inv, Complex.norm_natCast, norm_pow, ← hr]
    field_simp
  -- Cauchy in time: every term is at most `3ε 2^{-n}`
  have htail : ∀ n, ‖a n‖ ≤ 3 * ε * (1 / 2) ^ n := by
    intro n
    have hC := norm_iteratedDeriv_le_ball hT hf hb n
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [hna, div_le_iff₀ hfac]
    have hrT : r ^ n ≤ (T / 2) ^ n := pow_le_pow_left₀ hr0 hσT n
    have hTn : 0 < T ^ n := by positivity
    have hD := norm_nonneg (iteratedDeriv n f t)
    have e1 : (T / 2) ^ n = T ^ n * (1 / 2) ^ n := by rw [div_pow, one_div_pow]; ring
    calc r ^ n * ‖iteratedDeriv n f t‖ ≤ (T / 2) ^ n * ‖iteratedDeriv n f t‖ :=
          mul_le_mul_of_nonneg_right hrT hD
      _ = (1 / 2) ^ n * (‖iteratedDeriv n f t‖ * T ^ n) := by rw [e1]; ring
      _ ≤ (1 / 2) ^ n * (n ! * (3 * ε)) := by gcongr
      _ = 3 * ε * (1 / 2) ^ n * n ! := by ring
  have hsumm : Summable fun n => ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) htail
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  rw [← hTs.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsumm).trans ?_
  rw [← hsumm.sum_add_tsum_nat_add (m₀ + 1)]
  -- the head: each term at most `ε' 4^{-l}`
  have hhead : ∑ i ∈ Finset.range (m₀ + 1), ‖a i‖ ≤ 2 * ε' := by
    calc ∑ i ∈ Finset.range (m₀ + 1), ‖a i‖ ≤ ∑ i ∈ Finset.range (m₀ + 1), ε' * (1 / 2) ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hfac : (0 : ℝ) < i ! := by exact_mod_cast Nat.factorial_pos i
          rw [hna, div_le_iff₀ hfac]
          have h1 := hN i him
          have h2 := two_mul_factorial_le i
          have hi2 : (2 * i : ℝ) ≤ 2 * m₀ := by exact_mod_cast Nat.mul_le_mul_left 2 him
          -- `r · A · 2i · (2/w)^2 ≤ 1/4`
          have hq : r * A * (2 * i) * (2 / w) ^ 2 ≤ 1 / 2 := by
            have hw2 : 0 < w ^ 2 := by positivity
            have : r * A * (2 * i) * (2 / w) ^ 2 = 8 * (r * A * i) / w ^ 2 := by
              field_simp; ring
            rw [this, div_le_iff₀ hw2]
            have : r * A * i ≤ r * A * m₀ := by
              have : (i : ℝ) ≤ m₀ := by exact_mod_cast him
              exact mul_le_mul_of_nonneg_left this (by positivity)
            nlinarith
          have hq0 : 0 ≤ r * A * (2 * i) * (2 / w) ^ 2 := by positivity
          calc r ^ i * ‖iteratedDeriv i f t‖
              ≤ r ^ i * (ε' * A ^ i * (i ! * (2 * i : ℝ) ^ i) * (2 / w) ^ (2 * i)) := by
                gcongr
                exact h1.trans (by gcongr)
            _ = ε' * (r ^ i * A ^ i * (2 * i : ℝ) ^ i * ((2 / w) ^ 2) ^ i) * i ! := by
                rw [pow_mul]; ring
            _ ≤ ε' * (1 / 2) ^ i * i ! := by
                rw [← mul_pow, ← mul_pow, ← mul_pow]; gcongr
      _ ≤ 2 * ε' := by
          rw [← Finset.mul_sum]
          have := sum_geometric_two_le (m₀ + 1)
          simp only [one_div] at this ⊢
          nlinarith
  -- the tail: at most `3ε 2^{-m₀} ≤ ε'/2`
  have htl : ∑' i, ‖a (i + (m₀ + 1))‖ ≤ ε' / 2 := by
    have hs : Summable fun i : ℕ => 3 * ε * (1 / 2) ^ (i + (m₀ + 1)) := by
      simp_rw [pow_add]
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left _
    calc ∑' i, ‖a (i + (m₀ + 1))‖ ≤ ∑' i : ℕ, 3 * ε * (1 / 2) ^ (i + (m₀ + 1)) :=
          (hsumm.comp_injective (add_left_injective (m₀ + 1))).tsum_le_tsum
            (fun i => htail _) hs
      _ = 3 * ε * (1 / 2) ^ (m₀ + 1) * 2 := by
          have hfun : (fun i : ℕ => 3 * ε * (1 / 2 : ℝ) ^ (i + (m₀ + 1)))
              = fun i => (3 * ε * (1 / 2) ^ (m₀ + 1)) * (1 / 2) ^ i := by
            funext i; rw [pow_add]; ring
          rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ = 3 * ε / 2 ^ m₀ := by rw [pow_succ, one_div_pow]; field_simp
      _ ≤ ε' / 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **lem:time** at a point of `D(x', w/2)`: the Nagumo bound `‖P_l(z)‖ δ^{2l} ≤ ε' A^l (2l)!` of
`thm:nagumo` (`δ = w - |z - x'| ≥ w/2`) for the time derivatives `P_l(z) = ∂_t^l ψ(z, t)` gives
`|ψ(z, σ)| ≤ 3ε'` for `|σ - t| ≤ min(T/2, w²/(32 A m₀))`. -/
theorem time_descent_nagumo {f : ℂ → ℂ} {P : ℕ → ℂ → ℂ} {x z t σ : ℂ} {T w ε ε' A : ℝ} {m₀ : ℕ}
    (hT : 0 < T) (hw : 0 < w) (hε' : 0 ≤ ε') (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (ball t T)) (hb : ∀ s ∈ ball t T, ‖f s‖ ≤ 3 * ε)
    (hm : 6 * ε ≤ ε' * 2 ^ m₀) (hz : ‖z - x‖ ≤ w / 2)
    (hNag : ∀ l ≤ m₀, ‖P l z‖ * (w - ‖z - x‖) ^ (2 * l) ≤ ε' * A ^ l * (2 * l)!)
    (hid : ∀ l ≤ m₀, iteratedDeriv l f t = P l z)
    (hσT : ‖σ - t‖ ≤ T / 2) (hσw : ‖σ - t‖ * (32 * A * m₀) ≤ w ^ 2) :
    ‖f σ‖ ≤ 3 * ε' := by
  refine time_descent hT hw hε' hA hf hb hm (fun l hl => ?_) hσT hσw
  rw [hid l hl]
  have hδ : w / 2 ≤ w - ‖z - x‖ := by linarith
  have hw2 : 0 < (w / 2) ^ (2 * l) := by positivity
  have h1 : ‖P l z‖ * (w / 2) ^ (2 * l) ≤ ε' * A ^ l * (2 * l)! :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ _) (norm_nonneg _)).trans
      (hNag l hl)
  have e : (2 / w) ^ (2 * l) = 1 / (w / 2) ^ (2 * l) := by
    rw [one_div, ← inv_pow, inv_div]
  rw [e, mul_one_div, le_div_iff₀ hw2]
  exact h1

/-- The order `m₀` in `cor:descend`: `2^{m₀} ≥ 2 M^J` and `m₀ ≤ 2 + J log₂ M`. -/
lemma exists_m0 {M : ℝ} (hM : 1 ≤ M) (J : ℕ) :
    ∃ m₀ : ℕ, 2 * M ^ J ≤ 2 ^ m₀ ∧ (m₀ : ℝ) ≤ 2 + J * Real.logb 2 M := by
  have hM0 : 0 < M := by linarith
  have hx : 0 < 2 * M ^ J := by positivity
  set y := Real.logb 2 (2 * M ^ J)
  have hy : y = 1 + J * Real.logb 2 M := by
    simp only [y]
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow]
  have hy0 : 0 ≤ y := by
    rw [hy]; have := Real.logb_nonneg (b := 2) (by norm_num) hM; positivity
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · calc 2 * M ^ J = (2 : ℝ) ^ y := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ (⌈y⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil y)
      _ = 2 ^ ⌈y⌉₊ := Real.rpow_natCast 2 _
  · have := Nat.ceil_lt_add_one hy0
    linarith [hy]

/-- The time radius in `cor:descend`: with `A = e² + 1`, `J = 3`, `m₀ ≤ 2 + 3 log₂ M` and
`log M ≥ 15`, `8 A m₀ ≤ 300 log M` (`= 100 J log M`). -/
lemma descent_time_const {M : ℝ} {m₀ : ℕ} (hL : 15 ≤ Real.log M)
    (hm : (m₀ : ℝ) ≤ 2 + 3 * Real.logb 2 M) :
    8 * (Real.exp 1 ^ 2 + 1) * m₀ ≤ 300 * Real.log M := by
  have he : Real.exp 1 ^ 2 < 7.4 := by
    have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
  have hl2 := Real.log_two_gt_d9
  have hlb : Real.logb 2 M = Real.log M / Real.log 2 := rfl
  have hlb' : Real.logb 2 M ≤ Real.log M / 0.6931471803 := by
    rw [hlb]; exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2.le
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hA : 8 * (Real.exp 1 ^ 2 + 1) ≤ 67.2 := by linarith
  have hA0 : 0 ≤ 8 * (Real.exp 1 ^ 2 + 1) := by positivity
  calc 8 * (Real.exp 1 ^ 2 + 1) * m₀ ≤ 67.2 * m₀ := by gcongr
    _ ≤ 67.2 * (2 + 3 * (Real.log M / 0.6931471803)) := by gcongr; linarith
    _ ≤ 300 * Real.log M := by
        have : 67.2 * (2 + 3 * (Real.log M / 0.6931471803))
            = 134.4 + (201.6 / 0.6931471803) * Real.log M := by ring
        rw [this]
        have : 201.6 / 0.6931471803 ≤ (290.9 : ℝ) := by norm_num
        nlinarith

end Untwisting
