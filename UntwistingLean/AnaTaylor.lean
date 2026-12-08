import Mathlib

/-!
# Taylor series for chains of derivatives (stage (e), part 2; the note's §5 lemma, one variable)

A chain `f n` with `(f n)' = f (n+1)` on `[x₀, x]` and `|f n| ≤ K n! rⁿ` there equals its Taylor
series at `x₀` when `|x - x₀| r < 1` (`taylor_chain`). The remainder is bounded by induction on the
order, through the derivative-boundary comparison lemma (`taylor_rem_pos`), and the case `x < x₀`
by reflection.
-/

open Finset Set Filter Topology

namespace Untwisting
namespace Ana

lemma hasDerivAt_poly_sum (c : ℕ → ℝ) (x0 : ℝ) (N : ℕ) (y : ℝ) :
    HasDerivAt (fun y => ∑ n ∈ range (N + 1), (y - x0) ^ n / (n.factorial : ℝ) * c n)
      (∑ m ∈ range N, (y - x0) ^ m / (m.factorial : ℝ) * c (m + 1)) y := by
  have h : ∀ n ∈ range (N + 1), HasDerivAt (fun y => (y - x0) ^ n / (n.factorial : ℝ) * c n)
      ((n : ℝ) * (y - x0) ^ (n - 1) / (n.factorial : ℝ) * c n) y := by
    intro n _
    have := (((hasDerivAt_id' y).sub_const x0).pow n).div_const (n.factorial : ℝ) |>.mul_const (c n)
    convert this using 1; ring
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have := Nat.factorial_pos m
  field_simp

/-- The remainder for `x ≥ x₀`: `|f₀(x) - ∑_{n<N} (x-x₀)ⁿ/n! fₙ(x₀)| ≤ M_N (x-x₀)^N / N!`. -/
lemma taylor_rem_pos (N : ℕ) : ∀ {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {x0 x : ℝ}, x0 ≤ x →
    (∀ n, ∀ y ∈ Icc x0 x, HasDerivAt (f n) (f (n + 1) y) y) →
    (∀ n, ∀ y ∈ Icc x0 x, |f n y| ≤ M n) →
    |f 0 x - ∑ n ∈ range N, (x - x0) ^ n / (n.factorial : ℝ) * f n x0|
      ≤ M N * (x - x0) ^ N / (N.factorial : ℝ) := by
  induction N with
  | zero =>
    intro f M x0 x hx _ hb
    simpa using hb 0 x ⟨hx, le_rfl⟩
  | succ N ih =>
    intro f M x0 x hx hd hb
    set g := fun y => f 0 y - ∑ n ∈ range (N + 1), (y - x0) ^ n / (n.factorial : ℝ) * f n x0
    set g' := fun y => f 1 y - ∑ m ∈ range N, (y - x0) ^ m / (m.factorial : ℝ) * f (m + 1) x0
    have hgd : ∀ y ∈ Icc x0 x, HasDerivAt g (g' y) y := fun y hy =>
      (hd 0 y hy).sub (hasDerivAt_poly_sum (fun n => f n x0) x0 N y)
    have hg0 : g x0 = 0 := by
      simp only [g]
      rw [sum_range_succ']
      simp
    have hbd : ∀ y ∈ Ico x0 x, ‖g' y‖ ≤ M (N + 1) * (y - x0) ^ N / (N.factorial : ℝ) := by
      intro y hy
      have := ih (f := fun n => f (n + 1)) (M := fun n => M (n + 1)) (x0 := x0) (x := y) hy.1
        (fun n z hz => hd (n + 1) z ⟨hz.1, hz.2.trans hy.2.le⟩)
        (fun n z hz => hb (n + 1) z ⟨hz.1, hz.2.trans hy.2.le⟩)
      rw [Real.norm_eq_abs]
      exact this
    have hB : ∀ y, HasDerivAt (fun y => M (N + 1) * (y - x0) ^ (N + 1) / ((N + 1).factorial : ℝ))
        (M (N + 1) * (y - x0) ^ N / (N.factorial : ℝ)) y := by
      intro y
      have := ((((hasDerivAt_id' y).sub_const x0).pow (N + 1)).const_mul (M (N + 1))).div_const
        ((N + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have := Nat.factorial_pos N
      field_simp
    have hcont : ContinuousOn g (Icc x0 x) := fun y hy => (hgd y hy).continuousAt.continuousWithinAt
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
      (fun y hy => (hgd y (Ico_subset_Icc_self hy)).hasDerivWithinAt) (B := fun y => M (N + 1)
        * (y - x0) ^ (N + 1) / ((N + 1).factorial : ℝ))
      (by simp [hg0]) hB hbd ⟨hx, le_rfl⟩
    rw [Real.norm_eq_abs] at this
    exact this

/-- **Taylor's series for a chain with factorial bounds.** -/
theorem taylor_chain {f : ℕ → ℝ → ℝ} {x0 x K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hd : ∀ n, ∀ y ∈ uIcc x0 x, HasDerivAt (f n) (f (n + 1) y) y)
    (hb : ∀ n, ∀ y ∈ uIcc x0 x, |f n y| ≤ K * (n.factorial : ℝ) * r ^ n)
    (hxr : |x - x0| * r < 1) :
    HasSum (fun n => (x - x0) ^ n / (n.factorial : ℝ) * f n x0) (f 0 x) := by
  set q := |x - x0| * r
  have hq0 : 0 ≤ q := by positivity
  -- the remainder estimate in both directions
  have hrem : ∀ N, |f 0 x - ∑ n ∈ range N, (x - x0) ^ n / (n.factorial : ℝ) * f n x0| ≤ K * q ^ N := by
    intro N
    have hfac : ∀ N : ℕ, K * (N.factorial : ℝ) * r ^ N * |x - x0| ^ N / (N.factorial : ℝ)
        = K * q ^ N := fun N => by
      have := Nat.factorial_pos N; simp only [q]; field_simp; ring
    rcases le_total x0 x with hx | hx
    · have h := taylor_rem_pos N (M := fun n => K * (n.factorial : ℝ) * r ^ n) hx
        (fun n y hy => hd n y (by rwa [uIcc_of_le hx])) (fun n y hy => hb n y (by rwa [uIcc_of_le hx]))
      rw [← hfac N, abs_of_nonneg (by linarith : 0 ≤ x - x0)]
      simpa [mul_div_assoc] using h
    · -- reflect: `g n y = (-1)ⁿ f n (2x₀ - y)`
      set g : ℕ → ℝ → ℝ := fun n y => (-1) ^ n * f n (2 * x0 - y)
      have hx' : x0 ≤ 2 * x0 - x := by linarith
      have hmem : ∀ y ∈ Icc x0 (2 * x0 - x), 2 * x0 - y ∈ uIcc x0 x := by
        intro y hy; rw [uIcc_of_ge hx]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h := taylor_rem_pos N (f := g) (M := fun n => K * (n.factorial : ℝ) * r ^ n) hx'
        (fun n y hy => by
          have := ((hd n (2 * x0 - y) (hmem y hy)).comp y ((hasDerivAt_id' y).const_sub (2 * x0)))
          have h2 : HasDerivAt (g n) ((-1 : ℝ) ^ n * (f (n + 1) (2 * x0 - y) * -1)) y := by
            simpa [g, Function.comp_def] using this.const_mul ((-1 : ℝ) ^ n)
          convert h2 using 1
          simp only [g, pow_succ]; ring)
        (fun n y hy => by
          simp only [g, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hb n _ (hmem y hy))
      have e1 : g 0 (2 * x0 - x) = f 0 x := by
        simp only [g, pow_zero, one_mul]; congr 1; ring
      have e2 : ∀ n, (2 * x0 - x - x0) ^ n / (n.factorial : ℝ) * g n x0
          = (x - x0) ^ n / (n.factorial : ℝ) * f n x0 := by
        intro n; simp only [g]
        rw [show 2 * x0 - x0 = x0 by ring, show 2 * x0 - x - x0 = -(x - x0) by ring, neg_pow]
        have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination ((x - x0) ^ n / (n.factorial : ℝ) * f n x0) * this
      simp only [e1, e2] at h
      rw [← hfac N, abs_of_nonpos (by linarith : x - x0 ≤ 0)]
      rw [show 2 * x0 - x - x0 = -(x - x0) by ring] at h
      simpa [mul_div_assoc] using h
  -- summability and the limit
  have hsum : Summable fun n => (x - x0) ^ n / (n.factorial : ℝ) * f n x0 := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hxr).mul_left K) fun n => ?_
    have h1 := hb n x0 left_mem_uIcc
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hf := Nat.factorial_pos n
    calc |x - x0| ^ n / (n.factorial : ℝ) * |f n x0|
        ≤ |x - x0| ^ n / (n.factorial : ℝ) * (K * (n.factorial : ℝ) * r ^ n) := by gcongr
      _ = K * q ^ n := by simp only [q]; field_simp; ring
  rw [hsum.hasSum_iff_tendsto_nat]
  have hlim : Tendsto (fun N => K * q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hxr).const_mul K
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hrem N

end Ana
end Untwisting
