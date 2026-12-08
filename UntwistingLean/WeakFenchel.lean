import Mathlib

/-!
# A weak Fenchel theorem: a closed curve has total curvature at least `1`

`weak_fenchel`: let `T` be a unit tangent field along a closed curve, parametrised by `x ∈ [0, 1]`
with speed `ν > 0`, with `|T_x| = ν κ`, and closing up: `∫₀¹ ν T dx = 0`. Then
`K = ∫₀¹ κ ν dx ≥ 1`. (Fenchel's theorem gives `2π`; the argument only needs a positive lower
bound.) Proof: with `e = T(0)`, `|T(x) - e| ≤ ∫ |T_x| ≤ K`, so `⟨e, T⟩ ≥ 1 - K` everywhere, and
`0 = ⟨e, ∫ ν T⟩ ≥ (1 - K) ∫ ν`.
-/

open MeasureTheory Set Real

namespace Untwisting

theorem weak_fenchel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T T' : ℝ → E} {ν κ : ℝ → ℝ} (hT : ∀ x, ‖T x‖ = 1) (hTd : ∀ x, HasDerivAt T (T' x) x)
    (hT' : ∀ x, ‖T' x‖ = ν x * κ x) (hcT' : Continuous T') (hν : ∀ x, 0 < ν x)
    (hcν : Continuous ν) (hcκ : Continuous κ) (hclosed : ∫ x in (0 : ℝ)..1, ν x • T x = 0) :
    1 ≤ ∫ x in (0 : ℝ)..1, κ x * ν x := by
  set K := ∫ x in (0 : ℝ)..1, κ x * ν x
  have hcT : Continuous T := continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt
  have hκν : ∀ x, 0 ≤ κ x * ν x := fun x => by
    rw [mul_comm, ← hT' x]; exact norm_nonneg _
  -- `|T(x) - T(0)| ≤ K`
  have hdist : ∀ x ∈ Icc (0 : ℝ) 1, ‖T x - T 0‖ ≤ K := by
    intro x hx
    have e : T x - T 0 = ∫ y in (0 : ℝ)..x, T' y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hTd y)
        (hcT'.intervalIntegrable 0 x)).symm
    rw [e]
    calc ‖∫ y in (0 : ℝ)..x, T' y‖ ≤ ∫ y in (0 : ℝ)..x, ‖T' y‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ = ∫ y in (0 : ℝ)..x, κ y * ν y := by
          congr 1; funext y; rw [hT' y, mul_comm]
      _ ≤ K := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Filter.Eventually.of_forall fun y => hκν y)
          ((hcκ.mul hcν).intervalIntegrable 0 1)
  -- `⟨T(0), T(x)⟩ ≥ 1 - K`
  have hinner : ∀ x ∈ Icc (0 : ℝ) 1, 1 - K ≤ inner ℝ (T 0) (T x) := by
    intro x hx
    have e : inner ℝ (T 0) (T x) = inner ℝ (T 0) (T 0) + inner ℝ (T 0) (T x - T 0) := by
      rw [← inner_add_right, add_sub_cancel]
    rw [e, real_inner_self_eq_norm_sq, hT 0, one_pow]
    have h1 := abs_real_inner_le_norm (T 0) (T x - T 0)
    rw [hT 0, one_mul] at h1
    have h2 := hdist x hx
    linarith [neg_abs_le (inner ℝ (T 0) (T x - T 0))]
  -- `∫ ν ⟨T(0), T⟩ = 0`
  have hcI : Continuous fun x => ν x * inner ℝ (T 0) (T x) :=
    hcν.mul (continuous_const.inner hcT)
  have h0 : ∫ x in (0 : ℝ)..1, ν x * inner ℝ (T 0) (T x) = 0 := by
    have hint : IntegrableOn (fun x => ν x • T x) (Ioc 0 1) :=
      ((hcν.smul hcT).intervalIntegrable 0 1).1
    have := integral_inner (𝕜 := ℝ) hint (T 0)
    rw [← intervalIntegral.integral_of_le zero_le_one (f := fun x => ν x • T x), hclosed,
      inner_zero_right] at this
    calc ∫ x in (0 : ℝ)..1, ν x * inner ℝ (T 0) (T x)
        = ∫ x in Ioc (0 : ℝ) 1, inner ℝ (T 0) (ν x • T x) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          congr 1; funext x; rw [real_inner_smul_right]
      _ = 0 := this
  -- compare
  have hmono : ∫ x in (0 : ℝ)..1, ν x * (1 - K) ≤ ∫ x in (0 : ℝ)..1, ν x * inner ℝ (T 0) (T x) :=
    intervalIntegral.integral_mono_on zero_le_one ((hcν.mul continuous_const).intervalIntegrable _ _)
      (hcI.intervalIntegrable _ _) fun x hx => mul_le_mul_of_nonneg_left (hinner x hx) (hν x).le
  rw [h0, intervalIntegral.integral_mul_const] at hmono
  have hL : 0 < ∫ x in (0 : ℝ)..1, ν x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcν.intervalIntegrable 0 1)
      (fun x _ => hν x) zero_lt_one
  nlinarith

end Untwisting
