import Mathlib

/-!
# Persistence of total curvature: the diffusion term (`lem:persist`)

At a fixed time, in a material coordinate `x` with arclength density `ν` (`ds = ν dx`), let `S` be
signed arclength from `q` (`S_x = ν`), and let `[a, b]` be the window `|S| ≤ R`, so `S(a) = -R` and
`S(b) = R`. With the weight `φ = 1 - S²/R²` and `κ_x = ν κ_s`, `(κ_s)_x = ν κ_ss`:
`∫_a^b φ κ_ss ν dx = (2/R)(κ(a) + κ(b)) - (2/R²) ∫_a^b κ ν dx ≥ -(2/R²) ∫_a^b κ ν dx`.
This is the paper's "integrate by parts twice": the weight vanishes at the ends, so the moving
endpoints contribute only the nonnegative boundary term `(2/R)(κ(a) + κ(b))`.
-/

open Set intervalIntegral

namespace Untwisting

theorem persist_diffusion {S ν κ κs κss : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hSa : S a = -R) (hSb : S b = R)
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (ν x) x)
    (hκ : ∀ x ∈ uIcc a b, HasDerivAt κ (ν x * κs x) x)
    (hκs : ∀ x ∈ uIcc a b, HasDerivAt κs (ν x * κss x) x)
    (hcν : ContinuousOn ν (uIcc a b)) (hcκ : ContinuousOn κ (uIcc a b))
    (hcκs : ContinuousOn κs (uIcc a b)) (hcκss : ContinuousOn κss (uIcc a b))
    (hκa : 0 ≤ κ a) (hκb : 0 ≤ κ b) :
    -(2 / R ^ 2) * ∫ x in a..b, κ x * ν x
      ≤ ∫ x in a..b, (1 - S x ^ 2 / R ^ 2) * (ν x * κss x) := by
  have hcS : ContinuousOn S (uIcc a b) := fun x hx => (hS x hx).continuousAt.continuousWithinAt
  -- the weight and its derivative
  have hφ : ∀ x ∈ uIcc a b, HasDerivAt (fun x => 1 - S x ^ 2 / R ^ 2) (-(2 * S x * ν x) / R ^ 2) x := by
    intro x hx
    have := ((hS x hx).pow 2).div_const (R ^ 2)
    refine (this.const_sub 1).congr_deriv ?_
    push_cast; ring
  -- first integration by parts: `∫ φ (κ_s)' = [φ κ_s] - ∫ φ' κ_s`, and `φ = 0` at the ends
  have h1 := integral_mul_deriv_eq_deriv_mul (u := fun x => 1 - S x ^ 2 / R ^ 2)
    (u' := fun x => -(2 * S x * ν x) / R ^ 2) (v := κs) (v' := fun x => ν x * κss x) hφ hκs
    ((((continuousOn_const.mul hcS).mul hcν).neg.div_const (R ^ 2)).intervalIntegrable)
    ((hcν.mul hcκss).intervalIntegrable)
  rw [hSa, hSb] at h1
  simp only [neg_sq, div_self (pow_ne_zero 2 hR.ne'), sub_self, zero_mul, sub_zero] at h1
  -- second integration by parts: `∫ (2S/R²) κ' = [(2S/R²) κ] - ∫ (2ν/R²) κ`
  have hψ : ∀ x ∈ uIcc a b, HasDerivAt (fun x => 2 * S x / R ^ 2) (2 * ν x / R ^ 2) x := by
    intro x hx
    exact (((hS x hx).const_mul 2).div_const (R ^ 2))
  have h2 := integral_mul_deriv_eq_deriv_mul (u := fun x => 2 * S x / R ^ 2)
    (u' := fun x => 2 * ν x / R ^ 2) (v := κ) (v' := fun x => ν x * κs x) hψ hκ
    (((continuousOn_const.mul hcν).div_const _).intervalIntegrable)
    ((hcν.mul hcκs).intervalIntegrable)
  rw [hSa, hSb] at h2
  -- combine
  have e1 : ∫ x in a..b, -(2 * S x * ν x) / R ^ 2 * κs x
      = -∫ x in a..b, 2 * S x / R ^ 2 * (ν x * κs x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  have e2 : ∫ x in a..b, 2 * ν x / R ^ 2 * κ x = 2 / R ^ 2 * ∫ x in a..b, κ x * ν x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  rw [e1] at h1
  rw [e2] at h2
  have hb : 0 ≤ 2 * R / R ^ 2 * κ b - 2 * -R / R ^ 2 * κ a := by
    have h0 : 0 ≤ 2 * R / R ^ 2 := by positivity
    rw [show 2 * R / R ^ 2 * κ b - 2 * -R / R ^ 2 * κ a = 2 * R / R ^ 2 * (κ b + κ a) by ring]
    exact mul_nonneg h0 (add_nonneg hκb hκa)
  linarith

end Untwisting
