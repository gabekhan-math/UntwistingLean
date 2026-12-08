import Mathlib
import UntwistingLean.ArgumentPrinciple
import UntwistingLean.Horiz
import UntwistingLean.HermiteZeros

/-!
# Zero counts of products, and the `k` zeros of a cluster (`lem:zeros`, first item)

* `zeroCount_prod`: `∏_{i ∈ s} (z - w_i) · h(z)`, with `h` zero-free and all `w_i` in the open disc,
  has zero count `|s|` (the argument principle; `hasDerivAt_prod_sub`).
* `k_zeros`: if `|ψ - a H_k(· - p, -s²/2)| < |a H_k(· - p, -s²/2)|` on a circle `|z - c| = R`
  enclosing all the points `p + s h_j`, then `ψ` has exactly `k` zeros in the disc (Rouché against
  `a H_k = a ∏ (z - p - s h_j)`).
-/

open Complex Metric Set Filter Topology Polynomial Real

namespace Untwisting

/-- The zero count of `∏ (z - w_i) · h`. -/
theorem zeroCount_prod {ι : Type*} (s : Finset ι) (w : ι → ℂ) {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hh : AnalyticOnNhd ℂ h (closedBall c R))
    (hh0 : ∀ z ∈ closedBall c R, h z ≠ 0) (hw : ∀ i ∈ s, w i ∈ ball c R) :
    zeroCount (fun z => (∏ i ∈ s, (z - w i)) * h z) c R = s.card := by
  have hwz : ∀ z ∈ sphere c R, ∀ i ∈ s, z ≠ w i := fun z hz i hi h0 => by
    have := hw i hi
    rw [← h0, mem_ball, mem_sphere.1 hz] at this
    exact lt_irrefl _ this
  have hpoly : Differentiable ℂ (fun z => ∏ i ∈ s, (z - w i)) :=
    Differentiable.fun_finsetProd fun i _ => differentiable_id.sub_const _
  have hf : AnalyticOnNhd ℂ (fun z => (∏ i ∈ s, (z - w i)) * h z) (closedBall c R) :=
    fun z hz => (hpoly.analyticAt z).mul (hh z hz)
  have hne : ∀ z ∈ sphere c R, (∏ i ∈ s, (z - w i)) * h z ≠ 0 := fun z hz =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hwz z hz i hi))
      (hh0 z (sphere_subset_closedBall hz))
  have hAP := argument_principle hR hf hne
  have heq : EqOn (fun z => deriv (fun z => (∏ i ∈ s, (z - w i)) * h z) z
        / ((∏ i ∈ s, (z - w i)) * h z))
      (fun z => (∑ i ∈ s, (z - w i)⁻¹) + deriv h z / h z) (sphere c R) := by
    intro z hz
    have hd : HasDerivAt (fun z => (∏ i ∈ s, (z - w i)) * h z) _ z :=
      (hasDerivAt_prod_sub s w (hwz z hz)).mul
        (hh z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt
    simp only
    rw [hd.deriv]
    have h1 : ∏ i ∈ s, (z - w i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hwz z hz i hi)
    have h2 := hh0 z (sphere_subset_closedBall hz)
    field_simp
  rw [circleIntegral.integral_congr hR.le heq] at hAP
  have hc1 : ∀ i ∈ s, ContinuousOn (fun z => (z - w i)⁻¹) (sphere c R) := fun i hi =>
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hwz z hz i hi)
  have hc2 : ContinuousOn (fun z => deriv h z / h z) (closedBall c R) := fun z hz =>
    ((hh z hz).deriv.continuousAt.div (hh z hz).continuousAt (hh0 z hz)).continuousWithinAt
  rw [circleIntegral.integral_add ((continuousOn_finsetSum s hc1).circleIntegrable hR.le)
    ((hc2.mono sphere_subset_closedBall).circleIntegrable hR.le),
    circleIntegral.integral_fun_sum (fun i hi => (hc1 i hi).circleIntegrable hR.le),
    Finset.sum_congr rfl (fun i hi => circleIntegral.integral_sub_inv_of_mem_ball (hw i hi)),
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty hc2
      fun z hz => ((hh z (ball_subset_closedBall hz.1)).deriv.differentiableAt.div
        (hh z (ball_subset_closedBall hz.1)).differentiableAt
        (hh0 z (ball_subset_closedBall hz.1))), add_zero, Finset.sum_const, nsmul_eq_mul]
    at hAP
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : ((zeroCount (fun z => (∏ i ∈ s, (z - w i)) * h z) c R : ℤ) : ℂ) = (s.card : ℂ) := by
    have e := hAP.symm
    rw [mul_comm (s.card : ℂ)] at e
    exact mul_left_cancel₀ h2pi e
  exact_mod_cast this

/-- `lem:zeros`, first item: `k` zeros in a disc enclosing the cluster. -/
theorem k_zeros {ψ : ℂ → ℂ} {k : ℕ} {s a p c : ℂ} (hs : s ≠ 0) (ha : a ≠ 0) {R : ℝ}
    (hR : 0 < R) (hin : ∀ h ∈ hroots k, p + s * h ∈ ball c R)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall c R))
    (hclose : ∀ z ∈ sphere c R,
      ‖ψ z - a * heatPoly k (z - p) (-s ^ 2 / 2)‖ < ‖a * heatPoly k (z - p) (-s ^ 2 / 2)‖) :
    zeroCount ψ c R = k := by
  have hg : (fun z => a * heatPoly k (z - p) (-s ^ 2 / 2))
      = fun z => (∏ h ∈ hroots k, (z - (p + s * h))) * a := by
    funext z
    rw [heatPoly_factor k hs, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro h _
    ring
  have hgA : AnalyticOnNhd ℂ (fun z => (∏ h ∈ hroots k, (z - (p + s * h))) * a)
      (closedBall c R) := fun z _ =>
    ((Differentiable.fun_finsetProd fun h _ => differentiable_id.sub_const _).analyticAt z).mul
      analyticAt_const
  have hr := rouche hR hψ hgA (fun z hz => by
    have := hclose z hz
    rwa [show a * heatPoly k (z - p) (-s ^ 2 / 2)
      = (∏ h ∈ hroots k, (z - (p + s * h))) * a from congrFun hg z] at this)
  rw [hr, zeroCount_prod (hroots k) (fun h => p + s * h) hR
    (fun _ _ => analyticAt_const) (fun _ _ => ha) hin, hroots_card]

end Untwisting
