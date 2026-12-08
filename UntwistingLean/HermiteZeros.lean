import Mathlib
import UntwistingLean.Hermite
import UntwistingLean.ArgumentPrinciple

/-!
# One zero near each scaled Hermite zero (`lem:zeros`, second item)

* `heatPoly_factor`: `H_k(z, -s²/2) = ∏_j (z - s h_j)`, from `heatPoly_eq_hermite` and the
  factorisation of `He_k` over its real zeros;
* `one_zero_near`: if `ψ` is analytic on the closed disc of radius `η|s|` about `w = p + s h`,
  where `h` is a zero of `He_k` at distance `> η` from the others, and
  `|ψ - a H_k(· - p, -s²/2)| < |a H_k(· - p, -s²/2)|` on its boundary circle, then `ψ` has exactly
  one zero in the disc (Rouché against `a H_k`, which there is `(z - w)` times a zero-free factor).
  With `s = √(2T)` this is the statement at `σ = -T`, with `s = i√(2T)` the one at `σ = +T`.
  The closeness hypothesis is what `lem:heatpoly` provides.
-/

open Complex Metric Set Filter Topology Polynomial

namespace Untwisting

/-- `H_k(z, -s²/2) = ∏_j (z - s h_j)`. -/
theorem heatPoly_factor (k : ℕ) {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    heatPoly k z (-s ^ 2 / 2) = ∏ h ∈ hroots k, (z - s * h) := by
  have e : s ^ k = ∏ _h ∈ hroots k, s := by rw [Finset.prod_const, hroots_card]
  rw [heatPoly_eq_hermite k hs, aeval_hermite_eq_prod, e, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro h _
  field_simp

/-- Exactly one zero of `ψ` in the disc of radius `η|s|` about `p + s h`. -/
theorem one_zero_near {ψ : ℂ → ℂ} {k : ℕ} {s a p : ℂ} (hs : s ≠ 0) (ha : a ≠ 0) {h : ℝ}
    (hh : h ∈ hroots k) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ h' ∈ hroots k, h' ≠ h → η < |h' - h|)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall (p + s * h) (η * ‖s‖)))
    (hclose : ∀ z ∈ sphere (p + s * h) (η * ‖s‖),
      ‖ψ z - a * heatPoly k (z - p) (-s ^ 2 / 2)‖ < ‖a * heatPoly k (z - p) (-s ^ 2 / 2)‖) :
    zeroCount ψ (p + s * h) (η * ‖s‖) = 1 := by
  set w := p + s * h
  have hρ : 0 < η * ‖s‖ := mul_pos hη (norm_pos_iff.2 hs)
  set q : ℂ → ℂ := fun z => a * ∏ h' ∈ (hroots k).erase h, (z - p - s * h')
  have hg : (fun z => a * heatPoly k (z - p) (-s ^ 2 / 2)) = fun z => (z - w) * q z := by
    funext z
    simp only [heatPoly_factor k hs, q, w]
    rw [← Finset.mul_prod_erase _ _ hh]
    ring_nf
  have hqd : Differentiable ℂ q :=
    (differentiable_const a).mul (Differentiable.fun_finsetProd fun h' _ =>
      ((differentiable_id.sub_const p).sub_const _))
  have hq : AnalyticOnNhd ℂ q (closedBall w (η * ‖s‖)) := fun z _ => hqd.analyticAt z
  have hq0 : ∀ z ∈ closedBall w (η * ‖s‖), q z ≠ 0 := by
    intro z hz
    refine mul_ne_zero ha (Finset.prod_ne_zero_iff.2 fun h' hh' => ?_)
    have hne := (Finset.mem_erase.1 hh').1
    have hgap := hsep h' (Finset.mem_erase.1 hh').2 hne
    intro h0
    have e : z - w = s * ((h' : ℂ) - h) := by simp only [w]; linear_combination h0
    have hz' : ‖z - w‖ ≤ η * ‖s‖ := by rw [← dist_eq_norm]; exact hz
    rw [e, norm_mul, mul_comm] at hz'
    have : ‖((h' : ℂ) - h)‖ = |h' - h| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at hz'
    have := le_of_mul_le_mul_right hz' (norm_pos_iff.2 hs)
    linarith
  have hgA : AnalyticOnNhd ℂ (fun z => (z - w) * q z) (closedBall w (η * ‖s‖)) := fun z hz =>
    (analyticAt_id.sub analyticAt_const).mul (hq z hz)
  have hr := rouche hρ hψ hgA (fun z hz => by
    have := hclose z hz
    rw [show a * heatPoly k (z - p) (-s ^ 2 / 2) = (z - w) * q z from congrFun hg z] at this
    exact this)
  rw [hr]
  exact zeroCount_simple hρ hq hq0 (mem_ball_self hρ)

/-- `|He_k|` has a positive minimum on a circle of radius `η` about a zero `h` that is `η`-isolated. -/
theorem hermite_min_on_circle {k : ℕ} {h : ℝ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ h' ∈ hroots k, h' ≠ h → η < |h' - h|) :
    ∃ m > 0, ∀ x ∈ sphere (h : ℂ) η, m ≤ ‖aeval x (hermite k)‖ := by
  have hne : ∀ x ∈ sphere (h : ℂ) η, aeval x (hermite k) ≠ 0 := by
    intro x hx h0
    obtain ⟨h', hh', rfl⟩ := aeval_hermite_eq_zero_iff.1 h0
    have hd : |h' - h| = η := by
      rw [mem_sphere, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hx
      exact hx
    by_cases heq : h' = h
    · rw [heq, sub_self, abs_zero] at hd; linarith
    · linarith [hsep h' hh' heq]
  have hcont : Continuous fun x : ℂ => ‖aeval x (hermite k)‖ :=
    (Polynomial.continuous_aeval _).norm
  have hnem : (sphere (h : ℂ) η).Nonempty := ⟨(h : ℂ) + η, by simp [abs_of_pos hη]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (h : ℂ) η).exists_isMinOn hnem hcont.continuousOn
  exact ⟨‖aeval x₀ (hermite k)‖, norm_pos_iff.2 (hne x₀ hx₀),
    fun x hx => isMinOn_iff.1 hmin x hx⟩

/-- The scaled lower bound: `|H_k(z - p, -s²/2)| ≥ |s|^k m` on the circle of radius `η|s|`
about `p + s h`. -/
theorem heatPoly_lower {k : ℕ} {s p : ℂ} (hs : s ≠ 0) {h η m : ℝ}
    (hm : ∀ x ∈ sphere (h : ℂ) η, m ≤ ‖aeval x (hermite k)‖) :
    ∀ z ∈ sphere (p + s * h) (η * ‖s‖), ‖s‖ ^ k * m ≤ ‖heatPoly k (z - p) (-s ^ 2 / 2)‖ := by
  intro z hz
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hx : (z - p) / s ∈ sphere (h : ℂ) η := by
    rw [mem_sphere, dist_eq_norm] at hz ⊢
    have e : (z - p) / s - h = (z - (p + s * h)) / s := by field_simp; ring
    rw [e, norm_div, hz]
    field_simp
  rw [heatPoly_eq_hermite k hs, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hm _ hx) (by positivity)

/-- `lem:zeros`, second item, in the paper's form: if the error is below `|a| |s|^k m` on the
circle, `ψ` has exactly one zero in the disc. -/
theorem one_zero_near' {ψ : ℂ → ℂ} {k : ℕ} {s a p : ℂ} (hs : s ≠ 0) (ha : a ≠ 0) {h : ℝ}
    (hh : h ∈ hroots k) {η m : ℝ} (hη : 0 < η)
    (hsep : ∀ h' ∈ hroots k, h' ≠ h → η < |h' - h|)
    (hm : ∀ x ∈ sphere (h : ℂ) η, m ≤ ‖aeval x (hermite k)‖)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall (p + s * h) (η * ‖s‖)))
    (herr : ∀ z ∈ sphere (p + s * h) (η * ‖s‖),
      ‖ψ z - a * heatPoly k (z - p) (-s ^ 2 / 2)‖ < ‖a‖ * (‖s‖ ^ k * m)) :
    zeroCount ψ (p + s * h) (η * ‖s‖) = 1 :=
  one_zero_near hs ha hh hη hsep hψ fun z hz => by
    have := heatPoly_lower (p := p) hs hm z hz
    rw [norm_mul]
    exact lt_of_lt_of_le (herr z hz) (mul_le_mul_of_nonneg_left this (norm_nonneg a))

end Untwisting
