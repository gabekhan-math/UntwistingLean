import Mathlib
import UntwistingLean.ModelWindow

/-!
# The future-gap formula (`lem:futuregap`)

In the linear model, `Y(·, h)` is the heat flow of the initial profile `Y₀ = Y(·, 0)`, so the gap at
time `h` is `g(h) = -Y(0,h) = -∫ G_h Y₀`, with `G_h(s) = e^{-s²/4h}/√(4πh)`. We take this
representation as the definition of the model's gap. (It is the standard solution formula; the
uniqueness of polynomially growing solutions of the heat equation is not in Mathlib.)

With the normal form `Y₀(0) = -d`, `Y₀'(0) = 0`, the profile `ζ = s Y₀' - Y₀`, its even part `ζ_e` and
`W = (ζ_e - d)/s²`:
`g(h) = d - ∫ W Φ_h`, with `Φ_h(s) = √(h/π) e^{-s²/4h}`.

Proof. Only the even part `Y_e` of `Y₀` matters, and `∫ G_h = 1`, so `g(h) = d - ∫ G_h (Y_e + d)`.
Both integrands are even. On `(0, ∞)` put `q = (Y_e + d)/s`; then `q' = W`, `q(0⁺) = 0`, and
`s G_h = -Φ_h'`. Integrating by parts, `∫_{s>0} G_h (Y_e + d) = -∫ Φ_h' q = ∫ Φ_h W`. The paper
instead swaps the order of integration; the integration by parts is the same computation.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

/-- The heat kernel `G_h(s) = e^{-s²/4h} / √(4πh)`. -/
noncomputable def heatKernel (h s : ℝ) : ℝ := exp (-(1 / (4 * h)) * s ^ 2) / √(4 * π * h)

lemma integral_heatKernel {h : ℝ} (hh : 0 < h) : ∫ s, heatKernel h s = 1 := by
  unfold heatKernel
  rw [integral_div, integral_gaussian]
  have : π / (1 / (4 * h)) = 4 * π * h := by field_simp
  rw [this, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

lemma integrable_heatKernel {h : ℝ} (hh : 0 < h) : Integrable (heatKernel h) :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * h))).div_const _

lemma heatKernel_neg (h s : ℝ) : heatKernel h (-s) = heatKernel h s := by
  simp [heatKernel]

lemma Phi_neg (h s : ℝ) : Phi h (-s) = Phi h s := by simp [Phi]

/-- `Φ_h' = -s G_h`. -/
lemma hasDerivAt_Phi {h : ℝ} (hh : 0 < h) (s : ℝ) :
    HasDerivAt (Phi h) (-(s * heatKernel h s)) s := by
  unfold Phi heatKernel
  have h1 : HasDerivAt (fun s : ℝ => -(1 / (4 * h)) * s ^ 2) (-(1 / (4 * h)) * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (-(1 / (4 * h)))
  have := (h1.exp).const_mul (√(h / π))
  convert this using 1
  have hπ : 0 < π := pi_pos
  rw [Real.sqrt_div hh.le, show (4 : ℝ) * π * h = 2 ^ 2 * (π * h) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hπ.le]
  have : 0 < √h := Real.sqrt_pos.mpr hh
  have : 0 < √π := Real.sqrt_pos.mpr hπ
  have hsq : √h ^ 2 = h := Real.sq_sqrt hh.le
  field_simp
  rw [hsq]; ring

/-- `lem:futuregap`. -/
theorem futuregap {d h : ℝ} {Y₀ Y₀' : ℝ → ℝ} (hh : 0 < h)
    (hY : ∀ s, HasDerivAt Y₀ (Y₀' s) s) (hY0 : Y₀ 0 = -d) (hY'0 : Y₀' 0 = 0)
    (hGY : Integrable (fun s => heatKernel h s * Y₀ s))
    (hWΦ : Integrable (fun s => ((s * Y₀' s - Y₀ s + ((-s) * Y₀' (-s) - Y₀ (-s))) / 2 - d) / s ^ 2
      * Phi h s))
    (hinf : Tendsto (fun s => Phi h s * (((Y₀ s + Y₀ (-s)) / 2 + d) / s)) atTop (𝓝 0)) :
    -∫ s, heatKernel h s * Y₀ s
      = d - ∫ s, ((s * Y₀' s - Y₀ s + ((-s) * Y₀' (-s) - Y₀ (-s))) / 2 - d) / s ^ 2 * Phi h s := by
  set Ye : ℝ → ℝ := fun s => (Y₀ s + Y₀ (-s)) / 2
  set W : ℝ → ℝ := fun s => ((s * Y₀' s - Y₀ s + ((-s) * Y₀' (-s) - Y₀ (-s))) / 2 - d) / s ^ 2
  set q : ℝ → ℝ := fun s => (Ye s + d) / s
  have hG := integrable_heatKernel hh
  -- `∫ G Y₀ = ∫ G Y_e`, since `G` is even
  have hGYneg : Integrable (fun s => heatKernel h s * Y₀ (-s)) := by
    have := hGY.comp_neg
    simpa [heatKernel_neg] using this
  have hneg : ∫ s, heatKernel h s * Y₀ (-s) = ∫ s, heatKernel h s * Y₀ s := by
    rw [← integral_neg_eq_self (fun s => heatKernel h s * Y₀ s)]
    simp [heatKernel_neg]
  have hGYe : Integrable (fun s => heatKernel h s * (Ye s + d)) := by
    have := ((hGY.add hGYneg).div_const 2).add (hG.mul_const d)
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [Ye, Pi.add_apply]; ring
  have hstep1 : ∫ s, heatKernel h s * (Ye s + d) = (∫ s, heatKernel h s * Y₀ s) + d := by
    have e : (fun s => heatKernel h s * (Ye s + d))
        = fun s => (heatKernel h s * Y₀ s + heatKernel h s * Y₀ (-s)) / 2 + heatKernel h s * d := by
      funext s; simp only [Ye]; ring
    have i2 : Integrable (fun s => heatKernel h s * Y₀ s + heatKernel h s * Y₀ (-s)) :=
      hGY.add hGYneg
    have i1 : Integrable (fun s => (heatKernel h s * Y₀ s + heatKernel h s * Y₀ (-s)) / 2) :=
      i2.div_const 2
    rw [e, integral_add i1 (hG.mul_const d), integral_div,
      integral_add hGY hGYneg, hneg, integral_mul_const, integral_heatKernel hh]
    ring
  -- reduce both integrals to `(0, ∞)`
  have heven1 : ∫ s, heatKernel h s * (Ye s + d) = 2 * ∫ s in Ioi 0, heatKernel h s * (Ye s + d) := by
    rw [← integral_comp_abs (f := fun s => heatKernel h s * (Ye s + d))]
    congr 1; ext s
    rcases abs_choice s with hs | hs <;> rw [hs]
    simp only [Ye, heatKernel_neg, neg_neg]; ring
  have heven2 : ∫ s, W s * Phi h s = 2 * ∫ s in Ioi 0, W s * Phi h s := by
    rw [← integral_comp_abs (f := fun s => W s * Phi h s)]
    congr 1; ext s
    rcases abs_choice s with hs | hs <;> rw [hs]
    simp only [W, Phi_neg, neg_neg, neg_sq]; ring
  -- integration by parts on `(0, ∞)`
  have hq : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q (W s) s := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_Ioi.mp hs).ne'
    have hYe : HasDerivAt Ye ((Y₀' s - Y₀' (-s)) / 2) s := by
      have h1 := (hY (-s)).comp s (hasDerivAt_neg s)
      have := ((hY s).add h1).div_const 2
      exact this.congr_deriv (by ring)
    have := ((hYe.add_const d).div (hasDerivAt_id s) hs0)
    refine this.congr_deriv ?_
    simp only [W, Ye, id]
    field_simp
    ring
  have h0 : Tendsto (fun s => Phi h s * q s) (𝓝[>] 0) (𝓝 0) := by
    -- `q(s) → Y_e'(0) = 0`, since `Y_e(0) = -d`
    have hYe0 : HasDerivAt Ye 0 0 := by
      have h1 := (hY (-0)).comp 0 (hasDerivAt_neg 0)
      have := ((hY 0).add h1).div_const 2
      refine this.congr_deriv ?_
      simp [hY'0]
    have hslope := hYe0.tendsto_slope_zero_right
    have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [q, Ye, zero_add, neg_zero, hY0, smul_eq_mul]
      field_simp
      ring
    have hΦ : Tendsto (Phi h) (𝓝[>] 0) (𝓝 (Phi h 0)) :=
      (hasDerivAt_Phi hh 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hΦ.mul hq0
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := Phi h) (u' := fun s => -(s * heatKernel h s)) (v := q) (v' := W)
    (fun s _ => hasDerivAt_Phi hh s) hq
    (by
      refine (hWΦ.integrableOn).congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply]; ring)
    (by
      refine (hGYe.neg.integrableOn).congr_fun (fun s hs => ?_) measurableSet_Ioi
      have hs0 : s ≠ 0 := (mem_Ioi.mp hs).ne'
      simp only [Pi.mul_apply, Pi.neg_apply, q]
      field_simp)
    h0 hinf
  have hmid : ∫ s in Ioi 0, W s * Phi h s = ∫ s in Ioi 0, heatKernel h s * (Ye s + d) := by
    have e1 : ∫ s in Ioi (0 : ℝ), W s * Phi h s = ∫ s in Ioi (0 : ℝ), Phi h s * W s := by
      congr 1; ext s; ring
    have e2 : ∫ s in Ioi (0 : ℝ), -(s * heatKernel h s) * q s
        = -∫ s in Ioi (0 : ℝ), heatKernel h s * (Ye s + d) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs0 : s ≠ 0 := (mem_Ioi.mp hs).ne'
      simp only [q]
      field_simp
    rw [e1, hparts, e2]
    ring
  rw [heven2, hmid, ← heven1, hstep1]
  ring

end Untwisting
