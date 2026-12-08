import Mathlib
import UntwistingLean.EntropyIdentity

/-!
# The entropy identity (`lem:entropy`) for a closed curve

In a material coordinate `x` of period `P`, with arclength density `ν` (`ds = ν dx`), given (F1)
and (F2): `E(t) = ∫₀ᴾ κ log(τ/κ²) ν dx` has derivative `∫₀ᴾ (κ B² + κτ²(2 - log u)) ν dx`, where
`B = τ_s/τ` and `u = τ/κ²`.

The proof differentiates under the integral (dominated convergence, with a uniform bound from
continuity on a compact set). It then uses the pointwise identity `entropy_density_identity`, and
the fact that the flux `G = κ_s log u + κ τ_s/τ` is periodic, so `∫₀ᴾ G_x = 0`.
-/

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace Untwisting

variable {κ τ ν κs κss τs τss : ℝ → ℝ → ℝ} {P : ℝ}

theorem entropy_derivative (t₀ : ℝ) {U : Set ℝ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hκ : ∀ x t, 0 < κ x t) (hτ : ∀ x t, 0 < τ x t)
    (hcκ : Continuous (Function.uncurry κ)) (hcτ : Continuous (Function.uncurry τ))
    (hcν : Continuous (Function.uncurry ν)) (hcκs : Continuous (Function.uncurry κs))
    (hcκss : Continuous (Function.uncurry κss)) (hcτs : Continuous (Function.uncurry τs))
    (hcτss : Continuous (Function.uncurry τss))
    (hpκ : ∀ x t, κ (x + P) t = κ x t) (hpτ : ∀ x t, τ (x + P) t = τ x t)
    (hpκs : ∀ x t, κs (x + P) t = κs x t) (hpτs : ∀ x t, τs (x + P) t = τs x t)
    (hxκ : ∀ x t, HasDerivAt (fun x => κ x t) (ν x t * κs x t) x)
    (hxκs : ∀ x t, HasDerivAt (fun x => κs x t) (ν x t * κss x t) x)
    (hxτ : ∀ x t, HasDerivAt (fun x => τ x t) (ν x t * τs x t) x)
    (hxτs : ∀ x t, HasDerivAt (fun x => τs x t) (ν x t * τss x t) x)
    (hF1 : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => ν x t) (-κ x t ^ 2 * ν x t) t)
    (hF2κ : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => κ x t) (κss x t + κ x t ^ 3 - κ x t * τ x t ^ 2) t)
    (hF2τ : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => τ x t) (τss x t + 2 * (κs x t / κ x t) * τs x t
      + (2 * κ x t ^ 2 + 2 * (κss x t / κ x t - (κs x t / κ x t) ^ 2)) * τ x t) t) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..P, κ x t * log (τ x t / κ x t ^ 2) * ν x t)
      (∫ x in (0 : ℝ)..P, (κ x t₀ * (τs x t₀ / τ x t₀) ^ 2
        + κ x t₀ * τ x t₀ ^ 2 * (2 - log (τ x t₀ / κ x t₀ ^ 2))) * ν x t₀) t₀ := by
  have hκne : ∀ p : ℝ × ℝ, κ p.1 p.2 ≠ 0 := fun p => (hκ p.1 p.2).ne'
  have hτne : ∀ p : ℝ × ℝ, τ p.1 p.2 ≠ 0 := fun p => (hτ p.1 p.2).ne'
  -- the logarithm and its continuity
  have hcL : Continuous (fun p : ℝ × ℝ => log (τ p.1 p.2 / κ p.1 p.2 ^ 2)) :=
    (hcτ.div (hcκ.pow 2) (fun p => pow_ne_zero 2 (hκne p))).log
      (fun p => (div_pos (hτ p.1 p.2) (pow_pos (hκ p.1 p.2) 2)).ne')
  have hcκt : Continuous (fun p : ℝ × ℝ => κss p.1 p.2 + κ p.1 p.2 ^ 3 - κ p.1 p.2 * τ p.1 p.2 ^ 2) :=
    (hcκss.add (hcκ.pow 3)).sub (hcκ.mul (hcτ.pow 2))
  have hcA : Continuous (fun p : ℝ × ℝ => κs p.1 p.2 / κ p.1 p.2) := hcκs.div hcκ hκne
  have hcτt : Continuous (fun p : ℝ × ℝ => τss p.1 p.2 + 2 * (κs p.1 p.2 / κ p.1 p.2) * τs p.1 p.2
      + (2 * κ p.1 p.2 ^ 2 + 2 * (κss p.1 p.2 / κ p.1 p.2 - (κs p.1 p.2 / κ p.1 p.2) ^ 2))
        * τ p.1 p.2) :=
    (hcτss.add ((continuous_const.mul hcA).mul hcτs)).add
      (((continuous_const.mul (hcκ.pow 2)).add (continuous_const.mul ((hcκss.div hcκ hκne).sub
        (hcA.pow 2)))).mul hcτ)
  -- the time derivative of the density, as a function of `(x, t)`
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ → ℝ, D = fun x t =>
    (κss x t + κ x t ^ 3 - κ x t * τ x t ^ 2) * log (τ x t / κ x t ^ 2) * ν x t
    + κ x t * ((τss x t + 2 * (κs x t / κ x t) * τs x t
        + (2 * κ x t ^ 2 + 2 * (κss x t / κ x t - (κs x t / κ x t) ^ 2)) * τ x t) / τ x t
      - 2 * ((κss x t + κ x t ^ 3 - κ x t * τ x t ^ 2) / κ x t)) * ν x t
    + κ x t * log (τ x t / κ x t ^ 2) * (-κ x t ^ 2 * ν x t) := ⟨_, rfl⟩
  have hdiff : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => κ x t * log (τ x t / κ x t ^ 2) * ν x t)
      (D x t) t := by
    intro x t htU
    have hk := hκ x t
    have ht := hτ x t
    have h2 : HasDerivAt (fun t => κ x t ^ 2)
        (2 * κ x t * (κss x t + κ x t ^ 3 - κ x t * τ x t ^ 2)) t := by
      refine ((hF2κ x t htU).pow 2).congr_deriv ?_; push_cast; ring
    have hq := (hF2τ x t htU).div h2 (pow_pos hk 2).ne'
    have hlog := hq.log (div_pos ht (pow_pos hk 2)).ne'
    refine (((hF2κ x t htU).mul hlog).mul (hF1 x t htU)).congr_deriv ?_
    simp only [hD, Pi.div_apply, Pi.mul_apply]
    generalize log (τ x t / κ x t ^ 2) = Lv
    field_simp
  have hcD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by
    simp only [hD]
    exact ((hcκt.mul hcL).mul hcν).add ((hcκ.mul ((hcτt.div hcτ hτne).sub
      (continuous_const.mul (hcκt.div hcκ hκne)))).mul hcν) |>.add
      ((hcκ.mul hcL).mul ((hcκ.pow 2).neg.mul hcν))
  have hcDt : Continuous (fun x => D x t₀) := hcD.comp (continuous_id.prodMk continuous_const)
  have hcF : ∀ t, Continuous (fun x => κ x t * log (τ x t / κ x t ^ 2) * ν x t) := fun t =>
    ((hcκ.mul hcL).mul hcν).comp (continuous_id.prodMk continuous_const)
  -- a uniform bound on a compact neighbourhood of `t₀` inside `U`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have hsU : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ U := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := (0 : ℝ)) (b := P)).prod
    (isCompact_Icc (a := t₀ - ε / 2) (b := t₀ + ε / 2))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => D p.1 p.2) hcD.continuousOn
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := P)
    (F := fun t x => κ x t * log (τ x t / κ x t ^ 2) * ν x t) (F' := fun t x => D x t) (x₀ := t₀)
    (s := Icc (t₀ - ε / 2) (t₀ + ε / 2)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
    ((hcF t₀).intervalIntegrable _ _) hcDt.aestronglyMeasurable
    (Eventually.of_forall fun x hx t ht => hC (x, t) ⟨uIoc_subset_uIcc hx, ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ t ht => hdiff x t (hsU ht))
  refine hdom.2.congr_deriv ?_
  -- the flux `G = κ_s log u + κ τ_s/τ` and its derivative
  obtain ⟨Gx, hGx⟩ : ∃ Gx : ℝ → ℝ, Gx = fun x => ν x t₀ * κss x t₀ * log (τ x t₀ / κ x t₀ ^ 2)
      + κs x t₀ * (ν x t₀ * (τs x t₀ / τ x t₀ - 2 * (κs x t₀ / κ x t₀)))
      + ν x t₀ * κs x t₀ * (τs x t₀ / τ x t₀)
      + κ x t₀ * (ν x t₀ * (τss x t₀ / τ x t₀ - τs x t₀ ^ 2 / τ x t₀ ^ 2)) := ⟨_, rfl⟩
  have hG : ∀ x, HasDerivAt
      (fun x => κs x t₀ * log (τ x t₀ / κ x t₀ ^ 2) + κ x t₀ * (τs x t₀ / τ x t₀)) (Gx x) x := by
    intro x
    have hk := hκ x t₀
    have ht := hτ x t₀
    have h2 : HasDerivAt (fun x => κ x t₀ ^ 2) (2 * κ x t₀ * (ν x t₀ * κs x t₀)) x := by
      refine ((hxκ x t₀).pow 2).congr_deriv ?_; push_cast; ring
    have hL := ((hxτ x t₀).div h2 (pow_pos hk 2).ne').log (div_pos ht (pow_pos hk 2)).ne'
    have h1 := (hxκs x t₀).mul hL
    have h3 := (hxκ x t₀).mul ((hxτs x t₀).div (hxτ x t₀) ht.ne')
    refine (h1.add h3).congr_deriv ?_
    simp only [hGx, Pi.div_apply, Pi.mul_apply]
    generalize log (τ x t₀ / κ x t₀ ^ 2) = Lv
    field_simp
    ring
  have e : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (fun x => f x t₀) :=
    fun hf => hf.comp (continuous_id.prodMk continuous_const)
  have hτne' : ∀ x, τ x t₀ ≠ 0 := fun x => (hτ x t₀).ne'
  have hκne' : ∀ x, κ x t₀ ≠ 0 := fun x => (hκ x t₀).ne'
  have hcL' : Continuous (fun x => log (τ x t₀ / κ x t₀ ^ 2)) :=
    hcL.comp (continuous_id.prodMk continuous_const)
  have hGc : Continuous Gx := by
    simp only [hGx]
    exact ((((e hcν).mul (e hcκss)).mul hcL').add ((e hcκs).mul ((e hcν).mul
      (((e hcτs).div (e hcτ) hτne').sub (continuous_const.mul ((e hcκs).div (e hcκ) hκne'))))))
      |>.add (((e hcν).mul (e hcκs)).mul ((e hcτs).div (e hcτ) hτne'))
      |>.add ((e hcκ).mul ((e hcν).mul (((e hcτss).div (e hcτ) hτne').sub
        (((e hcτs).pow 2).div ((e hcτ).pow 2) (fun x => pow_ne_zero 2 (hτne' x))))))
  have hGint : ∫ x in (0 : ℝ)..P, Gx x = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hG x) (hGc.intervalIntegrable _ _)]
    have h1 := hpκ 0 t₀
    have h2 := hpτ 0 t₀
    have h3 := hpκs 0 t₀
    have h4 := hpτs 0 t₀
    simp only [zero_add] at h1 h2 h3 h4
    simp only [h1, h2, h3, h4, sub_self]
  -- the pointwise identity
  have hpt : ∀ x, D x t₀ = (κ x t₀ * (τs x t₀ / τ x t₀) ^ 2
      + κ x t₀ * τ x t₀ ^ 2 * (2 - log (τ x t₀ / κ x t₀ ^ 2))) * ν x t₀ + Gx x := by
    intro x
    have := entropy_density_identity (κ := κ x t₀) (τ := τ x t₀) (ν := ν x t₀) (κs := κs x t₀)
      (κss := κss x t₀) (τs := τs x t₀) (τss := τss x t₀) (ℓ := log (τ x t₀ / κ x t₀ ^ 2))
      (hκ x t₀) (hτ x t₀)
    simp only [hD, hGx]
    exact this
  have hTc : Continuous (fun x => (κ x t₀ * (τs x t₀ / τ x t₀) ^ 2
      + κ x t₀ * τ x t₀ ^ 2 * (2 - log (τ x t₀ / κ x t₀ ^ 2))) * ν x t₀) :=
    (((e hcκ).mul (((e hcτs).div (e hcτ) hτne').pow 2)).add
      (((e hcκ).mul ((e hcτ).pow 2)).mul (continuous_const.sub hcL'))).mul (e hcν)
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hTc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _),
    hGint, add_zero]

end Untwisting

namespace Untwisting

/-- The integrated form of `lem:entropy`: if `E' = 𝒟' + ∫ κτ²(2 - log u) ds` with
`2 - log u ≥ -(log u - 2)⁺`, then `E(T) ≥ E(0) + 𝒟(T) - II(T)`. Stated for any `E` with a
continuous derivative `E' ≥ d - i` on `[0, T]`, with `d`, `i` continuous. -/
theorem entropy_integrated {E E' d i : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.uIcc 0 T, HasDerivAt E (E' t) t) (hE'c : Continuous E')
    (hdc : Continuous d) (hic : Continuous i) (hle : ∀ t ∈ Set.Icc 0 T, d t - i t ≤ E' t) :
    E 0 + (∫ t in (0 : ℝ)..T, d t) - (∫ t in (0 : ℝ)..T, i t) ≤ E T := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hE (hE'c.intervalIntegrable _ _)
  have h2 : ∫ t in (0 : ℝ)..T, (d t - i t) ≤ ∫ t in (0 : ℝ)..T, E' t :=
    intervalIntegral.integral_mono_on hT ((hdc.sub hic).intervalIntegrable _ _)
      (hE'c.intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_sub (hdc.intervalIntegrable _ _) (hic.intervalIntegrable _ _)] at h2
  linarith

/-- `entropy_integrated` with the derivative only at interior times and `E` continuous on `[0, T]`. -/
theorem entropy_integrated' {E E' d i : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hEc : ContinuousOn E (Set.Icc 0 T)) (hE : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (E' t) t)
    (hE'i : IntervalIntegrable E' MeasureTheory.volume 0 T)
    (hdc : Continuous d) (hic : Continuous i) (hle : ∀ t ∈ Set.Icc 0 T, d t - i t ≤ E' t) :
    E 0 + (∫ t in (0 : ℝ)..T, d t) - (∫ t in (0 : ℝ)..T, i t) ≤ E T := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hEc
    (fun t ht => (hE t ht).hasDerivWithinAt) hE'i
  have h2 : ∫ t in (0 : ℝ)..T, (d t - i t) ≤ ∫ t in (0 : ℝ)..T, E' t :=
    intervalIntegral.integral_mono_on hT ((hdc.sub hic).intervalIntegrable _ _) hE'i hle
  rw [intervalIntegral.integral_sub (hdc.intervalIntegrable _ _) (hic.intervalIntegrable _ _)] at h2
  linarith

/-- The pointwise inequality behind it: `2 - log u ≥ -(log u - 2)⁺`. -/
lemma two_sub_log_ge (ℓ : ℝ) : -max (ℓ - 2) 0 ≤ 2 - ℓ := by
  have := le_max_left (ℓ - 2) 0; linarith

end Untwisting
