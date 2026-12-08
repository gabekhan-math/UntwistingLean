import Mathlib
import UntwistingLean.FastRareAll
import UntwistingLean.Holo

/-!
# Deficits are rare (`prop:deficit`), the bookkeeping

On one time interval `I_j = [a, b]` of length `≤ 2ρ`, every deficit time lies on one of finitely
many holomorphic branches (`lem:holo`, counted by `lem:arc`(d)), and by `prop:noopen` that branch
opens fast there: `g(σ + h) > 2 g(σ)` for some `h ≤ H(g σ) = c √(g σ)`. So the deficit times have
measure at most `#branches · (7 log₂(8𝓜/θ²) + 40) c √θ` (`fastrare_all`), and the integral of
`Σ_{deficits} II_loc` is at most `K` times that, when `K` bounds the sum at each time.
The cover of `[-T̂/8, T̂/8]` by `Γ^{C₄+1}` intervals is a finite union (`measure_biUnion_finset_le`).
-/

open Metric Set MeasureTheory Filter Topology

namespace Untwisting

/-- `prop:deficit` on one interval: measure of the deficit times. -/
theorem deficit_measure {ι : Type*} (S : Finset ι) {θ ρ 𝓜 a b c : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ : 0 < ρ) (hM : 1 ≤ 𝓜) (hlen : b - a ≤ 2 * ρ) (hc : 0 < c) (hcρ : c * Real.sqrt θ ≤ ρ)
    {g : ι → ℝ → ℝ} {G : ι → ℂ → ℂ}
    (hgpos : ∀ j ∈ S, ∀ x ∈ Icc a (b + ρ), 0 < g j x)
    (hgc : ∀ j ∈ S, ContinuousOn (g j) (Icc a (b + ρ)))
    (hG : ∀ j ∈ S, DifferentiableOn ℂ (G j) (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ))))
    (hGg : ∀ j ∈ S, ∀ x ∈ Icc a (b + ρ), G j x = ((g j x ^ 2 : ℝ) : ℂ))
    (hGM : ∀ j ∈ S, ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ)), ‖G j z‖ ≤ 𝓜)
    {D : Set ℝ}
    (hD : ∀ σ ∈ D, ∃ j ∈ S, σ ∈ Icc a b ∧ g j σ ≤ θ ∧
      ∃ h ∈ Ioc 0 (c * Real.sqrt (g j σ)), 2 * g j σ < g j (σ + h)) :
    volume D ≤ S.card
      * ENNReal.ofReal ((7 * Real.logb 2 (8 * 𝓜 / θ ^ 2) + 40) * (c * Real.sqrt θ)) := by
  set F : ι → Set ℝ := fun j =>
    {σ ∈ Icc a b | g j σ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt (g j σ)), 2 * g j σ < g j (σ + h)}
  have hsub : D ⊆ ⋃ j ∈ S, F j := fun σ hσ => by
    obtain ⟨j, hj, h1, h2, h3⟩ := hD σ hσ
    exact mem_biUnion hj ⟨h1, h2, h3⟩
  calc volume D ≤ volume (⋃ j ∈ S, F j) := measure_mono hsub
    _ ≤ ∑ j ∈ S, volume (F j) := measure_biUnion_finset_le S F
    _ ≤ ∑ _j ∈ S, ENNReal.ofReal ((7 * Real.logb 2 (8 * 𝓜 / θ ^ 2) + 40) * (c * Real.sqrt θ)) :=
        Finset.sum_le_sum fun j hj => fastrare_all hθ hθ1 hρ hM hlen hc hcρ (hgpos j hj) (hgc j hj)
          (hG j hj) (hGg j hj) (hGM j hj)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A nonnegative function bounded by `K` on `D` and vanishing off `D` has integral at most
`K · |D|` (no measurability of `D` needed). -/
lemma lintegral_le_of_supp {f : ℝ → ℝ} {D : Set ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ σ ∈ D, f σ ≤ K) (hf0 : ∀ σ ∉ D, f σ ≤ 0) :
    ∫⁻ σ, ENNReal.ofReal (f σ) ≤ ENNReal.ofReal K * volume D := by
  set T := toMeasurable volume D
  calc ∫⁻ σ, ENNReal.ofReal (f σ) ≤ ∫⁻ σ, T.indicator (fun _ => ENNReal.ofReal K) σ := by
        refine lintegral_mono fun σ => ?_
        by_cases hσ : σ ∈ D
        · rw [indicator_of_mem (subset_toMeasurable volume D hσ)]
          exact ENNReal.ofReal_le_ofReal (hfK σ hσ)
        · rw [ENNReal.ofReal_of_nonpos (hf0 σ hσ)]; exact zero_le
    _ = ENNReal.ofReal K * volume T := lintegral_indicator_const (measurableSet_toMeasurable _ _) _
    _ = ENNReal.ofReal K * volume D := by rw [measure_toMeasurable]

/-- `prop:deficit` on one interval: if at each time the deficits carry `Σ II_loc ≤ K`
(at most `#branches` deficits, each with `II_loc ≤ pp`), the integral over time is at most
`K · #branches · (7 log₂(8𝓜/θ²) + 40) c √θ`. -/
theorem deficit_integral {ι : Type*} (S : Finset ι) {θ ρ 𝓜 a b c K : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hρ : 0 < ρ) (hM : 1 ≤ 𝓜) (hlen : b - a ≤ 2 * ρ) (hc : 0 < c)
    (hcρ : c * Real.sqrt θ ≤ ρ) (hK : 0 ≤ K)
    {g : ι → ℝ → ℝ} {G : ι → ℂ → ℂ}
    (hgpos : ∀ j ∈ S, ∀ x ∈ Icc a (b + ρ), 0 < g j x)
    (hgc : ∀ j ∈ S, ContinuousOn (g j) (Icc a (b + ρ)))
    (hG : ∀ j ∈ S, DifferentiableOn ℂ (G j) (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ))))
    (hGg : ∀ j ∈ S, ∀ x ∈ Icc a (b + ρ), G j x = ((g j x ^ 2 : ℝ) : ℂ))
    (hGM : ∀ j ∈ S, ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ)), ‖G j z‖ ≤ 𝓜)
    {D : Set ℝ}
    (hD : ∀ σ ∈ D, ∃ j ∈ S, σ ∈ Icc a b ∧ g j σ ≤ θ ∧
      ∃ h ∈ Ioc 0 (c * Real.sqrt (g j σ)), 2 * g j σ < g j (σ + h))
    {II : ℝ → ℝ} (hIIK : ∀ σ ∈ D, II σ ≤ K) (hII0 : ∀ σ ∉ D, II σ ≤ 0) :
    ∫⁻ σ, ENNReal.ofReal (II σ) ≤ ENNReal.ofReal K *
      (S.card * ENNReal.ofReal ((7 * Real.logb 2 (8 * 𝓜 / θ ^ 2) + 40) * (c * Real.sqrt θ))) :=
  (lintegral_le_of_supp hK hIIK hII0).trans (by
    gcongr; exact deficit_measure S hθ hθ1 hρ hM hlen hc hcρ hgpos hgc hG hGg hGM hD)

end Untwisting
