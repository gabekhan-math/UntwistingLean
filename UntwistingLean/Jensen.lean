import Mathlib

/-!
# Jensen's bound

`lem:jensen` of `untwisting-v5.tex`: if `G` is holomorphic on `D(z₀, 2R)` with `|G - m| ≤ 𝓜`
there and `|G(z₀) - m| ≥ μ > 0`, then `G - m` has at most `log(𝓜/μ)/log 2` zeros in the disc of
radius `R`, counted with multiplicity. We prove it for the closed disc, which is stronger.

It follows from Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le` on the closed disc of
radius `r'`, letting `r' ↑ 2R`. Mathlib's version needs `1 ≤ 𝓜`, which is the case in which the
paper uses it (`lem:fastrare` assumes `𝓜 ≥ 1`).
-/

open Metric Filter Topology Set

namespace Untwisting

theorem jensen_bound {G : ℂ → ℂ} {z₀ m : ℂ} {R 𝓜 μ : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (hM : 1 ≤ 𝓜) (hG : DifferentiableOn ℂ G (ball z₀ (2 * R)))
    (hbound : ∀ z ∈ ball z₀ (2 * R), ‖G z - m‖ ≤ 𝓜) (hc : μ ≤ ‖G z₀ - m‖) :
    ((∑ᶠ u, MeromorphicOn.divisor (fun z => G z - m) (closedBall z₀ R) u : ℤ) : ℝ)
      ≤ Real.log (𝓜 / μ) / Real.log 2 := by
  set f : ℂ → ℂ := fun z => G z - m
  have hfa : AnalyticOnNhd ℂ f (ball z₀ (2 * R)) :=
    (hG.sub_const m).analyticOnNhd isOpen_ball
  have hfc : f z₀ ≠ 0 := by
    intro h
    have : ‖f z₀‖ = 0 := by simp [h]
    simp only [f] at this
    linarith
  have hfc' : μ ≤ ‖f z₀‖ := hc
  -- the bound for every radius `r' ∈ (R, 2R)`
  have key : ∀ r' ∈ Ioo R (2 * R),
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall z₀ R) u : ℤ) : ℝ)
        ≤ Real.log (𝓜 / μ) / Real.log (r' / R) := by
    intro r' hr'
    have hr'pos : 0 < r' := hR.trans hr'.1
    have hsub : closedBall z₀ |r'| ⊆ ball z₀ (2 * R) := by
      rw [abs_of_pos hr'pos]
      exact closedBall_subset_ball hr'.2
    have hJ := AnalyticOnNhd.sum_divisor_le (c := z₀) (r := R) (R := r') (M := 𝓜) (f := f)
      (by rw [abs_of_pos hR]; exact hR) (by rw [abs_of_pos hR, abs_of_pos hr'pos]; exact hr'.1)
      hM (hfa.mono hsub) hfc
      (fun z hz => hbound z (hsub (sphere_subset_closedBall hz)))
    rw [abs_of_pos hR] at hJ
    refine hJ.trans ?_
    have hlog : 0 < Real.log (r' / R) := Real.log_pos (by rw [lt_div_iff₀ hR]; linarith [hr'.1])
    apply div_le_div_of_nonneg_right _ hlog.le
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by linarith) hμ hfc'
  -- let `r' ↑ 2R`
  have hlim : Tendsto (fun r' => Real.log (𝓜 / μ) / Real.log (r' / R))
      (𝓝[<] (2 * R)) (𝓝 (Real.log (𝓜 / μ) / Real.log 2)) := by
    have hcont : ContinuousAt (fun r' => Real.log (𝓜 / μ) / Real.log (r' / R)) (2 * R) := by
      have h2 : (2 * R) / R = 2 := by field_simp
      apply ContinuousAt.div continuousAt_const
      · apply ContinuousAt.log (continuousAt_id.div_const R)
        simp only [id, h2]; norm_num
      · show Real.log (2 * R / R) ≠ 0
        rw [h2]
        exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have := hcont.tendsto
    simp only [show (2 * R) / R = 2 by field_simp] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r' in 𝓝[<] (2 * R),
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall z₀ R) u : ℤ) : ℝ)
        ≤ Real.log (𝓜 / μ) / Real.log (r' / R) := by
    have : Ioo R (2 * R) ∈ 𝓝[<] (2 * R) := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [this] with r' hr' using key r' hr'
  exact ge_of_tendsto hlim hev

end Untwisting
