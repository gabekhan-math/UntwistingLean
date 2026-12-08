import UntwistingLean.WindowNagumo
import UntwistingLean.TimeDescent
import UntwistingLean.SpaceDescent

/-!
# One step of the descent in a window (`cor:descend`, normalised, at the window centre)

In a normalised window, suppose the centre is `M^{-3}`-flat at the central time:
`|∂_ξ^j ψ(0, 0)|/j! ≤ M^{-3}` for `j ≤ 3`, with `M ≥ 6` and `log M ≥ 15`. Then
`|ψ|, |ψ*| ≤ 9 M^{-3}` on `D(0, 1/(4M)) × D(0, min(T/2, (1/(4M))²/(300 log M)))`.

In the paper's units (`ε_{n+1} = 3 M^{-J} ε_n`, `w_{n+1} = w_n/(4M)`,
`T_{n+1} = min(T_n/2, w_{n+1}²/(100 J log M))`, `J = 3`) this is the level-`(n+1)` polydisc of
`cor:descend`. Steps: `lem:space` (`space_descent`) at time `0` on `D(0, 1/(2M))` (and the reflection
for `ψ*`), then `thm:nagumo` (`NormWindow.nagumo`) with `ε' = 3M^{-3}`, `r = 1/(2M)`, and
`lem:time` (`time_descent_nagumo`) with `ε = 1` (`|ψ| ≤ 3` by (W2)) and `m₀` from `exists_m0`;
the time radius `r²/(32 A m₀)` is at least `(1/(4M))²/(300 log M)` by `descent_time_const`.
-/

open Metric Set Filter Topology Nat

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `ψ*(z, 0) = conj ψ(z̄, 0)`. -/
lemma psis_time0 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    w.ψs (z, 0) = starRingEnd ℂ (w.ψ (starRingEnd ℂ z, 0)) := by
  have := w.W1ψ (z, 0) (mem_U0 w.T_pos hz)
  simpa using this

theorem descend {M : ℝ} (hM : 6 ≤ M) (hL : 15 ≤ Real.log M)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => w.ψ (ξ, 0)) 0‖ / j ! ≤ (1 / M) ^ 3)
    {z σ : ℂ} (hz : ‖z‖ < 1 / (4 * M)) (hσ1 : ‖σ‖ < w.T / 2)
    (hσ2 : ‖σ‖ < (1 / (4 * M)) ^ 2 / (300 * Real.log M)) :
    ‖w.ψ (z, σ)‖ ≤ 9 * (1 / M) ^ 3 ∧ ‖w.ψs (z, σ)‖ ≤ 9 * (1 / M) ^ 3 := by
  have hT := w.T_pos
  have hM0 : 0 < M := by linarith
  have hlog : 0 < Real.log M := by linarith
  set r := 1 / (2 * M) with hr
  set ε' := 3 * (1 / M) ^ 3 with hε'
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  have hε'0 : 0 ≤ ε' := by positivity
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ (by linarith)
  have hεr : ε' * r ≤ 1 / 6 := by
    rw [hε', hr]
    have h1M : 1 / M ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hM0 (by norm_num)]; linarith
    have h1M0 : 0 ≤ 1 / M := by positivity
    have : (1 / M) ^ 3 ≤ 1 / 6 := by
      calc (1 / M) ^ 3 ≤ (1 / 6) ^ 3 := by gcongr
        _ ≤ 1 / 6 := by norm_num
    have h2 : 1 / (2 * M) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc 3 * (1 / M) ^ 3 * (1 / (2 * M)) ≤ 3 * (1 / 6) * (1 / 12) := by gcongr
      _ ≤ 1 / 6 := by norm_num
  -- `lem:space` at time 0
  have hd0 : DifferentiableOn ℂ (fun ξ => w.ψ (ξ, 0)) (ball 0 1) := fun ξ hξ =>
    (hasDerivAt_slice_ξ' w.aψ (mem_U0 hT hξ)).differentiableAt.differentiableWithinAt
  have hsp : ∀ ζ ∈ ball (0 : ℂ) r, ‖w.ψ (ζ, 0)‖ ≤ ε' := fun ζ hζ =>
    space_descent hM hd0 (fun ξ hξ => w.W2ψ _ (mem_U0 hT hξ)) hflat
      (by rw [mem_ball, _root_.dist_zero_right] at hζ; exact hζ.le)
  have hsps : ∀ ζ ∈ ball (0 : ℂ) r, ‖w.ψs (ζ, 0)‖ ≤ ε' := fun ζ hζ => by
    rw [w.psis_time0 (ball_subset_ball hr1 hζ), Complex.norm_conj]
    exact hsp _ (conj_mem_ball hζ)
  -- `thm:nagumo`
  have hN := w.nagumo hr0 hr1 hε'0 hεr hsp hsps
  -- the order `m₀`
  obtain ⟨m₀, hm1, hm2⟩ := exists_m0 (by linarith : (1 : ℝ) ≤ M) 3
  have hm : 6 * 1 ≤ ε' * 2 ^ m₀ := by
    have : ε' * (2 * M ^ 3) = 6 := by rw [hε']; field_simp; ring
    calc 6 * 1 = ε' * (2 * M ^ 3) := by rw [this]; ring
      _ ≤ ε' * 2 ^ m₀ := by gcongr
  have hc := descent_time_const hL hm2
  set A := Real.exp 1 ^ 2 + 1
  have hA0 : 0 ≤ A := by positivity
  -- the time window
  have hzr : ‖z‖ ≤ r / 2 := by
    rw [hr]; have : 1 / (2 * M) / 2 = 1 / (4 * M) := by field_simp; ring
    rw [this]; exact hz.le
  have hzb : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball, _root_.dist_zero_right]; linarith
  have hσT : ‖σ - 0‖ ≤ w.T / 2 := by rw [sub_zero]; exact hσ1.le
  have hσw : ‖σ - 0‖ * (32 * A * m₀) ≤ r ^ 2 := by
    rw [sub_zero]
    have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have e : r ^ 2 = 4 * (1 / (4 * M)) ^ 2 := by rw [hr]; field_simp; ring
    rw [e]
    have h1 : ‖σ‖ * (300 * Real.log M) ≤ (1 / (4 * M)) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)] at hσ2; exact hσ2.le
    have h2 : 8 * A * m₀ ≤ 300 * Real.log M := hc
    have hσ0 := norm_nonneg σ
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ0]
  -- `lem:time`
  have key : ∀ (G : ℂ × ℂ → ℂ), AnalyticOnNhd ℂ G (Upoly w.T) → (∀ p ∈ Upoly w.T, ‖G p‖ ≤ 3) →
      (∀ l, ‖Qs G l z‖ * (r - ‖z‖) ^ (2 * l) ≤ ε' * A ^ l * (2 * l)!) →
      ‖G (z, σ)‖ ≤ 3 * ε' := by
    intro G hG hG3 hNG
    have hzU : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 hzb
    refine time_descent_nagumo (f := fun s => G (z, s)) (P := Qs G) (x := 0) (t := 0) hT hr0 hε'0
      hA0 (fun s hs => (hasDerivAt_slice_σ' hG (⟨hzU, hs⟩ : (z, s) ∈ Upoly w.T))
        |>.differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [mul_one]; exact hG3 _ ⟨hzU, hs⟩) hm (by rwa [sub_zero])
      (fun l _ => by rw [sub_zero]; exact hNG l) (fun l _ => rfl) hσT hσw
  have e9 : 3 * ε' = 9 * (1 / M) ^ 3 := by rw [hε']; ring
  refine ⟨?_, ?_⟩
  · rw [← e9]
    exact key w.ψ w.aψ w.W2ψ (fun l => (hN l).1 z hzb)
  · rw [← e9]
    exact key w.ψs w.aψs w.W2ψs (fun l => (hN l).2 z hzb)

end NormWindow

end Untwisting
