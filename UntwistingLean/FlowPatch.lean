import UntwistingLean.PatchDescent
import UntwistingLean.OmegaFlowBase

/-!
# Patches of the flow (Step 3 on the flow, part (A))

A `FlowPatch Φ Γ` is a `Patch Γ` (the complexified intrinsic system on
`D(x_c, w) × D(t_c, w² T̂)`) together with its correspondence with the real flow `Φ`:

* a chart `y` from the patch's real coordinate to material points, with `y' = 1/ν(y, t_c)`, so that
  the patch coordinate is arclength at time `t_c` (`arclength_chart`);
* at real points: `|ψ| = κ(y, t)`, `ν_patch = ν(y, t)/ν(y, t_c)` and
  `Im(ψ̄ ψ_ξ) = ν_patch κ² τ (y, t)` (the twist density in the patch coordinate).

`LevelZero Φ` is the analytic hypothesis of Step 3 (now derived from the smaller `AnalyticCore Φ`,
the statement of thm:AN alone, in `LevelZeroCore.lean`) (thm:AN with lem:intrinsic and
lem:level0): around every material point and time where `κ² ≤ M` on a time interval of length
`3/M`, there is such a patch with `ε = max(1, C₀/3) M^{1/2}`, `w = c₀ M^{-1/2}`, `T̂ = 1`.
-/

open Set Metric Real

namespace Untwisting

/-- A patch of the flow: the complexified system plus its correspondence with `Φ`. -/
structure FlowPatch (Φ : OmegaFlow) (Γ : ℝ) extends Patch Γ where
  y : ℝ → ℝ
  hyd : ∀ ξ : ℝ, HasDerivAt y (1 / Φ.ν (y ξ) tc) ξ
  htime : 0 < tc - w ^ 2 * T ∧ tc + w ^ 2 * T < Φ.ω
  hκ : ∀ ξ t : ℝ, ((ξ : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T → ‖ψ (ξ, t)‖ = Φ.κ (y ξ) t
  hν : ∀ ξ t : ℝ, ((ξ : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T →
    ν (ξ, t) = ((Φ.ν (y ξ) t / Φ.ν (y ξ) tc : ℝ) : ℂ)
  hζ : ∀ ξ t : ℝ, ((ξ : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T →
    (star (ψ (ξ, t)) * pξ ψ (ξ, t)).im = Φ.ν (y ξ) t / Φ.ν (y ξ) tc * (Φ.κ (y ξ) t ^ 2 * Φ.τ (y ξ) t)

/-- **The analytic hypothesis of Step 3** (thm:AN + lem:intrinsic, normalised as in lem:level0):
universal constants `c₀, C₀` such that, wherever `κ² ≤ M` on `[t₁ - 2/M, t₁ + 1/M]`, every material
point `x₀` and time `t'` with `|t' - t₁| ≤ 1/(2M)` carry a flow patch centred at `(x₀, t')` with
`ε = max(1, C₀/3) M^{1/2}`, `w = c₀ M^{-1/2}`, `T̂ = 1`. -/
def LevelZero (Φ : OmegaFlow) : Prop :=
  ∃ c0 C0 M0 : ℝ, 0 < c0 ∧ 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M → ∀ x0 t1 t' : ℝ,
    0 ≤ t1 - 2 / M → t1 + 1 / M < Φ.ω →
    (∀ x, ∀ r ∈ Icc (t1 - 2 / M) (t1 + 1 / M), Φ.κ x r ^ 2 ≤ M) →
    |t' - t1| ≤ 1 / (2 * M) →
    ∃ P : FlowPatch Φ M, P.y P.xc = x0 ∧ P.tc = t' ∧ P.ε = max 1 (C0 / 3) * √M ∧
      P.w = c0 / √M ∧ P.T = 1

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

lemma tc_mem : P.tc ∈ Ico 0 Φ.ω := by
  have h := P.htime
  have : 0 ≤ P.w ^ 2 * P.T := by have := P.hw; have := P.T_pos; positivity
  exact ⟨by linarith, by linarith⟩

/-- The chart is arclength at time `t_c`: `d/dξ S(y ξ, t_c) = 1`. -/
lemma arclength_chart (ξ : ℝ) : HasDerivAt (fun ξ => Φ.S (P.y ξ) P.tc) 1 ξ := by
  have h1 := Φ.hxS (P.y ξ) P.tc P.tc_mem
  have h2 := h1.comp ξ (P.hyd ξ)
  have hν := Φ.hν (P.y ξ) P.tc P.tc_mem
  refine h2.congr_deriv ?_
  rw [mul_one_div, div_self hν.ne']

lemma chart_strictMono : StrictMono P.y :=
  strictMono_of_deriv_pos fun ξ => by
    rw [(P.hyd ξ).deriv]
    have := Φ.hν (P.y ξ) P.tc P.tc_mem
    positivity

/-- The next-level polydisc lies in the current one. -/
lemma descend_sub (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) :
    Ppoly P.xc P.tc (P.w / (4 * Γ)) (1 / (300 * Real.log Γ)) ⊆ Ppoly P.xc P.tc P.w P.T := by
  have hw := P.hw
  have hΓ0 : 0 < Γ := by linarith
  have hlog : 0 < Real.log Γ := by linarith
  apply Ppoly_mono
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · have hT := P.hT0
    have : (P.w / (4 * Γ)) ^ 2 ≤ P.w ^ 2 := by
      rw [div_pow]; apply _root_.div_le_self (by positivity); nlinarith
    exact mul_le_mul this hT (by positivity) (by positivity)

/-- **Descent of a flow patch** (`cor:descend` on the flow): the chart and the correspondence are
inherited by the next-level patch. -/
noncomputable def descend (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / Nat.factorial j ≤ (1 / Γ) ^ 3) :
    FlowPatch Φ Γ where
  toPatch := P.toPatch.descend hM hL hflat
  y := P.y
  hyd := P.hyd
  htime := by
    have h := P.htime
    have hsub := P.descend_sub hM hL
    have hT : (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ)) ≤ P.w ^ 2 * P.T := by
      have hw := P.hw
      have hΓ0 : 0 < Γ := by linarith
      have hlog : 0 < Real.log Γ := by linarith
      have : (P.w / (4 * Γ)) ^ 2 ≤ P.w ^ 2 := by
        rw [div_pow]; apply _root_.div_le_self (by positivity); nlinarith
      exact mul_le_mul this P.hT0 (by positivity) (by positivity)
    have h0 : 0 ≤ (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ)) := by
      have : 0 < Real.log Γ := by linarith
      positivity
    change 0 < P.tc - (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ)) ∧
      P.tc + (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ)) < Φ.ω
    exact ⟨by linarith, by linarith⟩
  hκ := fun ξ t hp => P.hκ ξ t (P.descend_sub hM hL hp)
  hν := fun ξ t hp => P.hν ξ t (P.descend_sub hM hL hp)
  hζ := fun ξ t hp => P.hζ ξ t (P.descend_sub hM hL hp)

lemma descend_spec (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / Nat.factorial j ≤ (1 / Γ) ^ 3) :
    (P.descend hM hL hflat).y = P.y ∧ (P.descend hM hL hflat).xc = P.xc ∧
    (P.descend hM hL hflat).tc = P.tc ∧
    (P.descend hM hL hflat).ε = 3 * (1 / Γ) ^ 3 * P.ε ∧
    (P.descend hM hL hflat).w = P.w / (4 * Γ) ∧
    (P.descend hM hL hflat).T = 1 / (300 * Real.log Γ) ∧
    (P.descend hM hL hflat).ψ = P.ψ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FlowPatch

end Untwisting
