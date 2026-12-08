import Mathlib
import UntwistingLean.OmegaFlowBase
import UntwistingLean.CurveScale

/-!
# The smooth-curve hypothesis: an `OmegaFlow` realised by smooth curve shortening flows

`OmegaFlow` (OmegaFlowBase.lean) is the scalar model of a twisted flow: `κ, τ, ν` and finitely many
derivatives, with their evolution equations. It does not contain the curve. The proof of
`thm:AN` (Appendix A of `untwisting-v6.tex`) works on the curve itself: Step 1 applies `thm:IE`
to `γ`, Steps 2–5 reparametrise it, and Step 7 builds the Bishop frame from it. So deriving
`AnalyticCore Φ` needs the hypothesis that `Φ` comes from a smooth closed curve shortening flow in
`ℝ³`.

`SmoothRealisation Φ`: on every compact window `[a, b] ⊂ [0, ω)` there is a smooth closed flow
`C : Curve.CurveFlow ℝ³` (period `1` in the material coordinate, `γ_t = k` on `[a, b]`) whose
speed, curvature, twist density `κ²τ = ⟨T × k, ∇k⟩` and unit tangent are those of `Φ`. A single
smooth `γ` on `ℝ²` cannot be used, because the curvature blows up at `ω`. This is the paper's
setting: `thm:main` is about a smooth closed flow, and the fields of `OmegaFlow` are standard
facts about it.

`RealisesOn.interior_estimate` transfers `thm:IE` (`Curve.CurveFlow.interior_estimate`) to a
realised `OmegaFlow`. It is the first step of the proof of `thm:AN`.
-/

open Set
open scoped Matrix

namespace Untwisting

open Curve

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The twist density `κ²τ = ⟨T × k, ∇k⟩` of a curve in `ℝ³` (Frenet: `∇k = κ_s N + κτ B`). -/
noncomputable def twistDensity (γ : ℝ × ℝ → E3) (q : ℝ × ℝ) : ℝ :=
  crossProduct (Tg γ q).ofLp (kc γ q).ofLp ⬝ᵥ (Dk γ 1 q).ofLp

/-- The smooth flow `C` realises `Φ` on the window `[a, b]`: same window and period, and the
speed, curvature, twist density and unit tangent agree with those of `Φ` there. -/
structure RealisesOn (Φ : OmegaFlow) (a b : ℝ) (C : Curve.CurveFlow E3) : Prop where
  ha : C.a = a
  hb : C.b = b
  hP : C.P = 1
  hν : ∀ x, ∀ t ∈ Icc a b, nu C.γ (x, t) = Φ.ν x t
  hκ : ∀ x, ∀ t ∈ Icc a b, ‖kc C.γ (x, t)‖ = Φ.κ x t
  hζ : ∀ x, ∀ t ∈ Icc a b, twistDensity C.γ (x, t) = Φ.κ x t ^ 2 * Φ.τ x t
  hT : ∀ x, ∀ t ∈ Icc a b, Tg C.γ (x, t) = Φ.Tg x t

/-- **The smooth-curve hypothesis.** On every compact window `[a, b] ⊂ [0, ω)`, `Φ` is the
scalar data of a smooth closed curve shortening flow in `ℝ³`. -/
def SmoothRealisation (Φ : OmegaFlow) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < Φ.ω → ∃ C : Curve.CurveFlow E3, RealisesOn Φ a b C

/-- **`thm:IE` for a realised flow.** For every `n` there is a universal `K` such that, if `C`
realises `Φ` on `[a, b]` and `κ² ≤ M` on `[t₀, t₀ + 1/M] ⊂ [a, b]`, then
`|∇ⁿk|² (t - t₀)ⁿ ≤ K M` on `(t₀, t₀ + 1/M]`. -/
theorem RealisesOn.interior_estimate (n : ℕ) : ∃ K : ℝ, ∀ (Φ : OmegaFlow) (a b : ℝ)
    (C : Curve.CurveFlow E3), RealisesOn Φ a b C → ∀ M t₀ : ℝ, 0 < M → a ≤ t₀ → t₀ + 1 / M ≤ b →
    (∀ x, ∀ t ∈ Icc t₀ (t₀ + 1 / M), Φ.κ x t ^ 2 ≤ M) →
    ∀ x, ∀ t ∈ Ioc t₀ (t₀ + 1 / M), ‖Dk C.γ n (x, t)‖ ^ 2 * (t - t₀) ^ n ≤ K * M := by
  obtain ⟨K, hK⟩ := Curve.CurveFlow.interior_estimate (E := E3) n
  refine ⟨K, fun Φ a b C hR M t₀ hM ha hb hbd => ?_⟩
  have hsub : Icc t₀ (t₀ + 1 / M) ⊆ Icc a b := Icc_subset_Icc ha hb
  refine hK C.γ C.P C.hP C.hsm C.hper C.himm M t₀ hM (fun x t ht => ?_) (fun x t ht => ?_)
  · have := hsub ht
    rw [← hR.ha, ← hR.hb] at this
    exact C.hcsf x t this
  · rw [hR.hκ x t (hsub ht)]
    exact hbd x t ht

/-! ### `OmegaFlow` fields that follow from a realisation

On a window, the unit tangent `hTg`, the frame derivative `hTgs` (`|T_x| = νκ`) and (F1)
(`ν_t = -κ²ν`) are consequences of the curve. The remaining fields, (F2) for `κ` and `τ`, the
`κ_s` evolution and the closing condition, are not derived here; see `lean/PLAN.md`. -/

namespace RealisesOn

variable {Φ : OmegaFlow} {a b : ℝ} {C : Curve.CurveFlow E3}

lemma Tg_norm (hR : RealisesOn Φ a b C) {x t : ℝ} (ht : t ∈ Icc a b) : ‖Φ.Tg x t‖ = 1 := by
  rw [← hR.hT x t ht]
  have h := Tg_inner_self C.hsm C.himm (x, t)
  rw [real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (Tg C.γ (x, t))
  nlinarith [sq_nonneg (‖Tg C.γ (x, t)‖ - 1)]

/-- `|T_x| = νκ`: the `OmegaFlow` frame derivative is the curve's. -/
lemma Tgs_norm (hR : RealisesOn Φ a b C) (ha0 : 0 ≤ a) (hbω : b < Φ.ω) {x t : ℝ}
    (ht : t ∈ Icc a b) : ‖Φ.Tgs x t‖ = Φ.ν x t * Φ.κ x t := by
  have htω : t ∈ Ico 0 Φ.ω := ⟨ha0.trans ht.1, ht.2.trans_lt hbω⟩
  have h1 := Φ.hTgx x t htω
  have e : (fun y => Φ.Tg y t) = fun y => Tg C.γ (y, t) := funext fun y => (hR.hT y t ht).symm
  rw [e] at h1
  have h2 := hasDerivAt_x (sm_Tg C.hsm C.himm) x t
  rw [h1.unique h2]
  -- `T_x = ν k`, since `k = ν⁻¹ T_x`
  have hk : Dv (1, 0) (Tg C.γ) (x, t) = nu C.γ (x, t) • kc C.γ (x, t) := by
    unfold kc Ds
    rw [smul_smul, mul_inv_cancel₀ (nu_ne C.hsm C.himm (x, t)), one_smul]
  rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos (nu_pos C.hsm C.himm (x, t)),
    hR.hν x t ht, hR.hκ x t ht]

/-- (F1) `ν_t = -κ²ν` at interior times of the window, from the curve. -/
lemma nu_deriv (hR : RealisesOn Φ a b C) {x t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => Φ.ν x r) (-Φ.κ x t ^ 2 * Φ.ν x t) t := by
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hC : t ∈ Icc C.a C.b := by rw [hR.ha, hR.hb]; exact ht'
  have h1 := hasDerivAt_t (sm_nu C.hsm C.himm) x t
  rw [Curve.CurveFlow.Dt_nu C hC, real_inner_self_eq_norm_sq, hR.hκ x t ht', hR.hν x t ht'] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact (hR.hν x r (Ioo_subset_Icc_self hr)).symm

end RealisesOn

end Untwisting
