import Mathlib
import UntwistingLean.BernCore4

/-!
# Stage (e), part 8: the setting of Theorem 4.6 for a realised `OmegaFlow`

`CoreSetup Φ C M T t'`: `C` realises `Φ` on `[t' - T/2, t' + T]`, and Theorem 7.1 applies
(`8C_*MT ≤ 1`, `4K_th MT ≤ 1`, `|k|² ≤ M` at `t' - T/2`, `TMc₁⁴ ≤ 1/2`). Consequences:
* `kappa_ne`: the curvature does not vanish on the window;
* `chart_deriv`: the arclength chart at `t'` has derivative `1/ν(·, t')`;
* `Ds_zeta`: `∂_s(κ²τ) = 2κκ_sτ + κ²τ_s` in `Φ`'s variables.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset Metric

namespace Untwisting
open Curve Curve.CurveFlow Bern

structure CoreSetup (Φ : OmegaFlow) (C : Curve.CurveFlow E3) (M T t' : ℝ) : Prop where
  hM : 0 < M
  hT : 0 < T
  h0 : 0 ≤ t' - T / 2
  hω : t' + T < Φ.ω
  hRe : RealisesOn Φ (t' - T / 2) (t' + T) C
  hTC : 8 * Cstar * M * T ≤ 1
  hTK : 4 * Kth * M * T ≤ 1
  hk : ∀ x, Φ.κ x (t' - T / 2) ^ 2 ≤ M
  hsm : T * M * c1 ^ 4 ≤ 1 / 2

namespace CoreSetup
variable {Φ : OmegaFlow} {C : Curve.CurveFlow E3} {M T t' : ℝ} (S : CoreSetup Φ C M T t')
include S

lemma ha : C.a = t' - T / 2 := S.hRe.ha
lemma hb : C.b = t' + T := S.hRe.hb

lemma mem_win {t : ℝ} (ht : t ∈ Icc (t' - T / 2) (t' + T)) : t ∈ Ico 0 Φ.ω :=
  ⟨S.h0.trans ht.1, lt_of_le_of_lt ht.2 S.hω⟩

lemma kappa_ne : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0 := by
  intro x t ht
  rw [S.ha, S.hb] at ht
  have h1 := S.hRe.hκ x t ht
  have h2 := Φ.hκ x t (S.mem_win ht)
  intro h; rw [h, norm_zero] at h1; linarith

lemma hk' : ∀ x, ‖kc C.γ (x, C.a)‖ ^ 2 ≤ M := by
  intro x
  rw [S.ha, S.hRe.hκ x _ ⟨le_rfl, by linarith [S.hT]⟩]
  exact S.hk x

lemma ht' : t' ∈ Icc (t' - T / 2) (t' + T) := ⟨by linarith [S.hT], by linarith [S.hT]⟩

lemma chart_deriv (x0 : ℝ) (ξ : ℝ) :
    HasDerivAt (Φ.chart x0 t') (nu C.γ (Φ.chart x0 t' ξ, t'))⁻¹ ξ := by
  have := Φ.hasDerivAt_chart (S.mem_win S.ht') (x0 := x0) ξ
  rw [← S.hRe.hν _ _ S.ht', one_div] at this
  exact this

lemma chart_zero' (x0 : ℝ) : Φ.chart x0 t' 0 = x0 := Φ.chart_zero (S.mem_win S.ht')

lemma Ds_zeta {x t : ℝ} (ht : t ∈ Icc (t' - T / 2) (t' + T)) :
    Ds C.γ C.zeta (x, t) = 2 * Φ.κ x t * Φ.κs x t * Φ.τ x t + Φ.κ x t ^ 2 * Φ.τs x t := by
  have htω := S.mem_win ht
  have h1 := hasDerivAt_x C.sm_zeta x t
  have hfun : (fun y => C.zeta (y, t)) = fun y => Φ.κ y t ^ 2 * Φ.τ y t := by
    funext y; rw [C.zeta_eq_twistDensity, S.hRe.hζ y t ht]
  rw [hfun] at h1
  have h2 := ((Φ.hxκ x t htω).pow 2).mul (Φ.hxτ x t htω)
  have hu := h1.unique h2
  have hν := S.hRe.hν x t ht
  have hνp := Φ.hν x t htω
  have hu' : Dv (1, 0) C.zeta (x, t) = Φ.ν x t * (2 * Φ.κ x t * Φ.κs x t * Φ.τ x t
      + Φ.κ x t ^ 2 * Φ.τs x t) := by
    rw [hu]; simp only [Pi.pow_apply]; norm_num; ring
  unfold Ds
  rw [hu', hν, smul_eq_mul]
  field_simp

end CoreSetup
end Untwisting
