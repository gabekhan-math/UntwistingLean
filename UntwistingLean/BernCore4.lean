import Mathlib
import UntwistingLean.BernCore3

/-!
# Stage (e), part 7: the holomorphic functions of Theorem 4.6 on the realising flow

`Rc T = 2c₁²·32/√T`, `Qc T = 16384/T`; the four extensions `G₁, G₂` (of `⟨k,U₁⟩, ⟨k,U₂⟩`),
`G_N`, `G_ϖ` are analytic on `D(0, 1/Rc) × D(t', 1/(2Qc))`, commute with conjugation, obey the
polydisc bounds, and at real points are the flow's quantities (with their `ξ`- and `t`-derivatives).
-/

open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Set Filter Topology Finset Metric
open Untwisting.Bern Untwisting.Ana

namespace Untwisting
namespace Curve
namespace CurveFlow

noncomputable def Rc (T : ℝ) : ℝ := 2 * c1 ^ 2 * (32 / √T)
noncomputable def Qc (T : ℝ) : ℝ := 16384 / T

/-- The four extensions. -/
noncomputable def G1 (C : CurveFlow E3) (x0 t' T : ℝ) (X : ℝ → ℝ) : ℂ × ℂ → ℂ :=
  extG (dF C t' X (ck1 C x0 t')) t' (Rc T) (2 * Qc T)
noncomputable def G2 (C : CurveFlow E3) (x0 t' T : ℝ) (X : ℝ → ℝ) : ℂ × ℂ → ℂ :=
  extG (dF C t' X (ck2 C x0 t')) t' (Rc T) (2 * Qc T)
noncomputable def GN (C : CurveFlow E3) (t' T : ℝ) (X : ℝ → ℝ) : ℂ × ℂ → ℂ :=
  extG (dF C t' X (Nf C.γ t')) t' (Rc T) (2 * Qc T)
noncomputable def Gϖ (C : CurveFlow E3) (x0 t' T : ℝ) (X : ℝ → ℝ) : ℂ × ℂ → ℂ :=
  extG (dF C t' X (C.varpi x0 t')) t' (Rc T) (2 * Qc T)

variable {C : CurveFlow E3} (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) {M T t' : ℝ} (x0 : ℝ)
  {X : ℝ → ℝ} (hX0 : X 0 = x0) (hX : ∀ ξ, HasDerivAt X (nu C.γ (X ξ, t'))⁻¹ ξ)
  (hM : 0 < M) (hT : 0 < T) (ha : C.a = t' - T / 2) (hTb : C.a + T < C.b)
  (hTC : 8 * Cstar * M * T ≤ 1) (hTK : 4 * Kth * M * T ≤ 1)
  (hk : ∀ x, ‖kc C.γ (x, C.a)‖ ^ 2 ≤ M) (hsm : T * M * c1 ^ 4 ≤ 1 / 2)

include hκ hX0 hX hM hT ha hTb hTC hTK hk hsm

lemma core_H : XiHyp C t' (T / 4) (2 * √M) (32 / √T) (16384 / T) :=
  xiHyp_of_bernstein hM hT ha hTb hTC hTK hk hsm

lemma core_hP : 0 < 32 / √T := by have := Real.sqrt_pos.2 hT; positivity

lemma core_R : 0 < Rc T := by unfold Rc; have := c1_pos; have := Real.sqrt_pos.2 hT; positivity

lemma core_ρ : 0 ≤ 1 / Rc T := (one_div_pos.2 (core_R hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm)).le

lemma sD1 : StepD (dF C t' X (ck1 C x0 t')) t' (1 / Rc T) (T / 4) (2 * (2 * √M)) (Rc T) (2 * Qc T) :=
  stepD_ck1 (core_H hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm)
    (core_hP hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm) hκ x0 hX0 hX
lemma sD2 : StepD (dF C t' X (ck2 C x0 t')) t' (1 / Rc T) (T / 4) (2 * (2 * √M)) (Rc T) (2 * Qc T) :=
  stepD_ck2 (core_H hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm)
    (core_hP hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm) hκ x0 hX0 hX
lemma sDN : StepD (dF C t' X (Nf C.γ t')) t' (1 / Rc T) (T / 4) 2 (Rc T) (2 * Qc T) :=
  stepD_N (core_H hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm)
    (core_hP hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm) hκ x0 hX0 hX
lemma sDϖ : StepD (dF C t' X (C.varpi x0 t')) t' (1 / Rc T) (T / 4) (c1 ^ 2 * (2 * √M * (2 * √M)))
    (Rc T) (2 * Qc T) :=
  stepD_varpi (core_H hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm)
    (core_hP hκ x0 hX0 hX hM hT ha hTb hTC hTK hk hsm) hκ x0 hX0 hX

lemma GN_center : dF C t' X (Nf C.γ t') 0 0 0 t' = 1 := by
  unfold dF; simp only [Function.iterate_zero, id, hX0]; exact Nf_init t' C.hsm C.himm x0

end CurveFlow
end Curve
end Untwisting
