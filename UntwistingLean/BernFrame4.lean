import Mathlib
import UntwistingLean.BernFrame3

/-!
# Stage (d), part 7: the frame is parallel in `s` and rotates by `ϖ` in time

* `nabU1`, `nabU2` (window): `∇U₁ = ∇U₂ = 0`;
* `nabtU1`, `nabtU2` (open window): `D U₁ = -ϖ U₂`, `D U₂ = ϖ U₁`;
* `Dξ_c1`, `Dξ_c2`: `∂_ξ ⟨W, U_j⟩ = ⟨𝔈W, U_j⟩`; `Pt_c1`, `Pt_c2`: `∂_t⟨W,U₁⟩ = ⟨DW,U₁⟩ - ϖ⟨W,U₂⟩`,
  `∂_t⟨W,U₂⟩ = ⟨DW,U₂⟩ + ϖ⟨W,U₁⟩`; `cJ1`, `cJ2`: `⟨JW,U₁⟩ = -⟨W,U₂⟩`, `⟨JW,U₂⟩ = ⟨W,U₁⟩`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve
namespace CurveFlow
variable {C : CurveFlow E3} (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 t' : ℝ)
include hκ

lemma sm_cosθ : Sm (fun p => Real.cos (C.thetaF x0 t' p)) :=
  (Real.contDiff_cos (n := ∞)).comp (sm_thetaF hκ x0 t')
lemma sm_sinθ : Sm (fun p => Real.sin (C.thetaF x0 t' p)) :=
  (Real.contDiff_sin (n := ∞)).comp (sm_thetaF hκ x0 t')

lemma dv_cosθ (v q : ℝ × ℝ) : Dv v (fun p => Real.cos (C.thetaF x0 t' p)) q
    = -Real.sin (C.thetaF x0 t' q) * Dv v (C.thetaF x0 t') q :=
  dv_comp_real (sm_thetaF hκ x0 t') (fun y => -Real.sin y) Real.hasDerivAt_cos v q
lemma dv_sinθ (v q : ℝ × ℝ) : Dv v (fun p => Real.sin (C.thetaF x0 t' p)) q
    = Real.cos (C.thetaF x0 t' q) * Dv v (C.thetaF x0 t') q :=
  dv_comp_real (sm_thetaF hκ x0 t') Real.cos Real.hasDerivAt_sin v q

lemma Ds_cosθ (q : ℝ × ℝ) : Ds C.γ (fun p => Real.cos (C.thetaF x0 t' p)) q
    = -Real.sin (C.thetaF x0 t' q) * C.tauF q := by
  rw [← Ds_thetaF hκ x0 t' q]; unfold Ds; rw [dv_cosθ hκ, smul_eq_mul, smul_eq_mul]; ring
lemma Ds_sinθ (q : ℝ × ℝ) : Ds C.γ (fun p => Real.sin (C.thetaF x0 t' p)) q
    = Real.cos (C.thetaF x0 t' q) * C.tauF q := by
  rw [← Ds_thetaF hκ x0 t' q]; unfold Ds; rw [dv_sinθ hκ, smul_eq_mul, smul_eq_mul]; ring

lemma nabU1 {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : nab C.γ (C.U1 x0 t') q = 0 := by
  have hsm := C.hsm; have him := C.himm
  have e : C.U1 x0 t' = fun p => (fun p => Real.cos (C.thetaF x0 t' p) • C.NF p) p
      - (fun p => Real.sin (C.thetaF x0 t' p) • C.BF p) p := rfl
  rw [e, nab_sub hsm him ((sm_cosθ hκ x0 t').smul (good_NF hκ).1)
    ((sm_sinθ hκ x0 t').smul (good_BF hκ).1), nab_smul hsm him (sm_cosθ hκ x0 t') (good_NF hκ),
    nab_smul hsm him (sm_sinθ hκ x0 t') (good_BF hκ), Ds_cosθ hκ, Ds_sinθ hκ, nabNF hκ hq,
    nabBF hκ hq]
  module

lemma nabU2 {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : nab C.γ (C.U2 x0 t') q = 0 := by
  have hsm := C.hsm; have him := C.himm
  have e : C.U2 x0 t' = fun p => (fun p => Real.sin (C.thetaF x0 t' p) • C.NF p) p
      + (fun p => Real.cos (C.thetaF x0 t' p) • C.BF p) p := rfl
  rw [e, nab_add hsm him ((sm_sinθ hκ x0 t').smul (good_NF hκ).1)
    ((sm_cosθ hκ x0 t').smul (good_BF hκ).1), nab_smul hsm him (sm_sinθ hκ x0 t') (good_NF hκ),
    nab_smul hsm him (sm_cosθ hκ x0 t') (good_BF hκ), Ds_cosθ hκ, Ds_sinθ hκ, nabNF hκ hq,
    nabBF hκ hq]
  module

lemma nabtU1 {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nabt C.γ (C.U1 x0 t') q = -(C.varpi x0 t' q • C.U2 x0 t' q) := by
  have e : C.U1 x0 t' = fun p => (fun p => Real.cos (C.thetaF x0 t' p) • C.NF p) p
      - (fun p => Real.sin (C.thetaF x0 t' p) • C.BF p) p := rfl
  rw [e, nabt_sub ((sm_cosθ hκ x0 t').smul (good_NF hκ).1)
    ((sm_sinθ hκ x0 t').smul (good_BF hκ).1), nabt_smul (sm_cosθ hκ x0 t') (good_NF hκ),
    nabt_smul (sm_sinθ hκ x0 t') (good_BF hκ), nabtNF hκ hq, nabtBF hκ hq]
  unfold Pt varpi U2 Pt
  rw [dv_cosθ hκ, dv_sinθ hκ]
  module

lemma nabtU2 {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nabt C.γ (C.U2 x0 t') q = C.varpi x0 t' q • C.U1 x0 t' q := by
  have e : C.U2 x0 t' = fun p => (fun p => Real.sin (C.thetaF x0 t' p) • C.NF p) p
      + (fun p => Real.cos (C.thetaF x0 t' p) • C.BF p) p := rfl
  rw [e, nabt_add ((sm_sinθ hκ x0 t').smul (good_NF hκ).1)
    ((sm_cosθ hκ x0 t').smul (good_BF hκ).1), nabt_smul (sm_sinθ hκ x0 t') (good_NF hκ),
    nabt_smul (sm_cosθ hκ x0 t') (good_BF hκ), nabtNF hκ hq, nabtBF hκ hq]
  unfold Pt varpi U1 Pt
  rw [dv_cosθ hκ, dv_sinθ hκ]
  module

lemma Ds_c1 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    Ds C.γ (fun p => ⟪W p, C.U1 x0 t' p⟫) q = ⟪nab C.γ W q, C.U1 x0 t' q⟫ := by
  rw [Ds_inner' C.hsm C.himm hW (good_U1 hκ x0 t'), nabU1 hκ x0 t' hq, inner_zero_right, add_zero]

lemma Ds_c2 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    Ds C.γ (fun p => ⟪W p, C.U2 x0 t' p⟫) q = ⟪nab C.γ W q, C.U2 x0 t' q⟫ := by
  rw [Ds_inner' C.hsm C.himm hW (good_U2 hκ x0 t'), nabU2 hκ x0 t' hq, inner_zero_right, add_zero]

lemma Dξ_c1 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    Dξ C.γ t' (fun p => ⟪W p, C.U1 x0 t' p⟫) q = ⟪Eξ C.γ t' W q, C.U1 x0 t' q⟫ := by
  rw [Dξ_eq t' C.hsm C.himm, Ds_c1 hκ x0 t' hW hq]
  unfold Eξ; rw [real_inner_smul_left]

lemma Dξ_c2 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    Dξ C.γ t' (fun p => ⟪W p, C.U2 x0 t' p⟫) q = ⟪Eξ C.γ t' W q, C.U2 x0 t' q⟫ := by
  rw [Dξ_eq t' C.hsm C.himm, Ds_c2 hκ x0 t' hW hq]
  unfold Eξ; rw [real_inner_smul_left]

lemma Pt_c1 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt (fun p => ⟪W p, C.U1 x0 t' p⟫) q
      = ⟪nabt C.γ W q, C.U1 x0 t' q⟫ - C.varpi x0 t' q * ⟪W q, C.U2 x0 t' q⟫ := by
  rw [Pt_inner C.hsm C.himm hW (good_U1 hκ x0 t'), nabtU1 hκ x0 t' hq, inner_neg_right,
    real_inner_smul_right]; ring

lemma Pt_c2 {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt (fun p => ⟪W p, C.U2 x0 t' p⟫) q
      = ⟪nabt C.γ W q, C.U2 x0 t' q⟫ + C.varpi x0 t' q * ⟪W q, C.U1 x0 t' q⟫ := by
  rw [Pt_inner C.hsm C.himm hW (good_U2 hκ x0 t'), nabtU2 hκ x0 t' hq, real_inner_smul_right]

lemma cJ1 (q : ℝ × ℝ) (W : E3) :
    ⟪cr (Tg C.γ q) W, C.U1 x0 t' q⟫ = -⟪W, C.U2 x0 t' q⟫ := by
  rw [inner_J, J_U1 hκ]

lemma cJ2 (q : ℝ × ℝ) (W : E3) :
    ⟪cr (Tg C.γ q) W, C.U2 x0 t' q⟫ = ⟪W, C.U1 x0 t' q⟫ := by
  rw [inner_J, J_U2 hκ, inner_neg_right, neg_neg]

end CurveFlow
end Curve
end Untwisting
