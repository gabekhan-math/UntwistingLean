import Mathlib
import UntwistingLean.BernFrame2

/-!
# Stage (d), part 6: derivatives of the frame

On the window: `∇N = τ B`, `∇B = -τ N`, `D N = φ B`, `D B = -φ N`; `∂_s θ = τ`, `θ_t(x₀,·) = φ(x₀,·)`
(so `ϖ(x₀, ·) = 0`); `∇U₁ = ∇U₂ = 0`, `D U₁ = -ϖ U₂`, `D U₂ = ϖ U₁`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

lemma dv_comp_real {g : ℝ × ℝ → ℝ} (hg : Sm g) {h : ℝ → ℝ} (h' : ℝ → ℝ)
    (hh : ∀ y, HasDerivAt h (h' y) y) (v q : ℝ × ℝ) :
    Dv v (fun p => h (g p)) q = h' (g q) * Dv v g q := by
  have h1 := (hh (g q)).comp_hasFDerivAt q ((hg.differentiable (by simp)) q).hasFDerivAt
  unfold Dv
  rw [show (fun p => h (g p)) = h ∘ g from rfl, h1.fderiv, ContinuousLinearMap.smul_apply,
    smul_eq_mul]

namespace CurveFlow
variable {C : CurveFlow E3} (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0)
include hκ

lemma nabNF_BF (q : ℝ × ℝ) : ⟪nab C.γ C.NF q, C.BF q⟫ = C.tauF q := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hinv : Sm (fun q => (C.kapt q)⁻¹) := (sm_kapt hκ).inv' fun q => (kapt_pos hκ q).ne'
  have e : C.NF = fun p => (C.kapt p)⁻¹ • kc C.γ p := rfl
  have hB : C.BF q = (C.kapt q)⁻¹ • cr (Tg C.γ q) (kc C.γ q) := by
    unfold BF Jf; rw [e]; dsimp only; rw [cr_smul_right]
  rw [e, nab_smul hsm him hinv hk, hB]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
  have h1 : ⟪kc C.γ q, cr (Tg C.γ q) (kc C.γ q)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cr_right _ _
  have h2 : ⟪nab C.γ (kc C.γ) q, cr (Tg C.γ q) (kc C.γ q)⟫ = C.zeta q := by
    unfold zeta; rw [real_inner_comm]
  rw [h1, h2]
  have hk2 : C.kapt q ^ 2 = C.kap2 q := Real.sq_sqrt (kap2_pos hκ q).le
  have hpos := kapt_pos hκ q
  unfold tauF
  rw [← hk2]
  field_simp
  ring

lemma nabNF_NF {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : ⟪nab C.γ C.NF q, C.NF q⟫ = 0 := by
  have hsm := C.hsm; have him := C.himm
  have hN := good_NF hκ
  obtain ⟨x, t⟩ := q
  have h1 := Ds_inner' hsm him hN hN (x, t)
  have h2 : Ds C.γ (fun p => ⟪C.NF p, C.NF p⟫) (x, t) = 0 := by
    unfold Ds
    rw [dx_congr_line (hN.1.inner' hN.1) contDiff_const (g := fun _ => (1 : ℝ))
      (fun y => NF_unit hκ hq) x, dv_const, smul_zero]
  rw [h2, real_inner_comm (C.NF (x, t)) (nab C.γ C.NF (x, t))] at h1
  rw [real_inner_comm]
  linarith

lemma nabNF {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : nab C.γ C.NF q = C.tauF q • C.BF q := by
  have h := decomp hκ hq ((good_nab C.hsm C.himm (good_NF hκ)).2 q)
  rw [nabNF_NF hκ hq, nabNF_BF hκ, zero_smul, zero_add] at h
  exact h

lemma nabBF {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : nab C.γ C.BF q = -(C.tauF q • C.NF q) := by
  have hN := good_NF hκ
  have e : nab C.γ C.BF q = cr (Tg C.γ q) (nab C.γ C.NF q) := nab_Jf C.hsm C.himm hN.1 hN.2 q
  rw [e, nabNF hκ hq, cr_smul_right, J_BF hκ, smul_neg]

lemma nabtNF_NF {q : ℝ × ℝ} (hq : q ∈ C.Win) : ⟪nabt C.γ C.NF q, C.NF q⟫ = 0 := by
  have hsm := C.hsm; have him := C.himm
  have hN := good_NF hκ
  have h1 := Pt_inner hsm him hN hN q
  have hEq : EqOn (fun p => ⟪C.NF p, C.NF p⟫) (fun _ => (1 : ℝ)) C.Win :=
    fun p hp => NF_unit hκ (C.Win_Icc hp)
  have h2 : Pt (fun p => ⟪C.NF p, C.NF p⟫) q = 0 := by
    rw [C.Pt_congr_Win hEq hq]; unfold Pt; exact dv_const _ _ _
  rw [h2, real_inner_comm (C.NF q) (nabt C.γ C.NF q)] at h1
  rw [real_inner_comm]
  linarith

lemma nabtNF {q : ℝ × ℝ} (hq : q ∈ C.Win) : nabt C.γ C.NF q = C.phiF q • C.BF q := by
  have h := decomp hκ (C.Win_Icc hq) ((good_nabt C.hsm C.himm (good_NF hκ)).2 q)
  rw [nabtNF_NF hκ hq, zero_smul, zero_add] at h
  exact h

lemma nabtBF {q : ℝ × ℝ} (hq : q ∈ C.Win) : nabt C.γ C.BF q = -(C.phiF q • C.NF q) := by
  have hN := good_NF hκ
  obtain ⟨x, t⟩ := q
  have e : nabt C.γ C.BF (x, t) = cr (Tg C.γ (x, t)) (nabt C.γ C.NF (x, t)) :=
    C.nabt_Jf hN.1 hN.2 (C.Win_Icc hq)
  rw [e, nabtNF hκ hq, cr_smul_right, J_BF hκ, smul_neg]

lemma dx_thetaF (x0 t' : ℝ) (q : ℝ × ℝ) :
    Dv (1, 0) (C.thetaF x0 t') q = nu C.γ q * C.tauF q := by
  obtain ⟨x, t⟩ := q
  have hc : Continuous fun u => nu C.γ (x0 + u, t) * C.tauF (x0 + u, t) :=
    (((sm_nu C.hsm C.himm).mul (sm_tauF hκ)).continuous).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)
  have h1 := ((hc.integral_hasStrictDerivAt 0 (x - x0)).hasDerivAt).comp x
    ((hasDerivAt_id' x).sub_const x0)
  have h2 : HasDerivAt (fun y => C.thetaF x0 t' (y, t)) (nu C.γ (x, t) * C.tauF (x, t)) x := by
    unfold thetaF
    simp only
    have := (hasDerivAt_const x (∫ u in (0 : ℝ)..(t - t'), C.phiF (x0, t' + u))).add h1
    simp only [Function.comp_def, mul_one, zero_add, add_sub_cancel] at this
    exact this
  exact (hasDerivAt_x (sm_thetaF hκ x0 t') x t).unique h2

lemma Ds_thetaF (x0 t' : ℝ) (q : ℝ × ℝ) : Ds C.γ (C.thetaF x0 t') q = C.tauF q := by
  unfold Ds
  rw [dx_thetaF hκ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (nu_ne C.hsm C.himm q), one_mul]

lemma Pt_thetaF_x0 (x0 t' t : ℝ) : Pt (C.thetaF x0 t') (x0, t) = C.phiF (x0, t) := by
  have hc : Continuous fun u => C.phiF (x0, t' + u) :=
    (sm_phiF hκ).continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have h1 := ((hc.integral_hasStrictDerivAt 0 (t - t')).hasDerivAt).comp t
    ((hasDerivAt_id' t).sub_const t')
  have h2 : HasDerivAt (fun s => C.thetaF x0 t' (x0, s)) (C.phiF (x0, t)) t := by
    unfold thetaF
    simp only [sub_self, intervalIntegral.integral_same, add_zero]
    simp only [Function.comp_def, mul_one, add_sub_cancel] at h1
    exact h1
  exact (hasDerivAt_t (sm_thetaF hκ x0 t') x0 t).unique h2

lemma varpi_x0 (x0 t' t : ℝ) : C.varpi x0 t' (x0, t) = 0 := by
  unfold varpi; rw [Pt_thetaF_x0 hκ, sub_self]

end CurveFlow
end Curve
end Untwisting
