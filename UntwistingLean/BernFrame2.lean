import Mathlib
import UntwistingLean.BernFrame1

/-!
# Stage (d), part 5: pointwise algebra of the frame

* `NF_unit`, `BF_unit`, `NF_BF` (window); `decomp`: a normal `W` is `⟨W,N⟩N + ⟨W,B⟩B` (window);
* `J_NF`, `J_BF`, `J_U1`, `J_U2`: `J N = B`, `J B = -N`, `J U₁ = U₂`, `J U₂ = -U₁` (everywhere);
* `inner_J`: `⟨JV, W⟩ = -⟨V, JW⟩`; `U_orth`: `U₁, U₂` orthonormal; `normsq_U`: `|W|² = ⟨W,U₁⟩² + ⟨W,U₂⟩²`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve
namespace CurveFlow
variable {C : CurveFlow E3}

lemma inner_J (q : ℝ × ℝ) (V W : E3) :
    ⟪cr (Tg C.γ q) V, W⟫ = -⟪V, cr (Tg C.γ q) W⟫ := by
  rw [triple_cyc, cr_anticomm (Tg C.γ q) W, inner_neg_left, real_inner_comm]

lemma JJ {q : ℝ × ℝ} {V : E3} (hV : ⟪V, Tg C.γ q⟫ = 0) :
    cr (Tg C.γ q) (cr (Tg C.γ q) V) = -V := by
  rw [cr_cr, Tg_inner_self C.hsm C.himm q, real_inner_comm, hV, zero_smul, one_smul, zero_sub]

variable (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0)
include hκ

lemma kapt_eq {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : C.kapt q = ‖kc C.γ q‖ := by
  unfold kapt kap2
  rw [hcut_eq_zero hκ hq, add_zero, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma NF_unit {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : ⟪C.NF q, C.NF q⟫ = 1 := by
  obtain ⟨x, t⟩ := q
  have hk := norm_pos_iff.2 (hκ x t hq)
  unfold NF
  rw [kapt_eq hκ hq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

lemma NF_normal (q : ℝ × ℝ) : ⟪C.NF q, Tg C.γ q⟫ = 0 := (good_NF hκ).2 q

lemma J_NF (q : ℝ × ℝ) : cr (Tg C.γ q) (C.NF q) = C.BF q := rfl

lemma J_BF (q : ℝ × ℝ) : cr (Tg C.γ q) (C.BF q) = -C.NF q := JJ (NF_normal hκ q)

lemma BF_normal (q : ℝ × ℝ) : ⟪C.BF q, Tg C.γ q⟫ = 0 := (good_BF hκ).2 q

lemma BF_unit {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) : ⟪C.BF q, C.BF q⟫ = 1 := by
  rw [← J_NF hκ, norm_J_sq (Tg_inner_self C.hsm C.himm q) (NF_normal hκ q), NF_unit hκ hq]

lemma NF_BF (q : ℝ × ℝ) : ⟪C.NF q, C.BF q⟫ = 0 := by
  rw [← J_NF hκ, real_inner_comm]; exact inner_cr_right _ _

/-- **Decomposition** of a normal vector in the frame `(N, B)`. -/
lemma decomp {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) {W : E3} (hW : ⟪W, Tg C.γ q⟫ = 0) :
    W = ⟪W, C.NF q⟫ • C.NF q + ⟪W, C.BF q⟫ • C.BF q := by
  have h := A_eq (w := C.NF q) (Tg_inner_self C.hsm C.himm q) (NF_normal hκ q) hW
  rw [NF_unit hκ hq, one_smul, J_NF hκ] at h
  rw [real_inner_comm (C.NF q) W, real_inner_comm (C.BF q) W, ← h]; abel

lemma J_U1 (x0 t' : ℝ) (q : ℝ × ℝ) : cr (Tg C.γ q) (C.U1 x0 t' q) = C.U2 x0 t' q := by
  unfold U1 U2
  rw [cr_sub_right, cr_smul_right, cr_smul_right, J_NF hκ, J_BF hκ, smul_neg]; abel

lemma J_U2 (x0 t' : ℝ) (q : ℝ × ℝ) : cr (Tg C.γ q) (C.U2 x0 t' q) = -C.U1 x0 t' q := by
  unfold U1 U2
  rw [cr_add_right, cr_smul_right, cr_smul_right, J_NF hκ, J_BF hκ, smul_neg]; abel

lemma U_orth (x0 t' : ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    ⟪C.U1 x0 t' q, C.U1 x0 t' q⟫ = 1 ∧ ⟪C.U2 x0 t' q, C.U2 x0 t' q⟫ = 1
      ∧ ⟪C.U1 x0 t' q, C.U2 x0 t' q⟫ = 0 := by
  have h1 := NF_unit hκ hq; have h2 := BF_unit hκ hq; have h3 := NF_BF hκ q
  have h3' : ⟪C.BF q, C.NF q⟫ = 0 := by rw [real_inner_comm]; exact h3
  have hcs := Real.cos_sq_add_sin_sq (C.thetaF x0 t' q)
  unfold U1 U2
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h1, h2, h3, h3']
  refine ⟨by linear_combination hcs, by linear_combination hcs, by ring⟩

lemma U_inner (x0 t' : ℝ) (q : ℝ × ℝ) (W : E3) :
    ⟪W, C.U1 x0 t' q⟫ = ⟪W, C.NF q⟫ * Real.cos (C.thetaF x0 t' q)
        - ⟪W, C.BF q⟫ * Real.sin (C.thetaF x0 t' q) ∧
      ⟪W, C.U2 x0 t' q⟫ = ⟪W, C.NF q⟫ * Real.sin (C.thetaF x0 t' q)
        + ⟪W, C.BF q⟫ * Real.cos (C.thetaF x0 t' q) := by
  unfold U1 U2
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  constructor <;> ring

lemma U_decomp (x0 t' : ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) {W : E3}
    (hW : ⟪W, Tg C.γ q⟫ = 0) :
    W = ⟪W, C.U1 x0 t' q⟫ • C.U1 x0 t' q + ⟪W, C.U2 x0 t' q⟫ • C.U2 x0 t' q := by
  have hcs := Real.cos_sq_add_sin_sq (C.thetaF x0 t' q)
  obtain ⟨e1, e2⟩ := U_inner hκ x0 t' q W
  rw [e1, e2]
  unfold U1 U2
  generalize Real.cos (C.thetaF x0 t' q) = c at hcs ⊢
  generalize Real.sin (C.thetaF x0 t' q) = s at hcs ⊢
  have e : (⟪W, C.NF q⟫ * c - ⟪W, C.BF q⟫ * s) • (c • C.NF q - s • C.BF q)
      + (⟪W, C.NF q⟫ * s + ⟪W, C.BF q⟫ * c) • (s • C.NF q + c • C.BF q)
      = (⟪W, C.NF q⟫ * (c ^ 2 + s ^ 2)) • C.NF q + (⟪W, C.BF q⟫ * (c ^ 2 + s ^ 2)) • C.BF q := by
    module
  rw [e, hcs, mul_one, mul_one]
  exact decomp hκ hq hW

lemma normsq_U (x0 t' : ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) {W : E3}
    (hW : ⟪W, Tg C.γ q⟫ = 0) :
    ⟪W, W⟫ = ⟪W, C.U1 x0 t' q⟫ ^ 2 + ⟪W, C.U2 x0 t' q⟫ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := U_orth hκ x0 t' hq
  have h3' : ⟪C.U2 x0 t' q, C.U1 x0 t' q⟫ = 0 := by rw [real_inner_comm]; exact h3
  conv_lhs => rw [U_decomp hκ x0 t' hq hW]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2,
    h3, h3']
  ring

end CurveFlow
end Curve
end Untwisting
