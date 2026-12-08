import Mathlib
import UntwistingLean.BernCore1

/-!
# Stage (e), part 5: the geometric identities behind the `AnalyticCore` fields

With `p_j = ⟨k, U_j⟩` at a point of the window:
* `ck_normsq`: `p₁² + p₂² = |k|²`;
* `ck_cross`: `p₁⟨W,U₂⟩ - p₂⟨W,U₁⟩ = ⟨Jk, W⟩` for normal `W`;
* `ck_xi`: `p₁ 𝔇p₂ - p₂ 𝔇p₁ = N ζ`;
* `ck_t`: `p₁ ∂_t p₂ - p₂ ∂_t p₁ = ∂_s ζ + ϖ |k|²`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve
namespace CurveFlow

variable {C : CurveFlow E3} (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 t' : ℝ)
include hκ

lemma ck_normsq {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    ck1 C x0 t' q ^ 2 + ck2 C x0 t' q ^ 2 = ‖kc C.γ q‖ ^ 2 := by
  unfold ck1 ck2
  rw [← normsq_U hκ x0 t' hq ((good_kc C.hsm C.himm).2 q), real_inner_self_eq_norm_sq]

lemma ck_cross {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) (W : E3) :
    ck1 C x0 t' q * ⟪W, C.U2 x0 t' q⟫ - ck2 C x0 t' q * ⟪W, C.U1 x0 t' q⟫
      = ⟪cr (Tg C.γ q) (kc C.γ q), W⟫ := by
  have hJ : ⟪cr (Tg C.γ q) (kc C.γ q), Tg C.γ q⟫ = 0 := inner_cr_left _ _
  have hd := U_decomp hκ x0 t' hq hJ
  rw [cJ1 hκ x0 t' q, cJ2 hκ x0 t' q] at hd
  conv_rhs => rw [hd]
  unfold ck1 ck2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm W,
    real_inner_comm W]
  ring

lemma ck_xi {q : ℝ × ℝ} (hq : q.2 ∈ Icc C.a C.b) :
    ck1 C x0 t' q * Dξ C.γ t' (ck2 C x0 t') q - ck2 C x0 t' q * Dξ C.γ t' (ck1 C x0 t') q
      = etaξ C t' q := by
  have hk := good_kc C.hsm C.himm
  unfold ck1 ck2
  rw [Dξ_c1 hκ x0 t' hk hq, Dξ_c2 hκ x0 t' hk hq]
  have := ck_cross hκ x0 t' hq (Eξ C.γ t' (kc C.γ) q)
  unfold ck1 ck2 at this
  rw [this, etaξ_eq]; rfl

lemma Jk_Dk {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ⟪cr (Tg C.γ q) (kc C.γ q), nabt C.γ (kc C.γ) q⟫ = Ds C.γ C.zeta q := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hJk := good_Jf hsm him hk
  have hNk := good_nab hsm him hk
  obtain ⟨x, t⟩ := q
  have hqt : t ∈ Icc C.a C.b := C.Win_Icc hq
  have e1 := C.nabt_kc (x := x) hqt
  have e2 : Ds C.γ C.zeta (x, t) = ⟪nab C.γ (Jf C.γ (kc C.γ)) (x, t), nab C.γ (kc C.γ) (x, t)⟫
      + ⟪Jf C.γ (kc C.γ) (x, t), nab C.γ (nab C.γ (kc C.γ)) (x, t)⟫ := by
    have hz : C.zeta = fun p => ⟪Jf C.γ (kc C.γ) p, nab C.γ (kc C.γ) p⟫ := by funext p; rfl
    rw [hz]
    exact Ds_inner' hsm him hJk hNk (x, t)
  have e3 : nab C.γ (Jf C.γ (kc C.γ)) (x, t) = Jf C.γ (nab C.γ (kc C.γ)) (x, t) :=
    nab_Jf hsm him hk.1 hk.2 (x, t)
  have e4 : ⟪Jf C.γ (nab C.γ (kc C.γ)) (x, t), nab C.γ (kc C.γ) (x, t)⟫ = 0 := inner_cr_right _ _
  have h0 : ⟪cr (Tg C.γ (x, t)) (kc C.γ (x, t)), kc C.γ (x, t)⟫ = 0 := inner_cr_right _ _
  have hJ : Jf C.γ (kc C.γ) (x, t) = cr (Tg C.γ (x, t)) (kc C.γ (x, t)) := rfl
  rw [e2, e3, e4, zero_add, e1, inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero, hJ]

lemma ck_t {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ck1 C x0 t' q * Pt (ck2 C x0 t') q - ck2 C x0 t' q * Pt (ck1 C x0 t') q
      = Ds C.γ C.zeta q + C.varpi x0 t' q * ‖kc C.γ q‖ ^ 2 := by
  have hk := good_kc C.hsm C.himm
  have hqI := C.Win_Icc hq
  have e1 : Pt (ck1 C x0 t') q = ⟪nabt C.γ (kc C.γ) q, C.U1 x0 t' q⟫
      - C.varpi x0 t' q * ck2 C x0 t' q := Pt_c1 hκ x0 t' hk hq
  have e2 : Pt (ck2 C x0 t') q = ⟪nabt C.γ (kc C.γ) q, C.U2 x0 t' q⟫
      + C.varpi x0 t' q * ck1 C x0 t' q := Pt_c2 hκ x0 t' hk hq
  rw [e1, e2, ← Jk_Dk hκ hq, ← ck_cross hκ x0 t' hqI, ← ck_normsq hκ x0 t' hqI]
  ring

end CurveFlow
end Curve
end Untwisting
