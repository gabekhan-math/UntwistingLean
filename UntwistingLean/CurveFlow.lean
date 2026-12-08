import UntwistingLean.CurveGeom

/-!
# Curve shortening flow: the evolution identities of lem:evol

`CurveFlow E`: a smooth, `x`-periodic, immersed `γ : ℝ × ℝ → E` solving `γ_t = k` (curve shortening
flow in a material coordinate) at the times `t ∈ [a, b]`. (Global smoothness costs nothing:
compose the time variable with a smooth map that is the identity near the window.)

At window points: `ν_t = -|k|²ν`, `T_t = ∇k`, `[∂_t, D_s] = |k|² D_s`,
`∇_t k = ∇²k + |k|²k`, and for normal `W`,
`∇_t∇W = ∇∇_t W + |k|²∇W + ⟨W, k⟩∇k - ⟨W, ∇k⟩k` (lem:evol).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace Untwisting
namespace Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A closed curve shortening flow on the window `t ∈ [a, b]`. -/
structure CurveFlow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  γ : ℝ × ℝ → E
  P : ℝ
  hP : 0 < P
  hsm : Sm γ
  hper : ∀ q : ℝ × ℝ, γ (q.1 + P, q.2) = γ q
  himm : ∀ q, gx γ q ≠ 0
  a : ℝ
  b : ℝ
  hcsf : ∀ x, ∀ t ∈ Icc a b, Dv (0, 1) γ (x, t) = kc γ (x, t)

/-- The `x`-derivative at `(x, t)` depends only on the line `{t} × ℝ`. -/
lemma dx_congr_line {f g : ℝ × ℝ → V} (hf : Sm f) (hg : Sm g) {t : ℝ}
    (h : ∀ y, f (y, t) = g (y, t)) (x : ℝ) : Dv (1, 0) f (x, t) = Dv (1, 0) g (x, t) := by
  have h1 := hasDerivAt_x hf x t
  have h2 := hasDerivAt_x hg x t
  have e : (fun y => f (y, t)) = fun y => g (y, t) := funext h
  rw [e] at h1
  exact h1.unique h2

namespace CurveFlow
variable (C : CurveFlow E)

local notation "γ" => C.γ
local notation "ν" => nu C.γ
local notation "T" => Tg C.γ
local notation "k" => kc C.γ

lemma Ds_congr_line {f g : ℝ × ℝ → V} (hf : Sm f) (hg : Sm g) {t : ℝ}
    (h : ∀ y, f (y, t) = g (y, t)) (x : ℝ) : Ds γ f (x, t) = Ds γ g (x, t) := by
  unfold Ds; rw [dx_congr_line hf hg h]

lemma gx_eq (q : ℝ × ℝ) : gx γ q = ν q • T q := by
  unfold Tg; rw [smul_smul, mul_inv_cancel₀ (nu_ne C.hsm C.himm q), one_smul]

/-- `∂_t γ_x = ∂_x k` on the window. -/
lemma Dt_gx {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    Dv (0, 1) (gx γ) (x, t) = Dv (1, 0) k (x, t) := by
  unfold gx
  rw [dv_comm C.hsm]
  exact dx_congr_line (C.hsm.dv _) (sm_kc C.hsm C.himm) (fun y => C.hcsf y t ht) x

/-- `|k|² + ⟨T, D_s k⟩ = 0`. -/
lemma kk_add (q : ℝ × ℝ) : ⟪k q, k q⟫ + ⟪T q, Ds γ k q⟫ = 0 := by
  have h := Ds_inner C.hsm C.himm (sm_Tg C.hsm C.himm) (sm_kc C.hsm C.himm) q
  have e : (fun p => ⟪T p, k p⟫) = fun _ => (0 : ℝ) := funext (Tg_inner_kc C.hsm C.himm)
  rw [e, Ds_const] at h
  unfold kc at h ⊢
  linarith

/-- **`ν_t = -|k|² ν`** on the window (F1). -/
lemma Dt_nu {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    Dv (0, 1) ν (x, t) = -⟪k (x, t), k (x, t)⟫ * ν (x, t) := by
  have hν := sm_nu C.hsm C.himm
  have hg := sm_gx C.hsm
  have hnn := nu_ne C.hsm C.himm (x, t)
  -- `ν² = ⟨γ_x, γ_x⟩`
  have e : (fun q => ν q * ν q) = fun q => ⟪gx γ q, gx γ q⟫ := funext fun q => by
    rw [real_inner_self_eq_norm_sq]; unfold nu; ring
  have h1 := dv_mul hν hν (0, 1) (x, t)
  rw [e, dv_inner hg hg, Dt_gx C ht] at h1
  have hk : Dv (1, 0) k (x, t) = ν (x, t) • Ds γ k (x, t) := by
    unfold Ds; rw [smul_smul, mul_inv_cancel₀ hnn, one_smul]
  rw [hk, gx_eq C, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right] at h1
  have hkk := kk_add C (x, t)
  have : 2 * ν (x, t) * (Dv (0, 1) ν (x, t) + ⟪k (x, t), k (x, t)⟫ * ν (x, t)) = 0 := by
    have hTD : ⟪T (x, t), Ds γ k (x, t)⟫ = -⟪k (x, t), k (x, t)⟫ := by linarith
    rw [hTD] at h1
    have hDT' : ⟪k (x, t), k (x, t)⟫ + ⟪Ds γ k (x, t), T (x, t)⟫ = 0 := by
      rw [real_inner_comm (T (x, t)) (Ds γ k (x, t))]; exact hkk
    linear_combination (-1 : ℝ) * h1 + (ν (x, t)) ^ 2 * hDT'
  have h2 : (2 * ν (x, t)) ≠ 0 := mul_ne_zero two_ne_zero hnn
  have := (mul_eq_zero.1 this).resolve_left h2
  linarith

/-- **`T_t = ∇k`** on the window. -/
lemma Dt_Tg {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    Dv (0, 1) T (x, t) = nab γ k (x, t) := by
  have hν := sm_nu C.hsm C.himm
  have hnn := nu_ne C.hsm C.himm (x, t)
  have hTd : Dv (0, 1) T (x, t)
      = Dv (0, 1) (fun q => (ν q)⁻¹) (x, t) • gx γ (x, t) + (ν (x, t))⁻¹ • Dv (0, 1) (gx γ) (x, t) :=
    dv_smul (sm_nuinv C.hsm C.himm) (sm_gx C.hsm) _ _
  rw [hTd, dv_inv hν (nu_ne C.hsm C.himm), Dt_nu C ht, Dt_gx C ht]
  have hDs : (ν (x, t))⁻¹ • Dv (1, 0) k (x, t) = Ds γ k (x, t) := rfl
  rw [hDs, Ds_normal C.hsm C.himm (sm_kc C.hsm C.himm) (normal_kc C.hsm C.himm), gx_eq C,
    smul_smul]
  have : -(ν (x, t) ^ 2)⁻¹ * (-⟪k (x, t), k (x, t)⟫ * ν (x, t)) * ν (x, t) = ⟪k (x, t), k (x, t)⟫ := by
    field_simp
  rw [this]
  abel

/-- **`[∂_t, D_s] = |k|² D_s`** on the window. -/
lemma Dt_Ds {f : ℝ × ℝ → V} (hf : Sm f) {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    Dv (0, 1) (Ds γ f) (x, t) = Ds γ (Dv (0, 1) f) (x, t) + ⟪k (x, t), k (x, t)⟫ • Ds γ f (x, t) := by
  have hν := sm_nu C.hsm C.himm
  have hnn := nu_ne C.hsm C.himm (x, t)
  have h := dv_smul (sm_nuinv C.hsm C.himm) (hf.dv (1, 0)) (0, 1) (x, t)
  have e : Ds γ f = fun q => (ν q)⁻¹ • Dv (1, 0) f q := rfl
  rw [e, h, dv_inv hν (nu_ne C.hsm C.himm), Dt_nu C ht, dv_comm hf]
  unfold Ds
  rw [smul_smul]
  have : -(ν (x, t) ^ 2)⁻¹ * (-⟪k (x, t), k (x, t)⟫ * ν (x, t)) = ⟪k (x, t), k (x, t)⟫ * (ν (x, t))⁻¹ := by
    field_simp
  rw [this, ← smul_smul]
  abel

/-- Pointwise normal projection, and its linearity. -/
lemma nproj_apply (W : ℝ × ℝ → E) (q : ℝ × ℝ) :
    nproj γ W q = W q - ⟪W q, T q⟫ • T q := rfl

lemma proj_T (q : ℝ × ℝ) : T q - ⟪T q, T q⟫ • T q = 0 := by
  rw [Tg_inner_self C.hsm C.himm, one_smul, sub_self]

/-- **`∇_t k = ∇²k + |k|² k`** on the window (lem:evol, first identity). -/
lemma nabt_kc {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    nabt γ k (x, t) = nab γ (nab γ k) (x, t) + ⟪k (x, t), k (x, t)⟫ • k (x, t) := by
  have hT := sm_Tg C.hsm C.himm
  have h1 : Dv (0, 1) k (x, t) = Ds γ (Dv (0, 1) T) (x, t) + ⟪k (x, t), k (x, t)⟫ • k (x, t) :=
    Dt_Ds C hT ht
  have h2 : Ds γ (Dv (0, 1) T) (x, t) = Ds γ (nab γ k) (x, t) :=
    Ds_congr_line C (hT.dv _) (sm_nab C.hsm C.himm (sm_kc C.hsm C.himm))
      (fun y => Dt_Tg C ht) x
  have hkn := normal_kc C.hsm C.himm (x, t)
  show nproj γ (Dv (0, 1) k) (x, t)
    = nproj γ (Ds γ (nab γ k)) (x, t) + ⟪k (x, t), k (x, t)⟫ • k (x, t)
  rw [nproj_apply, nproj_apply, h1, h2, inner_add_left, real_inner_smul_left, hkn, mul_zero,
    add_zero]
  abel

/-- **`[∇_t, ∇]W = |k|²∇W + ⟨W, k⟩∇k - ⟨W, ∇k⟩k`** for normal `W`, on the window
(lem:evol, second identity). -/
lemma nabt_nab {W : ℝ × ℝ → E} (hW : Sm W) (hn : Normal γ W) {x t : ℝ} (ht : t ∈ Icc C.a C.b) :
    nabt γ (nab γ W) (x, t) = nab γ (nabt γ W) (x, t) + ⟪k (x, t), k (x, t)⟫ • nab γ W (x, t)
      + ⟪W (x, t), k (x, t)⟫ • nab γ k (x, t) - ⟪W (x, t), nab γ k (x, t)⟫ • k (x, t) := by
  have hsm := C.hsm
  have him := C.himm
  have hT := sm_Tg hsm him
  have hk := sm_kc hsm him
  have hDsW := sm_Ds hsm him hW
  have hWk : Sm (fun p => ⟪W p, k p⟫) := hW.inner' hk
  have hWT : Sm (fun p => ⟪W p, Dv (0, 1) T p⟫) := hW.inner' (hT.dv _)
  set q : ℝ × ℝ := (x, t)
  -- `∇W = D_s W + ⟨W, k⟩T` as functions
  have hnabW : nab γ W = fun p => Ds γ W p + ⟪W p, k p⟫ • T p := funext fun p => by
    rw [Ds_normal hsm him hW hn p]; abel
  have e1 : Dv (0, 1) (nab γ W) q = (Ds γ (Dv (0, 1) W) q + ⟪k q, k q⟫ • Ds γ W q)
      + (Dv (0, 1) (fun p => ⟪W p, k p⟫) q • T q + ⟪W q, k q⟫ • Dv (0, 1) T q) := by
    rw [hnabW, dv_add hDsW (hWk.smul hT), dv_smul hWk hT, Dt_Ds C hW ht]
  -- `∂_t W = ∇_t W - ⟨W, T_t⟩T` as functions
  have hDtW : Dv (0, 1) W = fun p => nabt γ W p - ⟪W p, Dv (0, 1) T p⟫ • T p :=
    funext fun p => Dt_normal hsm him hW hn p
  have e2 : Ds γ (Dv (0, 1) W) q = Ds γ (nabt γ W) q
      - (Ds γ (fun p => ⟪W p, Dv (0, 1) T p⟫) q • T q + ⟪W q, Dv (0, 1) T q⟫ • k q) := by
    rw [hDtW, Ds_sub hsm him (sm_nabt hsm him hW) (hWT.smul hT), Ds_smul hsm him hWT hT]
    rfl
  have e3 : Dv (0, 1) T q = nab γ k q := Dt_Tg C ht
  have hkT : ⟪k q, T q⟫ = 0 := normal_kc hsm him q
  have hnkT : ⟪nab γ k q, T q⟫ = 0 := normal_nproj hsm him _ q
  have hTT : ⟪T q, T q⟫ = 1 := Tg_inner_self hsm him q
  show nproj γ (Dv (0, 1) (nab γ W)) q = nproj γ (Ds γ (nabt γ W)) q
      + ⟪k q, k q⟫ • nproj γ (Ds γ W) q + ⟪W q, k q⟫ • nab γ k q - ⟪W q, nab γ k q⟫ • k q
  rw [nproj_apply, nproj_apply, nproj_apply, e1, e2, e3]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hkT, hnkT, hTT]
  module

end CurveFlow
end Curve
end Untwisting
