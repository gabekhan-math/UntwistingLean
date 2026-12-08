import UntwistingLean.CurveCalc

/-!
# The geometry of a parametrised curve family in an inner product space

For smooth `γ : ℝ × ℝ → E` with `γ_x ≠ 0`: speed `ν = |γ_x|`, unit tangent `T = γ_x/ν`, arclength
derivative `D_s f = ν⁻¹ f_x`, curvature vector `k = D_s T`, normal projection
`π W = W - ⟨W, T⟩T`, normal connection `∇W = π(D_s W)`, `∇_t W = π(∂_t W)`, and the tower
`∇^n k`. This file holds the facts that need no flow equation.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace Untwisting
namespace Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def gx (γ : ℝ × ℝ → E) : ℝ × ℝ → E := Dv (1, 0) γ
noncomputable def nu (γ : ℝ × ℝ → E) (q : ℝ × ℝ) : ℝ := ‖gx γ q‖
noncomputable def Ds (γ : ℝ × ℝ → E) (f : ℝ × ℝ → V) (q : ℝ × ℝ) : V := (nu γ q)⁻¹ • Dv (1, 0) f q
noncomputable def Tg (γ : ℝ × ℝ → E) (q : ℝ × ℝ) : E := (nu γ q)⁻¹ • gx γ q
noncomputable def kc (γ : ℝ × ℝ → E) : ℝ × ℝ → E := Ds γ (Tg γ)
noncomputable def nproj (γ : ℝ × ℝ → E) (W : ℝ × ℝ → E) (q : ℝ × ℝ) : E :=
  W q - ⟪W q, Tg γ q⟫ • Tg γ q
lemma nproj_apply_def (γ : ℝ × ℝ → E) (W : ℝ × ℝ → E) (q : ℝ × ℝ) :
    nproj γ W q = W q - ⟪W q, Tg γ q⟫ • Tg γ q := rfl

noncomputable def nab (γ : ℝ × ℝ → E) (W : ℝ × ℝ → E) : ℝ × ℝ → E := nproj γ (Ds γ W)
noncomputable def nabt (γ : ℝ × ℝ → E) (W : ℝ × ℝ → E) : ℝ × ℝ → E := nproj γ (Dv (0, 1) W)

/-- The tower `∇^n k`. -/
noncomputable def Dk (γ : ℝ × ℝ → E) : ℕ → ℝ × ℝ → E
  | 0 => kc γ
  | n + 1 => nab γ (Dk γ n)

variable {γ : ℝ × ℝ → E} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma nu_pos (q : ℝ × ℝ) : 0 < nu γ q := norm_pos_iff.2 (himm q)

lemma nu_ne (q : ℝ × ℝ) : nu γ q ≠ 0 := (nu_pos hγ himm q).ne'

omit himm in
lemma sm_gx : Sm (gx γ) := hγ.dv _

lemma sm_nu : Sm (nu γ) := (sm_gx hγ).norm ℝ himm

lemma sm_nuinv : Sm (fun q => (nu γ q)⁻¹) := (sm_nu hγ himm).inv' (nu_ne hγ himm)

lemma sm_Ds {f : ℝ × ℝ → V} (hf : Sm f) : Sm (Ds γ f) := (sm_nuinv hγ himm).smul (hf.dv _)

lemma sm_Tg : Sm (Tg γ) := (sm_nuinv hγ himm).smul (sm_gx hγ)

lemma sm_kc : Sm (kc γ) := sm_Ds hγ himm (sm_Tg hγ himm)

lemma sm_nproj {W : ℝ × ℝ → E} (hW : Sm W) : Sm (nproj γ W) :=
  hW.sub ((hW.inner' (sm_Tg hγ himm)).smul (sm_Tg hγ himm))

lemma sm_nab {W : ℝ × ℝ → E} (hW : Sm W) : Sm (nab γ W) :=
  sm_nproj hγ himm (sm_Ds hγ himm hW)

lemma sm_nabt {W : ℝ × ℝ → E} (hW : Sm W) : Sm (nabt γ W) := sm_nproj hγ himm (hW.dv _)

lemma sm_Dk (n : ℕ) : Sm (Dk γ n) := by
  induction n with
  | zero => exact sm_kc hγ himm
  | succ n ih => exact sm_nab hγ himm ih

lemma Tg_inner_self (q : ℝ × ℝ) : ⟪Tg γ q, Tg γ q⟫ = 1 := by
  unfold Tg
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := nu_ne hγ himm q
  unfold nu at h ⊢
  field_simp

/-- `D_s` is a derivation for inner products. -/
lemma Ds_inner {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    Ds γ (fun p => ⟪f p, g p⟫) q = ⟪Ds γ f q, g q⟫ + ⟪f q, Ds γ g q⟫ := by
  unfold Ds
  rw [dv_inner hf hg, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- `D_s` is a derivation for scalar multiples. -/
lemma Ds_smul {c : ℝ × ℝ → ℝ} {f : ℝ × ℝ → E} (hc : Sm c) (hf : Sm f) (q : ℝ × ℝ) :
    Ds γ (fun p => c p • f p) q = Ds γ c q • f q + c q • Ds γ f q := by
  unfold Ds
  rw [dv_smul hc hf]
  simp only [smul_add, smul_smul, smul_eq_mul]
  rw [mul_comm (c q)]

lemma Ds_add {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    Ds γ (fun p => f p + g p) q = Ds γ f q + Ds γ g q := by
  unfold Ds; rw [dv_add hf hg, smul_add]

lemma Ds_sub {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    Ds γ (fun p => f p - g p) q = Ds γ f q - Ds γ g q := by
  unfold Ds; rw [dv_sub hf hg, smul_sub]

omit hγ himm in
lemma Ds_const (c : V) (q : ℝ × ℝ) : Ds γ (fun _ => c) q = 0 := by
  unfold Ds; rw [dv_const, smul_zero]

/-- `⟨T, k⟩ = 0`. -/
lemma Tg_inner_kc (q : ℝ × ℝ) : ⟪Tg γ q, kc γ q⟫ = 0 := by
  have h := Ds_inner hγ himm (sm_Tg hγ himm) (sm_Tg hγ himm) q
  have e : (fun p => ⟪Tg γ p, Tg γ p⟫) = fun _ => (1 : ℝ) := funext (Tg_inner_self hγ himm)
  rw [e, Ds_const] at h
  unfold kc
  rw [real_inner_comm] at h
  linarith

/-- A field is normal when `⟨W, T⟩ = 0` everywhere. -/
def Normal (γ : ℝ × ℝ → E) (W : ℝ × ℝ → E) : Prop := ∀ q, ⟪W q, Tg γ q⟫ = 0

lemma normal_nproj (W : ℝ × ℝ → E) : Normal γ (nproj γ W) := fun q => by
  unfold nproj
  rw [inner_sub_left, real_inner_smul_left, Tg_inner_self hγ himm]; ring

lemma normal_kc : Normal γ (kc γ) := fun q => by
  rw [real_inner_comm]; exact Tg_inner_kc hγ himm q

lemma normal_Dk (n : ℕ) : Normal γ (Dk γ n) := by
  cases n with
  | zero => exact normal_kc hγ himm
  | succ n => exact normal_nproj hγ himm _

omit hγ himm in
lemma nproj_normal {W : ℝ × ℝ → E} (hW : Normal γ W) (q : ℝ × ℝ) : nproj γ W q = W q := by
  unfold nproj; rw [hW q, zero_smul, sub_zero]

/-- For a normal field, `D_s W = ∇W - ⟨W, k⟩T`. -/
lemma Ds_normal {W : ℝ × ℝ → E} (hW : Sm W) (hn : Normal γ W) (q : ℝ × ℝ) :
    Ds γ W q = nab γ W q - ⟪W q, kc γ q⟫ • Tg γ q := by
  have h := Ds_inner hγ himm hW (sm_Tg hγ himm) q
  have e : (fun p => ⟪W p, Tg γ p⟫) = fun _ => (0 : ℝ) := funext hn
  rw [e, Ds_const] at h
  have hk : ⟪Ds γ W q, Tg γ q⟫ = -⟪W q, kc γ q⟫ := by unfold kc; linarith
  unfold nab nproj
  rw [hk, neg_smul, sub_neg_eq_add, add_sub_cancel_right]

/-- For a normal field, `∂_t W = ∇_t W - ⟨W, ∂_t T⟩T`. -/
lemma Dt_normal {W : ℝ × ℝ → E} (hW : Sm W) (hn : Normal γ W) (q : ℝ × ℝ) :
    Dv (0, 1) W q = nabt γ W q - ⟪W q, Dv (0, 1) (Tg γ) q⟫ • Tg γ q := by
  have h := dv_inner hW (sm_Tg hγ himm) (0, 1) q
  have e : (fun p => ⟪W p, Tg γ p⟫) = fun _ => (0 : ℝ) := funext hn
  rw [e, dv_const] at h
  have hk : ⟪Dv (0, 1) W q, Tg γ q⟫ = -⟪W q, Dv (0, 1) (Tg γ) q⟫ := by linarith
  unfold nabt nproj
  rw [hk, neg_smul, sub_neg_eq_add, add_sub_cancel_right]

/-- For normal fields, `D_s⟨V, W⟩ = ⟨∇V, W⟩ + ⟨V, ∇W⟩`. -/
lemma Ds_inner_normal {U W : ℝ × ℝ → E} (hU : Sm U) (hW : Sm W) (hUn : Normal γ U)
    (hWn : Normal γ W) (q : ℝ × ℝ) :
    Ds γ (fun p => ⟪U p, W p⟫) q = ⟪nab γ U q, W q⟫ + ⟪U q, nab γ W q⟫ := by
  rw [Ds_inner hγ himm hU hW, Ds_normal hγ himm hU hUn, Ds_normal hγ himm hW hWn,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (W q) (Tg γ q), hWn q, hUn q]
  ring

/-- For normal fields, `∂_t⟨V, W⟩ = ⟨∇_t V, W⟩ + ⟨V, ∇_t W⟩`. -/
lemma Dt_inner_normal {U W : ℝ × ℝ → E} (hU : Sm U) (hW : Sm W) (hUn : Normal γ U)
    (hWn : Normal γ W) (q : ℝ × ℝ) :
    Dv (0, 1) (fun p => ⟪U p, W p⟫) q = ⟪nabt γ U q, W q⟫ + ⟪U q, nabt γ W q⟫ := by
  rw [dv_inner hU hW, Dt_normal hγ himm hU hUn, Dt_normal hγ himm hW hWn,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (W q) (Tg γ q), hWn q, hUn q]
  ring

end Curve
end Untwisting
