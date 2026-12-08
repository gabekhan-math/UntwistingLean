import UntwistingLean.CurveEvol

/-!
# thm:IE in the paper's form, by parabolic rescaling

`γ̃(x, τ) = √M γ(x, t₀ + τ/M)` is again a curve shortening flow, with `∇̃^n k̃ = M^{-(n+1)/2} ∇^n k`
(`Dk_rescale`). So `interior_estimate_unit` gives **thm:IE**: if `|k|² ≤ M` on `[t₀, t₀ + 1/M]`, then
`|∇^n k|² (t - t₀)^n ≤ K_n M` on `(t₀, t₀ + 1/M]`, with `K_n` universal.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace Untwisting
namespace Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine time change `(x, τ) ↦ (x, t₀ + τ/M)`. -/
noncomputable def Aff (t0 M : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, t0 + q.2 / M)

variable {t0 M : ℝ}

lemma fderiv_Aff_apply (q v : ℝ × ℝ) : fderiv ℝ (Aff t0 M) q v = (v.1, v.2 / M) := by
  have hA : HasFDerivAt (fun q : ℝ × ℝ => (q.1, t0 + q.2 / M))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / M) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    refine hasFDerivAt_fst.prodMk ?_
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).const_smul (1 / M)
    have h3 := h2.const_add t0
    convert h3 using 1
    funext p; simp [div_eq_mul_inv, mul_comm]
  have e : Aff t0 M = fun q : ℝ × ℝ => (q.1, t0 + q.2 / M) := rfl
  rw [e, hA.fderiv]
  simp [div_eq_mul_inv, mul_comm]

lemma sm_Aff : Sm (Aff t0 M) := by
  unfold Aff
  exact contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.div_const M))

lemma sm_comp {f : ℝ × ℝ → V} (hf : Sm f) : Sm (fun q => f (Aff t0 M q)) := hf.comp sm_Aff

lemma dv_comp {f : ℝ × ℝ → V} (hf : Sm f) (v q : ℝ × ℝ) :
    Dv v (fun q => f (Aff t0 M q)) q = Dv (v.1, v.2 / M) f (Aff t0 M q) := by
  unfold Dv
  show fderiv ℝ (f ∘ Aff t0 M) q v = _
  rw [fderiv_comp q (hf.diff _) ((sm_Aff (t0 := t0) (M := M)).diff q),
    ContinuousLinearMap.comp_apply, fderiv_Aff_apply]

lemma dv_const_smul {f : ℝ × ℝ → V} (hf : Sm f) (c : ℝ) (v q : ℝ × ℝ) :
    Dv v (fun q => c • f q) q = c • Dv v f q := by
  rw [dv_smul contDiff_const hf, dv_const, zero_smul, zero_add]

lemma Ds_const_smul {γ : ℝ × ℝ → E} {f : ℝ × ℝ → E} (hf : Sm f) (c : ℝ) (q : ℝ × ℝ) :
    Ds γ (fun q => c • f q) q = c • Ds γ f q := by
  unfold Ds; rw [dv_const_smul hf, smul_comm]

/-- The rescaled flow `γ̃(x, τ) = √M γ(x, t₀ + τ/M)`. -/
noncomputable def rescale (γ : ℝ × ℝ → E) (t0 M : ℝ) (q : ℝ × ℝ) : E := √M • γ (Aff t0 M q)

variable {γ : ℝ × ℝ → E} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0) (hM : 0 < M)
include hγ himm hM

lemma sm_rescale : Sm (rescale γ t0 M) := contDiff_const.smul (sm_comp hγ)

lemma gx_rescale (q : ℝ × ℝ) : gx (rescale γ t0 M) q = √M • gx γ (Aff t0 M q) := by
  unfold gx rescale
  rw [dv_const_smul (sm_comp hγ), dv_comp hγ]
  norm_num

lemma himm_rescale (q : ℝ × ℝ) : gx (rescale γ t0 M) q ≠ 0 := by
  rw [gx_rescale hγ himm hM]
  exact smul_ne_zero (Real.sqrt_pos.2 hM).ne' (himm _)

lemma nu_rescale (q : ℝ × ℝ) : nu (rescale γ t0 M) q = √M * nu γ (Aff t0 M q) := by
  unfold nu; rw [gx_rescale hγ himm hM, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma Tg_rescale (q : ℝ × ℝ) : Tg (rescale γ t0 M) q = Tg γ (Aff t0 M q) := by
  unfold Tg
  rw [nu_rescale hγ himm hM, gx_rescale hγ himm hM, smul_smul]
  congr 1
  have := (Real.sqrt_pos.2 hM).ne'
  field_simp

lemma Ds_rescale {f : ℝ × ℝ → E} (hf : Sm f) (q : ℝ × ℝ) :
    Ds (rescale γ t0 M) (fun q => f (Aff t0 M q)) q = (√M)⁻¹ • Ds γ f (Aff t0 M q) := by
  unfold Ds
  rw [nu_rescale hγ himm hM, dv_comp hf, show ((1 : ℝ), (0 : ℝ) / M) = ((1 : ℝ), (0 : ℝ)) by simp,
    smul_smul, mul_inv]

lemma kc_rescale (q : ℝ × ℝ) : kc (rescale γ t0 M) q = (√M)⁻¹ • kc γ (Aff t0 M q) := by
  unfold kc
  have e : Tg (rescale γ t0 M) = fun q => Tg γ (Aff t0 M q) := funext (Tg_rescale hγ himm hM)
  rw [e, Ds_rescale hγ himm hM (sm_Tg hγ himm)]

/-- **`∇̃^n k̃ = M^{-(n+1)/2} ∇^n k`.** -/
lemma Dk_rescale : ∀ n : ℕ, ∀ q : ℝ × ℝ,
    Dk (rescale γ t0 M) n q = ((√M)⁻¹) ^ (n + 1) • Dk γ n (Aff t0 M q)
  | 0, q => by simp only [Dk, zero_add, pow_one]; exact kc_rescale hγ himm hM q
  | n + 1, q => by
    have e : Dk (rescale γ t0 M) n = fun q => ((√M)⁻¹) ^ (n + 1) • Dk γ n (Aff t0 M q) :=
      funext (Dk_rescale n)
    have hD := sm_Dk hγ himm n
    have hDs : Ds (rescale γ t0 M) (Dk (rescale γ t0 M) n) q
        = ((√M)⁻¹) ^ (n + 1) • ((√M)⁻¹ • Ds γ (Dk γ n) (Aff t0 M q)) := by
      rw [e, Ds_const_smul (sm_comp hD), Ds_rescale hγ himm hM hD]
    show nproj (rescale γ t0 M) (Ds (rescale γ t0 M) (Dk (rescale γ t0 M) n)) q = _
    rw [nproj_apply_def, hDs, Tg_rescale hγ himm hM]
    show _ = ((√M)⁻¹) ^ (n + 1 + 1) • nproj γ (Ds γ (Dk γ n)) (Aff t0 M q)
    rw [nproj_apply_def, real_inner_smul_left, real_inner_smul_left]
    module

omit himm hM in
lemma dt_rescale (q : ℝ × ℝ) :
    Dv (0, 1) (rescale γ t0 M) q = (√M / M) • Dv (0, 1) γ (Aff t0 M q) := by
  unfold rescale
  rw [dv_const_smul (sm_comp hγ), dv_comp hγ]
  have e : ((0, 1) : ℝ × ℝ).1 = 0 := rfl
  have e' : (((0 : ℝ), (1 : ℝ) / M) : ℝ × ℝ) = (1 / M) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [e]
  unfold Dv
  rw [e', map_smul, smul_smul]
  congr 1; ring

end Curve

namespace Curve.CurveFlow
open Curve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **thm:IE (interior estimates).** For every `n` there is a universal `K_n` such that, for every
closed curve shortening flow with `|k|² ≤ M` on `[t₀, t₀ + 1/M]`,
`|∇^n k|² (t - t₀)^n ≤ K_n M` for `t ∈ (t₀, t₀ + 1/M]`. -/
theorem interior_estimate (n : ℕ) : ∃ K : ℝ, ∀ (γ : ℝ × ℝ → E) (P : ℝ), 0 < P → Sm γ →
    (∀ q : ℝ × ℝ, γ (q.1 + P, q.2) = γ q) → (∀ q, gx γ q ≠ 0) → ∀ M t0 : ℝ, 0 < M →
    (∀ x, ∀ t ∈ Icc t0 (t0 + 1 / M), Dv (0, 1) γ (x, t) = kc γ (x, t)) →
    (∀ x, ∀ t ∈ Icc t0 (t0 + 1 / M), ‖kc γ (x, t)‖ ^ 2 ≤ M) →
    ∀ x, ∀ t ∈ Ioc t0 (t0 + 1 / M), ‖Dk γ n (x, t)‖ ^ 2 * (t - t0) ^ n ≤ K * M := by
  obtain ⟨K, hK⟩ := interior_estimate_unit (E := E) n
  refine ⟨K, fun γ P hP hγ hper himm M t0 hM hcsf hbd x t ht => ?_⟩
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  have hMM : √M * √M = M := Real.mul_self_sqrt hM.le
  have hwin : ∀ τ ∈ Icc (0 : ℝ) 1, t0 + τ / M ∈ Icc t0 (t0 + 1 / M) := fun τ hτ => by
    constructor
    · have : 0 ≤ τ / M := div_nonneg hτ.1 hM.le
      linarith
    · have : τ / M ≤ 1 / M := div_le_div_of_nonneg_right hτ.2 hM.le
      linarith
  let C : CurveFlow E :=
    { γ := rescale γ t0 M
      P := P
      hP := hP
      hsm := sm_rescale hγ himm hM
      hper := fun q => by
        unfold rescale Aff
        have := hper (q.1, t0 + q.2 / M)
        simp only at this
        rw [this]
      himm := himm_rescale hγ himm hM
      a := 0
      b := 1
      hcsf := fun y τ hτ => by
        rw [dt_rescale hγ, kc_rescale hγ himm hM]
        unfold Aff
        rw [hcsf y _ (hwin τ hτ)]
        congr 1
        field_simp
        rw [Real.sq_sqrt hM.le] }
  have hk1 : ∀ y, ∀ τ ∈ Icc (0 : ℝ) 1, ‖kc C.γ (y, τ)‖ ^ 2 ≤ 1 := fun y τ hτ => by
    show ‖kc (rescale γ t0 M) (y, τ)‖ ^ 2 ≤ 1
    rw [kc_rescale hγ himm hM, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt hM.le]
    have := hbd y _ (hwin τ hτ)
    unfold Aff
    rw [inv_mul_le_iff₀ hM, mul_one]
    exact this
  set s := t - t0 with hs
  have hs0 : 0 < s := by rw [hs]; linarith [ht.1]
  have hτ : M * s ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have := ht.2
    have : s ≤ 1 / M := by rw [hs]; linarith
    rw [le_div_iff₀ hM] at this
    linarith
  have h := hK C subset_rfl hk1 x (M * s) hτ
  have hA : Aff t0 M (x, M * s) = (x, t) := by
    unfold Aff; simp only; congr 1; field_simp; rw [hs]; ring
  have hD : Dk C.γ n (x, M * s) = ((√M)⁻¹) ^ (n + 1) • Dk γ n (x, t) := by
    show Dk (rescale γ t0 M) n (x, M * s) = _
    rw [Dk_rescale hγ himm hM, hA]
  rw [hD, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have ha2 : ((√M)⁻¹) ^ 2 = M⁻¹ := by rw [inv_pow, Real.sq_sqrt hM.le]
  have key : (M * s) ^ n * (((√M)⁻¹) ^ (n + 1) * ‖Dk γ n (x, t)‖) ^ 2
      = (‖Dk γ n (x, t)‖ ^ 2 * s ^ n) / M := by
    rw [mul_pow (((√M)⁻¹) ^ (n + 1)), ← pow_mul, mul_comm (n + 1) 2, pow_mul, ha2, mul_pow,
      pow_succ]
    field_simp
    rw [← mul_pow, mul_one_div_cancel hM.ne', one_pow, one_mul]
  rw [key, div_le_iff₀ hM] at h
  exact h

end Curve.CurveFlow

namespace Curve
end Curve
end Untwisting
