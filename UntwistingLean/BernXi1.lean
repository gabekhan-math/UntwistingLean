import Mathlib
import UntwistingLean.BernGeo3

/-!
# Stage (d), part 2: the coordinate `ξ` (arclength at time `t'`) as operators

In the material coordinate `x`, `∂_ξ = ν(x,t')⁻¹ ∂_x` (the chart has derivative `1/ν(·,t')`).
* `w0 = ν(·,t')⁻¹` (time-independent), `Nf = ν/ν(·,t')` (the note's `ν` in the coordinate `ξ`);
* `Dξ f = w0 ∂_x f = Nf ∂_s f` on scalars, `Eξ W = Nf ∇W` on normal fields (the covariant `∂_ξ`);
* `Dξ` commutes with `∂_t` (`Dξ_Pt`), Leibniz rules `Dξ_mul`, `Eξ_smul`, `Dξ_inner`, and their iterates.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

section
variable {γ : ℝ × ℝ → E3} (t' : ℝ)

/-- `ν(x, t')⁻¹`. -/
noncomputable def w0 (γ : ℝ × ℝ → E3) (t' : ℝ) (q : ℝ × ℝ) : ℝ := (nu γ (q.1, t'))⁻¹
/-- `N = ν(x,t)/ν(x,t')`. -/
noncomputable def Nf (γ : ℝ × ℝ → E3) (t' : ℝ) (q : ℝ × ℝ) : ℝ := nu γ q * w0 γ t' q
/-- `∂_ξ` on scalars. -/
noncomputable def Dξ (γ : ℝ × ℝ → E3) (t' : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  w0 γ t' q * Dv (1, 0) f q
/-- The covariant `∂_ξ` on normal fields. -/
noncomputable def Eξ (γ : ℝ × ℝ → E3) (t' : ℝ) (W : ℝ × ℝ → E3) (q : ℝ × ℝ) : E3 :=
  Nf γ t' q • nab γ W q

variable (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma sm_w0 : Sm (w0 γ t') :=
  (sm_nuinv hγ himm).comp (contDiff_fst.prodMk contDiff_const)

lemma sm_Nf : Sm (Nf γ t') := (sm_nu hγ himm).mul (sm_w0 t' hγ himm)

lemma sm_Dξ {f : ℝ × ℝ → ℝ} (hf : Sm f) : Sm (Dξ γ t' f) := (sm_w0 t' hγ himm).mul (hf.dv _)

lemma sm_iter_Dξ {f : ℝ × ℝ → ℝ} (hf : Sm f) (i : ℕ) : Sm ((Dξ γ t')^[i] f) := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact sm_Dξ t' hγ himm ih

lemma good_Eξ {W : ℝ × ℝ → E3} (hW : Good γ W) : Good γ (Eξ γ t' W) :=
  good_smul (sm_Nf t' hγ himm) (good_nab hγ himm hW)

lemma good_iter_Eξ {W : ℝ × ℝ → E3} (hW : Good γ W) (a : ℕ) : Good γ ((Eξ γ t')^[a] W) := by
  induction a with
  | zero => exact hW
  | succ a ih => rw [Function.iterate_succ_apply']; exact good_Eξ t' hγ himm ih

lemma Dξ_eq (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Dξ γ t' f q = Nf γ t' q * Ds γ f q := by
  unfold Dξ Nf Ds
  rw [smul_eq_mul, ← mul_assoc, mul_comm (nu γ q), mul_assoc, mul_assoc,
    ← mul_assoc (nu γ q), mul_inv_cancel₀ (nu_ne hγ himm q), one_mul]

lemma Pt_w0 (q : ℝ × ℝ) : Pt (w0 γ t') q = 0 := by
  obtain ⟨x, t⟩ := q
  have h1 := hasDerivAt_t (sm_w0 t' hγ himm) x t
  have h2 : HasDerivAt (fun s => w0 γ t' (x, s)) 0 t := by
    simp only [w0]; exact hasDerivAt_const _ _
  exact h1.unique h2

lemma Dξ_Pt {f : ℝ × ℝ → ℝ} (hf : Sm f) (q : ℝ × ℝ) :
    Pt (Dξ γ t' f) q = Dξ γ t' (Pt f) q := by
  unfold Dξ Pt
  rw [dv_mul (sm_w0 t' hγ himm) (hf.dv _), show Dv (0, 1) (w0 γ t') q = 0 from Pt_w0 t' hγ himm q,
    zero_mul, zero_add, dv_comm hf]

lemma iter_Dξ_Pt {f : ℝ × ℝ → ℝ} (hf : Sm f) (i : ℕ) :
    Pt ((Dξ γ t')^[i] f) = (Dξ γ t')^[i] (Pt f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext q
    rw [Function.iterate_succ_apply', Dξ_Pt t' hγ himm (sm_iter_Dξ t' hγ himm hf i),
      Function.iterate_succ_apply', ih]

lemma iter_Dξ_iter_Pt {f : ℝ × ℝ → ℝ} (hf : Sm f) (i l : ℕ) :
    Pt^[l] ((Dξ γ t')^[i] f) = (Dξ γ t')^[i] (Pt^[l] f) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iter_Dξ_Pt t' hγ himm hf i]
    exact ih (hf.dv _)

lemma Dξ_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, Sm (f i))
    (q : ℝ × ℝ) : Dξ γ t' (fun p => ∑ i ∈ s, f i p) q = ∑ i ∈ s, Dξ γ t' (f i) q := by
  rw [Dξ.eq_1]
  have h : Dv (1, 0) (fun p => ∑ i ∈ s, f i p) q = ∑ i ∈ s, Dv (1, 0) (f i) q := by
    unfold Dv
    rw [fderiv_fun_sum fun i hi => (hf i hi).diff q]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  rw [h, mul_sum]
  exact sum_congr rfl fun i _ => (Dξ.eq_1 _ _ _ _).symm

lemma Dξ_mul {c d : ℝ × ℝ → ℝ} (hc : Sm c) (hd : Sm d) (q : ℝ × ℝ) :
    Dξ γ t' (fun p => c p * d p) q = Dξ γ t' c q * d q + c q * Dξ γ t' d q := by
  rw [Dξ.eq_1, Dξ.eq_1, Dξ.eq_1, dv_mul hc hd]; ring

lemma Dξ_const_mul {c : ℝ × ℝ → ℝ} (hc : Sm c) (r : ℝ) (q : ℝ × ℝ) :
    Dξ γ t' (fun p => r * c p) q = r * Dξ γ t' c q := by
  rw [Dξ.eq_1, Dξ.eq_1, dv_mul contDiff_const hc, dv_const]; ring

lemma iter_Dξ_mul {c d : ℝ × ℝ → ℝ} (hc : Sm c) (hd : Sm d) (n : ℕ) :
    (Dξ γ t')^[n] (fun p => c p * d p)
      = fun q => ∑ m ∈ range (n + 1), (n.choose m : ℝ)
          * ((Dξ γ t')^[m] c q * (Dξ γ t')^[n - m] d q) := by
  induction n with
  | zero => funext q; simp
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hc' := sm_iter_Dξ t' hγ himm hc
    have hd' := sm_iter_Dξ t' hγ himm hd
    have hterm : ∀ m ∈ range (n + 1), Sm (fun p => (n.choose m : ℝ) * ((Dξ γ t')^[m] c p
        * (Dξ γ t')^[n - m] d p)) := fun m _ => contDiff_const.mul ((hc' m).mul (hd' _))
    rw [Dξ_sum t' hγ himm _ hterm]
    have hstep : ∀ m ∈ range (n + 1), Dξ γ t' (fun p => (n.choose m : ℝ) * ((Dξ γ t')^[m] c p
        * (Dξ γ t')^[n - m] d p)) q
        = (n.choose m : ℝ) * ((Dξ γ t')^[m] c q * (Dξ γ t')^[n + 1 - m] d q)
          + (n.choose m : ℝ) * ((Dξ γ t')^[m + 1] c q * (Dξ γ t')^[n - m] d q) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [Dξ_const_mul t' hγ himm ((hc' m).mul (hd' _)), Dξ_mul t' hγ himm (hc' m) (hd' _),
        show n + 1 - m = n - m + 1 by omega, Function.iterate_succ_apply' (Dξ γ t') m,
        Function.iterate_succ_apply' (Dξ γ t') (n - m)]
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h := sum_choose_succ_nsmul (fun i j => (Dξ γ t')^[i] c q * (Dξ γ t')^[j] d q) n
    simp only [nsmul_eq_mul] at h
    rw [h]

lemma Eξ_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (q : ℝ × ℝ) :
    Eξ γ t' (fun p => c p • W p) q = Dξ γ t' c q • W q + c q • Eξ γ t' W q := by
  unfold Eξ
  rw [nab_smul hγ himm hc hW, Dξ_eq t' hγ himm, smul_add, smul_smul, smul_smul, smul_smul,
    mul_comm (Nf γ t' q) (c q)]

lemma Eξ_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Sm (W i))
    (q : ℝ × ℝ) : Eξ γ t' (fun p => ∑ i ∈ s, W i p) q = ∑ i ∈ s, Eξ γ t' (W i) q := by
  unfold Eξ; rw [nab_sum s hW, smul_sum]

lemma Eξ_nsmul {W : ℝ × ℝ → E3} (hW : Good γ W) (n : ℕ) (q : ℝ × ℝ) :
    Eξ γ t' (fun p => n • W p) q = n • Eξ γ t' W q := by
  unfold Eξ; rw [nab_nsmul hγ himm hW, smul_comm]

lemma iter_Eξ_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (a : ℕ) :
    (Eξ γ t')^[a] (fun p => c p • W p)
      = fun q => ∑ i ∈ range (a + 1), a.choose i
          • ((Dξ γ t')^[i] c q • (Eξ γ t')^[a - i] W q) := by
  induction a with
  | zero => funext q; simp
  | succ a ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hD := sm_iter_Dξ t' hγ himm hc
    have hG : ∀ m, Good γ ((Eξ γ t')^[m] W) := good_iter_Eξ t' hγ himm hW
    have hterm : ∀ i ∈ range (a + 1), Sm (fun p => a.choose i • ((Dξ γ t')^[i] c p
        • (Eξ γ t')^[a - i] W p)) := fun i _ => ((hD i).smul (hG (a - i)).1).const_smul _
    rw [Eξ_sum t' hγ himm _ hterm]
    have hstep : ∀ i ∈ range (a + 1), Eξ γ t' (fun p => a.choose i • ((Dξ γ t')^[i] c p
        • (Eξ γ t')^[a - i] W p)) q
        = a.choose i • ((Dξ γ t')^[i] c q • (Eξ γ t')^[a + 1 - i] W q)
          + a.choose i • ((Dξ γ t')^[i + 1] c q • (Eξ γ t')^[a - i] W q) := by
      intro i hi
      have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [Eξ_nsmul t' hγ himm (good_smul (hD i) (hG _)), Eξ_smul t' hγ himm (hD i) (hG _),
        show a + 1 - i = a - i + 1 by omega, Function.iterate_succ_apply' (Eξ γ t') (a - i),
        Function.iterate_succ_apply' (Dξ γ t') i, smul_add]
      abel
    rw [sum_congr rfl hstep, sum_add_distrib]
    exact (sum_choose_succ_nsmul (fun i j => (Dξ γ t')^[i] c q • (Eξ γ t')^[j] W q) a).symm

lemma Dξ_inner {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (q : ℝ × ℝ) :
    Dξ γ t' (fun p => ⟪U p, W p⟫) q = ⟪Eξ γ t' U q, W q⟫ + ⟪U q, Eξ γ t' W q⟫ := by
  rw [Dξ_eq t' hγ himm, Ds_inner_normal hγ himm hU.1 hW.1 hU.2 hW.2]
  unfold Eξ
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

end

end Curve
end Untwisting
