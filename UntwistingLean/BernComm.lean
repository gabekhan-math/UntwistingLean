import Mathlib
import UntwistingLean.BernCross
import UntwistingLean.CurveEvol

/-!
# Closed-form commutators for the Bernstein route (stage (b), part 2)

`notes/thm-AN-bernstein.md` §7.1–7.2, for a curve shortening flow `C` in `ℝ³`, in vector form:
`D = ∇_t` (`nabt`), `∂_s = ∇` (`nab`) on normal fields, `J = T ×` (`Jf`), `ρ = |k|²`,
`ζ = ⟨T × k, ∇k⟩` (`zeta`), `ν` the speed. Identities that involve the flow equation hold on the
open window `Win = ℝ × (a, b)`, because iterated time derivatives need the equation on an open set
of times.

This file: the infrastructure (`Good` = smooth and normal; congruence on `Win`; linearity; the
Leibniz rule for `D` and `∇` on `c • W`), the base identities on `Win`, and their iterates.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

/-- The scalar time derivative. -/
noncomputable abbrev Pt (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := Dv (0, 1) f

variable {γ : ℝ × ℝ → E3}

/-- A smooth normal field. -/
def Good (γ : ℝ × ℝ → E3) (W : ℝ × ℝ → E3) : Prop := Sm W ∧ Normal γ W

section calculus
variable (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma good_nabt {W : ℝ × ℝ → E3} (hW : Good γ W) : Good γ (nabt γ W) :=
  ⟨sm_nabt hγ himm hW.1, normal_nproj hγ himm _⟩

lemma good_nab {W : ℝ × ℝ → E3} (hW : Good γ W) : Good γ (nab γ W) :=
  ⟨sm_nab hγ himm hW.1, normal_nproj hγ himm _⟩

lemma good_Jf {W : ℝ × ℝ → E3} (hW : Good γ W) : Good γ (Jf γ W) :=
  ⟨sm_Jf hγ himm hW.1, normal_Jf _⟩

lemma good_kc : Good γ (kc γ) := ⟨sm_kc hγ himm, normal_kc hγ himm⟩

lemma good_Dk (n : ℕ) : Good γ (Dk γ n) := ⟨sm_Dk hγ himm n, normal_Dk hγ himm n⟩

lemma good_iter_nabt {W : ℝ × ℝ → E3} (hW : Good γ W) (b : ℕ) : Good γ ((nabt γ)^[b] W) := by
  induction b with
  | zero => exact hW
  | succ b ih => rw [Function.iterate_succ_apply']; exact good_nabt hγ himm ih

omit hγ himm in
lemma good_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) :
    Good γ (fun p => c p • W p) :=
  ⟨hc.smul hW.1, fun q => by rw [real_inner_smul_left, hW.2 q, mul_zero]⟩

omit hγ himm in
lemma good_add {W W' : ℝ × ℝ → E3} (hW : Good γ W) (hW' : Good γ W') :
    Good γ (fun p => W p + W' p) :=
  ⟨hW.1.add hW'.1, fun q => by rw [inner_add_left, hW.2 q, hW'.2 q, add_zero]⟩

omit hγ himm in
lemma good_sub {W W' : ℝ × ℝ → E3} (hW : Good γ W) (hW' : Good γ W') :
    Good γ (fun p => W p - W' p) :=
  ⟨hW.1.sub hW'.1, fun q => by rw [inner_sub_left, hW.2 q, hW'.2 q, sub_zero]⟩

omit hγ himm in
lemma good_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Good γ (W i)) :
    Good γ (fun p => ∑ i ∈ s, W i p) := by
  refine ⟨ContDiff.sum fun i hi => (hW i hi).1, fun q => ?_⟩
  rw [sum_inner]
  exact sum_eq_zero fun i hi => (hW i hi).2 q

omit hγ himm in
/-- `∇_t` of a sum. -/
lemma nabt_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Sm (W i))
    (q : ℝ × ℝ) : nabt γ (fun p => ∑ i ∈ s, W i p) q = ∑ i ∈ s, nabt γ (W i) q := by
  unfold nabt nproj Dv
  rw [fderiv_fun_sum fun i hi => (hW i hi).diff q]
  simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, sum_smul, sum_sub_distrib]

omit hγ himm in
/-- `∇` of a sum. -/
lemma nab_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Sm (W i))
    (q : ℝ × ℝ) : nab γ (fun p => ∑ i ∈ s, W i p) q = ∑ i ∈ s, nab γ (W i) q := by
  unfold nab nproj Ds Dv
  rw [fderiv_fun_sum fun i hi => (hW i hi).diff q]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_sum, sum_inner, sum_smul, sum_sub_distrib]

omit hγ himm in
lemma nabt_add {W W' : ℝ × ℝ → E3} (hW : Sm W) (hW' : Sm W') (q : ℝ × ℝ) :
    nabt γ (fun p => W p + W' p) q = nabt γ W q + nabt γ W' q := by
  unfold nabt nproj
  rw [dv_add hW hW', inner_add_left, add_smul]; abel

omit hγ himm in
lemma nabt_sub {W W' : ℝ × ℝ → E3} (hW : Sm W) (hW' : Sm W') (q : ℝ × ℝ) :
    nabt γ (fun p => W p - W' p) q = nabt γ W q - nabt γ W' q := by
  unfold nabt nproj
  rw [dv_sub hW hW', inner_sub_left, sub_smul]; abel

lemma nab_sub {W W' : ℝ × ℝ → E3} (hW : Sm W) (hW' : Sm W') (q : ℝ × ℝ) :
    nab γ (fun p => W p - W' p) q = nab γ W q - nab γ W' q := by
  unfold nab nproj
  rw [Ds_sub hγ himm hW hW', inner_sub_left, sub_smul]; abel

omit hγ himm in
/-- **Leibniz for `∇_t`**: `∇_t(c W) = c_t W + c ∇_t W` for normal `W`. -/
lemma nabt_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (q : ℝ × ℝ) :
    nabt γ (fun p => c p • W p) q = Pt c q • W q + c q • nabt γ W q := by
  unfold nabt nproj
  rw [dv_smul hc hW.1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hW.2 q,
    mul_zero, zero_add, smul_sub, smul_smul]
  abel

/-- **Leibniz for `∇`**: `∇(c W) = (D_s c) W + c ∇W` for normal `W`. -/
lemma nab_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (q : ℝ × ℝ) :
    nab γ (fun p => c p • W p) q = Ds γ c q • W q + c q • nab γ W q := by
  unfold nab nproj
  rw [Ds_smul hγ himm hc hW.1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hW.2 q, mul_zero, zero_add, smul_sub, smul_smul]
  abel

/-- `∇_t` of an inner product of normal fields. -/
lemma Pt_inner {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (q : ℝ × ℝ) :
    Pt (fun p => ⟪U p, W p⟫) q = ⟪nabt γ U q, W q⟫ + ⟪U q, nabt γ W q⟫ :=
  Dt_inner_normal hγ himm hU.1 hW.1 hU.2 hW.2 q

/-- `D_s` of an inner product of normal fields. -/
lemma Ds_inner' {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (q : ℝ × ℝ) :
    Ds γ (fun p => ⟪U p, W p⟫) q = ⟪nab γ U q, W q⟫ + ⟪U q, nab γ W q⟫ :=
  Ds_inner_normal hγ himm hU.1 hW.1 hU.2 hW.2 q

omit hγ himm in
/-- The scalar iterates `∂_t^m c` are smooth. -/
lemma sm_iter_Pt {c : ℝ × ℝ → ℝ} (hc : Sm c) (m : ℕ) : Sm (Pt^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ihm => rw [Function.iterate_succ_apply']; exact ihm.dv _

/-- **Iterated Leibniz for `∇_t`**: `D^b(c W) = ∑_m C(b,m) (∂_t^m c) D^{b-m} W` (no flow equation
needed). -/
lemma iter_nabt_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (b : ℕ) :
    (nabt γ)^[b] (fun p => c p • W p)
      = fun q => ∑ m ∈ range (b + 1), b.choose m • (Pt^[m] c q • (nabt γ)^[b - m] W q) := by
  induction b with
  | zero => funext q; simp
  | succ b ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hPt := sm_iter_Pt hc
    have hG : ∀ m, Good γ ((nabt γ)^[m] W) := good_iter_nabt hγ himm hW
    have hterm : ∀ m ∈ range (b + 1), Sm (fun p => b.choose m • (Pt^[m] c p
        • (nabt γ)^[b - m] W p)) := fun m _ => ((hPt m).smul (hG (b - m)).1).const_smul _
    rw [nabt_sum _ hterm]
    have hstep : ∀ m ∈ range (b + 1), nabt γ (fun p => b.choose m • (Pt^[m] c p
        • (nabt γ)^[b - m] W p)) q
        = b.choose m • (Pt^[m] c q • (nabt γ)^[b + 1 - m] W q)
          + b.choose m • (Pt^[m + 1] c q • (nabt γ)^[b - m] W q) := by
      intro m hm
      have hmb : m ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have e : (fun p => b.choose m • (Pt^[m] c p • (nabt γ)^[b - m] W p))
          = fun p => ((b.choose m : ℝ) * Pt^[m] c p) • (nabt γ)^[b - m] W p := by
        funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
      rw [e, nabt_smul (contDiff_const.mul (hPt m)) (hG _)]
      have hd : Pt (fun p => (b.choose m : ℝ) * Pt^[m] c p) q
          = (b.choose m : ℝ) * Pt^[m + 1] c q := by
        show Dv (0, 1) (fun p => (b.choose m : ℝ) * Pt^[m] c p) q = _
        rw [dv_mul contDiff_const (hPt m), dv_const, zero_mul, zero_add,
          Function.iterate_succ_apply']
      have e2 : b + 1 - m = b - m + 1 := by omega
      rw [hd, e2, Function.iterate_succ_apply' (nabt γ), ← smul_smul, ← smul_smul,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      abel
    rw [sum_congr rfl hstep, sum_add_distrib]
    exact (sum_choose_succ_nsmul (fun i j => Pt^[i] c q • (nabt γ)^[j] W q) b).symm

end calculus

end Curve
end Untwisting
