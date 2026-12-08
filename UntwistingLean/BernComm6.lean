import Mathlib
import UntwistingLean.BernComm5

/-!
# The scalar coefficients `ρ_{ij}`, `ζ_{ij}`, `ς_m`, `θ_l` (stage (b), part 7)

`notes/thm-AN-bernstein.md` §7.2 and the table of §7.4.
* `rho_ij` (global): `∂_t^j ∂_s^i ρ = ∑ C(i,i₁) C(j,j₁) ⟨Z_{i₁j₁}, Z_{i-i₁,j-j₁}⟩`;
* `zeta_ij` (window): `∂_t^j ∂_s^i ζ = ∑ C(i,i₁) C(j,j₁) ⟨J Z_{i₁j₁}, Z_{i-i₁+1,j-j₁}⟩`;
* `sig_succ` (window): `ς_{m+1} = -∑_j C(m,j) (∂_t^j ρ) ς_{m-j}`, the recursion that replaces (7.1);
* `theta_eq`: `θ_l = ∑_j C(l,j) ς_j ∂_t^{l-j} ζ`;
* `Ds_sig_succ`, `Ds_theta`: the `∂_s` of these, through (7.2′).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

lemma iter_Pt_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} (hF : ∀ i ∈ s, Sm (F i))
    (n : ℕ) : Pt^[n] (fun p => ∑ i ∈ s, F i p) = fun q => ∑ i ∈ s, Pt^[n] (F i) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    show Dv (0, 1) _ q = _
    unfold Dv
    rw [fderiv_fun_sum fun i hi => (sm_iter_Pt (hF i hi) n).diff q]
    simp only [FunLike.coe_sum, Finset.sum_apply, Function.iterate_succ_apply']
    rfl

lemma iter_Pt_const_mul {F : ℝ × ℝ → ℝ} (hF : Sm F) (r : ℝ) (n : ℕ) :
    Pt^[n] (fun p => r * F p) = fun q => r * Pt^[n] F q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    show Dv (0, 1) _ q = r * Dv (0, 1) _ q
    rw [dv_mul (contDiff_const (c := r)) (sm_iter_Pt hF n), dv_const, zero_mul, zero_add]

/-- `D_s` of a product of scalars. -/
lemma Ds_mul {γ : ℝ × ℝ → E3} {f g : ℝ × ℝ → ℝ} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    Ds γ (fun p => f p * g p) q = Ds γ f q * g q + f q * Ds γ g q := by
  unfold Ds
  rw [dv_mul hf hg, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

section
variable {γ : ℝ × ℝ → E3} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

/-- Iterated `∂_t` of an inner product of normal fields. -/
lemma iter_Pt_inner {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (n : ℕ) :
    Pt^[n] (fun p => ⟪U p, W p⟫)
      = fun q => ∑ m ∈ range (n + 1), (n.choose m : ℝ)
          * ⟪(nabt γ)^[m] U q, (nabt γ)^[n - m] W q⟫ := by
  induction n with
  | zero => funext q; simp
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hU' := good_iter_nabt hγ himm hU
    have hW' := good_iter_nabt hγ himm hW
    have hterm : ∀ m ∈ range (n + 1), Sm (fun p => (n.choose m : ℝ)
        * ⟪(nabt γ)^[m] U p, (nabt γ)^[n - m] W p⟫) := fun m _ =>
      contDiff_const.mul ((hU' m).1.inner' (hW' _).1)
    show Dv (0, 1) _ q = _
    unfold Dv
    rw [fderiv_fun_sum fun m hm => (hterm m hm).diff q]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hstep : ∀ m ∈ range (n + 1), fderiv ℝ (fun p => (n.choose m : ℝ)
        * ⟪(nabt γ)^[m] U p, (nabt γ)^[n - m] W p⟫) q (0, 1)
        = (n.choose m : ℝ) * ⟪(nabt γ)^[m] U q, (nabt γ)^[n + 1 - m] W q⟫
          + (n.choose m : ℝ) * ⟪(nabt γ)^[m + 1] U q, (nabt γ)^[n - m] W q⟫ := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have h1 := dv_mul (contDiff_const (c := (n.choose m : ℝ))) ((hU' m).1.inner' (hW' (n - m)).1)
        (0, 1) q
      unfold Dv at h1
      rw [h1]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
        zero_add]
      have h2 := Pt_inner hγ himm (hU' m) (hW' (n - m)) q
      unfold Pt Dv at h2
      rw [h2, show n + 1 - m = n - m + 1 by omega, Function.iterate_succ_apply' (nabt γ) m,
        Function.iterate_succ_apply' (nabt γ) (n - m)]
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h := sum_choose_succ_nsmul
      (fun i j => ⟪(nabt γ)^[i] U q, (nabt γ)^[j] W q⟫) n
    simp only [nsmul_eq_mul] at h
    rw [h]

/-- Iterated `∂_s` of an inner product of normal fields. -/
lemma iter_Ds_inner {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (n : ℕ) :
    (Ds γ)^[n] (fun p => ⟪U p, W p⟫)
      = fun q => ∑ m ∈ range (n + 1), (n.choose m : ℝ)
          * ⟪(nab γ)^[m] U q, (nab γ)^[n - m] W q⟫ := by
  induction n with
  | zero => funext q; simp
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hU' := good_iter_nab hγ himm hU
    have hW' := good_iter_nab hγ himm hW
    have hterm : ∀ m ∈ range (n + 1), Sm (fun p => (n.choose m : ℝ)
        * ⟪(nab γ)^[m] U p, (nab γ)^[n - m] W p⟫) := fun m _ =>
      contDiff_const.mul ((hU' m).1.inner' (hW' _).1)
    unfold Ds Dv
    rw [fderiv_fun_sum fun m hm => (hterm m hm).diff q]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_sum]
    have hstep : ∀ m ∈ range (n + 1), (nu γ q)⁻¹ • fderiv ℝ (fun p => (n.choose m : ℝ)
        * ⟪(nab γ)^[m] U p, (nab γ)^[n - m] W p⟫) q (1, 0)
        = (n.choose m : ℝ) * ⟪(nab γ)^[m] U q, (nab γ)^[n + 1 - m] W q⟫
          + (n.choose m : ℝ) * ⟪(nab γ)^[m + 1] U q, (nab γ)^[n - m] W q⟫ := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have h1 : (nu γ q)⁻¹ • fderiv ℝ (fun p => (n.choose m : ℝ)
          * ⟪(nab γ)^[m] U p, (nab γ)^[n - m] W p⟫) q (1, 0)
          = Ds γ (fun p => (n.choose m : ℝ) * ⟪(nab γ)^[m] U p, (nab γ)^[n - m] W p⟫) q := rfl
      rw [h1, Ds_const_mul ((hU' m).1.inner' (hW' (n - m)).1), Ds_inner' hγ himm (hU' m) (hW' _),
        show n + 1 - m = n - m + 1 by omega, nab_iter_succ, nab_iter_succ]
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h := sum_choose_succ_nsmul (fun i j => ⟪(nab γ)^[i] U q, (nab γ)^[j] W q⟫) n
    simp only [nsmul_eq_mul] at h
    rw [h]

end

namespace CurveFlow
variable (C : CurveFlow E3)

lemma Zf_eq (a b : ℕ) : C.Zf a b = (nabt C.γ)^[b] ((nab C.γ)^[a] (kc C.γ)) := by
  unfold Zf; rw [iter_nab_eq_Dk C.hsm C.himm]

/-- **`ρ_{ij}` in Leibniz form** (no flow equation needed). -/
lemma rho_ij (i j : ℕ) (q : ℝ × ℝ) :
    Pt^[j] ((Ds C.γ)^[i] C.rho) q
      = ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1), (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ)
          * ⟪C.Zf i₁ j₁ q, C.Zf (i - i₁) (j - j₁) q⟫ := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hN := good_iter_nab hsm him hk
  have e : (Ds C.γ)^[i] C.rho = fun q => ∑ m ∈ range (i + 1), (i.choose m : ℝ)
      * ⟪(nab C.γ)^[m] (kc C.γ) q, (nab C.γ)^[i - m] (kc C.γ) q⟫ :=
    iter_Ds_inner hsm him hk hk i
  rw [e, iter_Pt_sum _ fun m _ => contDiff_const.mul ((hN m).1.inner' (hN _).1)]
  refine sum_congr rfl fun i₁ _ => ?_
  rw [iter_Pt_const_mul ((hN i₁).1.inner' (hN _).1), iter_Pt_inner hsm him (hN _) (hN _)]
  simp only
  rw [mul_sum]
  refine sum_congr rfl fun j₁ _ => ?_
  rw [C.Zf_eq, C.Zf_eq]
  ring

/-- **`ζ_{ij}` in Leibniz form** on the window. -/
lemma zeta_ij (i j : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt^[j] ((Ds C.γ)^[i] C.zeta) q
      = ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1), (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ)
          * ⟪Jf C.γ (C.Zf i₁ j₁) q, C.Zf (i - i₁ + 1) (j - j₁) q⟫ := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hN := good_iter_nab hsm him hk
  have hJk := good_Jf hsm him hk
  have hNk := good_nab hsm him hk
  have hz : C.zeta = fun p => ⟪Jf C.γ (kc C.γ) p, nab C.γ (kc C.γ) p⟫ := rfl
  have e : (Ds C.γ)^[i] C.zeta = fun q => ∑ m ∈ range (i + 1), (i.choose m : ℝ)
      * ⟪Jf C.γ ((nab C.γ)^[m] (kc C.γ)) q, (nab C.γ)^[i - m + 1] (kc C.γ) q⟫ := by
    rw [hz, iter_Ds_inner hsm him hJk hNk i]
    funext q
    refine sum_congr rfl fun m _ => ?_
    rw [iter_nab_Jf hsm him hk, ← Function.iterate_succ_apply (nab C.γ)]
  have hJN : ∀ m, Good C.γ (Jf C.γ ((nab C.γ)^[m] (kc C.γ))) := fun m => good_Jf hsm him (hN m)
  rw [e, iter_Pt_sum _ fun m _ => contDiff_const.mul ((hJN m).1.inner' (hN _).1)]
  refine sum_congr rfl fun i₁ _ => ?_
  rw [iter_Pt_const_mul ((hJN i₁).1.inner' (hN _).1), iter_Pt_inner hsm him (hJN _) (hN _)]
  simp only
  rw [mul_sum]
  refine sum_congr rfl fun j₁ _ => ?_
  rw [C.iter_nabt_Jf (hN i₁) j₁ hq, C.Zf_eq, C.Zf_eq]
  ring

/-- Iterated `∂_t` respects equality on the window. -/
lemma iter_Pt_congr {F G : ℝ × ℝ → ℝ} (h : EqOn F G C.Win) (n : ℕ) :
    EqOn (Pt^[n] F) (Pt^[n] G) C.Win := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact C.Pt_congr_Win ih hq

/-- **The recursion for `ς`** on the window: `ς_{m+1} = -∑_j C(m,j) (∂_t^j ρ) ς_{m-j}`. -/
lemma sig_succ (m : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    sig C.γ (m + 1) q
      = -∑ j ∈ range (m + 1), (m.choose j : ℝ) * (Pt^[j] C.rho q * sig C.γ (m - j) q) := by
  have hsm := C.hsm; have him := C.himm
  have hnu := sm_nu hsm him
  have hnn := nu_ne hsm him q
  have hPnu : EqOn (Pt (nu C.γ)) (fun p => (-1 : ℝ) * (C.rho p * nu C.γ p)) C.Win := by
    intro p hp
    obtain ⟨y, s⟩ := p
    show Dv (0, 1) (nu C.γ) (y, s) = _
    rw [C.Dt_nu (C.Win_Icc hp : s ∈ Icc C.a C.b)]
    unfold rho; ring
  unfold sig
  rw [Function.iterate_succ_apply, C.iter_Pt_congr hPnu m hq]
  rw [iter_Pt_const_mul (C.sm_rho.mul hnu), iter_Pt_mul C.sm_rho hnu]
  simp only
  rw [neg_one_mul, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- `θ_l = ∑_j C(l,j) ς_j ∂_t^{l-j} ζ` (no flow equation needed). -/
lemma theta_eq (l : ℕ) (q : ℝ × ℝ) :
    C.theta l q = ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (sig C.γ j q * Pt^[l - j] C.zeta q) := by
  unfold theta eta sig
  rw [iter_Pt_mul (sm_nu C.hsm C.himm) C.sm_zeta, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- `∂_s ς_{m+1}` on the window (from `sig_succ` and (7.2′)). -/
lemma Ds_sig_succ (m : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Ds C.γ (sig C.γ (m + 1)) q
      = -∑ j ∈ range (m + 1), (m.choose j : ℝ)
          * ((∑ r ∈ range (j + 1), (j.choose r : ℝ) * (sig C.γ r q * Pt^[j - r] (Ds C.γ C.rho) q))
              * sig C.γ (m - j) q
            + Pt^[j] C.rho q * Ds C.γ (sig C.γ (m - j)) q) := by
  have hsm := C.hsm; have him := C.himm
  have hrec : EqOn (sig C.γ (m + 1)) (fun p => -∑ j ∈ range (m + 1), (m.choose j : ℝ)
      * (Pt^[j] C.rho p * sig C.γ (m - j) p)) C.Win := fun p hp => C.sig_succ m hp
  have hterm : ∀ j ∈ range (m + 1), Sm (fun p => (m.choose j : ℝ)
      * (Pt^[j] C.rho p * sig C.γ (m - j) p)) := fun j _ =>
    contDiff_const.mul ((sm_iter_Pt C.sm_rho j).mul (sm_sig hsm him _))
  rw [C.Ds_congr_Win hrec hq]
  have hneg : Ds C.γ (fun p => -∑ j ∈ range (m + 1), (m.choose j : ℝ)
      * (Pt^[j] C.rho p * sig C.γ (m - j) p)) q
      = -∑ j ∈ range (m + 1), Ds C.γ (fun p => (m.choose j : ℝ)
        * (Pt^[j] C.rho p * sig C.γ (m - j) p)) q := by
    unfold Ds Dv
    rw [fderiv_fun_neg, fderiv_fun_sum fun j hj => (hterm j hj).diff q]
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_neg,
      smul_sum]
  rw [hneg]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Ds_const_mul ((sm_iter_Pt C.sm_rho j).mul (sm_sig hsm him _)),
    Ds_mul (sm_iter_Pt C.sm_rho j) (sm_sig hsm him _), Ds_iter_Pt hsm him C.sm_rho j q]

/-- `D_s` of a finite sum of scalars. -/
lemma Ds_sum' {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} (hF : ∀ i ∈ s, Sm (F i))
    (q : ℝ × ℝ) : Ds C.γ (fun p => ∑ i ∈ s, F i p) q = ∑ i ∈ s, Ds C.γ (F i) q := by
  unfold Ds Dv
  rw [fderiv_fun_sum fun i hi => (hF i hi).diff q]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_sum]

/-- `∂_s θ_l` (no flow equation needed). -/
lemma Ds_theta (l : ℕ) (q : ℝ × ℝ) :
    Ds C.γ (C.theta l) q
      = ∑ j ∈ range (l + 1), (l.choose j : ℝ)
          * (Ds C.γ (sig C.γ j) q * Pt^[l - j] C.zeta q
            + sig C.γ j q * ∑ r ∈ range (l - j + 1), ((l - j).choose r : ℝ)
                * (sig C.γ r q * Pt^[l - j - r] (Ds C.γ C.zeta) q)) := by
  have hsm := C.hsm; have him := C.himm
  have e : C.theta l = fun p => ∑ j ∈ range (l + 1), (l.choose j : ℝ)
      * (sig C.γ j p * Pt^[l - j] C.zeta p) := funext (C.theta_eq l)
  have hterm : ∀ j ∈ range (l + 1), Sm (fun p => (l.choose j : ℝ)
      * (sig C.γ j p * Pt^[l - j] C.zeta p)) := fun j _ =>
    contDiff_const.mul ((sm_sig hsm him j).mul (sm_iter_Pt C.sm_zeta _))
  rw [e, C.Ds_sum' _ hterm]
  refine sum_congr rfl fun j _ => ?_
  rw [Ds_const_mul ((sm_sig hsm him j).mul (sm_iter_Pt C.sm_zeta _)),
    Ds_mul (sm_sig hsm him j) (sm_iter_Pt C.sm_zeta _), Ds_iter_Pt hsm him C.sm_zeta]

end CurveFlow
end Curve
end Untwisting
