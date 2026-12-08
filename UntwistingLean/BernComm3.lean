import Mathlib
import UntwistingLean.BernComm2

/-!
# The closed form (7.2), the family `Z_{ab}`, (7.3), and the scalar coefficients (stage (b), part 4)

`notes/thm-AN-bernstein.md` §7.1–7.2.
* `nab_iter` (**(7.2)**): `∇ D^b g = ∑_m C(b,m) ς_m D^{b-m} ∇g - ∑_{l<b} C(b,l+1) θ_l J D^{b-1-l} g`.
* `Zf a b = D^b ∇^a k`; `Cf a b` the good-term defect; `nab_Zf` (**(7.3)**): `∇Z_{ab} = Z_{a+1,b} + C_{ab}`.
* `iter_Pt_mul` (scalar Leibniz), `Ds_iter_Pt` (**(7.2′)**): `∂_s ∂_t^n f = ∑_q C(n,q) ς_q ∂_t^{n-q} ∂_s f`.
* `sigma_succ`: `ς_{m+1} = -∑_j C(m,j) (∂_t^j ρ) ς_{m-j}` on the window (replaces the Bell formula (7.1)).
* `theta_eq`: `θ_l = ∑_j C(l,j) ς_j ∂_t^{l-j} ζ`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

/-- **Iterated scalar Leibniz**: `∂_t^n (c d) = ∑_q C(n,q) ∂_t^q c ∂_t^{n-q} d`. -/
lemma iter_Pt_mul {c d : ℝ × ℝ → ℝ} (hc : Sm c) (hd : Sm d) (n : ℕ) :
    Pt^[n] (fun p => c p * d p)
      = fun q => ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (Pt^[m] c q * Pt^[n - m] d q) := by
  induction n with
  | zero => funext q; simp
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hc' := sm_iter_Pt hc
    have hd' := sm_iter_Pt hd
    have hterm : ∀ m ∈ range (n + 1), Sm (fun p => (n.choose m : ℝ) * (Pt^[m] c p
        * Pt^[n - m] d p)) := fun m _ => contDiff_const.mul ((hc' m).mul (hd' _))
    show Dv (0, 1) _ q = _
    unfold Dv
    rw [fderiv_fun_sum fun m hm => (hterm m hm).diff q]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hstep : ∀ m ∈ range (n + 1), fderiv ℝ (fun p => (n.choose m : ℝ) * (Pt^[m] c p
        * Pt^[n - m] d p)) q (0, 1)
        = (n.choose m : ℝ) * (Pt^[m] c q * Pt^[n + 1 - m] d q)
          + (n.choose m : ℝ) * (Pt^[m + 1] c q * Pt^[n - m] d q) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have := dv_mul (contDiff_const (c := (n.choose m : ℝ))) ((hc' m).mul (hd' (n - m))) (0, 1) q
      unfold Dv at this
      rw [this]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
        zero_add]
      have h2 := dv_mul (hc' m) (hd' (n - m)) (0, 1) q
      unfold Dv at h2
      rw [h2, show n + 1 - m = n - m + 1 by omega, Function.iterate_succ_apply' Pt m,
        Function.iterate_succ_apply' Pt (n - m)]
      unfold Pt Dv
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h := sum_choose_succ_nsmul (fun i j => Pt^[i] c q * Pt^[j] d q) n
    simp only [nsmul_eq_mul] at h
    rw [h]

section
variable {γ : ℝ × ℝ → E3} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

/-- `ς_m = ν⁻¹ ∂_t^m ν`. -/
noncomputable def sig (γ : ℝ × ℝ → E3) (m : ℕ) (q : ℝ × ℝ) : ℝ := (nu γ q)⁻¹ * Pt^[m] (nu γ) q

omit hγ himm in
lemma sig_zero (q : ℝ × ℝ) (h : nu γ q ≠ 0) : sig γ 0 q = 1 := by
  unfold sig; simp [h]

lemma sm_sig (m : ℕ) : Sm (sig γ m) :=
  (sm_nuinv hγ himm).mul (sm_iter_Pt (sm_nu hγ himm) m)

omit hγ himm in
/-- `∂_x ∂_t^n f = ∂_t^n ∂_x f`. -/
lemma dx_iter_Pt {f : ℝ × ℝ → ℝ} (hf : Sm f) (n : ℕ) :
    Dv (1, 0) (Pt^[n] f) = Pt^[n] (Dv (1, 0) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext q
    exact dv_comm (sm_iter_Pt hf n) _ _ q

/-- **(7.2′)**: `∂_s ∂_t^n f = ∑_q C(n,q) ς_q ∂_t^{n-q} ∂_s f`. -/
lemma Ds_iter_Pt {f : ℝ × ℝ → ℝ} (hf : Sm f) (n : ℕ) (q : ℝ × ℝ) :
    Ds γ (Pt^[n] f) q
      = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (sig γ m q * Pt^[n - m] (Ds γ f) q) := by
  have hnu := sm_nu hγ himm
  have hnn := nu_ne hγ himm q
  have hDs : Sm (Ds γ f) := sm_Ds hγ himm hf
  have e1 : Dv (1, 0) f = fun p => nu γ p * Ds γ f p := funext fun p => by
    unfold Ds; rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (nu_ne hγ himm p), one_mul]
  show (nu γ q)⁻¹ • Dv (1, 0) (Pt^[n] f) q = _
  rw [dx_iter_Pt hf, e1, iter_Pt_mul hnu hDs, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold sig; ring

end

namespace CurveFlow
variable (C : CurveFlow E3)

/-- **(7.2)**: `∇ D^b g = ∑_m C(b,m) ς_m D^{b-m} ∇g - ∑_{l<b} C(b,l+1) θ_l J D^{b-1-l} g` on the
window, with `θ_l = ν⁻¹ ∂_t^l η`. -/
lemma nab_iter {g : ℝ × ℝ → E3} (hg : Good C.γ g) (b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nab C.γ ((nabt C.γ)^[b] g) q
      = ∑ m ∈ range (b + 1), b.choose m • (sig C.γ m q • (nabt C.γ)^[b - m] (nab C.γ g) q)
        - ∑ l ∈ range b, b.choose (l + 1)
          • (((nu C.γ q)⁻¹ * Pt^[l] C.eta q) • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) q) := by
  have hsm := C.hsm; have him := C.himm
  have hnn := nu_ne hsm him q
  have h1 := C.E_iter hg b hq
  have hN : nab C.γ ((nabt C.γ)^[b] g) q = (nu C.γ q)⁻¹ • C.Eop ((nabt C.γ)^[b] g) q := by
    unfold Eop; rw [smul_smul, inv_mul_cancel₀ hnn, one_smul]
  rw [hN, h1]
  have hE : C.Eop g = fun p => nu C.γ p • nab C.γ g p := rfl
  simp only
  rw [hE, iter_nabt_smul hsm him (sm_nu hsm him) (good_nab hsm him hg), smul_sub, smul_sum,
    smul_sum]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    unfold sig
    rw [smul_comm, smul_smul]
  · refine sum_congr rfl fun l _ => ?_
    rw [smul_comm, smul_smul]

/-- The family `Z_{ab} = D^b ∇^a k`. -/
noncomputable def Zf (a b : ℕ) : ℝ × ℝ → E3 := (nabt C.γ)^[b] (Dk C.γ a)

lemma good_Zf (a b : ℕ) : Good C.γ (C.Zf a b) :=
  good_iter_nabt C.hsm C.himm (good_Dk C.hsm C.himm a) b

/-- `θ_l = ν⁻¹ ∂_t^l η`. -/
noncomputable def theta (l : ℕ) (q : ℝ × ℝ) : ℝ := (nu C.γ q)⁻¹ * Pt^[l] C.eta q

lemma sm_theta (l : ℕ) : Sm (C.theta l) :=
  (sm_nuinv C.hsm C.himm).mul (sm_iter_Pt C.sm_eta l)

/-- The good-term defect `C_{ab}` of (7.3). -/
noncomputable def Cf (a b : ℕ) (q : ℝ × ℝ) : E3 :=
  ∑ m ∈ range b, b.choose (m + 1) • (sig C.γ (m + 1) q • C.Zf (a + 1) (b - (m + 1)) q)
    - ∑ l ∈ range b, b.choose (l + 1) • (C.theta l q • Jf C.γ (C.Zf a (b - 1 - l)) q)

/-- **(7.3)**: `∇Z_{ab} = Z_{a+1,b} + C_{ab}` on the window. -/
lemma nab_Zf (a b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nab C.γ (C.Zf a b) q = C.Zf (a + 1) b q + C.Cf a b q := by
  have hsm := C.hsm; have him := C.himm
  unfold Cf
  simp only [Zf]
  rw [C.nab_iter (good_Dk hsm him a) b hq, sum_range_succ']
  simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, sig_zero q (nu_ne hsm him q)]
  have e : nab C.γ (Dk C.γ a) = Dk C.γ (a + 1) := rfl
  rw [e]
  unfold theta
  abel

end CurveFlow

end Curve
end Untwisting
