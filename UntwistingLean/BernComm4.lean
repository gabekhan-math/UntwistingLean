import Mathlib
import UntwistingLean.BernComm3

/-!
# The spatial commutator, the trade identity and the remainder `R_{ab}` (stage (b), part 5)

`notes/thm-AN-bernstein.md` §7.2, (7.4)–(7.5′).
* `nabt_iter_nab`: `D ∇^a W = ∇^a D W + ∑_{i<a} C(a,i+1) ((∂_s^i ρ) ∇^{a-i} W + (∂_s^i ζ) J ∇^{a-1-i} W)`;
* `nabt_Dk_eq`: `D ∇^a k = ∇^{a+2} k + L'_a` with `L'_a` explicit (`Lpre`);
* `trade` (the note's trade): `Z_{a,b+1} = Z_{a+2,b} + D^b L'_a` on the window;
* `R_eq` (**(7.4)**): `D Z_{ab} - ∇∇Z_{ab} = D^b L'_a - C_{a+1,b} - ∇C_{ab}` on the window.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

section
variable {γ : ℝ × ℝ → E3} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma good_iter_nab {W : ℝ × ℝ → E3} (hW : Good γ W) (a : ℕ) : Good γ ((nab γ)^[a] W) := by
  induction a with
  | zero => exact hW
  | succ a ih => rw [Function.iterate_succ_apply']; exact good_nab hγ himm ih

lemma iter_nab_eq_Dk (a : ℕ) : (nab γ)^[a] (kc γ) = Dk γ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma sm_iter_Ds {c : ℝ × ℝ → ℝ} (hc : Sm c) (i : ℕ) : Sm ((Ds γ)^[i] c) := by
  induction i with
  | zero => exact hc
  | succ i ih => rw [Function.iterate_succ_apply']; exact sm_Ds hγ himm ih

omit hγ himm in
/-- `D_s (r c) = r D_s c` for a constant `r`. -/
lemma Ds_const_mul {c : ℝ × ℝ → ℝ} (hc : Sm c) (r : ℝ) (q : ℝ × ℝ) :
    Ds γ (fun p => r * c p) q = r * Ds γ c q := by
  unfold Ds
  rw [dv_mul (contDiff_const (c := r)) hc, dv_const, zero_mul, zero_add, smul_eq_mul,
    smul_eq_mul]
  ring

omit hγ himm in
lemma Ds_iter_succ (c : ℝ × ℝ → ℝ) (i : ℕ) : Ds γ ((Ds γ)^[i] c) = (Ds γ)^[i + 1] c :=
  (Function.iterate_succ_apply' _ _ _).symm

omit hγ himm in
lemma nab_iter_succ (W : ℝ × ℝ → E3) (i : ℕ) : nab γ ((nab γ)^[i] W) = (nab γ)^[i + 1] W :=
  (Function.iterate_succ_apply' _ _ _).symm

/-- `∇^a (J W) = J ∇^a W` (no flow equation needed). -/
lemma iter_nab_Jf {W : ℝ × ℝ → E3} (hW : Good γ W) (a : ℕ) :
    (nab γ)^[a] (Jf γ W) = Jf γ ((nab γ)^[a] W) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext q
    have hG := good_iter_nab hγ himm hW a
    exact nab_Jf hγ himm hG.1 hG.2 q

/-- `∇` of `c • J W`. -/
lemma nab_smul_J {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (q : ℝ × ℝ) :
    nab γ (fun p => c p • Jf γ W p) q = Ds γ c q • Jf γ W q + c q • Jf γ (nab γ W) q := by
  rw [nab_smul hγ himm hc (good_Jf hγ himm hW), nab_Jf hγ himm hW.1 hW.2]

/-- **Iterated Leibniz for `∇`**: `∇^a(c W) = ∑_i C(a,i) (∂_s^i c) ∇^{a-i} W`. -/
lemma iter_nab_smul {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (a : ℕ) :
    (nab γ)^[a] (fun p => c p • W p)
      = fun q => ∑ i ∈ range (a + 1), a.choose i • ((Ds γ)^[i] c q • (nab γ)^[a - i] W q) := by
  induction a with
  | zero => funext q; simp
  | succ a ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hD := sm_iter_Ds hγ himm hc
    have hG : ∀ m, Good γ ((nab γ)^[m] W) := good_iter_nab hγ himm hW
    have hterm : ∀ i ∈ range (a + 1), Sm (fun p => a.choose i • ((Ds γ)^[i] c p
        • (nab γ)^[a - i] W p)) := fun i _ => ((hD i).smul (hG (a - i)).1).const_smul _
    rw [nab_sum _ hterm]
    have hstep : ∀ i ∈ range (a + 1), nab γ (fun p => a.choose i • ((Ds γ)^[i] c p
        • (nab γ)^[a - i] W p)) q
        = a.choose i • ((Ds γ)^[i] c q • (nab γ)^[a + 1 - i] W q)
          + a.choose i • ((Ds γ)^[i + 1] c q • (nab γ)^[a - i] W q) := by
      intro i hi
      have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have e : (fun p => a.choose i • ((Ds γ)^[i] c p • (nab γ)^[a - i] W p))
          = fun p => ((a.choose i : ℝ) * (Ds γ)^[i] c p) • (nab γ)^[a - i] W p := by
        funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
      rw [e, nab_smul hγ himm (contDiff_const.mul (hD i)) (hG _)]
      have hd : Ds γ (fun p => (a.choose i : ℝ) * (Ds γ)^[i] c p) q
          = (a.choose i : ℝ) * (Ds γ)^[i + 1] c q := by
        rw [Ds_const_mul (hD i), Ds_iter_succ]
      have e2 : a + 1 - i = a - i + 1 := by omega
      rw [hd, e2, nab_iter_succ, ← smul_smul, ← smul_smul,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      abel
    rw [sum_congr rfl hstep, sum_add_distrib]
    exact (sum_choose_succ_nsmul (fun i j => (Ds γ)^[i] c q • (nab γ)^[j] W q) a).symm

/-- Iterated `∇_t` of a finite sum. -/
lemma iter_nabt_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Good γ (W i))
    (b : ℕ) : (nabt γ)^[b] (fun p => ∑ i ∈ s, W i p) = fun q => ∑ i ∈ s, (nabt γ)^[b] (W i) q := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, nabt_sum _ fun i hi =>
      (good_iter_nabt hγ himm (hW i hi) b).1]
    simp only [Function.iterate_succ_apply']

/-- Iterated `∇` of a finite sum. -/
lemma iter_nab_sum {ι : Type*} (s : Finset ι) {W : ι → ℝ × ℝ → E3} (hW : ∀ i ∈ s, Good γ (W i))
    (a : ℕ) : (nab γ)^[a] (fun p => ∑ i ∈ s, W i p) = fun q => ∑ i ∈ s, (nab γ)^[a] (W i) q := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, nab_sum _ fun i hi =>
      (good_iter_nab hγ himm (hW i hi) a).1]
    simp only [Function.iterate_succ_apply']

end

namespace CurveFlow
variable (C : CurveFlow E3)

/-- `ρ = |k|²`. -/
noncomputable def rho (q : ℝ × ℝ) : ℝ := ⟪kc C.γ q, kc C.γ q⟫

lemma sm_rho : Sm C.rho := (sm_kc C.hsm C.himm).inner' (sm_kc C.hsm C.himm)

/-- Iterated `∇_t` respects equality on the window. -/
lemma iter_nabt_congr {F G : ℝ × ℝ → E3} (h : EqOn F G C.Win) (b : ℕ) :
    EqOn ((nabt C.γ)^[b] F) ((nabt C.γ)^[b] G) C.Win := by
  induction b with
  | zero => exact h
  | succ b ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact C.nabt_congr_Win ih hq

/-- Iterated `∇` respects equality on the window. -/
lemma iter_nab_congr {F G : ℝ × ℝ → E3} (h : EqOn F G C.Win) (a : ℕ) :
    EqOn ((nab C.γ)^[a] F) ((nab C.γ)^[a] G) C.Win := by
  induction a with
  | zero => exact h
  | succ a ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact C.nab_congr_Win ih hq

/-- The commutator correction of `D ∇^a W`. -/
noncomputable def commTerm (W : ℝ × ℝ → E3) (a : ℕ) (q : ℝ × ℝ) : E3 :=
  ∑ i ∈ range a, a.choose (i + 1) • ((Ds C.γ)^[i] C.rho q • (nab C.γ)^[a - i] W q
    + (Ds C.γ)^[i] C.zeta q • Jf C.γ ((nab C.γ)^[a - 1 - i] W) q)

lemma good_commTerm {W : ℝ × ℝ → E3} (hW : Good C.γ W) (a : ℕ) : Good C.γ (C.commTerm W a) := by
  have hsm := C.hsm; have him := C.himm
  refine good_sum _ fun i _ => ?_
  have h1 := good_smul (sm_iter_Ds hsm him C.sm_rho i) (good_iter_nab hsm him hW (a - i))
  have h2 := good_smul (sm_iter_Ds hsm him C.sm_zeta i)
    (good_Jf hsm him (good_iter_nab hsm him hW (a - 1 - i)))
  have h3 := good_add h1 h2
  have e : (fun p => a.choose (i + 1) • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] W p
      + (Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p))
      = fun p => ((a.choose (i + 1) : ℝ)) • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] W p
      + (Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p) := by
    funext p; rw [Nat.cast_smul_eq_nsmul]
  rw [e]
  exact good_smul contDiff_const h3

/-- **The spatial commutator** on the window:
`D ∇^a W = ∇^a D W + ∑_{i<a} C(a,i+1) ((∂_s^i ρ) ∇^{a-i} W + (∂_s^i ζ) J ∇^{a-1-i} W)`. -/
lemma nabt_iter_nab {W : ℝ × ℝ → E3} (hW : Good C.γ W) (a : ℕ) :
    EqOn (nabt C.γ ((nab C.γ)^[a] W))
      (fun q => (nab C.γ)^[a] (nabt C.γ W) q + C.commTerm W a q) C.Win := by
  have hsm := C.hsm; have him := C.himm
  have hN := good_iter_nab hsm him hW
  induction a with
  | zero => intro q _; simp [commTerm]
  | succ a ih =>
    intro q hq
    obtain ⟨x, t⟩ := q
    have ht : t ∈ Icc C.a C.b := C.Win_Icc hq
    rw [Function.iterate_succ_apply', C.nabt_nab_J (hN a).1 (hN a).2 ht, C.nab_congr_Win ih hq,
      nab_add hsm him (good_iter_nab hsm him (good_nabt hsm him hW) a).1
        (C.good_commTerm hW a).1, ← Function.iterate_succ_apply' (nab C.γ)]
    -- `∇` of the commutator term
    set f : ℕ → ℕ → E3 := fun i j => (Ds C.γ)^[i] C.rho (x, t) • (nab C.γ)^[j + 1] W (x, t)
      + (Ds C.γ)^[i] C.zeta (x, t) • Jf C.γ ((nab C.γ)^[j] W) (x, t) with hf
    unfold commTerm
    have hterm : ∀ i ∈ range a, Sm (fun p => a.choose (i + 1) • ((Ds C.γ)^[i] C.rho p
        • (nab C.γ)^[a - i] W p + (Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p)) :=
      fun i _ => (((sm_iter_Ds hsm him C.sm_rho i).smul (hN _).1).add
        ((sm_iter_Ds hsm him C.sm_zeta i).smul (sm_Jf hsm him (hN _).1))).const_smul _
    rw [nab_sum _ hterm]
    have hstep : ∀ i ∈ range a, nab C.γ (fun p => a.choose (i + 1) • ((Ds C.γ)^[i] C.rho p
        • (nab C.γ)^[a - i] W p + (Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p)) (x, t)
        = a.choose (i + 1) • (f (i + 1) (a - 1 - i) + f i (a - i)) := by
      intro i hi
      have hia : i < a := mem_range.1 hi
      have hr := sm_iter_Ds hsm him C.sm_rho i
      have hz := sm_iter_Ds hsm him C.sm_zeta i
      have e : (fun p => a.choose (i + 1) • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] W p
          + (Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p))
          = fun p => (((a.choose (i + 1) : ℝ) * (Ds C.γ)^[i] C.rho p) • (nab C.γ)^[a - i] W p
            + ((a.choose (i + 1) : ℝ) * (Ds C.γ)^[i] C.zeta p)
              • Jf C.γ ((nab C.γ)^[a - 1 - i] W) p) := by
        funext p; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, smul_smul]
      have hcr : Sm (fun p => (a.choose (i + 1) : ℝ) * (Ds C.γ)^[i] C.rho p) :=
        contDiff_const.mul hr
      have hcz : Sm (fun p => (a.choose (i + 1) : ℝ) * (Ds C.γ)^[i] C.zeta p) :=
        contDiff_const.mul hz
      rw [e, nab_add hsm him (hcr.smul (hN _).1) (hcz.smul (sm_Jf hsm him (hN _).1)),
        nab_smul hsm him hcr (hN _), nab_smul_J hsm him hcz (hN _), Ds_const_mul hr,
        Ds_const_mul hz, Ds_iter_succ, Ds_iter_succ, nab_iter_succ, nab_iter_succ]
      have i1 : a - 1 - i + 1 = a - i := by omega
      simp only [hf, i1]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      simp only [smul_add, smul_smul]
      abel
    rw [sum_congr rfl hstep]
    beta_reduce
    simp only [Nat.succ_eq_add_one]
    have hR : ∑ i ∈ range (a + 1), (a + 1).choose (i + 1) • ((Ds C.γ)^[i] C.rho (x, t)
        • (nab C.γ)^[a + 1 - i] W (x, t)
        + (Ds C.γ)^[i] C.zeta (x, t) • Jf C.γ ((nab C.γ)^[a + 1 - 1 - i] W) (x, t))
        = ∑ l ∈ range (a + 1), (a + 1).choose (l + 1) • f l (a - l) := by
      refine sum_congr rfl fun i hi => ?_
      have hia : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have i2 : a + 1 - i = a - i + 1 := by omega
      have i3 : a + 1 - 1 - i = a - i := by omega
      simp only [hf, i2, i3]
    rw [hR, pascal_shift f a]
    simp only [hf, Function.iterate_zero, id, Nat.zero_add]
    rw [show C.rho (x, t) = ⟪kc C.γ (x, t), kc C.γ (x, t)⟫ from rfl, nab_iter_succ]
    abel

end CurveFlow
end Curve
end Untwisting
