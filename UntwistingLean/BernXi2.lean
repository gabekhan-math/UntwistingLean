import Mathlib
import UntwistingLean.BernXi1

/-!
# Stage (d), part 3: the recursions behind Lemmas 4.2 and 4.3

* `Vt a j b = D^b 𝔈^a ∇^j k`; `V_succ_le`: `|V_{a+1,j,b}| ≤ Σ C(a,i)C(b,l) |∂_t^l𝔇^iN| |V_{a-i,j+1,b-l}|`
  (Lemma 4.2 by recursion, replacing Faà di Bruno); `Vt a 0 b = Y_{ab} = D^b 𝔈^a k`, `Vt 0 j b = Z_{jb}`;
* `rho_le`: Leibniz for `ρ = |k|²` in `(∂_ξ, ∂_t)`;
* `Nt_succ_le` (window): `|∂_t^{l+1}𝔇^iN| ≤ Σ C C |ρ_{i₁l₁}| |N_{i-i₁,l-l₁}|`;
* `uN = log N`; `Nx_succ_le`: `|𝔇^{i+1}N| ≤ Σ C(i,i₁) |𝔇^{i₁+1}u| |𝔇^{i-i₁}N|`;
  `u_Pt` (window): `∂_t 𝔇^i u = -𝔇^i ρ`; `u_init`: `𝔇^i u(·, t') = 0`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

/-- `V_{a,j,b} = D^b 𝔈^a ∇^j k`. -/
noncomputable def Vt (γ : ℝ × ℝ → E3) (t' : ℝ) (a j b : ℕ) : ℝ × ℝ → E3 :=
  (nabt γ)^[b] ((Eξ γ t')^[a] ((nab γ)^[j] (kc γ)))
/-- `∂_t^l 𝔇^i N`. -/
noncomputable def Nt (γ : ℝ × ℝ → E3) (t' : ℝ) (i l : ℕ) : ℝ × ℝ → ℝ :=
  Pt^[l] ((Dξ γ t')^[i] (Nf γ t'))
/-- `ρ = |k|²` as a scalar function. -/
noncomputable def rhoF (γ : ℝ × ℝ → E3) (q : ℝ × ℝ) : ℝ := ⟪kc γ q, kc γ q⟫
/-- `∂_t^l 𝔇^i ρ`. -/
noncomputable def rhoξ (γ : ℝ × ℝ → E3) (t' : ℝ) (i l : ℕ) : ℝ × ℝ → ℝ :=
  Pt^[l] ((Dξ γ t')^[i] (rhoF γ))
/-- `u = log N`. -/
noncomputable def uN (γ : ℝ × ℝ → E3) (t' : ℝ) (q : ℝ × ℝ) : ℝ := Real.log (Nf γ t' q)

section
variable {γ : ℝ × ℝ → E3} (t' : ℝ) (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma good_Vt (a j b : ℕ) : Good γ (Vt γ t' a j b) :=
  good_iter_nabt hγ himm (good_iter_Eξ t' hγ himm (good_iter_nab hγ himm (good_kc hγ himm) j) a) b

lemma Nf_pos (q : ℝ × ℝ) : 0 < Nf γ t' q :=
  mul_pos (nu_pos hγ himm q) (inv_pos.2 (nu_pos hγ himm _))

lemma Nf_init (x : ℝ) : Nf γ t' (x, t') = 1 := by
  unfold Nf w0; exact mul_inv_cancel₀ (nu_ne hγ himm _)

lemma sm_rhoF : Sm (rhoF γ) := (sm_kc hγ himm).inner' (sm_kc hγ himm)

lemma sm_uN : Sm (uN γ t') :=
  (sm_Nf t' hγ himm).log fun q => (Nf_pos t' hγ himm q).ne'

lemma iter_Dξ_const_mul {c : ℝ × ℝ → ℝ} (hc : Sm c) (r : ℝ) (n : ℕ) :
    (Dξ γ t')^[n] (fun p => r * c p) = fun q => r * (Dξ γ t')^[n] c q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, Dξ_const_mul t' hγ himm (sm_iter_Dξ t' hγ himm hc n),
      Function.iterate_succ_apply']

lemma iter_Dξ_inner {U W : ℝ × ℝ → E3} (hU : Good γ U) (hW : Good γ W) (n : ℕ) :
    (Dξ γ t')^[n] (fun p => ⟪U p, W p⟫)
      = fun q => ∑ m ∈ range (n + 1), (n.choose m : ℝ)
          * ⟪(Eξ γ t')^[m] U q, (Eξ γ t')^[n - m] W q⟫ := by
  induction n with
  | zero => funext q; simp
  | succ n ih =>
    funext q
    rw [Function.iterate_succ_apply', ih]
    have hU' := good_iter_Eξ t' hγ himm hU
    have hW' := good_iter_Eξ t' hγ himm hW
    have hterm : ∀ m ∈ range (n + 1), Sm (fun p => (n.choose m : ℝ)
        * ⟪(Eξ γ t')^[m] U p, (Eξ γ t')^[n - m] W p⟫) := fun m _ =>
      contDiff_const.mul ((hU' m).1.inner' (hW' _).1)
    rw [Dξ_sum t' hγ himm _ hterm]
    have hstep : ∀ m ∈ range (n + 1), Dξ γ t' (fun p => (n.choose m : ℝ)
        * ⟪(Eξ γ t')^[m] U p, (Eξ γ t')^[n - m] W p⟫) q
        = (n.choose m : ℝ) * ⟪(Eξ γ t')^[m] U q, (Eξ γ t')^[n + 1 - m] W q⟫
          + (n.choose m : ℝ) * ⟪(Eξ γ t')^[m + 1] U q, (Eξ γ t')^[n - m] W q⟫ := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [Dξ_const_mul t' hγ himm ((hU' m).1.inner' (hW' _).1),
        Dξ_inner t' hγ himm (hU' m) (hW' _), show n + 1 - m = n - m + 1 by omega,
        Function.iterate_succ_apply' (Eξ γ t') m, Function.iterate_succ_apply' (Eξ γ t') (n - m)]
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h := sum_choose_succ_nsmul
      (fun i j => ⟪(Eξ γ t')^[i] U q, (Eξ γ t')^[j] W q⟫) n
    simp only [nsmul_eq_mul] at h
    rw [h]

/-- **Lemma 4.2, recursive form.** -/
lemma V_succ_le (a j b : ℕ) (q : ℝ × ℝ) :
    ‖Vt γ t' (a + 1) j b q‖
      ≤ ∑ i ∈ range (a + 1), ∑ l ∈ range (b + 1), (a.choose i : ℝ) * (b.choose l : ℝ)
          * (|Nt γ t' i l q| * ‖Vt γ t' (a - i) (j + 1) (b - l) q‖) := by
  have hN := good_iter_nab hγ himm (good_kc hγ himm)
  have hW : Good γ ((nab γ)^[j + 1] (kc γ)) := hN (j + 1)
  have hD := sm_iter_Dξ t' hγ himm (sm_Nf t' hγ himm)
  have hG : ∀ m, Good γ ((Eξ γ t')^[m] ((nab γ)^[j + 1] (kc γ))) := good_iter_Eξ t' hγ himm hW
  have e1 : Eξ γ t' ((nab γ)^[j] (kc γ)) = fun p => Nf γ t' p • (nab γ)^[j + 1] (kc γ) p := by
    funext p; unfold Eξ; rw [nab_iter_succ]
  have e2 : Vt γ t' (a + 1) j b = (nabt γ)^[b] (fun q => ∑ i ∈ range (a + 1), a.choose i
      • ((Dξ γ t')^[i] (Nf γ t') q • (Eξ γ t')^[a - i] ((nab γ)^[j + 1] (kc γ)) q)) := by
    unfold Vt
    rw [Function.iterate_succ_apply, e1, iter_Eξ_smul t' hγ himm (sm_Nf t' hγ himm) hW]
  have hterm : ∀ i ∈ range (a + 1), Good γ (fun p => a.choose i
      • ((Dξ γ t')^[i] (Nf γ t') p • (Eξ γ t')^[a - i] ((nab γ)^[j + 1] (kc γ)) p)) :=
    fun i _ => good_nsmul (good_smul (hD i) (hG _)) _
  rw [e2, iter_nabt_sum hγ himm _ hterm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_iter_nsmul_smul_le hγ himm (hD i) (hG (a - i)) _ b q).trans (le_of_eq ?_)
  rfl

lemma Vt_zero_j (j b : ℕ) (C : CurveFlow E3) (hC : C.γ = γ) : Vt γ t' 0 j b = C.Zf j b := by
  subst hC; unfold Vt; rw [C.Zf_eq]; rfl

/-- **Leibniz for `ρ`.** -/
lemma rho_le (i l : ℕ) (q : ℝ × ℝ) :
    |rhoξ γ t' i l q| ≤ ∑ i₁ ∈ range (i + 1), ∑ l₁ ∈ range (l + 1),
      (i.choose i₁ : ℝ) * (l.choose l₁ : ℝ)
        * (‖Vt γ t' i₁ 0 l₁ q‖ * ‖Vt γ t' (i - i₁) 0 (l - l₁) q‖) := by
  have hk := good_kc hγ himm
  have hE := good_iter_Eξ t' hγ himm hk
  unfold rhoξ rhoF
  rw [iter_Dξ_inner t' hγ himm hk hk i]
  have hterm : ∀ m ∈ range (i + 1), Sm (fun p => (i.choose m : ℝ)
      * ⟪(Eξ γ t')^[m] (kc γ) p, (Eξ γ t')^[i - m] (kc γ) p⟫) := fun m _ =>
    contDiff_const.mul ((hE m).1.inner' (hE _).1)
  rw [iter_Pt_sum _ hterm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i₁ _ => ?_)
  rw [iter_Pt_const_mul ((hE i₁).1.inner' (hE _).1), iter_Pt_inner hγ himm (hE _) (hE _)]
  dsimp only
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l₁ _ => ?_
  rw [abs_mul, Nat.abs_cast]
  have h := abs_real_inner_le_norm ((nabt γ)^[l₁] ((Eξ γ t')^[i₁] (kc γ)) q)
    ((nabt γ)^[l - l₁] ((Eξ γ t')^[i - i₁] (kc γ)) q)
  have e : ∀ a b, Vt γ t' a 0 b = (nabt γ)^[b] ((Eξ γ t')^[a] (kc γ)) := fun a b => rfl
  rw [e, e]
  calc (i.choose i₁ : ℝ) * ((l.choose l₁ : ℝ) * |⟪_, _⟫|)
      ≤ (i.choose i₁ : ℝ) * ((l.choose l₁ : ℝ) * (‖(nabt γ)^[l₁] ((Eξ γ t')^[i₁] (kc γ)) q‖
        * ‖(nabt γ)^[l - l₁] ((Eξ γ t')^[i - i₁] (kc γ)) q‖)) := by gcongr
    _ = _ := by ring

lemma Dξ_uN (q : ℝ × ℝ) : Dξ γ t' (Nf γ t') q = Dξ γ t' (uN γ t') q * Nf γ t' q := by
  have hN := sm_Nf t' hγ himm
  have hpos := Nf_pos t' hγ himm q
  have h1 : HasFDerivAt (uN γ t') ((Nf γ t' q)⁻¹ • fderiv ℝ (Nf γ t') q) q := by
    unfold uN
    exact ((hN.differentiable (by simp)) q).hasFDerivAt.log hpos.ne'
  unfold Dξ Dv
  rw [h1.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- **The spatial recursion for `N = e^u`.** -/
lemma Nx_succ_le (i : ℕ) (q : ℝ × ℝ) :
    |Nt γ t' (i + 1) 0 q| ≤ ∑ i₁ ∈ range (i + 1), (i.choose i₁ : ℝ)
      * (|(Dξ γ t')^[i₁ + 1] (uN γ t') q| * |Nt γ t' (i - i₁) 0 q|) := by
  have hu := sm_uN t' hγ himm
  have hN := sm_Nf t' hγ himm
  have e : Dξ γ t' (Nf γ t') = fun p => Dξ γ t' (uN γ t') p * Nf γ t' p :=
    funext (Dξ_uN t' hγ himm)
  unfold Nt
  simp only [Function.iterate_zero, id]
  rw [Function.iterate_succ_apply, e, iter_Dξ_mul t' hγ himm (sm_Dξ t' hγ himm hu) hN]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i₁ _ => ?_))
  rw [abs_mul, abs_mul, Nat.abs_cast, ← Function.iterate_succ_apply]

lemma u_init (i : ℕ) (x : ℝ) : (Dξ γ t')^[i] (uN γ t') (x, t') = 0 := by
  have hu := sm_uN t' hγ himm
  have h : ∀ i, ∀ y, (Dξ γ t')^[i] (uN γ t') (y, t') = 0 := by
    intro i
    induction i with
    | zero => intro y; simp [uN, Nf_init t' hγ himm]
    | succ i ih =>
      intro y
      rw [Function.iterate_succ_apply', Dξ.eq_1,
        dx_congr_line (sm_iter_Dξ t' hγ himm hu i) contDiff_const (g := fun _ => (0 : ℝ)) ih y,
        dv_const, mul_zero]
  exact h i x

end

namespace CurveFlow
variable (C : CurveFlow E3) (t' : ℝ)

lemma Dξ_congr_Win {F G : ℝ × ℝ → ℝ} (h : EqOn F G C.Win) (n : ℕ) :
    EqOn ((Dξ C.γ t')^[n] F) ((Dξ C.γ t')^[n] G) C.Win := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Dξ.eq_1, Dξ.eq_1,
      C.dv_congr_Win ih hq]

lemma Pt_Nf {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt (Nf C.γ t') q = (-1) * (rhoF C.γ q * Nf C.γ t' q) := by
  have hsm := C.hsm; have him := C.himm
  obtain ⟨x, t⟩ := q
  unfold Nf Pt
  rw [dv_mul (sm_nu hsm him) (sm_w0 t' hsm him),
    show Dv (0, 1) (w0 C.γ t') (x, t) = 0 from Pt_w0 t' hsm him _, C.Dt_nu (C.Win_Icc hq)]
  unfold rhoF; ring

lemma Pt_uN {q : ℝ × ℝ} (hq : q ∈ C.Win) : Pt (uN C.γ t') q = (-1) * rhoF C.γ q := by
  have hsm := C.hsm; have him := C.himm
  have hN := sm_Nf t' hsm him
  have hpos := Nf_pos t' hsm him q
  have h1 : HasFDerivAt (uN C.γ t') ((Nf C.γ t' q)⁻¹ • fderiv ℝ (Nf C.γ t') q) q := by
    unfold uN
    exact ((hN.differentiable (by simp)) q).hasFDerivAt.log hpos.ne'
  have h2 := C.Pt_Nf t' hq
  unfold Pt Dv at h2 ⊢
  rw [h1.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, h2]
  field_simp

/-- **The time recursion for `N`** (window). -/
lemma Nt_succ_le (i l : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    |Nt C.γ t' i (l + 1) q| ≤ ∑ i₁ ∈ range (i + 1), ∑ l₁ ∈ range (l + 1),
      (i.choose i₁ : ℝ) * (l.choose l₁ : ℝ)
        * (|rhoξ C.γ t' i₁ l₁ q| * |Nt C.γ t' (i - i₁) (l - l₁) q|) := by
  have hsm := C.hsm; have him := C.himm
  have hN := sm_Nf t' hsm him
  have hr := sm_rhoF hsm him
  have hR := sm_iter_Dξ t' hsm him hr
  have hD := sm_iter_Dξ t' hsm him hN
  have h1 : Nt C.γ t' i (l + 1) q = Pt^[l] ((Dξ C.γ t')^[i] (Pt (Nf C.γ t'))) q := by
    unfold Nt; rw [Function.iterate_succ_apply, iter_Dξ_Pt t' hsm him hN i]
  have hEq : EqOn (Pt (Nf C.γ t')) (fun p => (-1) * (rhoF C.γ p * Nf C.γ t' p)) C.Win :=
    fun p hp => C.Pt_Nf t' hp
  rw [h1, C.iter_Pt_congr (C.Dξ_congr_Win t' hEq i) l hq,
    iter_Dξ_const_mul t' hsm him (hr.mul hN), iter_Pt_const_mul (sm_iter_Dξ t' hsm him (hr.mul hN) i),
    iter_Dξ_mul t' hsm him hr hN]
  have hterm : ∀ m ∈ range (i + 1), Sm (fun p => (i.choose m : ℝ)
      * ((Dξ C.γ t')^[m] (rhoF C.γ) p * (Dξ C.γ t')^[i - m] (Nf C.γ t') p)) := fun m _ =>
    contDiff_const.mul ((hR m).mul (hD _))
  rw [iter_Pt_sum _ hterm]
  dsimp only
  rw [abs_mul, abs_neg, abs_one, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i₁ _ => ?_)
  rw [iter_Pt_const_mul ((hR i₁).mul (hD _)), iter_Pt_mul (hR i₁) (hD _)]
  dsimp only
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
    (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun l₁ _ => ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  unfold rhoξ Nt
  ring

lemma u_Pt (i : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt ((Dξ C.γ t')^[i] (uN C.γ t')) q = (-1) * (Dξ C.γ t')^[i] (rhoF C.γ) q := by
  have hsm := C.hsm; have him := C.himm
  have hu := sm_uN t' hsm him
  have hEq : EqOn (Pt (uN C.γ t')) (fun p => (-1) * rhoF C.γ p) C.Win :=
    fun p hp => C.Pt_uN t' hp
  rw [iter_Dξ_Pt t' hsm him hu i, C.Dξ_congr_Win t' hEq i hq,
    iter_Dξ_const_mul t' hsm him (sm_rhoF hsm him)]

end CurveFlow
end Curve
end Untwisting
