import Mathlib
import UntwistingLean.BernComm4

/-!
# The trade identity, the remainder `R_{ab}`, and the evolution of `|Z_{ab}|²` (stage (b), part 6)

`notes/thm-AN-bernstein.md` (7.4) and the trade:
* `nabt_Dk_eq`: `D ∇^a k = ∇^{a+2} k + L'_a` on the window, with
  `L'_a = ∑_{i ≤ a} C(a,i) (∂_s^i ρ) ∇^{a-i} k + ∑_{i<a} C(a,i+1) ((∂_s^i ρ) ∇^{a-i} k + (∂_s^i ζ) J ∇^{a-1-i} k)`
  (the two `ρ`-sums together give the note's `C(a+1, i+1)`);
* `trade`: `Z_{a,b+1} = Z_{a+2,b} + D^b L'_a` on the window;
* `R_eq` (**(7.4)**): `D Z_{ab} - ∇∇Z_{ab} = D^b L'_a - C_{a+1,b} - ∇C_{ab}` on the window;
* `evol_normsq`: `(∂_t - ∂_s²)|Z|² = 2⟨Z, D Z - ∇∇Z⟩ - 2|∇Z|²` (for any smooth normal `Z`).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

section
variable {γ : ℝ × ℝ → E3} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma iter_nab_add {F G : ℝ × ℝ → E3} (hF : Good γ F) (hG : Good γ G) (a : ℕ) :
    (nab γ)^[a] (fun p => F p + G p) = fun q => (nab γ)^[a] F q + (nab γ)^[a] G q := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, nab_add hγ himm (good_iter_nab hγ himm hF a).1
      (good_iter_nab hγ himm hG a).1, Function.iterate_succ_apply', Function.iterate_succ_apply']

lemma iter_nabt_add {F G : ℝ × ℝ → E3} (hF : Good γ F) (hG : Good γ G) (b : ℕ) :
    (nabt γ)^[b] (fun p => F p + G p) = fun q => (nabt γ)^[b] F q + (nabt γ)^[b] G q := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, nabt_add (good_iter_nabt hγ himm hF b).1
      (good_iter_nabt hγ himm hG b).1, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **The evolution of `|Z|²`**: `∂_t|Z|² - ∂_s²|Z|² = 2⟨Z, DZ - ∇∇Z⟩ - 2|∇Z|²`. -/
lemma evol_normsq {Z : ℝ × ℝ → E3} (hZ : Good γ Z) (q : ℝ × ℝ) :
    Pt (fun p => ⟪Z p, Z p⟫) q - Ds γ (Ds γ (fun p => ⟪Z p, Z p⟫)) q
      = 2 * ⟪Z q, nabt γ Z q - nab γ (nab γ Z) q⟫ - 2 * ⟪nab γ Z q, nab γ Z q⟫ := by
  have hN := good_nab hγ himm hZ
  have hNN := good_nab hγ himm hN
  have e1 : Ds γ (fun p => ⟪Z p, Z p⟫) = fun p => ⟪nab γ Z p, Z p⟫ + ⟪Z p, nab γ Z p⟫ :=
    funext fun p => Ds_inner' hγ himm hZ hZ p
  rw [Pt_inner hγ himm hZ hZ, e1]
  have h2 : Ds γ (fun p => ⟪nab γ Z p, Z p⟫ + ⟪Z p, nab γ Z p⟫) q
      = (⟪nab γ (nab γ Z) q, Z q⟫ + ⟪nab γ Z q, nab γ Z q⟫)
        + (⟪nab γ Z q, nab γ Z q⟫ + ⟪Z q, nab γ (nab γ Z) q⟫) := by
    have hs1 : Sm (fun p => ⟪nab γ Z p, Z p⟫) := hN.1.inner' hZ.1
    have hs2 : Sm (fun p => ⟪Z p, nab γ Z p⟫) := hZ.1.inner' hN.1
    unfold Ds
    rw [dv_add hs1 hs2, smul_add]
    rw [show (nu γ q)⁻¹ • Dv (1, 0) (fun p => ⟪nab γ Z p, Z p⟫) q
        = Ds γ (fun p => ⟪nab γ Z p, Z p⟫) q from rfl,
      show (nu γ q)⁻¹ • Dv (1, 0) (fun p => ⟪Z p, nab γ Z p⟫) q
        = Ds γ (fun p => ⟪Z p, nab γ Z p⟫) q from rfl,
      Ds_inner' hγ himm hN hZ, Ds_inner' hγ himm hZ hN]
  rw [h2, inner_sub_right, real_inner_comm (nab γ (nab γ Z) q) (Z q),
    real_inner_comm (nabt γ Z q) (Z q)]
  ring

end

namespace CurveFlow
variable (C : CurveFlow E3)

/-- `L'_a`. -/
noncomputable def Lpre (a : ℕ) (q : ℝ × ℝ) : E3 :=
  ∑ i ∈ range (a + 1), a.choose i • ((Ds C.γ)^[i] C.rho q • (nab C.γ)^[a - i] (kc C.γ) q)
    + C.commTerm (kc C.γ) a q

lemma good_Lpre (a : ℕ) : Good C.γ (C.Lpre a) := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  refine good_add (good_sum _ fun i _ => ?_) (C.good_commTerm hk a)
  have e : (fun p => a.choose i • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] (kc C.γ) p))
      = fun p => ((a.choose i : ℝ) * (Ds C.γ)^[i] C.rho p) • (nab C.γ)^[a - i] (kc C.γ) p := by
    funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
  rw [e]
  exact good_smul (contDiff_const.mul (sm_iter_Ds hsm him C.sm_rho i)) (good_iter_nab hsm him hk _)

/-- `D ∇^a k = ∇^{a+2} k + L'_a` on the window. -/
lemma nabt_Dk_eq (a : ℕ) :
    EqOn (nabt C.γ (Dk C.γ a)) (fun q => Dk C.γ (a + 2) q + C.Lpre a q) C.Win := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  intro q hq
  obtain ⟨x, t⟩ := q
  -- `D k = ∇∇k + ρ k` on the window
  have hDk : EqOn (nabt C.γ (kc C.γ))
      (fun p => nab C.γ (nab C.γ (kc C.γ)) p + C.rho p • kc C.γ p) C.Win := by
    intro p hp
    obtain ⟨y, s⟩ := p
    exact C.nabt_kc (C.Win_Icc hp : s ∈ Icc C.a C.b)
  have h1 := C.nabt_iter_nab hk a hq
  rw [← iter_nab_eq_Dk hsm him a]
  rw [h1]
  simp only
  rw [C.iter_nab_congr hDk a hq,
    iter_nab_add hsm him (good_nab hsm him (good_nab hsm him hk)) (good_smul C.sm_rho hk),
    iter_nab_smul hsm him C.sm_rho hk]
  have e : (nab C.γ)^[a] (nab C.γ (nab C.γ (kc C.γ))) = Dk C.γ (a + 2) := by
    rw [← iter_nab_eq_Dk hsm him (a + 2), Function.iterate_add_apply]; rfl
  simp only [e]
  unfold Lpre
  abel

/-- **The trade**: `Z_{a,b+1} = Z_{a+2,b} + D^b L'_a` on the window. -/
lemma trade (a b : ℕ) :
    EqOn (C.Zf a (b + 1)) (fun q => C.Zf (a + 2) b q + (nabt C.γ)^[b] (C.Lpre a) q) C.Win := by
  have hsm := C.hsm; have him := C.himm
  intro q hq
  unfold Zf
  rw [Function.iterate_succ_apply, C.iter_nabt_congr (C.nabt_Dk_eq a) b hq,
    iter_nabt_add hsm him (good_Dk hsm him _) (C.good_Lpre a)]

lemma good_Cf (a b : ℕ) : Good C.γ (C.Cf a b) := by
  have hsm := C.hsm; have him := C.himm
  refine good_sub (good_sum _ fun m _ => ?_) (good_sum _ fun l _ => ?_)
  · have e : (fun p => b.choose (m + 1) • (sig C.γ (m + 1) p • C.Zf (a + 1) (b - (m + 1)) p))
        = fun p => ((b.choose (m + 1) : ℝ) * sig C.γ (m + 1) p) • C.Zf (a + 1) (b - (m + 1)) p := by
      funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
    rw [e]
    exact good_smul (contDiff_const.mul (sm_sig hsm him _)) (C.good_Zf _ _)
  · have e : (fun p => b.choose (l + 1) • (C.theta l p • Jf C.γ (C.Zf a (b - 1 - l)) p))
        = fun p => ((b.choose (l + 1) : ℝ) * C.theta l p) • Jf C.γ (C.Zf a (b - 1 - l)) p := by
      funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
    rw [e]
    exact good_smul (contDiff_const.mul (C.sm_theta l)) (good_Jf hsm him (C.good_Zf _ _))

/-- The remainder `R_{ab} = D Z_{ab} - ∇∇Z_{ab}`. -/
noncomputable def Rf (a b : ℕ) (q : ℝ × ℝ) : E3 :=
  nabt C.γ (C.Zf a b) q - nab C.γ (nab C.γ (C.Zf a b)) q

/-- **(7.4)**: `R_{ab} = D^b L'_a - C_{a+1,b} - ∇C_{ab}` on the window. -/
lemma R_eq (a b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    C.Rf a b q = (nabt C.γ)^[b] (C.Lpre a) q - C.Cf (a + 1) b q - nab C.γ (C.Cf a b) q := by
  have hsm := C.hsm; have him := C.himm
  have hNZ : EqOn (nab C.γ (C.Zf a b)) (fun p => C.Zf (a + 1) b p + C.Cf a b p) C.Win :=
    fun p hp => C.nab_Zf a b hp
  unfold Rf
  have hD : nabt C.γ (C.Zf a b) q = C.Zf a (b + 1) q := by
    unfold Zf; rw [Function.iterate_succ_apply']
  rw [hD, C.trade a b hq, C.nab_congr_Win hNZ hq,
    nab_add hsm him (C.good_Zf _ _).1 (C.good_Cf a b).1, C.nab_Zf (a + 1) b hq]
  simp only
  abel

end CurveFlow
end Curve
end Untwisting
