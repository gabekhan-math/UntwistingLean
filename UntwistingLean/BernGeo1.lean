import Mathlib
import UntwistingLean.BernComm6

/-!
# The geometric layer, part 1: norm bounds from the identities (stage (c), part 17)

Pointwise norm bounds that turn the identities of stage (b) into the inequalities of `RawData`:
* `norm_iter_smul_le`, `norm_iter_smul_J_le`: Leibniz for `D^b (c W)`, `D^b (c JW)` in norm;
* `norm_DLpre_le`: `|D^b L'_a|` (the trade remainder) in terms of `|∂_t^j ∂_s^i ρ|`, `|∂_t^j ∂_s^i ζ|`, `|Z|`;
* `norm_Cf_le`, `norm_nabC_le`: `|C_{ab}|` and `|∇C_{ab}|`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

lemma norm_nsmul_E (n : ℕ) (v : E3) : ‖n • v‖ = (n : ℝ) * ‖v‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

lemma good_nsmul {γ : ℝ × ℝ → E3} {W : ℝ × ℝ → E3} (hW : Good γ W) (n : ℕ) :
    Good γ (fun p => n • W p) := by
  have h := good_smul (c := fun _ => (n : ℝ)) contDiff_const hW
  simpa only [Nat.cast_smul_eq_nsmul] using h

lemma nabt_nsmul {γ : ℝ × ℝ → E3} {W : ℝ × ℝ → E3} (hW : Good γ W) (n : ℕ) (q : ℝ × ℝ) :
    nabt γ (fun p => n • W p) q = n • nabt γ W q := by
  have h := nabt_smul (c := fun _ => (n : ℝ)) contDiff_const hW q
  simp only [Nat.cast_smul_eq_nsmul] at h
  rw [h]
  unfold Pt; rw [dv_const, zero_smul, zero_add]

section
variable {γ : ℝ × ℝ → E3} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma iter_nabt_nsmul {W : ℝ × ℝ → E3} (hW : Good γ W) (n : ℕ) (b : ℕ) :
    (nabt γ)^[b] (fun p => n • W p) = fun q => n • (nabt γ)^[b] W q := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext q
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact nabt_nsmul (good_iter_nabt hγ himm hW b) n q

lemma nab_nsmul {W : ℝ × ℝ → E3} (hW : Good γ W) (n : ℕ) (q : ℝ × ℝ) :
    nab γ (fun p => n • W p) q = n • nab γ W q := by
  have h := nab_smul hγ himm (c := fun _ => (n : ℝ)) contDiff_const hW q
  simp only [Nat.cast_smul_eq_nsmul] at h
  rw [h]
  unfold Ds; rw [dv_const, smul_zero, zero_smul, zero_add]

lemma norm_iter_smul_le {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W) (b : ℕ)
    (q : ℝ × ℝ) :
    ‖(nabt γ)^[b] (fun p => c p • W p) q‖
      ≤ ∑ m ∈ range (b + 1), (b.choose m : ℝ) * (|Pt^[m] c q| * ‖(nabt γ)^[b - m] W q‖) := by
  rw [iter_nabt_smul hγ himm hc hW b]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [norm_nsmul_E, norm_smul, Real.norm_eq_abs]

lemma norm_iter_nsmul_smul_le {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good γ W)
    (n b : ℕ) (q : ℝ × ℝ) :
    ‖(nabt γ)^[b] (fun p => n • (c p • W p)) q‖
      ≤ ∑ m ∈ range (b + 1), (n : ℝ) * (b.choose m : ℝ)
          * (|Pt^[m] c q| * ‖(nabt γ)^[b - m] W q‖) := by
  rw [iter_nabt_nsmul hγ himm (good_smul hc hW) n b, norm_nsmul_E]
  refine (mul_le_mul_of_nonneg_left (norm_iter_smul_le hγ himm hc hW b q)
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [mul_sum]; exact sum_congr rfl fun m _ => by ring

end

namespace CurveFlow
variable (C : CurveFlow E3)

lemma norm_iter_smul_J_le {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c) (hW : Good C.γ W)
    (b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ‖(nabt C.γ)^[b] (fun p => c p • Jf C.γ W p) q‖
      ≤ ∑ m ∈ range (b + 1), (b.choose m : ℝ) * (|Pt^[m] c q| * ‖(nabt C.γ)^[b - m] W q‖) := by
  refine (norm_iter_smul_le C.hsm C.himm hc (good_Jf C.hsm C.himm hW) b q).trans
    (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [C.iter_nabt_Jf hW (b - m) hq, norm_Jf C.hsm C.himm (good_iter_nabt C.hsm C.himm hW _).2]

lemma norm_iter_nsmul_smul_J_le {c : ℝ × ℝ → ℝ} {W : ℝ × ℝ → E3} (hc : Sm c)
    (hW : Good C.γ W) (n b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ‖(nabt C.γ)^[b] (fun p => n • (c p • Jf C.γ W p)) q‖
      ≤ ∑ m ∈ range (b + 1), (n : ℝ) * (b.choose m : ℝ)
          * (|Pt^[m] c q| * ‖(nabt C.γ)^[b - m] W q‖) := by
  rw [iter_nabt_nsmul C.hsm C.himm (good_smul hc (good_Jf C.hsm C.himm hW)) n b, norm_nsmul_E]
  refine (mul_le_mul_of_nonneg_left (C.norm_iter_smul_J_le hc hW b hq)
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [mul_sum]; exact sum_congr rfl fun m _ => by ring

/-- `|D^b L'_a|`, the trade remainder. -/
lemma norm_DLpre_le (a b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ‖(nabt C.γ)^[b] (C.Lpre a) q‖
      ≤ ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), (a.choose i : ℝ) * (b.choose j : ℝ)
          * (|Pt^[j] ((Ds C.γ)^[i] C.rho) q| * ‖C.Zf (a - i) (b - j) q‖)
        + ∑ i ∈ range a, ∑ j ∈ range (b + 1), (a.choose (i + 1) : ℝ) * (b.choose j : ℝ)
          * (|Pt^[j] ((Ds C.γ)^[i] C.rho) q| * ‖C.Zf (a - i) (b - j) q‖
            + |Pt^[j] ((Ds C.γ)^[i] C.zeta) q| * ‖C.Zf (a - 1 - i) (b - j) q‖) := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hN : ∀ i, Good C.γ ((nab C.γ)^[i] (kc C.γ)) := good_iter_nab hsm him hk
  have hR : ∀ i, Sm ((Ds C.γ)^[i] C.rho) := sm_iter_Ds hsm him C.sm_rho
  have hZ : ∀ i, Sm ((Ds C.γ)^[i] C.zeta) := sm_iter_Ds hsm him C.sm_zeta
  have hZf : ∀ i j, (nabt C.γ)^[j] ((nab C.γ)^[i] (kc C.γ)) = C.Zf i j :=
    fun i j => (C.Zf_eq i j).symm
  set A : ℕ → ℝ × ℝ → E3 := fun i p =>
    a.choose i • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] (kc C.γ) p) with hAdef
  set X : ℕ → ℝ × ℝ → E3 := fun i p =>
    a.choose (i + 1) • ((Ds C.γ)^[i] C.rho p • (nab C.γ)^[a - i] (kc C.γ) p) with hXdef
  set Y : ℕ → ℝ × ℝ → E3 := fun i p =>
    a.choose (i + 1) • ((Ds C.γ)^[i] C.zeta p • Jf C.γ ((nab C.γ)^[a - 1 - i] (kc C.γ)) p)
    with hYdef
  have hA : ∀ i, Good C.γ (A i) := fun i => good_nsmul (good_smul (hR i) (hN _)) _
  have hX : ∀ i, Good C.γ (X i) := fun i => good_nsmul (good_smul (hR i) (hN _)) _
  have hY : ∀ i, Good C.γ (Y i) :=
    fun i => good_nsmul (good_smul (hZ i) (good_Jf hsm him (hN _))) _
  have hXY : ∀ i, Good C.γ (fun p => X i p + Y i p) := fun i => good_add (hX i) (hY i)
  have e : C.Lpre a = fun p => (fun p => ∑ i ∈ range (a + 1), A i p) p
      + (fun p => ∑ i ∈ range a, (fun p => X i p + Y i p) p) p := by
    funext p; simp only [Lpre, commTerm, A, X, Y, smul_add]
  rw [e, iter_nabt_add hsm him (good_sum _ fun i _ => hA i) (good_sum _ fun i _ => hXY i),
    iter_nabt_sum hsm him _ (fun i _ => hA i), iter_nabt_sum hsm him _ (fun i _ => hXY i)]
  dsimp only
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
  · have h := norm_iter_nsmul_smul_le hsm him (hR i) (hN (a - i)) (a.choose i) b q
    simp only [hZf] at h
    exact h.trans (le_of_eq (sum_congr rfl fun j _ => by ring))
  · rw [iter_nabt_add hsm him (hX i) (hY i)]
    dsimp only
    have h1 := norm_iter_nsmul_smul_le hsm him (hR i) (hN (a - i)) (a.choose (i + 1)) b q
    have h2 := C.norm_iter_nsmul_smul_J_le (hZ i) (hN (a - 1 - i)) (a.choose (i + 1)) b hq
    simp only [hZf] at h1 h2
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

lemma norm_Cf_le (a b : ℕ) (q : ℝ × ℝ) :
    ‖C.Cf a b q‖
      ≤ ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (|sig C.γ (m + 1) q| * ‖C.Zf (a + 1) (b - (m + 1)) q‖)
        + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (|C.theta l q| * ‖C.Zf a (b - 1 - l) q‖) := by
  unfold Cf
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq
    (sum_congr rfl fun m _ => ?_))) ((norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun l _ => ?_))))
  · rw [norm_nsmul_E, norm_smul, Real.norm_eq_abs]
  · rw [norm_nsmul_E, norm_smul, Real.norm_eq_abs,
      norm_Jf C.hsm C.himm (C.good_Zf _ _).2]

/-- `|∇C_{ab}|` on the window. -/
lemma norm_nabC_le (a b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    ‖nab C.γ (C.Cf a b) q‖
      ≤ ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (|Ds C.γ (sig C.γ (m + 1)) q|
            * ‖C.Zf (a + 1) (b - (m + 1)) q‖ + |sig C.γ (m + 1) q|
            * (‖C.Zf (a + 2) (b - (m + 1)) q‖ + ‖C.Cf (a + 1) (b - (m + 1)) q‖))
        + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (|Ds C.γ (C.theta l) q| * ‖C.Zf a (b - 1 - l) q‖
            + |C.theta l q| * (‖C.Zf (a + 1) (b - 1 - l) q‖ + ‖C.Cf a (b - 1 - l) q‖)) := by
  have hsm := C.hsm; have him := C.himm
  have hZ := C.good_Zf
  set U : ℕ → ℝ × ℝ → E3 := fun m p =>
    b.choose (m + 1) • (sig C.γ (m + 1) p • C.Zf (a + 1) (b - (m + 1)) p) with hU
  set V : ℕ → ℝ × ℝ → E3 := fun l p =>
    b.choose (l + 1) • (C.theta l p • Jf C.γ (C.Zf a (b - 1 - l)) p) with hV
  have hUg : ∀ m, Good C.γ (U m) := fun m => good_nsmul (good_smul (sm_sig hsm him _) (hZ _ _)) _
  have hVg : ∀ l, Good C.γ (V l) :=
    fun l => good_nsmul (good_smul (C.sm_theta l) (good_Jf hsm him (hZ _ _))) _
  have e : C.Cf a b = fun p => (fun p => ∑ m ∈ range b, U m p) p
      - (fun p => ∑ l ∈ range b, V l p) p := by
    funext p; rfl
  rw [e, nab_sub hsm him (good_sum _ fun m _ => hUg m).1 (good_sum _ fun l _ => hVg l).1,
    nab_sum _ (fun m _ => (hUg m).1), nab_sum _ (fun l _ => (hVg l).1)]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_))
    ((norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)))
  · simp only [U]
    rw [nab_nsmul hsm him (good_smul (sm_sig hsm him _) (hZ _ _)), nab_smul hsm him
      (sm_sig hsm him _) (hZ _ _), C.nab_Zf _ _ hq, norm_nsmul_E]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_))
      (Nat.cast_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
  · simp only [V]
    rw [nab_nsmul hsm him (good_smul (C.sm_theta l) (good_Jf hsm him (hZ _ _))), nab_smul hsm him
      (C.sm_theta l) (good_Jf hsm him (hZ _ _)), nab_Jf hsm him (hZ _ _).1 (hZ _ _).2,
      norm_nsmul_E]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_))
      (Nat.cast_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, norm_Jf hsm him (hZ _ _).2]
    · rw [norm_smul, Real.norm_eq_abs, norm_Jf hsm him (good_nab hsm him (hZ _ _)).2,
        C.nab_Zf _ _ hq]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)

end CurveFlow
end Curve
end Untwisting
