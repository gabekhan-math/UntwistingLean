import Mathlib
import UntwistingLean.BernXi5

/-!
# Stage (d), part 12: Lemma 4.4 at order 0, and Lemma 4.5

A chart `X` with `X 0 = x₀`, `X' = 1/ν(X,t')` is the coordinate `ξ`. On `|ξ| ≤ 4/R`:
* `varpi_bound`: `|∂_t^b 𝔇^a ϖ| ≤ c₁² K₀² m_a m_b R^a Q^b` (order 0 by the mean value inequality
  from `x₀`, where `ϖ = 0`);
* `psi_bound` (Lemma 4.5): `|∂_t^b 𝔇^a ⟨k, U_j⟩| ≤ 2K₀ m_a m_b R^a (2Q)^b`, by the recursion
  `∂_t⟨W,U₁⟩ = ⟨DW,U₁⟩ - ϖ⟨W,U₂⟩`, `∂_t⟨W,U₂⟩ = ⟨DW,U₂⟩ + ϖ⟨W,U₁⟩`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset
open Untwisting.Bern

namespace Untwisting
namespace Curve

lemma iter_Pt_add {f g : ℝ × ℝ → ℝ} (hf : Sm f) (hg : Sm g) (n : ℕ) :
    Pt^[n] (fun p => f p + g p) = fun q => Pt^[n] f q + Pt^[n] g q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext q
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold Pt
    exact dv_add (sm_iter_Pt hf n) (sm_iter_Pt hg n) _ q

namespace CurveFlow
variable {C : CurveFlow E3} {t' h K0 P Q : ℝ} (H : XiHyp C t' h K0 P Q)
  (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 : ℝ)
  {X : ℝ → ℝ} (hX0 : X 0 = x0) (hX : ∀ ξ, HasDerivAt X (nu C.γ (X ξ, t'))⁻¹ ξ)

local notation "I" => Icc (t' - h) (t' + h)
local notation "R" => 2 * c1 ^ 2 * P

include H hκ hX0 hX

/-- **Lemma 4.4 at order 0.** -/
lemma XiHyp.varpi_bound_zero (b : ℕ) {ξ : ℝ} (hξ : |ξ| * R ≤ 4) {t : ℝ} (ht : t ∈ I) :
    |Pt^[b] (C.varpi x0 t') (X ξ, t)| ≤ c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) := by
  have hsm := C.hsm; have him := C.himm
  have hv := sm_varpi hκ x0 t'
  have hf := sm_iter_Pt hv b
  set g := fun ξ' => Pt^[b] (C.varpi x0 t') (X ξ', t)
  set M := c1 ^ 2 * (K0 * (K0 * R)) * (mN 1 * mN b) * (R ^ 0 * Q ^ b)
  have hd : ∀ ξ' ∈ uIcc 0 ξ, HasDerivWithinAt g (Dξ C.γ t' (Pt^[b] (C.varpi x0 t')) (X ξ', t))
      (uIcc 0 ξ) ξ' := by
    intro ξ' _
    have h1 := (hasDerivAt_x hf (X ξ') t).comp ξ' (hX ξ')
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    unfold Dξ w0; ring
  have hb : ∀ ξ' ∈ uIcc 0 ξ, ‖Dξ C.γ t' (Pt^[b] (C.varpi x0 t')) (X ξ', t)‖ ≤ M := by
    intro ξ' _
    have e := iter_Dξ_iter_Pt t' hsm him hv 1 b
    simp only [Function.iterate_one] at e
    have e2 := C.iter_Pt_congr (Dξ_iter_varpi H hκ x0 0) b (H.win (x := X ξ') ht)
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id] at e2
    rw [← e, e2, Real.norm_eq_abs]
    have := H.eta_bound 0 b (X ξ') ht
    simp only [M]; simpa using this
  have hmvt := (convex_uIcc 0 ξ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  have h0 : g 0 = 0 := by
    simp only [g, hX0]
    have : ∀ n, ∀ s, Pt^[n] (C.varpi x0 t') (x0, s) = 0 := by
      intro n
      induction n with
      | zero => intro s; exact varpi_x0 hκ x0 t' s
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply']
        have h2 := hasDerivAt_t (sm_iter_Pt hv n) x0 s
        have h3 : HasDerivAt (fun s => Pt^[n] (C.varpi x0 t') (x0, s)) 0 s := by
          simp only [ih]; exact hasDerivAt_const _ _
        exact h2.unique h3
    exact this b t
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  have hm1 : mN 1 = 1 / 4 := by simp [mN]; norm_num
  have hM : M = c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) * (R / 4) := by
    simp only [M, hm1]; simp [mN]; ring
  rw [hM] at hmvt
  have hc : 0 ≤ c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
      (mul_nonneg (mN_pos 0).le (mN_pos b).le))
        (mul_nonneg (pow_nonneg H.hR 0) (pow_nonneg H.hQ.le b))
  calc |g ξ| ≤ c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) * (R / 4) * |ξ| := hmvt
    _ = c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) * (|ξ| * R / 4) := by ring
    _ ≤ c1 ^ 2 * (K0 * K0) * (mN 0 * mN b) * (R ^ 0 * Q ^ b) * 1 := by
        gcongr; linarith
    _ = _ := mul_one _

/-- **Lemma 4.4.** -/
lemma XiHyp.varpi_bound (a b : ℕ) {ξ : ℝ} (hξ : |ξ| * R ≤ 4) {t : ℝ} (ht : t ∈ I) :
    |Pt^[b] ((Dξ C.γ t')^[a] (C.varpi x0 t')) (X ξ, t)|
      ≤ c1 ^ 2 * (K0 * K0) * (mN a * mN b) * (R ^ a * Q ^ b) := by
  rcases a with _ | a
  · exact H.varpi_bound_zero hκ x0 hX0 hX b hξ ht
  · exact H.varpi_bound_succ hκ x0 a b (X ξ) ht

omit H hX0 hX in
lemma c_iter {U : ℝ × ℝ → E3} (hU : Good C.γ U)
    (hDU : ∀ {W : ℝ × ℝ → E3}, Good C.γ W → ∀ {p : ℝ × ℝ}, p.2 ∈ Icc C.a C.b →
      Dξ C.γ t' (fun p => ⟪W p, U p⟫) p = ⟪Eξ C.γ t' W p, U p⟫)
    {W : ℝ × ℝ → E3} (hW : Good C.γ W) (a : ℕ) :
    EqOn ((Dξ C.γ t')^[a] (fun p => ⟪W p, U p⟫)) (fun p => ⟪(Eξ C.γ t')^[a] W p, U p⟫) C.Win := by
  induction a with
  | zero => intro q _; rfl
  | succ a ih =>
    intro q hq
    have e := C.Dξ_congr_Win t' ih 1 hq
    simp only [Function.iterate_one] at e
    rw [Function.iterate_succ_apply', e, hDU (good_iter_Eξ t' C.hsm C.himm hW a) (C.Win_Icc hq),
      Function.iterate_succ_apply']

omit H hX0 hX in
/-- One step of the recursion of Lemma 4.5. -/
lemma c_rec {U U' : ℝ × ℝ → E3} (hU : Good C.γ U) (hU' : Good C.γ U') (sgn : ℝ)
    (hPt : ∀ {W : ℝ × ℝ → E3}, Good C.γ W → ∀ {p : ℝ × ℝ}, p ∈ C.Win →
      Pt (fun p => ⟪W p, U p⟫) p = ⟪nabt C.γ W p, U p⟫ + sgn * (C.varpi x0 t' p * ⟪W p, U' p⟫))
    (hsgn : |sgn| = 1) {W : ℝ × ℝ → E3} (hW : Good C.γ W) (b : ℕ) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    |Pt^[b + 1] (fun p => ⟪W p, U p⟫) q|
      ≤ |Pt^[b] (fun p => ⟪nabt C.γ W p, U p⟫) q| + ∑ l ∈ range (b + 1), (b.choose l : ℝ)
          * (|Pt^[l] (C.varpi x0 t') q| * |Pt^[b - l] (fun p => ⟪W p, U' p⟫) q|) := by
  have hsm := C.hsm; have him := C.himm
  have hv := sm_varpi hκ x0 t'
  have hS1 : Sm (fun p => ⟪nabt C.γ W p, U p⟫) := (good_nabt hsm him hW).1.inner' hU.1
  have hS2 : Sm (fun p => ⟪W p, U' p⟫) := hW.1.inner' hU'.1
  have hEq : EqOn (Pt (fun p => ⟪W p, U p⟫))
      (fun p => ⟪nabt C.γ W p, U p⟫ + sgn * (C.varpi x0 t' p * ⟪W p, U' p⟫)) C.Win :=
    fun p hp => hPt hW hp
  rw [Function.iterate_succ_apply, C.iter_Pt_congr hEq b hq,
    iter_Pt_add hS1 (contDiff_const.mul (hv.mul hS2)), iter_Pt_const_mul (hv.mul hS2),
    iter_Pt_mul hv hS2]
  dsimp only
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, hsgn, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ => ?_))
  rw [abs_mul, abs_mul, Nat.abs_cast]

/-- **Lemma 4.5.** -/
lemma XiHyp.psi_bound (a : ℕ) {ξ : ℝ} (hξ : |ξ| * R ≤ 4) {t : ℝ} (ht : t ∈ I) :
    ∀ b m, |Pt^[b] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|
      + |Pt^[b] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|
      ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (m + b) * Q ^ (m + b) := by
  have hsm := C.hsm; have him := C.himm
  have hq : (X ξ, t) ∈ C.Win := H.win ht
  have hqI := C.Win_Icc hq
  obtain ⟨hV, -, -⟩ := H.bounds
  have hVg : ∀ m, Good C.γ (Vt C.γ t' a 0 m) := fun m => good_Vt t' hsm him a 0 m
  have hϖ : ∀ l, |Pt^[l] (C.varpi x0 t') (X ξ, t)| ≤ c1 ^ 2 * (K0 * K0) * mN l * Q ^ l := by
    intro l
    have := H.varpi_bound hκ x0 hX0 hX 0 l hξ ht
    simpa [show mN 0 = 1 by simp [mN]] using this
  have hD : ∀ m, nabt C.γ (Vt C.γ t' a 0 m) = Vt C.γ t' a 0 (m + 1) := fun m => by
    unfold Vt; rw [Function.iterate_succ_apply']
  have hrec1 := fun b m => c_rec hκ x0 (good_U1 hκ x0 t') (good_U2 hκ x0 t') (-1)
    (fun hW p hp => by rw [Pt_c1 hκ x0 t' hW hp]; ring) (by norm_num) (hVg m) b hq
  have hrec2 := fun b m => c_rec hκ x0 (good_U2 hκ x0 t') (good_U1 hκ x0 t') 1
    (fun hW p hp => by rw [Pt_c2 hκ x0 t' hW hp]; ring) (by norm_num) (hVg m) b hq
  have hK : 0 ≤ K0 := H.hK0
  have hQ : 0 < Q := H.hQ
  have hmR : 0 ≤ mN a * R ^ a := mul_nonneg (mN_pos a).le (pow_nonneg H.hR a)
  have hs : 4 * c1 ^ 3 * K0 ^ 2 ≤ Q := by
    have := H.s2; have hc := four_le_c1
    have : c1 ^ 3 ≤ c1 ^ 4 := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ c1) 3]
    nlinarith [sq_nonneg K0]
  intro b
  induction b using Nat.strong_induction_on with
  | _ b IH =>
  intro m
  rcases b with _ | b
  · -- base: `|⟨W, U_j⟩| ≤ |W|`
    obtain ⟨h1, h2, -⟩ := U_orth hκ x0 t' hqI
    have hn1 : ‖C.U1 x0 t' (X ξ, t)‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
    have hn2 : ‖C.U2 x0 t' (X ξ, t)‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2
    simp only [Function.iterate_zero, id, pow_zero, mul_one, add_zero]
    have e1 := abs_real_inner_le_norm (Vt C.γ t' a 0 m (X ξ, t)) (C.U1 x0 t' (X ξ, t))
    have e2 := abs_real_inner_le_norm (Vt C.γ t' a 0 m (X ξ, t)) (C.U2 x0 t' (X ξ, t))
    rw [hn1, mul_one] at e1; rw [hn2, mul_one] at e2
    have := hV a 0 m (X ξ) t ht
    simp only [pow_zero, mul_one, add_zero] at this
    nlinarith
  · -- step
    have r1 := hrec1 b m; have r2 := hrec2 b m
    rw [hD m] at r1 r2
    have hIH := IH b (Nat.lt_succ_self b) (m + 1)
    have hsum : ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (|Pt^[l] (C.varpi x0 t') (X ξ, t)|
        * (|Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|
          + |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|))
        ≤ ∑ l ∈ range (b + 1), (2 * K0 * (mN a * R ^ a) * c1 ^ 2 * (K0 * K0) * 2 ^ b * Q ^ (m + b))
          * ((b.choose l : ℝ) * (mN l * mN (m + b - l))) := by
      refine sum_le_sum fun l hl => ?_
      have hlb : l ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hl)
      have h1 := hϖ l
      have h2 := IH (b - l) (by omega) m
      have hpow : Q ^ l * Q ^ (m + (b - l)) = Q ^ (m + b) := by rw [← pow_add]; congr 1; omega
      have h22 : (2 : ℝ) ^ (b - l) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
      have hc : (0 : ℝ) ≤ b.choose l := Nat.cast_nonneg _
      rw [show m + (b - l) = m + b - l by omega] at h2
      have hb2 : |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|
          + |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|
          ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (m + b - l) * Q ^ (m + (b - l)) := by
        rw [show m + (b - l) = m + b - l by omega]
        have := (mN_pos (m + b - l)).le
        have hQ' := pow_nonneg hQ.le (m + b - l)
        calc _ ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ (b - l) * mN (m + b - l) * Q ^ (m + b - l) := by
              linarith
          _ ≤ _ := by gcongr
      have hϖ0 : 0 ≤ |Pt^[l] (C.varpi x0 t') (X ξ, t)| := abs_nonneg _
      calc (b.choose l : ℝ) * (|Pt^[l] (C.varpi x0 t') (X ξ, t)|
            * (|Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|
              + |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|))
          ≤ (b.choose l : ℝ) * ((c1 ^ 2 * (K0 * K0) * mN l * Q ^ l)
            * (2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (m + b - l) * Q ^ (m + (b - l)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 hb2 (by positivity) (hϖ0.trans h1)) hc
        _ = _ := by rw [← hpow]; ring
    have hm := sum_choose_m_le (a := b) (n := m + b) (by omega)
    have hmr := mN_succ_ratio (m + b)
    rw [← mul_sum] at hsum
    have hA : 0 ≤ 2 * K0 * (mN a * R ^ a) * c1 ^ 2 * (K0 * K0) * 2 ^ b * Q ^ (m + b) := by
      have := pow_nonneg hQ.le (m + b); have := c1_pos; positivity
    have hfin : 2 * K0 * (mN a * R ^ a) * c1 ^ 2 * (K0 * K0) * 2 ^ b * Q ^ (m + b) * (c1 * mN (m + b))
        ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (m + b + 1) * Q ^ (m + b + 1) := by
      have hQp := pow_nonneg hQ.le (m + b)
      have hm1 := (mN_pos (m + b + 1)).le
      have hc0 := c1_pos.le
      have hB : 0 ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ b * Q ^ (m + b) := by positivity
      calc 2 * K0 * (mN a * R ^ a) * c1 ^ 2 * (K0 * K0) * 2 ^ b * Q ^ (m + b) * (c1 * mN (m + b))
          = (2 * K0 * (mN a * R ^ a) * 2 ^ b * Q ^ (m + b)) * (c1 ^ 3 * K0 ^ 2 * mN (m + b)) := by ring
        _ ≤ (2 * K0 * (mN a * R ^ a) * 2 ^ b * Q ^ (m + b)) * (c1 ^ 3 * K0 ^ 2 * (4 * mN (m + b + 1))) := by
            gcongr
        _ = (2 * K0 * (mN a * R ^ a) * 2 ^ b * Q ^ (m + b)) * mN (m + b + 1) * (4 * c1 ^ 3 * K0 ^ 2) := by
            ring
        _ ≤ (2 * K0 * (mN a * R ^ a) * 2 ^ b * Q ^ (m + b)) * mN (m + b + 1) * Q := by gcongr
        _ = _ := by rw [pow_succ]; ring
    have hsum' := hsum.trans ((mul_le_mul_of_nonneg_left hm hA).trans hfin)
    have hIH' : |Pt^[b] (fun p => ⟪Vt C.γ t' a 0 (m + 1) p, C.U1 x0 t' p⟫) (X ξ, t)|
        + |Pt^[b] (fun p => ⟪Vt C.γ t' a 0 (m + 1) p, C.U2 x0 t' p⟫) (X ξ, t)|
        ≤ 2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (m + b + 1) * Q ^ (m + b + 1) := by
      rw [show m + b + 1 = m + 1 + b by omega]; exact hIH
    have esplit : ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (|Pt^[l] (C.varpi x0 t') (X ξ, t)|
        * (|Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|
          + |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|))
        = ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (|Pt^[l] (C.varpi x0 t') (X ξ, t)|
          * |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U2 x0 t' p⟫) (X ξ, t)|)
        + ∑ l ∈ range (b + 1), (b.choose l : ℝ) * (|Pt^[l] (C.varpi x0 t') (X ξ, t)|
          * |Pt^[b - l] (fun p => ⟪Vt C.γ t' a 0 m p, C.U1 x0 t' p⟫) (X ξ, t)|) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [esplit] at hsum'
    have e2 : (2 : ℝ) ^ (b + 1) = 2 * 2 ^ b := by ring
    rw [e2, show m + (b + 1) = m + b + 1 by omega]
    nlinarith

end CurveFlow
end Curve
end Untwisting
