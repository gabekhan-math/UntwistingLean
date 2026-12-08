import Mathlib
import UntwistingLean.BernXi6
import UntwistingLean.AnaStepD

/-!
# Stage (e), part 4: the four derivative arrays and their holomorphic extensions

For a function `F` on the realising flow, `dF F a b ξ t = ∂_t^b 𝔇^a F (X ξ, t)` (with the chart `X`).
For `F = ⟨k, U₁⟩, ⟨k, U₂⟩, N, ϖ` these satisfy `StepD` with `R = 2c₁²P`, time scale `2Q`,
`ρ = 1/R`, `σ = h` (Lemmas 4.3–4.5).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset
open Untwisting.Bern Untwisting.Ana

namespace Untwisting
namespace Curve
namespace CurveFlow

/-- The derivative array of `F` in the chart. -/
noncomputable def dF (C : CurveFlow E3) (t' : ℝ) (X : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (a b : ℕ) (ξ t : ℝ) : ℝ :=
  Pt^[b] ((Dξ C.γ t')^[a] F) (X ξ, t)

/-- `⟨k, U₁⟩` and `⟨k, U₂⟩`. -/
noncomputable def ck1 (C : CurveFlow E3) (x0 t' : ℝ) (p : ℝ × ℝ) : ℝ := ⟪kc C.γ p, C.U1 x0 t' p⟫
noncomputable def ck2 (C : CurveFlow E3) (x0 t' : ℝ) (p : ℝ × ℝ) : ℝ := ⟪kc C.γ p, C.U2 x0 t' p⟫

variable {C : CurveFlow E3} {t' h K0 P Q : ℝ} (H : XiHyp C t' h K0 P Q) (hP : 0 < P)
  (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 : ℝ)
  {X : ℝ → ℝ} (hX0 : X 0 = x0) (hX : ∀ ξ, HasDerivAt X (nu C.γ (X ξ, t'))⁻¹ ξ)

local notation "I" => Icc (t' - h) (t' + h)
local notation "R" => 2 * c1 ^ 2 * P

omit hX0 in
include hX in
lemma chart_hasDerivAt {F : ℝ × ℝ → ℝ} (hF : Sm F) (ξ t : ℝ) :
    HasDerivAt (fun ξ => F (X ξ, t)) (Dξ C.γ t' F (X ξ, t)) ξ := by
  have h1 := (hasDerivAt_x hF (X ξ) t).comp ξ (hX ξ)
  refine h1.congr_deriv ?_
  unfold Dξ w0; ring

include H hP hX in
lemma stepD_of {F : ℝ × ℝ → ℝ} (hF : Sm F) {KF : ℝ} (hKF : 0 ≤ KF)
    (hb : ∀ a b ξ, |ξ| ≤ 1 / R → ∀ t ∈ I, |dF C t' X F a b ξ t| ≤ KF * (mN a * mN b) * (R ^ a * (2 * Q) ^ b)) :
    StepD (dF C t' X F) t' (1 / R) h KF R (2 * Q) where
  hR := by have := c1_pos; positivity
  hQ := by have := H.hQ; positivity
  hK := hKF
  hx a ξ _ t _ := by
    have := chart_hasDerivAt hX (sm_iter_Dξ t' C.hsm C.himm hF a) ξ t
    simpa [dF, Function.iterate_succ_apply'] using this
  ht a b ξ _ t _ := by
    have := hasDerivAt_t (sm_iter_Pt (sm_iter_Dξ t' C.hsm C.himm hF a) b) (X ξ) t
    simpa [dF, Function.iterate_succ_apply'] using this
  hb a b ξ hξ t ht := hb a b ξ (abs_le.2 ⟨by linarith [hξ.1], hξ.2⟩) t ht

include H hP hκ hX0 hX

lemma R_pos : 0 < R := by have := c1_pos; positivity

lemma xi_small {ξ : ℝ} (hξ : |ξ| ≤ 1 / R) : |ξ| * R ≤ 4 := by
  have := R_pos H hP hκ x0 hX0 hX
  rw [le_div_iff₀ this] at hξ; linarith

lemma ck_bound (j : Fin 2) (a b : ℕ) (ξ : ℝ) (hξ : |ξ| ≤ 1 / R) {t : ℝ} (ht : t ∈ I) :
    |dF C t' X (if j = 0 then ck1 C x0 t' else ck2 C x0 t') a b ξ t|
      ≤ (2 * K0) * (mN a * mN b) * (R ^ a * (2 * Q) ^ b) := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hq := H.win (x := X ξ) ht
  have hpsi := H.psi_bound hκ x0 hX0 hX a (xi_small H hP hκ x0 hX0 hX hξ) ht b 0
  have hV : Vt C.γ t' a 0 0 = (Eξ C.γ t')^[a] (kc C.γ) := rfl
  rw [hV] at hpsi
  have e1 := C.iter_Pt_congr (c_iter hκ (good_U1 hκ x0 t')
    (fun hW p hp => Dξ_c1 hκ x0 t' hW hp) hk a) b hq
  have e2 := C.iter_Pt_congr (c_iter hκ (good_U2 hκ x0 t')
    (fun hW p hp => Dξ_c2 hκ x0 t' hW hp) hk a) b hq
  have hab : 2 * K0 * (mN a * R ^ a) * 2 ^ b * mN (0 + b) * Q ^ (0 + b)
      = (2 * K0) * (mN a * mN b) * (R ^ a * (2 * Q) ^ b) := by
    rw [zero_add, mul_pow]; ring
  rw [hab] at hpsi
  unfold dF
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, if_true]
    unfold ck1; rw [e1]
    have := abs_nonneg (Pt^[b] (fun p => ⟪(Eξ C.γ t')^[a] (kc C.γ) p, C.U2 x0 t' p⟫) (X ξ, t))
    linarith
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    unfold ck2; rw [e2]
    have := abs_nonneg (Pt^[b] (fun p => ⟪(Eξ C.γ t')^[a] (kc C.γ) p, C.U1 x0 t' p⟫) (X ξ, t))
    linarith

lemma sm_ck1 : Sm (ck1 C x0 t') := (good_kc C.hsm C.himm).1.inner' (good_U1 hκ x0 t').1
lemma sm_ck2 : Sm (ck2 C x0 t') := (good_kc C.hsm C.himm).1.inner' (good_U2 hκ x0 t').1

lemma stepD_ck1 : StepD (dF C t' X (ck1 C x0 t')) t' (1 / R) h (2 * K0) R (2 * Q) :=
  stepD_of H hP hX (sm_ck1 H hP hκ x0 hX0 hX) (by have := H.hK0; positivity)
    (fun a b ξ hξ t ht => by simpa using ck_bound H hP hκ x0 hX0 hX 0 a b ξ hξ ht)

lemma stepD_ck2 : StepD (dF C t' X (ck2 C x0 t')) t' (1 / R) h (2 * K0) R (2 * Q) :=
  stepD_of H hP hX (sm_ck2 H hP hκ x0 hX0 hX) (by have := H.hK0; positivity)
    (fun a b ξ hξ t ht => by simpa using ck_bound H hP hκ x0 hX0 hX 1 a b ξ hξ ht)

lemma stepD_N : StepD (dF C t' X (Nf C.γ t')) t' (1 / R) h 2 R (2 * Q) :=
  stepD_of H hP hX (sm_Nf t' C.hsm C.himm) (by norm_num) fun a b ξ _ t ht => by
    have := H.bounds.2.1 a b (X ξ) t ht
    unfold dF
    refine this.trans ?_
    have := (mN_pos a).le; have := (mN_pos b).le; have := H.hQ.le
    have := pow_nonneg (R_pos H hP hκ x0 hX0 hX).le a
    have : Q ^ b ≤ (2 * Q) ^ b := pow_le_pow_left₀ H.hQ.le (by linarith) b
    gcongr

lemma stepD_varpi : StepD (dF C t' X (C.varpi x0 t')) t' (1 / R) h (c1 ^ 2 * (K0 * K0)) R (2 * Q) :=
  stepD_of H hP hX (sm_varpi hκ x0 t') (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) fun a b ξ hξ t ht => by
    have h1 := H.varpi_bound hκ x0 hX0 hX a b (xi_small H hP hκ x0 hX0 hX hξ) ht
    unfold dF
    refine h1.trans ?_
    have hQb : Q ^ b ≤ (2 * Q) ^ b := pow_le_pow_left₀ H.hQ.le (by linarith [H.hQ]) b
    have hc : 0 ≤ c1 ^ 2 * (K0 * K0) * (mN a * mN b) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_nonneg (mN_pos a).le (mN_pos b).le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQb
      (pow_nonneg (R_pos H hP hκ x0 hX0 hX).le a)) hc

end CurveFlow
end Curve
end Untwisting
