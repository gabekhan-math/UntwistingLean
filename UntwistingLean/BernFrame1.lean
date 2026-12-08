import Mathlib
import UntwistingLean.BernXi2
import UntwistingLean.AnaPrim

/-!
# Stage (d), part 4: an explicit parallel frame (no ODE)

On the window the curvature is positive. To keep every field smooth on `ℝ²`, normalise by
`κ̃ = √(|k|² + h(t))`, with `h` smooth, zero on `[a, b]` and positive outside; on the window
`κ̃ = κ`. Then `N_F = k/κ̃`, `B_F = T × N_F`, `τ̃ = ζ/κ̃²`, `φ = ⟨D N_F, B_F⟩`, and
`θ(x,t) = ∫_{t'}^t φ(x₀, ·) + ∫_{x₀}^x ν τ̃`, `U₁ = cos θ N_F - sin θ B_F`, `U₂ = sin θ N_F + cos θ B_F`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve
namespace CurveFlow
variable (C : CurveFlow E3)

/-- Smooth, zero on `[a, b]`, positive outside. -/
noncomputable def hcut (t : ℝ) : ℝ := expNegInvGlue (t - C.b) + expNegInvGlue (C.a - t)

noncomputable def kap2 (q : ℝ × ℝ) : ℝ := ⟪kc C.γ q, kc C.γ q⟫ + C.hcut q.2
noncomputable def kapt (q : ℝ × ℝ) : ℝ := √(C.kap2 q)
noncomputable def NF (q : ℝ × ℝ) : E3 := (C.kapt q)⁻¹ • kc C.γ q
noncomputable def BF (q : ℝ × ℝ) : E3 := Jf C.γ C.NF q
noncomputable def tauF (q : ℝ × ℝ) : ℝ := C.zeta q / C.kap2 q
noncomputable def phiF (q : ℝ × ℝ) : ℝ := ⟪nabt C.γ C.NF q, C.BF q⟫
noncomputable def thetaF (x0 t' : ℝ) (q : ℝ × ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..(q.2 - t'), C.phiF (x0, t' + u))
    + ∫ u in (0 : ℝ)..(q.1 - x0), nu C.γ (x0 + u, q.2) * C.tauF (x0 + u, q.2)
noncomputable def U1 (x0 t' : ℝ) (q : ℝ × ℝ) : E3 :=
  Real.cos (C.thetaF x0 t' q) • C.NF q - Real.sin (C.thetaF x0 t' q) • C.BF q
noncomputable def U2 (x0 t' : ℝ) (q : ℝ × ℝ) : E3 :=
  Real.sin (C.thetaF x0 t' q) • C.NF q + Real.cos (C.thetaF x0 t' q) • C.BF q
/-- The gauge term `ϖ = θ_t - φ`. -/
noncomputable def varpi (x0 t' : ℝ) (q : ℝ × ℝ) : ℝ := Pt (C.thetaF x0 t') q - C.phiF q

variable {C} (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0)
include hκ

lemma hcut_nonneg (t : ℝ) : 0 ≤ C.hcut t :=
  add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma hcut_eq_zero {t : ℝ} (ht : t ∈ Icc C.a C.b) : C.hcut t = 0 := by
  unfold hcut
  rw [expNegInvGlue.zero_of_nonpos (by linarith [ht.2]),
    expNegInvGlue.zero_of_nonpos (by linarith [ht.1]), add_zero]

lemma kap2_pos (q : ℝ × ℝ) : 0 < C.kap2 q := by
  obtain ⟨x, t⟩ := q
  unfold kap2
  by_cases ht : t ∈ Icc C.a C.b
  · rw [hcut_eq_zero hκ ht, add_zero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (hκ x t ht)) 2
  · have h0 := real_inner_self_nonneg (x := kc C.γ (x, t))
    have : 0 < C.hcut t := by
      unfold hcut
      rcases not_and_or.1 ht with h | h
      · have := expNegInvGlue.pos_of_pos (show 0 < C.a - t by push Not at h; linarith)
        have := expNegInvGlue.nonneg (t - C.b); linarith
      · have := expNegInvGlue.pos_of_pos (show 0 < t - C.b by push Not at h; linarith)
        have := expNegInvGlue.nonneg (C.a - t); linarith
    simp only; linarith

lemma sm_hcut : Sm (fun q : ℝ × ℝ => C.hcut q.2) := by
  unfold hcut
  exact ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_snd.sub contDiff_const)).add
    ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_snd))

lemma sm_kap2 : Sm C.kap2 :=
  ((sm_kc C.hsm C.himm).inner' (sm_kc C.hsm C.himm)).add (sm_hcut hκ)

lemma sm_kapt : Sm C.kapt := (sm_kap2 hκ).sqrt fun q => (kap2_pos hκ q).ne'

lemma kapt_pos (q : ℝ × ℝ) : 0 < C.kapt q := Real.sqrt_pos.2 (kap2_pos hκ q)

lemma sm_NF : Sm C.NF :=
  ((sm_kapt hκ).inv' fun q => (kapt_pos hκ q).ne').smul (sm_kc C.hsm C.himm)

lemma good_NF : Good C.γ C.NF := by
  have h := good_smul (c := fun q => (C.kapt q)⁻¹)
    ((sm_kapt hκ).inv' fun q => (kapt_pos hκ q).ne') (good_kc C.hsm C.himm)
  exact h

lemma good_BF : Good C.γ C.BF := good_Jf C.hsm C.himm (good_NF hκ)

lemma sm_tauF : Sm C.tauF := C.sm_zeta.div (sm_kap2 hκ) fun q => (kap2_pos hκ q).ne'

lemma sm_phiF : Sm C.phiF :=
  (sm_nabt C.hsm C.himm (good_NF hκ).1).inner' (good_BF hκ).1

lemma sm_thetaF (x0 t' : ℝ) : Sm (C.thetaF x0 t') := by
  have h1 := Ana.sm_prim (g := fun r : ℝ × ℝ => C.phiF (x0, t' + r.1))
    ((sm_phiF hκ).comp (contDiff_const.prodMk (contDiff_const.add contDiff_fst)))
  have h2 := Ana.sm_prim (g := fun r : ℝ × ℝ => nu C.γ (x0 + r.1, r.2) * C.tauF (x0 + r.1, r.2))
    (((sm_nu C.hsm C.himm).mul (sm_tauF hκ)).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  have e : C.thetaF x0 t' = fun q => (fun r : ℝ × ℝ => ∫ u in (0 : ℝ)..r.1,
      (fun r : ℝ × ℝ => C.phiF (x0, t' + r.1)) (u, r.2)) (q.2 - t', q.2)
      + (fun r : ℝ × ℝ => ∫ u in (0 : ℝ)..r.1, (fun r : ℝ × ℝ => nu C.γ (x0 + r.1, r.2)
        * C.tauF (x0 + r.1, r.2)) (u, r.2)) (q.1 - x0, q.2) := by
    funext q; rfl
  rw [e]
  exact (h1.comp ((contDiff_snd.sub contDiff_const).prodMk contDiff_snd)).add
    (h2.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))

lemma good_U1 (x0 t' : ℝ) : Good C.γ (C.U1 x0 t') := by
  have hc := (Real.contDiff_cos (n := ∞)).comp (sm_thetaF hκ x0 t')
  have hs := (Real.contDiff_sin (n := ∞)).comp (sm_thetaF hκ x0 t')
  exact good_sub (good_smul hc (good_NF hκ)) (good_smul hs (good_BF hκ))

lemma good_U2 (x0 t' : ℝ) : Good C.γ (C.U2 x0 t') := by
  have hc := (Real.contDiff_cos (n := ∞)).comp (sm_thetaF hκ x0 t')
  have hs := (Real.contDiff_sin (n := ∞)).comp (sm_thetaF hκ x0 t')
  exact good_add (good_smul hs (good_NF hκ)) (good_smul hc (good_BF hκ))

lemma sm_varpi (x0 t' : ℝ) : Sm (C.varpi x0 t') :=
  ((sm_thetaF hκ x0 t').dv _).sub (sm_phiF hκ)

end CurveFlow
end Curve
end Untwisting
