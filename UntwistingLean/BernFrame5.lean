import Mathlib
import UntwistingLean.BernFrame4

/-!
# Stage (d), part 8: `[D, 𝔈] = Nζ J` and `∂_ξ ϖ = N ζ` (the note's (4.2))
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve
namespace CurveFlow
variable {C : CurveFlow E3} (t' : ℝ)

lemma Eξ_eq_w0 (W : ℝ × ℝ → E3) : Eξ C.γ t' W = fun p => w0 C.γ t' p • C.Eop W p := by
  funext p; unfold Eξ Eop Nf; rw [smul_smul, mul_comm]

/-- `[D, 𝔈] W = N ζ J W` on the window. -/
lemma nabt_Eξ {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nabt C.γ (Eξ C.γ t' W) q
      = Eξ C.γ t' (nabt C.γ W) q + (Nf C.γ t' q * C.zeta q) • Jf C.γ W q := by
  have hsm := C.hsm; have him := C.himm
  rw [Eξ_eq_w0, nabt_smul (sm_w0 t' hsm him) (C.good_Eop hW), C.nabt_E hW hq, Eξ_eq_w0]
  dsimp only
  rw [Pt_w0 t' hsm him, zero_smul, zero_add, smul_add, smul_smul]
  unfold eta Nf
  ring_nf

lemma Dξ_sub {f g : ℝ × ℝ → ℝ} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    Dξ C.γ t' (fun p => f p - g p) q = Dξ C.γ t' f q - Dξ C.γ t' g q := by
  rw [Dξ.eq_1, Dξ.eq_1, Dξ.eq_1, dv_sub hf hg]; ring

variable (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 : ℝ)
include hκ

/-- **`∂_ξ ϖ = N ζ`** on the window. -/
lemma Dξ_varpi {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Dξ C.γ t' (C.varpi x0 t') q = Nf C.γ t' q * C.zeta q := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hEk := good_Eξ t' hsm him hk
  have hDk := good_nabt hsm him hk
  have hU1 := good_U1 hκ x0 t'; have hU2 := good_U2 hκ x0 t'
  have hv := sm_varpi hκ x0 t'
  have hqI := C.Win_Icc hq
  set P1 := fun p => ⟪kc C.γ p, C.U1 x0 t' p⟫
  set P2 := fun p => ⟪kc C.γ p, C.U2 x0 t' p⟫
  have hP1 : Sm P1 := hk.1.inner' hU1.1
  have hP2 : Sm P2 := hk.1.inner' hU2.1
  -- the commutation `∂_ξ ∂_t = ∂_t ∂_ξ` on each component
  have key : ∀ (Uj Uo : ℝ × ℝ → E3) (sgn : ℝ), Good C.γ Uj → Good C.γ Uo →
      (∀ {W : ℝ × ℝ → E3}, Good C.γ W → ∀ {p : ℝ × ℝ}, p ∈ C.Win →
        Pt (fun p => ⟪W p, Uj p⟫) p = ⟪nabt C.γ W p, Uj p⟫ + sgn * (C.varpi x0 t' p * ⟪W p, Uo p⟫))
      → (∀ {W : ℝ × ℝ → E3}, Good C.γ W → ∀ {p : ℝ × ℝ}, p.2 ∈ Icc C.a C.b →
        Dξ C.γ t' (fun p => ⟪W p, Uj p⟫) p = ⟪Eξ C.γ t' W p, Uj p⟫)
      → (∀ {W : ℝ × ℝ → E3}, Good C.γ W → ∀ {p : ℝ × ℝ}, p.2 ∈ Icc C.a C.b →
        Dξ C.γ t' (fun p => ⟪W p, Uo p⟫) p = ⟪Eξ C.γ t' W p, Uo p⟫) →
      sgn * (Dξ C.γ t' (C.varpi x0 t') q * ⟪kc C.γ q, Uo q⟫)
        = (Nf C.γ t' q * C.zeta q) * ⟪Jf C.γ (kc C.γ) q, Uj q⟫ := by
    intro Uj Uo sgn hUj hUo hPt hDξ hDξo
    have hS : Sm (fun p => ⟪kc C.γ p, Uj p⟫) := hk.1.inner' hUj.1
    have hPo : Sm (fun p => ⟪kc C.γ p, Uo p⟫) := hk.1.inner' hUo.1
    have h1 := Dξ_Pt t' hsm him hS q
    have hA : EqOn (Pt (fun p => ⟪kc C.γ p, Uj p⟫))
        (fun p => ⟪nabt C.γ (kc C.γ) p, Uj p⟫ + sgn * (C.varpi x0 t' p * ⟪kc C.γ p, Uo p⟫)) C.Win :=
      fun p hp => hPt hk hp
    have hB : EqOn (Dξ C.γ t' (fun p => ⟪kc C.γ p, Uj p⟫)) (fun p => ⟪Eξ C.γ t' (kc C.γ) p, Uj p⟫)
        C.Win := fun p hp => hDξ hk (C.Win_Icc hp)
    have hA' := C.Dξ_congr_Win t' hA 1 hq
    simp only [Function.iterate_one] at hA'
    rw [hA', C.Pt_congr_Win hB hq, hPt hEk hq] at h1
    have hS1 : Sm (fun p => ⟪nabt C.γ (kc C.γ) p, Uj p⟫) := hDk.1.inner' hUj.1
    have hS2 : Sm (fun p => sgn * (C.varpi x0 t' p * ⟪kc C.γ p, Uo p⟫)) :=
      contDiff_const.mul (hv.mul hPo)
    have hadd : Dξ C.γ t' (fun p => ⟪nabt C.γ (kc C.γ) p, Uj p⟫
        + sgn * (C.varpi x0 t' p * ⟪kc C.γ p, Uo p⟫)) q
        = Dξ C.γ t' (fun p => ⟪nabt C.γ (kc C.γ) p, Uj p⟫) q
          + Dξ C.γ t' (fun p => sgn * (C.varpi x0 t' p * ⟪kc C.γ p, Uo p⟫)) q := by
      rw [Dξ.eq_1, Dξ.eq_1, Dξ.eq_1, dv_add hS1 hS2]; ring
    rw [hadd, Dξ_const_mul t' hsm him (hv.mul hPo), Dξ_mul t' hsm him hv hPo, hDξ hDk hqI,
      hDξo hk hqI, nabt_Eξ t' hk hq, inner_add_left, real_inner_smul_left] at h1
    linarith
  have hJ1 := cJ1 hκ x0 t' q (kc C.γ q)
  have hJ2 := cJ2 hκ x0 t' q (kc C.γ q)
  have e1 := key (C.U1 x0 t') (C.U2 x0 t') (-1) hU1 hU2
    (fun hW p hp => by rw [Pt_c1 hκ x0 t' hW hp]; ring)
    (fun hW p hp => Dξ_c1 hκ x0 t' hW hp) (fun hW p hp => Dξ_c2 hκ x0 t' hW hp)
  have e2 := key (C.U2 x0 t') (C.U1 x0 t') 1 hU2 hU1
    (fun hW p hp => by rw [Pt_c2 hκ x0 t' hW hp]; ring)
    (fun hW p hp => Dξ_c2 hκ x0 t' hW hp) (fun hW p hp => Dξ_c1 hκ x0 t' hW hp)
  have hJk : Jf C.γ (kc C.γ) q = cr (Tg C.γ q) (kc C.γ q) := rfl
  rw [hJk, hJ1] at e1
  rw [hJk, hJ2] at e2
  have hn := normsq_U hκ x0 t' hqI ((good_kc hsm him).2 q)
  have hpos : 0 < ⟪kc C.γ q, kc C.γ q⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (hκ q.1 q.2 hqI)) 2
  set d := Dξ C.γ t' (C.varpi x0 t') q - Nf C.γ t' q * C.zeta q
  have h1 : d * ⟪kc C.γ q, C.U2 x0 t' q⟫ = 0 := by simp only [d]; linarith
  have h2 : d * ⟪kc C.γ q, C.U1 x0 t' q⟫ = 0 := by simp only [d]; linarith
  have h3 : d * ⟪kc C.γ q, kc C.γ q⟫ = 0 := by
    rw [hn]
    have : d * (⟪kc C.γ q, C.U1 x0 t' q⟫ ^ 2 + ⟪kc C.γ q, C.U2 x0 t' q⟫ ^ 2)
        = (d * ⟪kc C.γ q, C.U1 x0 t' q⟫) * ⟪kc C.γ q, C.U1 x0 t' q⟫
          + (d * ⟪kc C.γ q, C.U2 x0 t' q⟫) * ⟪kc C.γ q, C.U2 x0 t' q⟫ := by ring
    rw [this, h1, h2]; ring
  have hd : d = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h hpos.ne'
  simp only [d] at hd
  linarith

end CurveFlow
end Curve
end Untwisting
