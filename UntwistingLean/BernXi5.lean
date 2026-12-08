import Mathlib
import UntwistingLean.BernXi4
import UntwistingLean.BernFrame5

/-!
# Stage (d), part 11: Lemma 4.4 (the gauge term)

`η̃ = Nζ = ⟨Jk, 𝔈k⟩`; its `(∂_ξ, ∂_t)`-derivatives are Leibniz sums of `⟨J Y, Y'⟩`, so
`|∂_t^b 𝔇^a η̃| ≤ c₁² K₀² R m_{a+1} m_b R^a Q^b` (`eta_bound`); hence, through `𝔇ϖ = η̃`,
`|∂_t^b 𝔇^{a+1} ϖ| ≤ c₁² K₀² m_{a+1} m_b R^{a+1} Q^b` (`varpi_bound_succ`).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset
open Untwisting.Bern

namespace Untwisting
namespace Curve

lemma Eξ_Jf {γ : ℝ × ℝ → E3} (t' : ℝ) (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0) {W : ℝ × ℝ → E3}
    (hW : Good γ W) (q : ℝ × ℝ) : Eξ γ t' (Jf γ W) q = Jf γ (Eξ γ t' W) q := by
  unfold Eξ
  rw [nab_Jf hγ himm hW.1 hW.2]
  unfold Jf; rw [cr_smul_right]

lemma iter_Eξ_Jf {γ : ℝ × ℝ → E3} (t' : ℝ) (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
    {W : ℝ × ℝ → E3} (hW : Good γ W) (a : ℕ) :
    (Eξ γ t')^[a] (Jf γ W) = Jf γ ((Eξ γ t')^[a] W) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext q
    exact Eξ_Jf t' hγ himm (good_iter_Eξ t' hγ himm hW a) q

namespace CurveFlow
variable {C : CurveFlow E3} {t' h K0 P Q : ℝ} (H : XiHyp C t' h K0 P Q)

/-- `η̃ = N ζ`. -/
noncomputable def etaξ (C : CurveFlow E3) (t' : ℝ) (q : ℝ × ℝ) : ℝ := Nf C.γ t' q * C.zeta q

lemma etaξ_eq (C : CurveFlow E3) (t' : ℝ) :
    etaξ C t' = fun q => ⟪Jf C.γ (kc C.γ) q, Eξ C.γ t' (kc C.γ) q⟫ := by
  funext q; unfold etaξ zeta Eξ Jf; rw [real_inner_smul_right]

include H

local notation "I" => Icc (t' - h) (t' + h)
local notation "R" => 2 * c1 ^ 2 * P

lemma XiHyp.eta_bound (a b : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |Pt^[b] ((Dξ C.γ t')^[a] (etaξ C t')) (x, t)|
      ≤ c1 ^ 2 * (K0 * (K0 * R)) * (mN (a + 1) * mN b) * (R ^ a * Q ^ b) := by
  have hsm := C.hsm; have him := C.himm
  have hk := good_kc hsm him
  have hJk := good_Jf hsm him hk
  have hEk := good_Eξ t' hsm him hk
  have hE1 := good_iter_Eξ t' hsm him hJk
  have hE2 := good_iter_Eξ t' hsm him hEk
  obtain ⟨hV, -, -⟩ := H.bounds
  rw [etaξ_eq, iter_Dξ_inner t' hsm him hJk hEk a]
  have hterm : ∀ m ∈ range (a + 1), Sm (fun p => (a.choose m : ℝ)
      * ⟪(Eξ C.γ t')^[m] (Jf C.γ (kc C.γ)) p, (Eξ C.γ t')^[a - m] (Eξ C.γ t' (kc C.γ)) p⟫) :=
    fun m _ => contDiff_const.mul ((hE1 m).1.inner' (hE2 _).1)
  rw [iter_Pt_sum _ hterm]
  dsimp only
  have hstep : ∀ a₁ ∈ range (a + 1), |Pt^[b] (fun p => (a.choose a₁ : ℝ)
      * ⟪(Eξ C.γ t')^[a₁] (Jf C.γ (kc C.γ)) p, (Eξ C.γ t')^[a - a₁] (Eξ C.γ t' (kc C.γ)) p⟫) (x, t)|
      ≤ ∑ b₁ ∈ range (b + 1), (a.choose a₁ : ℝ) * (b.choose b₁ : ℝ)
        * (‖Vt C.γ t' a₁ 0 b₁ (x, t)‖ * ‖Vt C.γ t' (a - a₁ + 1) 0 (b - b₁) (x, t)‖) := by
    intro a₁ _
    rw [iter_Pt_const_mul ((hE1 a₁).1.inner' (hE2 _).1), iter_Pt_inner hsm him (hE1 _) (hE2 _)]
    dsimp only
    rw [abs_mul, Nat.abs_cast]
    refine (abs_sum_le_sum_abs _ _ |> mul_le_mul_of_nonneg_left <| Nat.cast_nonneg _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b₁ _ => ?_
    rw [abs_mul, Nat.abs_cast]
    have hJ : (nabt C.γ)^[b₁] ((Eξ C.γ t')^[a₁] (Jf C.γ (kc C.γ))) (x, t)
        = Jf C.γ ((nabt C.γ)^[b₁] ((Eξ C.γ t')^[a₁] (kc C.γ))) (x, t) := by
      rw [iter_Eξ_Jf t' hsm him hk]
      exact C.iter_nabt_Jf (good_iter_Eξ t' hsm him hk a₁) b₁ (H.win ht)
    have hE : (Eξ C.γ t')^[a - a₁] (Eξ C.γ t' (kc C.γ)) = (Eξ C.γ t')^[a - a₁ + 1] (kc C.γ) := by
      rw [Function.iterate_succ_apply]
    rw [hJ, hE]
    have h1 := abs_real_inner_le_norm (Jf C.γ ((nabt C.γ)^[b₁] ((Eξ C.γ t')^[a₁] (kc C.γ))) (x, t))
      ((nabt C.γ)^[b - b₁] ((Eξ C.γ t')^[a - a₁ + 1] (kc C.γ)) (x, t))
    rw [norm_Jf hsm him (good_iter_nabt hsm him (good_iter_Eξ t' hsm him hk a₁) b₁).2] at h1
    have e : ∀ a' b', Vt C.γ t' a' 0 b' = (nabt C.γ)^[b'] ((Eξ C.γ t')^[a'] (kc C.γ)) :=
      fun _ _ => rfl
    rw [e, e]
    have hc : (0 : ℝ) ≤ (a.choose a₁ : ℝ) * (b.choose b₁ : ℝ) := by positivity
    calc (a.choose a₁ : ℝ) * ((b.choose b₁ : ℝ) * |⟪_, _⟫|)
        = (a.choose a₁ : ℝ) * (b.choose b₁ : ℝ) * |⟪_, _⟫| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hstep).trans ?_)
  refine sum2_le (n := a + 1) (by omega) H.hR H.hQ.le H.hK0
    (by have := H.hK0; have := H.hR; positivity) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun a₁ _ b₁ _ => ?_) (fun a₁ ha₁ b₁ _ => ?_)
  · have := hV a₁ 0 b₁ x t ht; simpa using this
  · have := hV (a - a₁ + 1) 0 (b - b₁) x t ht
    have e1 : a - a₁ + 1 + 0 = a + 1 - a₁ := by omega
    calc ‖Vt C.γ t' (a - a₁ + 1) 0 (b - b₁) (x, t)‖
        ≤ K0 * P ^ 0 * (mN (a - a₁ + 1 + 0) * mN (b - b₁)) * (R ^ (a - a₁ + 1) * Q ^ (b - b₁)) :=
          this
      _ = K0 * R * (mN (a + 1 - a₁) * mN (b - b₁)) * (R ^ (a - a₁) * Q ^ (b - b₁)) := by
          rw [e1, show (2 * c1 ^ 2 * P) ^ (a + 1 - a₁) = (2 * c1 ^ 2 * P) ^ (a - a₁) * (2 * c1 ^ 2 * P)
            by rw [← pow_succ]; congr 1; omega]
          ring

variable (hκ : ∀ x, ∀ t ∈ Icc C.a C.b, kc C.γ (x, t) ≠ 0) (x0 : ℝ)
include hκ

lemma Dξ_iter_varpi (a : ℕ) :
    EqOn ((Dξ C.γ t')^[a + 1] (C.varpi x0 t')) ((Dξ C.γ t')^[a] (etaξ C t')) C.Win := by
  rw [Function.iterate_succ]
  exact C.Dξ_congr_Win t' (fun q hq => Dξ_varpi t' hκ x0 hq) a

/-- **Lemma 4.4**, spatial orders `≥ 1`. -/
lemma XiHyp.varpi_bound_succ (a b : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |Pt^[b] ((Dξ C.γ t')^[a + 1] (C.varpi x0 t')) (x, t)|
      ≤ c1 ^ 2 * (K0 * K0) * (mN (a + 1) * mN b) * (R ^ (a + 1) * Q ^ b) := by
  rw [C.iter_Pt_congr (Dξ_iter_varpi H hκ x0 a) b (H.win ht)]
  refine (H.eta_bound a b x ht).trans (le_of_eq ?_)
  ring

end CurveFlow
end Curve
end Untwisting
