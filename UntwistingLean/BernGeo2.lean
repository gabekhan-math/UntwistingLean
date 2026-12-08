import Mathlib
import UntwistingLean.BernGeo1
import UntwistingLean.BernAbs14

/-!
# The geometric layer, part 2: `RawData` at a point of the window (stage (c), part 18)

`CurveFlow.raw C hq N`: at `q ∈ Win`, the norms `|Z_{ab}|`, `|∇Z_{ab}|`, `|C_{ab}|`, `|R_{ab}|`,
`|D^b L'_a|`, `|∂_t^j ∂_s^i ρ|`, `|∂_t^j ∂_s^i ζ|`, `|ς_m|`, `|θ_l|`, `|∂_s ς_m|`, `|∂_s θ_l|`
satisfy every inequality of `RawData N` (for every `N`; the truncation is not needed here).
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

lemma abs_sum_cmul_le (s : Finset ℕ) (n : ℕ → ℕ) (u v : ℕ → ℝ) :
    |∑ j ∈ s, (n j : ℝ) * (u j * v j)| ≤ ∑ j ∈ s, (n j : ℝ) * (|u j| * |v j|) :=
  (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => by
    rw [abs_mul, abs_mul, Nat.abs_cast]))

namespace CurveFlow
variable (C : CurveFlow E3)

/-- **The raw data of the flow at a point of the window.** -/
noncomputable def raw {q : ℝ × ℝ} (hq : q ∈ C.Win) (N : ℕ) : Bern.RawData N where
  z a b := ‖C.Zf a b q‖
  nz a b := ‖nab C.γ (C.Zf a b) q‖
  c a b := ‖C.Cf a b q‖
  rr a b := ‖C.Rf a b q‖
  Lp a b := ‖(nabt C.γ)^[b] (C.Lpre a) q‖
  rho i j := |Pt^[j] ((Ds C.γ)^[i] C.rho) q|
  zet i j := |Pt^[j] ((Ds C.γ)^[i] C.zeta) q|
  sg m := |sig C.γ m q|
  th l := |C.theta l q|
  dsg m := |Ds C.γ (sig C.γ m) q|
  dth l := |Ds C.γ (C.theta l) q|
  z0 _ _ := norm_nonneg _
  nz0 _ _ := norm_nonneg _
  c0 _ _ := norm_nonneg _
  Lp0 _ _ := norm_nonneg _
  rho0 _ _ := abs_nonneg _
  zet0 _ _ := abs_nonneg _
  sg0' _ := abs_nonneg _
  th0 _ := abs_nonneg _
  dsg0' _ := abs_nonneg _
  dth0 _ := abs_nonneg _
  hρ i j _ := by
    rw [C.rho_ij]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i₁ _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j₁ _ => ?_))
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  hζ i j _ := by
    rw [C.zeta_ij i j hq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i₁ _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j₁ _ => ?_))
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
      (by positivity)
    rw [norm_Jf C.hsm C.himm (C.good_Zf _ _).2]
  hsg0 := by
    show |sig C.γ 0 q| = 1
    rw [sig_zero q (nu_ne C.hsm C.himm q), abs_one]
  hsg m _ := by
    show |sig C.γ (m + 1) q| ≤ _
    rw [C.sig_succ m hq, abs_neg]
    exact abs_sum_cmul_le _ _ _ _
  hth l _ := by
    show |C.theta l q| ≤ _
    rw [C.theta_eq]
    exact abs_sum_cmul_le _ _ _ _
  hdsg0 := by
    show |Ds C.γ (sig C.γ 0) q| = 0
    have e : sig C.γ 0 = fun _ => (1 : ℝ) := funext fun p => sig_zero p (nu_ne C.hsm C.himm p)
    rw [e]
    unfold Ds; rw [dv_const, smul_zero, abs_zero]
  hdsg m _ := by
    show |Ds C.γ (sig C.γ (m + 1)) q| ≤ _
    rw [C.Ds_sig_succ m hq, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_)))
      (Nat.cast_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_sum_cmul_le _ _ _ _) (abs_nonneg _)
    · rw [abs_mul]; rfl
  hdth l _ := by
    show |Ds C.γ (C.theta l) q| ≤ _
    rw [C.Ds_theta]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_))
      (Nat.cast_nonneg _)
    · rw [abs_mul]; rfl
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sum_cmul_le _ _ _ _) (abs_nonneg _)
  hc a b _ := C.norm_Cf_le a b q
  hnz a b _ := by
    show ‖C.Zf (a + 1) b q‖ ≤ ‖nab C.γ (C.Zf a b) q‖ + ‖C.Cf a b q‖
    rw [show C.Zf (a + 1) b q = nab C.γ (C.Zf a b) q - C.Cf a b q by
      rw [C.nab_Zf a b hq, add_sub_cancel_right]]
    exact norm_sub_le _ _
  hLp a b _ := C.norm_DLpre_le a b hq
  htrade a b _ := by
    show ‖C.Zf a (b + 1) q‖ ≤ ‖C.Zf (a + 2) b q‖ + ‖(nabt C.γ)^[b] (C.Lpre a) q‖
    rw [C.trade a b hq]
    exact norm_add_le _ _
  hrr a b _ := by
    show ‖C.Rf a b q‖ ≤ _
    rw [C.R_eq a b hq]
    have h1 := norm_sub_le ((nabt C.γ)^[b] (C.Lpre a) q - C.Cf (a + 1) b q) (nab C.γ (C.Cf a b) q)
    have h2 := norm_sub_le ((nabt C.γ)^[b] (C.Lpre a) q) (C.Cf (a + 1) b q)
    have h3 := C.norm_nabC_le a b hq
    linarith

end CurveFlow
end Curve
end Untwisting
