import Mathlib
import UntwistingLean.BernCore2

/-!
# Stage (e), part 6: Theorem 7.1 gives the hypotheses of the `ξ`-induction

`xiHyp_of_bernstein`: if Theorem 7.1 applies on `[a₀, a₀ + T]` with `a₀ = t' - T/2`, then on
`[t' - T/4, t' + T/4]` (where `t - a₀ ∈ [T/4, 3T/4]`) `|Z_{jb}| ≤ 2√M m_j m_b (32/√T)^j (16384/T)^b`;
with `T M c₁⁴ ≤ 1/2` this is `XiHyp C t' (T/4) (2√M) (32/√T) (16384/T)`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset
open Untwisting.Bern

namespace Untwisting
namespace Curve
namespace CurveFlow

variable {C : CurveFlow E3} {M T t' : ℝ}

lemma Wt_lower (j b : ℕ) {τ : ℝ} (hT : 0 < T) (hτ : T / 4 ≤ τ) :
    1 ≤ Wt (1 / 16) (1 / 4096) (√τ) j b * (mN j * mN b * ((32 / √T) ^ j * (16384 / T) ^ b)) := by
  have hτ0 : 0 < τ := by linarith
  have hsT := Real.sqrt_pos.2 hT
  have hsτ := Real.sqrt_pos.2 hτ0
  have hmj := mN_pos j; have hmb := mN_pos b
  have e : Wt (1 / 16) (1 / 4096) (√τ) j b * (mN j * mN b * ((32 / √T) ^ j * (16384 / T) ^ b))
      = (2 * √τ / √T) ^ j * (4 * τ / T) ^ b := by
    rw [show 2 * √τ / √T = (1 / 16) * 32 * √τ * (√T)⁻¹ by ring,
      show 4 * τ / T = (1 / 4096) * 16384 * τ * T⁻¹ by ring, mul_pow, mul_pow, mul_pow,
      mul_pow, mul_pow, mul_pow]
    unfold Wt
    rw [pow_add, pow_mul, Real.sq_sqrt hτ0.le]
    simp only [div_pow, inv_pow]
    field_simp
  rw [e]
  have h1 : 1 ≤ 2 * √τ / √T := by
    rw [le_div_iff₀ hsT, one_mul]
    have : √T ≤ 2 * √τ := by
      have : √T = 2 * √(T / 4) := by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
      rw [this]; gcongr
    exact this
  have h2 : 1 ≤ 4 * τ / T := by rw [le_div_iff₀ hT]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)

lemma xiHyp_of_bernstein (hM : 0 < M) (hT : 0 < T) (ha : C.a = t' - T / 2) (hTb : C.a + T < C.b)
    (hTC : 8 * Cstar * M * T ≤ 1) (hTK : 4 * Kth * M * T ≤ 1)
    (hk : ∀ x, ‖kc C.γ (x, C.a)‖ ^ 2 ≤ M) (hsm : T * M * c1 ^ 4 ≤ 1 / 2) :
    XiHyp C t' (T / 4) (2 * √M) (32 / √T) (16384 / T) where
  hh := by linarith
  hK0 := by positivity
  hP := by positivity
  hQ := by positivity
  hW := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  hZ := by
    intro j b x t ht
    set τ := t - C.a
    have hτ1 : T / 4 ≤ τ := by simp only [τ]; linarith [ht.1]
    have hτ2 : τ ≤ T := by simp only [τ]; linarith [ht.2]
    have hB := C.bernstein hM hT hTb hTC hTK hk j b x (t := τ) ⟨by linarith, hτ2⟩
    rw [show C.a + τ = t by simp only [τ]; ring] at hB
    have hL := Wt_lower j b hT hτ1
    have hWpos : 0 < Wt (1 / 16) (1 / 4096) (√τ) j b :=
      Wt_pos (by norm_num) (by norm_num) (Real.sqrt_pos.2 (by linarith)) j b
    set W := Wt (1 / 16) (1 / 4096) (√τ) j b
    set B := mN j * mN b * ((32 / √T) ^ j * (16384 / T) ^ b)
    have hB0 : 0 ≤ B := by have := (mN_pos j).le; have := (mN_pos b).le; positivity
    have hZ0 := norm_nonneg (C.Zf j b (x, t))
    have hsM := Real.sqrt_nonneg M
    calc ‖C.Zf j b (x, t)‖ ≤ ‖C.Zf j b (x, t)‖ * (W * B) := le_mul_of_one_le_right hZ0 hL
      _ = (W * ‖C.Zf j b (x, t)‖) * B := by ring
      _ ≤ (2 * √M) * B := mul_le_mul_of_nonneg_right hB hB0
      _ = _ := by simp only [B]; ring
  s1 := by
    have hc := four_le_c1
    have hsq : (2 * √M) ^ 2 = 4 * M := by rw [mul_pow, Real.sq_sqrt hM.le]; norm_num
    rw [hsq]
    have : c1 ^ 3 ≤ c1 ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ c1) 3]
    have hTM : 0 ≤ T * M := by positivity
    nlinarith
  s2 := by
    have hsq : (2 * √M) ^ 2 = 4 * M := by rw [mul_pow, Real.sq_sqrt hM.le]; norm_num
    rw [hsq, le_div_iff₀ hT]
    nlinarith

end CurveFlow
end Curve
end Untwisting
