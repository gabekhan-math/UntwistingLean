import Mathlib
import UntwistingLean.BernAbs13

/-!
# Layer B, part 7: the evolution bound from raw data (stage (c), part 16)

`RawData.evol_bound`: with `p = 1/16`, `r = 1/4096`, `s = √τ`, if `τΦ (1 + K_H + K_C + c₂⁴) ≤ 1`
then the evolution expression of `Φ_N` (the box sum in `layerA`) is at most `C_* Φ²`, with
`C_* = 4 + 4c₂⁴ + K_H/4096`. This is Layer A fed with the Layer B bounds (`CC_le`, `HH_le`,
`good_le`, `R_le`, `trade_le`, `Lc_le`), and the absorption bounds `Sg_le`, `Dg_le` (which need
`c₁ ≤ 7`, from `π < 3.15`).
-/

open Finset Real

namespace Untwisting
namespace Bern

lemma c1_le_seven : c1 ≤ 7 := by
  unfold c1; have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith

namespace RawData
variable {N K : ℕ} (D : RawData N)

theorem evol_bound (hK : N + 3 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (hΦ : 0 < nsq K (xt N (1 / 16) (1 / 4096) (√τ) D.z))
    (hsmall : τ * nsq K (xt N (1 / 16) (1 / 4096) (√τ) D.z) * (1 + KHc + KCc + c2 ^ 4) ≤ 1) :
    bsum K (fun a b => if a + 2 * b ≤ N then
        ((a : ℝ) + 2 * b) / τ * xt N (1 / 16) (1 / 4096) (√τ) D.z a b ^ 2
        + 2 * (xt N (1 / 16) (1 / 4096) (√τ) D.z a b * D.Rn (1 / 16) (1 / 4096) (√τ) a b)
        - 2 * D.NZ (1 / 16) (1 / 4096) (√τ) a b else 0)
      ≤ (4 + 4 * c2 ^ 4 + KHc / 4096) * nsq K (xt N (1 / 16) (1 / 4096) (√τ) D.z) ^ 2 := by
  set p : ℝ := 1 / 16 with hpdef
  set r : ℝ := 1 / 4096 with hrdef
  set s := √τ
  have hp : 0 < p := by norm_num [hpdef]
  have hr : 0 < r := by norm_num [hrdef]
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hsτ : s ^ 2 = τ := Real.sq_sqrt hτ.le
  set Φ := nsq K (xt N p r s D.z)
  obtain ⟨hA1, hA2, hA3, hA4, hKC, hT1, hT7, hKH⟩ := A_nonneg
  have hc1 := c1_pos
  have hc17 := c1_le_seven
  have hc2 : c2 = c1 ^ 2 := rfl
  have htΦ0 : 0 ≤ τ * Φ := by positivity
  have htΦ : τ * Φ ≤ 1 := by
    have h1 : 1 ≤ 1 + KHc + KCc + c2 ^ 4 := by have := pow_nonneg c2_pos.le 4; linarith
    nlinarith
  have hsq : (τ * Φ) ^ 2 ≤ 1 := pow_le_one₀ htΦ0 htΦ
  have hc6 : c1 ^ 6 ≤ 117649 := by
    have := pow_le_pow_left₀ hc1.le hc17 6; norm_num at this; linarith
  have hQ1 : r ^ 2 * (τ * Φ) ^ 2 ≤ 1 := by
    calc r ^ 2 * (τ * Φ) ^ 2 ≤ r ^ 2 * 1 := by gcongr
      _ ≤ 1 := by norm_num [hrdef]
  have hsm : 32 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * Φ) ^ 2 ≤ 1 / 2 := by
    rw [hc2]
    calc 32 * c1 ^ 2 * (c1 ^ 2) ^ 2 * r ^ 2 * (τ * Φ) ^ 2 = 32 * r ^ 2 * c1 ^ 6 * (τ * Φ) ^ 2 := by
          ring
      _ ≤ 32 * r ^ 2 * 117649 * 1 := by gcongr
      _ ≤ 1 / 2 := by norm_num [hrdef]
  have hSg := D.Sg_le hp.le hr.le hs.le (K := K) (by omega) hsτ hsm
  have hS1 : D.Sg (p := p) (r := r) (s := s) K ≤ 1 := by
    refine hSg.trans ?_
    rw [hc2]
    calc 64 * c1 ^ 2 * (c1 ^ 2) ^ 2 * r ^ 2 * (τ * Φ) ^ 2 = 64 * r ^ 2 * c1 ^ 6 * (τ * Φ) ^ 2 := by
          ring
      _ ≤ 64 * r ^ 2 * 117649 * 1 := by gcongr
      _ ≤ 1 := by norm_num [hrdef]
  have hS : D.Sg (p := p) (r := r) (s := s) K ≤ A1 * (r ^ 2 * (τ * Φ) ^ 2) := by
    refine hSg.trans (le_of_eq ?_); unfold A1; ring
  have hth : nsq1 K (thh N p r s D.th) ≤ A2 * Φ ^ 2 := by
    refine (D.nsq1_thh_le hp.le hr.le hs.le (K := K) (by omega)).trans ?_
    unfold A2
    have := mul_le_mul_of_nonneg_right (show 1 + D.Sg (p := p) (r := r) (s := s) K ≤ 2 by linarith)
      (show 0 ≤ c2 ^ 2 * Φ ^ 2 by positivity)
    have := mul_le_mul_of_nonneg_left this (sq_nonneg c1)
    linarith
  have hDg := D.Dg_le hp.le hr.le hs.le (K := K) (by omega) hsτ hsm hS1
  have hD : D.Dg (p := p) (r := r) (s := s) K ≤ A3 * (r ^ 2 * (τ * Φ) ^ 2) := by
    refine hDg.trans (le_of_eq ?_); unfold A3; ring
  have hdth : nsq1 K (dthh N p r s D.dth) ≤ A4 * Φ ^ 2 := by
    refine (D.nsq1_dthh_le hp.le hr.le hs.le (K := K) (by omega) hS1).trans ?_
    unfold A4
    have h1 := mul_le_mul_of_nonneg_right hD (show 0 ≤ c2 ^ 2 * Φ ^ 2 by positivity)
    have h2 : A3 * (r ^ 2 * (τ * Φ) ^ 2) * (c2 ^ 2 * Φ ^ 2) ≤ A3 * (c2 ^ 2 * Φ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hQ1 hA3
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ c2 ^ 2 * Φ ^ 2 by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 32 * c1 ^ 2 by positivity)
    rw [hc2] at h3 ⊢
    nlinarith
  have hC := D.CC_le hp.le hr.le hs.le hsτ hK hS hth
  have hH := D.HH_le hp.le hr.le hs.le hsτ hK hS hS1 hth hD hdth hQ1
  have eQ : r ^ 2 * (τ * Φ) ^ 2 = ((1 / 4096) * τ * Φ) ^ 2 := by rw [hrdef]; ring
  rw [eQ] at hC hH
  refine layerA (x := xt N p r s D.z) (xp := D.xp p r s) (rhoh := rh N p r s D.rho)
    (zeh := ze N p r s D.zet) (Ch := D.Ch p r s) (H := D.Hn p r s) (Lc := D.Lc p r s)
    (Rn := D.Rn p r s) (NZ := D.NZ p r s) hK hτ hKH hKC
    (xt_nonneg hp.le hr.le hs.le D.z0) (fun a b h => D.xt_zero h) (fun a b => rfl)
    (fun a b => ?_) hΦ (D.nsq_rh_le hp.le hr.le hs.le K) (D.nsq_ze_le hp.le hr.le hs.le K)
    (fun a b => D.Lc_le hp.le hr.le hs.le a b)
    (fun a b hab => D.good_le hp hr.le hs hsτ hab)
    (fun a b hab => D.R_le hp hr.le hs hsτ hab)
    (fun a b hab hb => D.trade_le hp hr.le hs hsτ hab hb) hH hC hsmall
  unfold Lc
  split_ifs
  · exact mul_nonneg (Wt_nonneg hp.le hr.le hs.le _ _) (D.Lp0 _ _)
  · exact le_rfl

end RawData

end Bern
end Untwisting
