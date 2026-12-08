import UntwistingLean.FlowRecord

/-!
# The final numerics of Step 3

The deep, deficit and leftover constants of `record_g` are bounded independently of the record,
by crude bounds: each term of the level sums is at most `K (n+1) 2^{-n}`, and
`∑ (n+1) 2^{-n} = 4` (`tsum_le_four`).
-/

open Set Filter Topology Real MeasureTheory

namespace Untwisting

lemma tsum_succ_half : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2) ^ n) 4 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2) ^ n) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
    convert this using 1; norm_num
  have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  convert h1.add h2 using 1
  · funext n; ring
  · norm_num

/-- A sum dominated by `K (n + 1) 2^{-n}` is at most `4K`. -/
lemma tsum_le_four {f : ℕ → ENNReal} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, f n ≤ ENNReal.ofReal (K * (((n : ℝ) + 1) * (1 / 2) ^ n))) :
    ∑' n, f n ≤ ENNReal.ofReal (4 * K) := by
  have hs : HasSum (fun n : ℕ => K * (((n : ℝ) + 1) * (1 / 2) ^ n)) (K * 4) :=
    tsum_succ_half.mul_left K
  calc ∑' n, f n ≤ ∑' n : ℕ, ENNReal.ofReal (K * (((n : ℝ) + 1) * (1 / 2) ^ n)) :=
        ENNReal.tsum_le_tsum h
    _ = ENNReal.ofReal (∑' n : ℕ, K * (((n : ℝ) + 1) * (1 / 2) ^ n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable).symm
    _ = ENNReal.ofReal (4 * K) := by rw [hs.tsum_eq, mul_comm]

/-- Crude: `log Γ ≤ Γ`. -/
lemma log_le_self' {Γ : ℝ} (hΓ : 0 < Γ) : log Γ ≤ Γ :=
  (Real.log_le_sub_one_of_pos hΓ).trans (by linarith)

lemma rpow_neg_nat {Γ : ℝ} (hΓ : 0 < Γ) (k : ℕ) : Γ ^ (-(k : ℝ)) = (Γ ^ k)⁻¹ := by
  rw [Real.rpow_neg hΓ.le, Real.rpow_natCast]

lemma pw_split {a : ℝ} (ha : 0 < a) (m k : ℕ) : a ^ (m + k) = a ^ m * a ^ k := pow_add a m k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The explicit window bound is tiny**: `explT ≤ Γ^{-582}` at `P = 43`, `C = 179`,
`θ = Γ^{-2000}`, for time radii `T ∈ [1/(300 log Γ), 1]`. -/
lemma explT_le {Γ T : ℝ} (hΓ : 1e27 ≤ Γ) (hT1 : T ≤ 1) (hT0 : 1 / (300 * log Γ) ≤ T) :
    explT Γ 43 179 (Γ ^ (-(2000 : ℝ))) T ≤ (Γ ^ 582)⁻¹ := by
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hlog : 0 < log Γ := Real.log_pos (by linarith)
  have hlogΓ : log Γ ≤ Γ := log_le_self' hΓ0
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT0
  have hTlow : (Γ ^ 2)⁻¹ ≤ T := by
    refine le_trans ?_ hT0
    rw [inv_le_comm₀ (by positivity) (by positivity), one_div, inv_inv]
    nlinarith
  -- `Γ^{-3} · 9216 ≤ T` and `Γ^{-3} · 4608 ≤ T`
  have hT3 : (Γ ^ 3)⁻¹ * 9216 ≤ T := by
    refine le_trans ?_ hTlow
    rw [show (Γ ^ 3)⁻¹ = (Γ ^ 2)⁻¹ * Γ⁻¹ by rw [pow_succ, mul_inv]]
    have : Γ⁻¹ * 9216 ≤ 1 := by rw [inv_mul_le_iff₀ hΓ0]; linarith
    have := inv_pos.2 (pow_pos hΓ0 2)
    nlinarith
  set c := (Γ ^ 179)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΓ1)
  have hC : Γ ^ (-(179 : ℝ)) = c := by
    have := rpow_neg_nat hΓ0 179; push_cast at this; rw [this]
  have hθ : Γ ^ (-(2000 : ℝ)) = (Γ ^ 2000)⁻¹ := by
    have := rpow_neg_nat hΓ0 2000; push_cast at this; exact this
  have hP : Γ ^ (43 : ℝ) = Γ ^ 43 := by
    rw [show (43 : ℝ) = ((43 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold explT
  rw [hC, hθ, hP]
  -- the radii
  set Ru := c / (4 * (2304 / T)) with hRu
  have hRu_eq : Ru = c * T / 9216 := by rw [hRu]; field_simp; ring
  have hRulow : c * (Γ ^ 3)⁻¹ ≤ Ru := by
    rw [hRu_eq, le_div_iff₀ (by norm_num)]
    calc c * (Γ ^ 3)⁻¹ * 9216 = c * ((Γ ^ 3)⁻¹ * 9216) := by ring
      _ ≤ c * T := mul_le_mul_of_nonneg_left hT3 hc0.le
  have hRu0 : 0 < Ru := lt_of_lt_of_le (mul_pos hc0 (inv_pos.2 (pow_pos hΓ0 3))) hRulow
  set Ru' := min Ru (c * Ru / (2 * (2304 / T))) with hRu'
  have hc2 : c ^ 2 * (Γ ^ 6)⁻¹ = (Γ ^ 364)⁻¹ := by
    have h1 : c ^ 2 = (Γ ^ 358)⁻¹ := by rw [hc, inv_pow, ← pow_mul]
    rw [h1, ← mul_inv, ← pow_add]
  have hRu'low : (Γ ^ 364)⁻¹ ≤ Ru' := by
    have h2 : c * Ru / (2 * (2304 / T)) = c * Ru * T / 4608 := by field_simp; ring
    have hT' : (Γ ^ 3)⁻¹ * 4608 ≤ T := le_trans (by
      have := inv_pos.2 (pow_pos hΓ0 3); nlinarith) hT3
    have e6 : (Γ ^ 364)⁻¹ = c * (c * (Γ ^ 3)⁻¹) * (Γ ^ 3)⁻¹ := by
      rw [← hc2, show (Γ ^ 6)⁻¹ = (Γ ^ 3)⁻¹ * (Γ ^ 3)⁻¹ by rw [← mul_inv, ← pow_add]]; ring
    refine le_min ?_ ?_
    · refine le_trans ?_ hRulow
      rw [e6]
      have h3 : (Γ ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΓ1)
      have := inv_pos.2 (pow_pos hΓ0 3)
      calc c * (c * (Γ ^ 3)⁻¹) * (Γ ^ 3)⁻¹ ≤ 1 * (c * (Γ ^ 3)⁻¹) * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) h3 (by positivity)
              (by positivity)
        _ = c * (Γ ^ 3)⁻¹ := by ring
    · rw [h2, le_div_iff₀ (by norm_num), e6]
      have := inv_pos.2 (pow_pos hΓ0 3)
      calc c * (c * (Γ ^ 3)⁻¹) * (Γ ^ 3)⁻¹ * 4608 = c * (c * (Γ ^ 3)⁻¹) * ((Γ ^ 3)⁻¹ * 4608) := by
            ring
        _ ≤ c * Ru * T := mul_le_mul (mul_le_mul_of_nonneg_left hRulow hc0.le) hT' (by positivity)
            (by positivity)
  have hRu'0 : 0 < Ru' := lt_of_lt_of_le (inv_pos.2 (pow_pos hΓ0 364)) hRu'low
  -- the polynomial factors
  have f1 : 1 + 192 * Γ ^ 43 ≤ Γ ^ 44 := by
    have : (1 : ℝ) ≤ Γ ^ 43 := one_le_pow₀ hΓ1
    rw [pow_succ]; nlinarith
  have f2 : T / Ru' + 2 ≤ Γ ^ 365 := by
    have h1 : T / Ru' ≤ Γ ^ 364 := by
      rw [div_le_iff₀ hRu'0]
      calc T ≤ 1 := hT1
        _ = Γ ^ 364 * (Γ ^ 364)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ Γ ^ 364 * Ru' := mul_le_mul_of_nonneg_left hRu'low (by positivity)
    have h2 : (1 : ℝ) ≤ Γ ^ 364 := one_le_pow₀ hΓ1
    rw [pow_succ]; nlinarith
  have f3 : 1 / (4 * Ru) + 1 ≤ Γ ^ 183 := by
    have e : c * (Γ ^ 3)⁻¹ = (Γ ^ 182)⁻¹ := by rw [hc, ← mul_inv, ← pow_add]
    have h1 : 1 / (4 * Ru) ≤ Γ ^ 182 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Γ ^ 182 * Ru := by
        calc (1 : ℝ) = Γ ^ 182 * (Γ ^ 182)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ = Γ ^ 182 * (c * (Γ ^ 3)⁻¹) := by rw [e]
          _ ≤ Γ ^ 182 * Ru := mul_le_mul_of_nonneg_left hRulow (by positivity)
      linarith
    have h2 : (1 : ℝ) ≤ Γ ^ 182 := one_le_pow₀ hΓ1
    rw [pow_succ]; nlinarith
  -- the logarithmic factors
  have hl := RecData.lamR_pos
  have hlv : NormWindow.lamR = 1 / 32 := rfl
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2' : 1 / 2 ≤ log (2 : ℝ) := by
    have := Real.log_two_gt_d9; linarith
  have hG2000 : 0 < Γ ^ 2000 := by positivity
  have f5a : log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) = log 64 + 2000 * log Γ := by
    rw [hlv, show 2 / (1 / 32 * (Γ ^ 2000)⁻¹) = 64 * Γ ^ 2000 by field_simp; ring,
      Real.log_mul (by norm_num) hG2000.ne', Real.log_pow]; push_cast; ring
  have hlog64 : log (64 : ℝ) ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 / exp 5 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 5).ne', Real.log_exp] at this
    have : (64 : ℝ) / exp 5 ≤ 1 := by
      rw [div_le_one (Real.exp_pos 5)]
      have := Real.add_one_le_exp (5 : ℝ)
      have h2 := Real.exp_one_gt_d9
      have : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h2.le 5]
    linarith
  have hlog64' : 0 ≤ log (64 : ℝ) := Real.log_nonneg (by norm_num)
  have f5 : 8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2) ≤ Γ ^ 2 := by
    rw [f5a]
    have hlog0 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  have f5' : 0 ≤ 8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2) := by
    rw [f5a]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have f6a : log (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) = log 72 + 4000 * log Γ := by
    rw [show 8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2 = 72 * Γ ^ 4000 by
      rw [inv_pow, ← pow_mul]; field_simp; norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlog72 : log (72 : ℝ) ≤ 6 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 72 / 64 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have hlog72' : 0 ≤ log (72 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog2p : 0 < log (2 : ℝ) := by linarith
  have f6 : 7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54 ≤ Γ ^ 2 := by
    rw [Real.logb, f6a]
    have hx : 0 ≤ log 72 + 4000 * log Γ := by positivity
    have : (log 72 + 4000 * log Γ) / log 2 ≤ 2 * (log 72 + 4000 * log Γ) := by
      rw [div_le_iff₀ hlog2p]; nlinarith
    nlinarith
  have f6' : 0 ≤ 7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54 := by
    rw [Real.logb, f6a]; positivity
  have hs2 : (1.41 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2' : 0 < √2 := by positivity
  have hq : (0.29 : ℝ) ≤ 1 - 1 / √2 := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs2']; nlinarith
  have f7 : 2 / (1 - 1 / √2) ^ 3 ≤ Γ := by
    rw [div_le_iff₀ (by positivity)]
    have : (0.29 : ℝ) ^ 3 ≤ (1 - 1 / √2) ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
    nlinarith
  have f7' : 0 ≤ 2 / (1 - 1 / √2) ^ 3 := by
    have : 0 < 1 - 1 / √2 := lt_of_lt_of_le (by norm_num) hq
    positivity
  have f4 : √((Γ ^ 2000)⁻¹) = (Γ ^ 1000)⁻¹ := by
    rw [Real.sqrt_inv, show Γ ^ 2000 = (Γ ^ 1000) ^ 2 by rw [← pow_mul],
      Real.sqrt_sq (by positivity)]
  rw [f4]
  have hA0 : 0 ≤ (T / Ru' + 2) * (1 / (4 * Ru) + 1) := by
    have : 0 ≤ T / Ru' := div_nonneg hTpos.le hRu'0.le
    have : 0 ≤ 1 / (4 * Ru) := div_nonneg zero_le_one (by linarith)
    nlinarith
  have hA : (1 + 192 * Γ ^ 43) * ((T / Ru' + 2) * (1 / (4 * Ru) + 1)) ≤ Γ ^ 44 * (Γ ^ 365 * Γ ^ 183) := by
    have : 0 ≤ T / Ru' + 2 := by have := div_nonneg hTpos.le hRu'0.le; linarith
    exact mul_le_mul f1 (mul_le_mul f2 f3 (by
      have := div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 4 * Ru); linarith) (by positivity))
      hA0 (by positivity)
  have hB : 8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2)
      * (7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3)
      ≤ Γ ^ 2 * Γ ^ 2 * Γ :=
    mul_le_mul (mul_le_mul f5 f6 f6' (by positivity)) f7 f7' (by positivity)
  have hB0 : 0 ≤ 8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2)
      * (7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3) :=
    mul_nonneg (mul_nonneg f5' f6') f7'
  have hcs : 0 ≤ c * (Γ ^ 1000)⁻¹ := mul_nonneg hc0.le (inv_pos.2 (pow_pos hΓ0 1000)).le
  have hfin : Γ ^ 44 * (Γ ^ 365 * Γ ^ 183) * (Γ ^ 2 * Γ ^ 2 * Γ) * (c * (Γ ^ 1000)⁻¹) = (Γ ^ 582)⁻¹ := by
    have e1 : Γ ^ 44 * (Γ ^ 365 * Γ ^ 183) * (Γ ^ 2 * Γ ^ 2 * Γ) = Γ ^ 597 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
    have e2 : c * (Γ ^ 1000)⁻¹ = (Γ ^ 1179)⁻¹ := by rw [hc, ← mul_inv, ← pow_add]
    rw [e1, e2, show (1179 : ℕ) = 597 + 582 by norm_num, pow_add, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc (1 + 192 * Γ ^ 43) * ((T / Ru' + 2) * (1 / (4 * Ru) + 1)) * c * (Γ ^ 1000)⁻¹
        * (8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2))
        * (7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3)
      = (1 + 192 * Γ ^ 43) * ((T / Ru' + 2) * (1 / (4 * Ru) + 1))
        * (8 * (6 * log (2 / (NormWindow.lamR * (Γ ^ 2000)⁻¹)) + 6.75 + 6 * log 2)
          * (7 * Real.logb 2 (8 * 9 / ((Γ ^ 2000)⁻¹) ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3))
        * (c * (Γ ^ 1000)⁻¹) := by ring
    _ ≤ Γ ^ 44 * (Γ ^ 365 * Γ ^ 183) * (Γ ^ 2 * Γ ^ 2 * Γ) * (c * (Γ ^ 1000)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA hB hB0 (by positivity)) hcs
    _ = _ := hfin

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ T t : ℝ} (F : PatchFamily Φ Γ T t)

lemma eps_div_w (n : ℕ) (hΓ : 0 < Γ) (hw0 : F.w0 ≠ 0) :
    F.epsL n / F.wL n ^ 2 = (48 / Γ) ^ n * (F.eps0 / F.w0 ^ 2) := by
  unfold epsL wL
  have key : 3 * (1 / Γ) ^ 3 * (4 * Γ) ^ 2 = 48 / Γ := by field_simp; ring
  have h4 : (4 * Γ) ^ n ≠ 0 := pow_ne_zero _ (by positivity)
  calc (3 * (1 / Γ) ^ 3) ^ n * F.eps0 / (F.w0 / (4 * Γ) ^ n) ^ 2
      = (3 * (1 / Γ) ^ 3) ^ n * ((4 * Γ) ^ n) ^ 2 * (F.eps0 / F.w0 ^ 2) := by
        rw [div_pow]; field_simp
    _ = (3 * (1 / Γ) ^ 3 * (4 * Γ) ^ 2) ^ n * (F.eps0 / F.w0 ^ 2) := by
        rw [mul_pow (3 * (1 / Γ) ^ 3), ← pow_mul, ← pow_mul, mul_comm n 2]
    _ = _ := by rw [key]

end PatchFamily

/-- The exponents used for the final assembly. -/
def E0 : Expo where
  P1 := 42
  P2 := 16
  P3 := 3
  N0 := 198
  hP3 := by norm_num
  h23 := by norm_num
  h12 := by norm_num
  hN := by norm_num
  hN1 := by norm_num

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ T t : ℝ} (F : PatchFamily Φ Γ T t)

/-- The numerical hypotheses on the family scales (true for `Γ` large). -/
structure Big (F : PatchFamily Φ Γ T t) : Prop where
  hΓ : 1e27 ≤ Γ
  hS : F.eps0 / F.w0 ^ 2 ≤ Γ ^ 2
  he1 : 1 ≤ F.eps0
  hw0 : 0 < F.w0
  hw1 : F.w0 ≤ 1
  hSig : 1 ≤ F.eps0 ^ 2 * F.w0
  hT0 : F.T0 = 1

variable {F}

lemma Big.Kbar_le (hB : F.Big) (n : ℕ) : F.Kbar E0 2000 179 n ≤ 250000 * ((n : ℝ) + 1) * Γ := by
  have hΓ0 : 0 < Γ := by linarith [hB.hΓ]
  have hlog : log Γ ≤ Γ := log_le_self' hΓ0
  have hlog0 : 0 ≤ log Γ := Real.log_nonneg (by linarith [hB.hΓ])
  have h8 : log (8 : ℝ) ≤ Γ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith [hB.hΓ]
  have hθ : log (1 / Γ ^ (-(2000 : ℝ))) = 2000 * log Γ := by
    have := rpow_neg_nat hΓ0 2000; push_cast at this
    rw [this, one_div, inv_inv, Real.log_pow]; push_cast; ring
  have hSig : max (log (1 / (F.eps0 ^ 2 * F.w0))) 0 = 0 := by
    refine max_eq_right ?_
    rw [one_div, Real.log_inv]
    have := Real.log_nonneg hB.hSig
    linarith
  unfold Kbar
  rw [show (E0.P1 : ℝ) = 42 from rfl, hθ, hSig]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma Big.Γ_pos (hB : F.Big) : 0 < Γ := by linarith [hB.hΓ]

/-- `q^n ≤ 2^{k} q^k (1/2)^n` for `n ≥ k`, `q ≤ 1/2`. -/
lemma geom_split {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) {k n : ℕ} (hkn : k ≤ n) :
    q ^ n ≤ 2 ^ k * q ^ k * (1 / 2) ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [pow_add, pow_add]
  have h1 : q ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ hq0 hq j
  have h2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hqk : 0 ≤ q ^ k := pow_nonneg hq0 k
  calc q ^ k * q ^ j ≤ q ^ k * (1 / 2) ^ j := mul_le_mul_of_nonneg_left h1 hqk
    _ = 2 ^ k * q ^ k * ((1 / 2) ^ k * (1 / 2) ^ j) := by
        rw [show 2 ^ k * q ^ k * ((1 / 2) ^ k * (1 / 2) ^ j)
          = (2 ^ k * (1 / 2) ^ k) * (q ^ k * (1 / 2) ^ j) by ring, h2, one_mul]

/-- **The deep levels contribute at most `4`.** -/
lemma Big.deep_le (hB : F.Big) :
    (∑' n : ℕ, if 6 ≤ n then ENNReal.ofReal (F.Kbar E0 2000 179 n)
        * ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2)) else 0)
      ≤ ENNReal.ofReal (4 * 1) := by
  have hΓ0 := hB.Γ_pos
  have hΓ := hB.hΓ
  refine tsum_le_four zero_le_one fun n => ?_
  split_ifs with hn
  swap; · exact zero_le
  have hKb0 : 0 ≤ F.Kbar E0 2000 179 n := by
    have := F.Kbar_nonneg E0 (N := 2000) (C := 179) (by linarith) (by norm_num)
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Γ by linarith)
          show (0 : ℝ) ≤ (8 * (42 + 1) + 4 * 179 + 9) * log Γ; positivity) n
    exact this
  rw [← ENNReal.ofReal_mul hKb0, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq0 : (0 : ℝ) ≤ 48 / Γ := by positivity
  have hq : 48 / Γ ≤ 1 / 2 := by rw [div_le_iff₀ hΓ0]; linarith
  have hgeo := geom_split hq0 hq hn
  have hS := hB.hS
  have heps := F.eps_div_w n hΓ0 hB.hw0.ne'
  have hb : 192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2)
      ≤ 6291456 * ((2 ^ 6 * (48 / Γ) ^ 6 * (1 / 2) ^ n) * Γ ^ 2) := by
    have hl : NormWindow.lamR = 1 / 32 := rfl
    rw [show 192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2)
      = 192 / NormWindow.lamR ^ 3 * (F.epsL n / F.wL n ^ 2) by ring, heps, hl]
    norm_num
    have h0 : 0 ≤ F.eps0 / F.w0 ^ 2 := by have := hB.hw0; have := hB.he1; positivity
    have := mul_le_mul hgeo hS h0 (by positivity)
    nlinarith
  have hKb := hB.Kbar_le n
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb0 : 0 ≤ 192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2) := by
    have := hB.hw0; have := hB.he1
    unfold epsL wL; have := RecData.lamR_pos; positivity
  calc F.Kbar E0 2000 179 n * (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2))
      ≤ (250000 * ((n : ℝ) + 1) * Γ) * (6291456 * ((2 ^ 6 * (48 / Γ) ^ 6 * (1 / 2) ^ n) * Γ ^ 2)) :=
        mul_le_mul hKb hb hb0 (by positivity)
    _ = ((n : ℝ) + 1) * (1 / 2) ^ n * ((250000 * 6291456 * 2 ^ 6 * 48 ^ 6) / Γ ^ 3) := by
        field_simp
    _ ≤ ((n : ℝ) + 1) * (1 / 2) ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        have : (1e27 : ℝ) ^ 3 ≤ Γ ^ 3 := pow_le_pow_left₀ (by norm_num) hΓ 3
        norm_num at this ⊢; linarith
    _ = _ := mul_one _

lemma Big.TL_mem (hB : F.Big) (n : ℕ) : 1 / (300 * log Γ) ≤ F.TL n ∧ F.TL n ≤ 1 := by
  have hlog : 1 ≤ log Γ := (Real.le_log_iff_exp_le (by linarith [hB.hΓ])).2 (by
    have h2 := Real.exp_one_lt_d9
    linarith [hB.hΓ])
  have hsmall : 1 / (300 * log Γ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  unfold TL
  split_ifs
  · rw [hB.hT0]; exact ⟨hsmall, le_rfl⟩
  · exact ⟨le_rfl, hsmall⟩

lemma Big.wL_le (hB : F.Big) (n : ℕ) : F.wL n ≤ 1 := by
  unfold wL
  have : (1 : ℝ) ≤ (4 * Γ) ^ n := one_le_pow₀ (by linarith [hB.hΓ])
  rw [div_le_one (by positivity)]
  linarith [hB.hw1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- One level of the deficit bound is at most `(n+1) 2^{-n}`. -/
lemma Big.rare_term (hB : F.Big) (hTt : T ≤ t) (hT0 : 0 ≤ T) (htω : t ≤ Φ.ω)
    (hflow : (8 * Φ.ω + 1) * (8 * Φ.L T + 1) ≤ Γ) (hL0 : 0 ≤ Φ.L T) (n : ℕ) :
    ((t - T) / F.δL n + 1) * (Φ.L T / F.σL n + 1)
        * (F.epsL n * F.wL n * explT Γ (E0.P1 + 1) 179 (Γ ^ (-(2000 : ℝ))) (F.TL n))
      ≤ 1 * (((n : ℝ) + 1) * (1 / 2) ^ n) := by
  have hΓ0 := hB.Γ_pos
  have hΓ := hB.hΓ
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  have hlog0 : 0 < log Γ := Real.log_pos (by linarith)
  obtain ⟨hTn0, hTn1⟩ := hB.TL_mem n
  have hTnp : 0 < F.TL n := lt_of_lt_of_le (by positivity) hTn0
  have hw := hB.wL_le n
  have hwp : 0 < F.wL n := by unfold wL; have := hB.hw0; positivity
  have hep : 0 < F.epsL n := by unfold epsL; have := hB.he1; positivity
  have hP : (E0.P1 + 1 : ℝ) = 43 := by show (42 : ℝ) + 1 = 43; norm_num
  rw [hP]
  have hX := explT_le hΓ hTn1 hTn0
  have hω0 : 0 ≤ Φ.ω := le_trans (hT0.trans hTt) htω
  -- the cell count
  have hcnt : ((t - T) / F.δL n + 1) * (Φ.L T / F.σL n + 1) ≤ Γ / (F.wL n ^ 3 * F.TL n) := by
    unfold δL σL
    have hw2T : F.wL n ^ 2 * F.TL n ≤ 1 := by
      have : F.wL n ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h1 : (t - T) / (F.wL n ^ 2 * F.TL n / 8) + 1 ≤ (8 * Φ.ω + 1) / (F.wL n ^ 2 * F.TL n) := by
      rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : (t - T) ≤ Φ.ω := by linarith
      nlinarith [mul_pos (pow_pos hwp 2) hTnp]
    have h2 : Φ.L T / (F.wL n / 8) + 1 ≤ (8 * Φ.L T + 1) / F.wL n := by
      rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) hwp]
      nlinarith
    calc ((t - T) / (F.wL n ^ 2 * F.TL n / 8) + 1) * (Φ.L T / (F.wL n / 8) + 1)
        ≤ (8 * Φ.ω + 1) / (F.wL n ^ 2 * F.TL n) * ((8 * Φ.L T + 1) / F.wL n) :=
          mul_le_mul h1 h2 (by have := div_nonneg hL0 (by positivity : (0 : ℝ) ≤ F.wL n / 8); linarith)
            (by positivity)
      _ = (8 * Φ.ω + 1) * (8 * Φ.L T + 1) / (F.wL n ^ 3 * F.TL n) := by field_simp
      _ ≤ Γ / (F.wL n ^ 3 * F.TL n) := div_le_div_of_nonneg_right hflow (by positivity)
  have hcnt0 : 0 ≤ ((t - T) / F.δL n + 1) * (Φ.L T / F.σL n + 1) := by
    unfold δL σL
    have : 0 ≤ (t - T) / (F.wL n ^ 2 * F.TL n / 8) := div_nonneg (by linarith) (by positivity)
    have : 0 ≤ Φ.L T / (F.wL n / 8) := div_nonneg hL0 (by positivity)
    positivity
  -- `ε/w² ≤ (48/Γ)^n Γ²`, `1/T ≤ 300 log Γ ≤ Γ²`
  have heps := F.eps_div_w n hΓ0 hB.hw0.ne'
  have hS0 : 0 ≤ F.eps0 / F.w0 ^ 2 := by have := hB.hw0; have := hB.he1; positivity
  have hq0 : (0 : ℝ) ≤ 48 / Γ := by positivity
  have hq : 48 / Γ ≤ 1 / 2 := by rw [div_le_iff₀ hΓ0]; linarith
  have hqn : (48 / Γ) ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hq0 hq n
  have hinvT : 1 / F.TL n ≤ Γ ^ 2 := by
    rw [div_le_iff₀ hTnp]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 300 * log Γ)).1 hTn0
    have hlogΓ := log_le_self' hΓ0
    nlinarith
  set Y := F.epsL n * F.wL n * explT Γ 43 179 (Γ ^ (-(2000 : ℝ))) (F.TL n)
  set Y' := F.epsL n * F.wL n * (Γ ^ 582)⁻¹
  have hYY : Y ≤ Y' := mul_le_mul_of_nonneg_left hX (by positivity)
  have hY'0 : 0 ≤ Y' := by positivity
  calc ((t - T) / F.δL n + 1) * (Φ.L T / F.σL n + 1) * Y
      ≤ ((t - T) / F.δL n + 1) * (Φ.L T / F.σL n + 1) * Y' := mul_le_mul_of_nonneg_left hYY hcnt0
    _ ≤ Γ / (F.wL n ^ 3 * F.TL n) * Y' := mul_le_mul_of_nonneg_right hcnt hY'0
    _ = Γ * (F.epsL n / F.wL n ^ 2) * (1 / F.TL n) * (Γ ^ 582)⁻¹ := by
        simp only [Y']; field_simp
    _ ≤ Γ * ((1 / 2) ^ n * Γ ^ 2) * Γ ^ 2 * (Γ ^ 582)⁻¹ := by
        rw [heps]
        have h1 : (48 / Γ) ^ n * (F.eps0 / F.w0 ^ 2) ≤ (1 / 2) ^ n * Γ ^ 2 :=
          mul_le_mul hqn hB.hS hS0 (by positivity)
        have h582 : 0 ≤ (Γ ^ 582)⁻¹ := by positivity
        have h1T : 0 ≤ 1 / F.TL n := by positivity
        gcongr
    _ = (1 / 2) ^ n * (Γ ^ 5 * (Γ ^ 582)⁻¹) := by ring
    _ ≤ (1 / 2) ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show (582 : ℕ) = 5 + 577 by norm_num, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hΓ1)
    _ ≤ 1 * (((n : ℝ) + 1) * (1 / 2) ^ n) := by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        nlinarith

/-- **The deficits contribute at most `4`.** -/
lemma Big.rare_le (hB : F.Big) (hTt : T ≤ t) (hT0 : 0 ≤ T) (htω : t ≤ Φ.ω)
    (hflow : (8 * Φ.ω + 1) * (8 * Φ.L T + 1) ≤ Γ) (hL0 : 0 ≤ Φ.L T)
    (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) (hN : E0.N0 ≤ 2000)
    (hL0' : 0 ≤ (8 * (E0.P1 + 1) + 4 * 179 + 9) * log Γ) :
    (∑' n : ℕ, ∫⁻ r, F.Maj E0 hM hL hB.hΓ hN (by norm_num : (0 : ℝ) ≤ 179) hL0' n r)
      ≤ ENNReal.ofReal (4 * 1) := by
  refine tsum_le_four zero_le_one fun n => ?_
  refine (F.Maj_integral E0 hM hL hB.hΓ hN (by norm_num) hL0' hTt n
    (by show 4 * ((42 : ℝ) + 1) + 7 ≤ 179; norm_num) (by norm_num)).trans ?_
  exact ENNReal.ofReal_le_ofReal (hB.rare_term hTt hT0 htω hflow hL0 n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The leftover points contribute at most `4`.** -/
lemma Big.left_le (hB : F.Big) :
    (∑' m : ℕ, if F.epsL (m + 1) * Γ ^ (-E0.N0) < Γ ^ (-(2000 : ℝ)) then
        ENNReal.ofReal ((6 * F.epsL m / F.wL m) ^ 2 / (F.epsL (m + 1) * Γ ^ (-E0.N0))
          * max (log ((6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * Γ ^ (-E0.N0)) ^ 3) - 2) 0)
        else 0) ≤ ENNReal.ofReal (4 * 1) := by
  have hΓ0 := hB.Γ_pos
  have hΓ := hB.hΓ
  have hΓ1 : (1 : ℝ) < Γ := by linarith
  refine tsum_le_four zero_le_one fun m => ?_
  split_ifs with hm
  swap; · exact zero_le
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : Γ ^ (-E0.N0) = (Γ ^ 198)⁻¹ := by
    have := rpow_neg_nat hΓ0 198; push_cast at this; exact this
  have hθ : Γ ^ (-(2000 : ℝ)) = (Γ ^ 2000)⁻¹ := by
    have := rpow_neg_nat hΓ0 2000; push_cast at this; exact this
  rw [hK, hθ] at hm
  rw [hK]
  have he0 := hB.he1
  have hw0 := hB.hw0
  have hεm : 0 < F.epsL m := by unfold epsL; positivity
  have hwm : 0 < F.wL m := by unfold wL; positivity
  have hstep : F.epsL (m + 1) = 3 / Γ ^ 3 * F.epsL m := by
    unfold epsL; rw [pow_succ]; field_simp
  -- the level is deep: `m ≥ 600`
  have hm600 : 600 ≤ m := by
    have hlow : (Γ ^ (3 * (m + 1)))⁻¹ ≤ F.epsL (m + 1) := by
      unfold epsL
      rw [pow_mul, ← inv_pow]
      have h1 : (Γ ^ 3)⁻¹ ≤ 3 * (1 / Γ) ^ 3 := by rw [one_div, inv_pow]; nlinarith [inv_pos.2 (pow_pos hΓ0 3)]
      calc ((Γ ^ 3)⁻¹) ^ (m + 1) ≤ (3 * (1 / Γ) ^ 3) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ (3 * (1 / Γ) ^ 3) ^ (m + 1) * F.eps0 := le_mul_of_one_le_right (by positivity) he0
    have h2 : (Γ ^ (3 * (m + 1) + 198))⁻¹ < (Γ ^ 2000)⁻¹ := by
      rw [pow_add, mul_inv]
      calc (Γ ^ (3 * (m + 1)))⁻¹ * (Γ ^ 198)⁻¹ ≤ F.epsL (m + 1) * (Γ ^ 198)⁻¹ :=
            mul_le_mul_of_nonneg_right hlow (by positivity)
        _ < _ := hm
    rw [inv_lt_inv₀ (by positivity) (by positivity)] at h2
    have := (pow_lt_pow_iff_right₀ hΓ1).1 h2
    omega
  -- the two factors
  set S := F.eps0 / F.w0 ^ 2
  have heps := F.eps_div_w m hΓ0 hw0.ne'
  have hS := hB.hS
  have hS0 : 0 ≤ S := by positivity
  have hfac1 : (6 * F.epsL m / F.wL m) ^ 2 / (F.epsL (m + 1) * (Γ ^ 198)⁻¹)
      = 12 * Γ ^ 201 * (F.epsL m / F.wL m ^ 2) := by
    rw [hstep, show (201 : ℕ) = 3 + 198 by norm_num, pow_add]; field_simp; ring
  have hlogq : max (log ((6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * (Γ ^ 198)⁻¹) ^ 3) - 2) 0
      ≤ (603 + 7 * (m : ℝ)) * Γ := by
    have hpos : 0 < (6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * (Γ ^ 198)⁻¹) ^ 3 := by
      rw [hstep]; positivity
    -- the argument is at most `Γ^{603 + 7m}`
    have hle : (6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * (Γ ^ 198)⁻¹) ^ 3 ≤ Γ ^ (603 + 7 * m) := by
      rw [hstep]
      have e : (6 * F.epsL m / F.wL m) / (3 / Γ ^ 3 * F.epsL m * (Γ ^ 198)⁻¹) ^ 3
          = 2 / 9 * Γ ^ 603 / (F.wL m * F.epsL m ^ 2) := by
        rw [show (603 : ℕ) = 9 + 594 by norm_num, pow_add,
          show Γ ^ 9 = (Γ ^ 3) ^ 3 by rw [← pow_mul],
          show Γ ^ 594 = (Γ ^ 198) ^ 3 by rw [← pow_mul]]
        field_simp; ring
      rw [e]
      have hwe : (Γ ^ 7)⁻¹ ^ m ≤ F.wL m * F.epsL m ^ 2 := by
        unfold wL epsL
        have hpow : F.w0 / (4 * Γ) ^ m * ((3 * (1 / Γ) ^ 3) ^ m * F.eps0) ^ 2
            = (F.eps0 ^ 2 * F.w0) * (9 / (4 * Γ ^ 7)) ^ m := by
          have e9 : (9 : ℝ) / (4 * Γ ^ 7) = (3 * (1 / Γ) ^ 3) ^ 2 / (4 * Γ) := by
            field_simp; ring
          rw [e9, div_pow ((3 * (1 / Γ) ^ 3) ^ 2) (4 * Γ) m, ← pow_mul, mul_pow ((3 * (1 / Γ) ^ 3) ^ m), ← pow_mul, mul_comm m 2]
          ring
        rw [hpow]
        have h1 : (Γ ^ 7)⁻¹ ≤ 9 / (4 * Γ ^ 7) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hΓ0 7]
        calc (Γ ^ 7)⁻¹ ^ m ≤ (9 / (4 * Γ ^ 7)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ ≤ (F.eps0 ^ 2 * F.w0) * (9 / (4 * Γ ^ 7)) ^ m := le_mul_of_one_le_left (by positivity) hB.hSig
      have hwe0 : 0 < F.wL m * F.epsL m ^ 2 := by positivity
      rw [div_le_iff₀ hwe0]
      calc 2 / 9 * Γ ^ 603 ≤ Γ ^ 603 := by nlinarith [pow_pos hΓ0 603]
        _ = Γ ^ (603 + 7 * m) * (Γ ^ 7)⁻¹ ^ m := by
            rw [pow_add, pow_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hΓ0.ne'),
              one_pow, mul_one]
        _ ≤ Γ ^ (603 + 7 * m) * (F.wL m * F.epsL m ^ 2) :=
            mul_le_mul_of_nonneg_left hwe (by positivity)
    have hl := Real.log_le_log hpos hle
    rw [Real.log_pow] at hl
    have hlogΓ := log_le_self' hΓ0
    have hlog0 : 0 ≤ log Γ := Real.log_nonneg hΓ1.le
    refine max_le ?_ (by positivity)
    push_cast at hl
    have : (603 + 7 * (m : ℝ)) * log Γ ≤ (603 + 7 * (m : ℝ)) * Γ :=
      mul_le_mul_of_nonneg_left hlogΓ (by positivity)
    linarith
  rw [hfac1, heps]
  have hq0 : (0 : ℝ) ≤ 48 / Γ := by positivity
  have hq : 48 / Γ ≤ 1 / 2 := by rw [div_le_iff₀ hΓ0]; linarith
  have hgeo := geom_split hq0 hq hm600
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hA : 0 ≤ 12 * Γ ^ 201 * ((48 / Γ) ^ m * S) := by positivity
  have hq96 : (2 : ℝ) ^ 600 * (48 / Γ) ^ 600 ≤ (Γ ^ 300)⁻¹ := by
    rw [← mul_pow, show (600 : ℕ) = 2 * 300 by norm_num, pow_mul, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2 * (48 / Γ) = 96 / Γ by ring, div_pow, div_le_iff₀ (by positivity), sq Γ,
      ← mul_assoc, inv_mul_cancel₀ hΓ0.ne', one_mul]
    norm_num; linarith
  have hp : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  have h12 : 12 * (Γ ^ 96)⁻¹ ≤ 1 / 700 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1e27 : ℝ) ≤ Γ ^ 96 := le_trans hΓ (le_self_pow₀ hΓ1.le (by norm_num))
    linarith
  calc 12 * Γ ^ 201 * ((48 / Γ) ^ m * S)
        * max (log ((6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * (Γ ^ 198)⁻¹) ^ 3) - 2) 0
      ≤ 12 * Γ ^ 201 * ((2 ^ 600 * (48 / Γ) ^ 600 * (1 / 2) ^ m) * Γ ^ 2) * ((603 + 7 * (m : ℝ)) * Γ) := by
        apply mul_le_mul _ hlogq (le_max_right _ _) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul hgeo hS hS0 (by positivity)) (by positivity)
    _ ≤ 12 * Γ ^ 201 * (((Γ ^ 300)⁻¹ * (1 / 2) ^ m) * Γ ^ 2) * ((603 + 7 * (m : ℝ)) * Γ) := by
        gcongr
    _ = (603 + 7 * (m : ℝ)) * (1 / 2) ^ m * (12 * (Γ ^ 96)⁻¹) := by
        field_simp
    _ ≤ (603 + 7 * (m : ℝ)) * (1 / 2) ^ m * (1 / 700) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ ≤ 1 * (((m : ℝ) + 1) * (1 / 2) ^ m) := by nlinarith [mul_nonneg hm0 hp]

end PatchFamily

end Untwisting