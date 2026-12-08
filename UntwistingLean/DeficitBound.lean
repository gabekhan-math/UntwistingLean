import UntwistingLean.DeficitIntegral

/-!
# `prop:deficit` on a window, explicit bound

Inserting `deficit_window` at each dyadic gap level `θ/2^k` into `deficit_integral` and summing:
`∫_{|t| ≤ T̂/8} ∑_{deficits} II ≤ (1 + 192Γ^P) B Γ^{-C} √θ α γ · 2/(1 - 2^{-1/2})³`, with
`B = (T̂/R' + 2)(1/(4R) + 1)` the radius factor of `deficit_window` (at `A₀ = Γ^{-C}`),
`α = 8(6 log(2/(λθ)) + 6.75 + 6 log 2)` and `γ = 7 log₂(72/θ²) + 54` (`deficit_explicit`).
Since `R, R' ≥ Γ^{-2C}/pp` and `θ ≥ Γ^{-N-1}`, this is the paper's `Γ^{C₅} N² θ^{1/2}`.
-/

open Set Metric Filter Topology Real MeasureTheory

namespace Untwisting

/-- `∑ (1+k)² r^k ≤ 2/(1-r)³`. -/
lemma sq_geom_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) ^ 2 * r ^ k) ∧
      ∑' k : ℕ, (1 + (k : ℝ)) ^ 2 * r ^ k ≤ 2 / (1 - r) ^ 3 := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hn
  have hle : ∀ k : ℕ, (1 + (k : ℝ)) ^ 2 * r ^ k ≤ 2 * (((k + 2).choose 2 : ℕ) * r ^ k) := by
    intro k
    have hc : (((k + 2).choose 2 : ℕ) : ℝ) = (k + 2) * (k + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [hc]
    have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h0 : ∀ k : ℕ, 0 ≤ (1 + (k : ℝ)) ^ 2 * r ^ k := fun k => by positivity
  have hsum2 := hs.summable.mul_left 2
  have hsum := Summable.of_nonneg_of_le h0 hle hsum2
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℕ, (1 + (k : ℝ)) ^ 2 * r ^ k ≤ ∑' k : ℕ, 2 * (((k + 2).choose 2 : ℕ) * r ^ k) :=
        hsum.tsum_le_tsum hle hsum2
    _ = 2 * (1 / (1 - r) ^ 3) := by rw [tsum_mul_left, hs.tsum_eq]
    _ = 2 / (1 - r) ^ 3 := by ring

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma Ru'_ge {A0 : ℝ} (hA0 : 0 < A0) (hA1 : A0 ≤ 1) :
    A0 ^ 2 * w.T ^ 2 / 42467328 ≤ w.Ru' A0 := by
  have hT := w.T_pos
  have hT1 := w.hT1
  unfold Ru' Ru holoM
  refine le_min ?_ ?_
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : A0 * w.T ≤ 1 := by nlinarith
    field_simp
    nlinarith [mul_pos hA0 hT]
  · apply le_of_eq; field_simp; ring

set_option maxHeartbeats 16000000 in
/-- The deficit majorant integrates to the explicit bound. -/
theorem defMaj_explicit {P C N θ : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 6 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hθ0 : 0 < θ) (hθN : θ ≤ Γ ^ (-N)) :
    ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), w.defMaj P C θ t
      ≤ ENNReal.ofReal ((1 + 192 * Γ ^ P)
          * ((w.T / w.Ru' (Γ ^ (-C)) + 2) * (1 / (4 * w.Ru (Γ ^ (-C))) + 1))
          * Γ ^ (-C) * √θ * (8 * (6 * log (2 / (NormWindow.lamR * θ)) + 6.75 + 6 * log 2))
          * (7 * Real.logb 2 (8 * 9 / θ ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3)) := by
  have hT := w.T_pos
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hl := RecData.lamR_pos
  have hl1 : NormWindow.lamR ≤ 1 := by rw [NormWindow.lamR]; norm_num
  set κ := Γ ^ (-C) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hΓ0 _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith)
  have hθ1 : θ ≤ 1 := hθN.trans (Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith))
  set r := 1 / √2 with hr
  have hs2 : 1 < √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hs2
  set B := (w.T / w.Ru' κ + 2) * (1 / (4 * w.Ru κ) + 1) with hB
  have hB0 : 0 ≤ B := by have := w.Ru'_pos hκ0; have := w.Ru_pos hκ0; positivity
  set a := log (2 / (NormWindow.lamR * θ)) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  set β := Real.logb 2 (8 * 9 / θ ^ 2) with hβ
  have hβ0 : 0 ≤ β := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ (by positivity)]; nlinarith [pow_le_one₀ hθ0.le hθ1 (n := 2)])
  set α := 8 * (6 * a + 6.75 + 6 * log 2) with hα
  set γ := 7 * β + 54 with hγ
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  set c := B * κ * √θ * α * γ with hc
  have hc0 : 0 ≤ c := by positivity
  -- the measure of the fast openings at each level
  have hlev : ∀ k : ℕ, ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
      * volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM κ (θ / 2 ^ k) κ σ}
      ≤ ENNReal.ofReal (c * ((1 + (k : ℝ)) ^ 2 * r ^ k)) := by
    intro k
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hθk : 0 < θ / 2 ^ k := by positivity
    have hθk1 : θ / 2 ^ k ≤ 1 := (div_le_self hθ0.le (one_le_pow₀ (by norm_num))).trans hθ1
    -- the radius condition of `deficit_window`
    have hρ : κ * √(θ / 2 ^ k) ≤ w.Ru' κ / 8 := by
      have h1 := w.Ru'_ge hκ0 hκ1
      have hlogΓ : log Γ ≤ Γ := by have := Real.log_le_sub_one_of_pos hΓ0; linarith
      have hT0' : 1 / (300 * Γ) ≤ w.T :=
        le_trans (one_div_le_one_div_of_le (by
          have := Real.log_pos (show (1 : ℝ) < Γ by linarith); positivity) (by linarith)) w.hT0
      have hT2 : 1 / (90000 * Γ ^ 2) ≤ w.T ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hT0' 2
        rw [div_pow, one_pow, mul_pow] at this; norm_num at this ⊢; linarith
      have hsθ : √(θ / 2 ^ k) ≤ Γ ^ (-(C + 3)) := by
        calc √(θ / 2 ^ k) ≤ √θ := Real.sqrt_le_sqrt (div_le_self hθ0.le (one_le_pow₀ (by norm_num)))
          _ ≤ √(Γ ^ (-N)) := Real.sqrt_le_sqrt hθN
          _ = Γ ^ (-(N / 2)) := rp_sqrt hΓ0 N
          _ ≤ Γ ^ (-(C + 3)) := rp_anti hΓ1 (by linarith)
      have e3 : Γ ^ (-(C + 3)) = κ * (1 / Γ ^ 3) := by
        rw [hκ, show -(C + 3) = -C + -(3 : ℝ) by ring, Real.rpow_add hΓ0, Real.rpow_neg hΓ0.le (3 : ℝ),
          show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have hG3 : 3.4e8 * 90000 ≤ Γ := by linarith
      have key : κ * (κ * (1 / Γ ^ 3)) ≤ κ ^ 2 * w.T ^ 2 / 42467328 / 8 := by
        have hκ2 : 0 < κ ^ 2 := by positivity
        rw [show κ * (κ * (1 / Γ ^ 3)) = κ ^ 2 * (1 / Γ ^ 3) by ring]
        rw [show κ ^ 2 * w.T ^ 2 / 42467328 / 8 = κ ^ 2 * (w.T ^ 2 / 339738624) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hκ2.le
        refine le_trans ?_ (div_le_div_of_nonneg_right hT2 (by norm_num))
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : Γ ^ 2 * 1 ≤ Γ ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ1 (by positivity)
        have hG2 : 0 < Γ ^ 2 := by positivity
        nlinarith
      calc κ * √(θ / 2 ^ k) ≤ κ * (κ * (1 / Γ ^ 3)) := by
            rw [← e3]; exact mul_le_mul_of_nonneg_left hsθ hκ0.le
        _ ≤ κ ^ 2 * w.T ^ 2 / 42467328 / 8 := key
        _ ≤ w.Ru' κ / 8 := by gcongr
    have hW := w.deficit_window hκ0 (by linarith) hθk hθk1 hκ0 hρ
    -- simplify the level quantities
    have hlogk : log (2 / (NormWindow.lamR * (θ / 2 ^ k))) = a + k * log 2 := by
      rw [ha, show 2 / (NormWindow.lamR * (θ / 2 ^ k)) = 2 / (NormWindow.lamR * θ) * 2 ^ k by
        field_simp, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlogbk : Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) = β + 2 * k := by
      rw [hβ, show 8 * 9 / (θ / 2 ^ k) ^ 2 = 8 * 9 / θ ^ 2 * ((2 : ℝ) ^ k) ^ 2 by
        field_simp, Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    have hsqk : √(θ / 2 ^ k) = √θ * r ^ k := by
      have e2 : √((2 : ℝ) ^ k) = (√2) ^ k := by
        rw [show (2 : ℝ) ^ k = ((√2) ^ k) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
          Real.sqrt_sq (by positivity)]
      rw [Real.sqrt_div' θ (by positivity), e2, hr, div_pow, one_pow]
      ring
    -- assemble
    have hV : 8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75) ≤ α * (1 + k) := by
      rw [hlogk, hα]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hL : 7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40 ≤ γ * (1 + k) := by
      rw [hlogbk, hγ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hV0 : 0 ≤ 8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75) := by
      rw [hlogk]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; positivity
    have hL0 : 0 ≤ 7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40 := by
      rw [hlogbk]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; positivity
    have hR'p := w.Ru'_pos hκ0
    have hRp := w.Ru_pos hκ0
    calc ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
          * volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM κ (θ / 2 ^ k) κ σ}
        ≤ ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
          * (ENNReal.ofReal (w.T / w.Ru' κ + 2) * (ENNReal.ofReal (1 / (4 * w.Ru κ) + 1)
            * ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40)
              * (κ * √(θ / 2 ^ k))))) := mul_le_mul' le_rfl hW
      _ = ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75)
          * ((w.T / w.Ru' κ + 2) * ((1 / (4 * w.Ru κ) + 1)
            * ((7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40) * (κ * √(θ / 2 ^ k)))))) := by
          have hX0 : 0 ≤ w.T / w.Ru' κ + 2 := by positivity
          have hY0 : 0 ≤ 1 / (4 * w.Ru κ) + 1 := by positivity
          rw [ENNReal.ofReal_mul hV0, ENNReal.ofReal_mul hX0, ENNReal.ofReal_mul hY0]
      _ ≤ ENNReal.ofReal (c * ((1 + (k : ℝ)) ^ 2 * r ^ k)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hsqk]
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
          have hsθ : 0 ≤ √θ := Real.sqrt_nonneg θ
          have e : c * ((1 + (k : ℝ)) ^ 2 * r ^ k)
              = (α * (1 + k)) * (B * ((γ * (1 + k)) * (κ * (√θ * r ^ k)))) := by
            rw [hc]; ring
          rw [e, show (w.T / w.Ru' κ + 2) * ((1 / (4 * w.Ru κ) + 1)
              * ((7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40) * (κ * (√θ * r ^ k))))
              = B * ((7 * Real.logb 2 (8 * 9 / (θ / 2 ^ k) ^ 2) + 40) * (κ * (√θ * r ^ k))) by
              rw [hB]; ring]
          have hX : 0 ≤ κ * (√θ * r ^ k) := by positivity
          gcongr
  -- sum
  have hD := w.defMaj_integral P C θ
  refine hD.trans ?_
  obtain ⟨hsum, hle⟩ := sq_geom_summable hr0 hr1
  have hsumc : Summable fun k : ℕ => c * ((1 + (k : ℝ)) ^ 2 * r ^ k) := hsum.mul_left c
  calc ENNReal.ofReal (1 + 192 * Γ ^ P) * ∑' k : ℕ,
        ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
        * volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM κ (θ / 2 ^ k) κ σ}
      ≤ ENNReal.ofReal (1 + 192 * Γ ^ P) * ∑' k : ℕ, ENNReal.ofReal (c * ((1 + (k : ℝ)) ^ 2 * r ^ k)) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hlev)
    _ = ENNReal.ofReal (1 + 192 * Γ ^ P) * ENNReal.ofReal (∑' k : ℕ, c * ((1 + (k : ℝ)) ^ 2 * r ^ k)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumc]
    _ ≤ ENNReal.ofReal (1 + 192 * Γ ^ P) * ENNReal.ofReal (c * (2 / (1 - r) ^ 3)) := by
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hle hc0
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hc]; ring

/-- **`prop:deficit` on a window, explicit form.** -/
theorem deficit_explicit {P C N θ : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 6 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hθ0 : 0 < θ) (hθN : θ ≤ Γ ^ (-N)) :
    ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), ∑' q : {q : ℝ // w.deficitAt P C θ t q},
        ENNReal.ofReal (w.IIval θ t q)
      ≤ ENNReal.ofReal ((1 + 192 * Γ ^ P)
          * ((w.T / w.Ru' (Γ ^ (-C)) + 2) * (1 / (4 * w.Ru (Γ ^ (-C))) + 1))
          * Γ ^ (-C) * √θ * (8 * (6 * log (2 / (NormWindow.lamR * θ)) + 6.75 + 6 * log 2))
          * (7 * Real.logb 2 (8 * 9 / θ ^ 2) + 54) * (2 / (1 - 1 / √2) ^ 3)) :=
  (lintegral_mono fun t => w.deficit_pointwise hP hC (by linarith) hΓ hθ0 hθN t).trans
    (w.defMaj_explicit hP hC hN hΓ hθ0 hθN)

end NormWindow

end Untwisting
