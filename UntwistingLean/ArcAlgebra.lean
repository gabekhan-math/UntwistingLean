import Mathlib

/-!
# The interior estimate on arcs (`prop:arc`): the algebra

Normalised to `Λ = 1`. Write `ρ = κ²`, `P = |∇k|²`, `Q = |∇²k|²`, and `H = ∂_t - ∂_s²` for the heat
operator. The proof combines three pointwise inequalities.

* `bernstein_shi` (Step 1): with `Hρ = -2P + 2ρ²`, `HP ≤ -2Q + 8ρP`, `ρ ≤ 1`, `|ρ_s| ≤ 2√P` and
  `|P_s| ≤ 2√(PQ)`, the product rule gives
  `H((8+ρ)P) = (8+ρ) HP + P Hρ - 2 ρ_s P_s ≤ -F²/81 + 10F`, where `F = (8+ρ)P`.
* `cutoff_heat` (Step 2): `φ = 1 - s_p² - 4ς` has `Hφ = 2 s_p Δ - 2 < 0` where `φ > 0`, if
  `|Δ| ≤ |s_p|` (this is (F4) with `κ ≤ 1` on the arc).
* `max_point_bound` (Step 3): at a positive maximum of `G = ς φ² F`, `0 ≤ HG` gives
  `G ≤ 81 (φ² + 6ς φ_s² + 10 ς φ²) ≤ 425.25`.
* `arc_conclusion`: at `(p, t₁)`, `G = F/32`, so `|∇k|² = P ≤ F/8 ≤ 1701 < 42²`.
-/

namespace Untwisting

/-- Step 1: the Bernstein–Shi absorbing inequality. -/
theorem bernstein_shi {ρ P Q Hρ HP ρs Ps : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hHρ : Hρ = -2 * P + 2 * ρ ^ 2) (hHP : HP ≤ -2 * Q + 8 * ρ * P)
    (hρs : |ρs| ≤ 2 * √P) (hPs : |Ps| ≤ 2 * √(P * Q)) :
    (8 + ρ) * HP + P * Hρ - 2 * ρs * Ps ≤ -((8 + ρ) * P) ^ 2 / 81 + 10 * ((8 + ρ) * P) := by
  set p := √P
  set q := √Q
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP
  have hq2 : q ^ 2 = Q := Real.sq_sqrt hQ
  have hpq : √(P * Q) = p * q := Real.sqrt_mul hP Q
  -- the cross term: `2|ρ_s||P_s| ≤ 8 P √Q`
  have hcross : -(2 * ρs * Ps) ≤ 8 * P * q := by
    have h1 : |ρs * Ps| ≤ (2 * p) * (2 * (p * q)) := by
      rw [abs_mul]; exact mul_le_mul hρs (hpq ▸ hPs) (abs_nonneg _) (by positivity)
    have h2 : -(ρs * Ps) ≤ |ρs * Ps| := neg_le_abs _
    nlinarith
  -- the first three terms
  have h1 : (8 + ρ) * HP ≤ (8 + ρ) * (-2 * Q + 8 * ρ * P) :=
    mul_le_mul_of_nonneg_left hHP (by linarith)
  -- `16Q + P² - 8P√Q = (4√Q - P)² ≥ 0` absorbs the cross term
  have habs : 0 ≤ (4 * q - P) ^ 2 := sq_nonneg _
  have hF8 : 8 * P ≤ (8 + ρ) * P := by nlinarith
  have hF9 : (8 + ρ) * P ≤ 9 * P := by nlinarith
  rw [hHρ]
  -- reduce to `-P² + 74 P ≤ -F²/81 + 10F`
  have key : (8 + ρ) * (-2 * Q + 8 * ρ * P) + P * (-2 * P + 2 * ρ ^ 2) + 8 * P * q
      ≤ -P ^ 2 + 74 * P := by
    rw [← hq2]
    nlinarith [mul_nonneg hρ0 hP, mul_nonneg (mul_nonneg hρ0 hρ0) hP, mul_nonneg hρ0 (sq_nonneg q)]
  have hF2 : ((8 + ρ) * P) ^ 2 ≤ 81 * P ^ 2 := by
    have : 0 ≤ (8 + ρ) * P := by positivity
    nlinarith
  nlinarith

/-- Step 2: the cutoff. -/
theorem cutoff_heat {sp Δ : ℝ} (hΔ : |Δ| ≤ |sp|) (hpos : sp ^ 2 < 1) :
    2 * sp * Δ - 2 < 0 := by
  have : sp * Δ ≤ sp ^ 2 := by
    calc sp * Δ ≤ |sp * Δ| := le_abs_self _
      _ = |sp| * |Δ| := abs_mul _ _
      _ ≤ |sp| * |sp| := mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
      _ = sp ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  linarith

/-- Step 3: at a positive maximum of `G = ς χ F` with `χ = φ²`. The maximum gives `0 ≤ HG`. The
product rule gives `HG = χF + ς (χ HF + F Hχ - 2 χ_s F_s)`, with `Hχ ≤ -2φ_s²`, `χ_s = 2φφ_s`, and
`F_s = -F χ_s/χ` (from `G_s = 0`). Together these bound `G`. -/
theorem max_point_bound {ς φ φs F HF Hχ Fs G : ℝ} (hς : 0 < ς) (hς8 : ς ≤ 1 / 8) (hφ : 0 < φ)
    (hφ1 : φ ≤ 1) (hφs : |φs| ≤ 2) (hF : 0 ≤ F) (hHF : HF ≤ -F ^ 2 / 81 + 10 * F)
    (hHχ : Hχ ≤ -2 * φs ^ 2) (hFs : Fs * φ ^ 2 = -F * (2 * φ * φs)) (hG : G = ς * φ ^ 2 * F)
    (hmax : 0 ≤ φ ^ 2 * F + ς * (φ ^ 2 * HF + F * Hχ - 2 * (2 * φ * φs) * Fs)) :
    G ≤ 81 * (1 + 6 * (1 / 8) * 4 + 10 * (1 / 8)) := by
  have hφ2 : 0 < φ ^ 2 := by positivity
  -- the cross term: `-2 χ_s F_s = 8 F φ_s²`
  have hcross : -2 * (2 * φ * φs) * Fs * φ ^ 2 = 8 * F * φs ^ 2 * φ ^ 2 := by
    have : -2 * (2 * φ * φs) * Fs * φ ^ 2 = -2 * (2 * φ * φs) * (Fs * φ ^ 2) := by ring
    rw [this, hFs]; ring
  have hcross' : -2 * (2 * φ * φs) * Fs = 8 * F * φs ^ 2 := by
    have := hcross
    field_simp at this ⊢
    nlinarith [this]
  -- so `0 ≤ φ²F + ς(φ²(-F²/81 + 10F) + 6 F φ_s²)`
  have h1 : 0 ≤ φ ^ 2 * F + ς * (φ ^ 2 * (-F ^ 2 / 81 + 10 * F) + 6 * F * φs ^ 2) := by
    have hFHχ : F * Hχ ≤ F * (-2 * φs ^ 2) := mul_le_mul_of_nonneg_left hHχ hF
    have hφHF : φ ^ 2 * HF ≤ φ ^ 2 * (-F ^ 2 / 81 + 10 * F) := mul_le_mul_of_nonneg_left hHF hφ2.le
    have : φ ^ 2 * HF + F * Hχ - 2 * (2 * φ * φs) * Fs
        ≤ φ ^ 2 * (-F ^ 2 / 81 + 10 * F) + 6 * F * φs ^ 2 := by
      rw [show φ ^ 2 * HF + F * Hχ - 2 * (2 * φ * φs) * Fs
          = φ ^ 2 * HF + F * Hχ + (-2 * (2 * φ * φs) * Fs) by ring, hcross']
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hς.le]
  -- multiply by `ς φ² > 0` and write in terms of `G`
  have h2 : 0 ≤ φ ^ 2 * G + 6 * ς * φs ^ 2 * G + 10 * ς * φ ^ 2 * G - G ^ 2 / 81 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ς * φ ^ 2)
    rw [hG]; nlinarith [this]
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hφs2 : φs ^ 2 ≤ 4 := by
    have := sq_abs φs; nlinarith [abs_nonneg φs]
  have hφ21 : φ ^ 2 ≤ 1 := by nlinarith
  -- `G²/81 ≤ G (φ² + 6ςφ_s² + 10ςφ²) ≤ G · 5.25`
  have h3 : φ ^ 2 + 6 * ς * φs ^ 2 + 10 * ς * φ ^ 2 ≤ 1 + 6 * (1 / 8) * 4 + 10 * (1 / 8) := by
    nlinarith [mul_le_mul hς8 hφs2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8),
      mul_le_mul hς8 hφ21 hφ2.le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  rcases hG0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have : G / 81 ≤ φ ^ 2 + 6 * ς * φs ^ 2 + 10 * ς * φ ^ 2 := by
      have : G ^ 2 / 81 ≤ G * (φ ^ 2 + 6 * ς * φs ^ 2 + 10 * ς * φ ^ 2) := by linarith
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith

/-- The conclusion at `(p, t₁)`: `ς = 1/8`, `φ = 1/2`, so `G = F/32 ≤ 425.25`, and
`P ≤ F/8`; hence `√P ≤ 42`. -/
theorem arc_conclusion {ρ P : ℝ} (hρ0 : 0 ≤ ρ) (hP : 0 ≤ P)
    (hG : 1 / 8 * (1 / 2) ^ 2 * ((8 + ρ) * P) ≤ 81 * (1 + 6 * (1 / 8) * 4 + 10 * (1 / 8))) :
    √P ≤ 42 := by
  have h8 : 8 * P ≤ (8 + ρ) * P := by nlinarith
  have hP' : P ≤ 42 ^ 2 := by nlinarith
  calc √P ≤ √(42 ^ 2) := Real.sqrt_le_sqrt hP'
    _ = 42 := Real.sqrt_sq (by norm_num)

end Untwisting
