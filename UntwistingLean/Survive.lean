import Mathlib
import UntwistingLean.Constants

/-!
# Bumps survive (`cor:survive`)

* `bump_weight`: at the time `t₀` of a bump of height `λ` (arc `|S| ≤ ρ`, `ρ = 1/(1344λ)`,
  `κ ≥ λ/2` there) with `ρ ≤ R/1344`, the weighted total curvature satisfies
  `Π(t₀) = ∫ (1 - S²/R²)⁺ κ ds ≥ (1 - 1344⁻²)/1344`.
* `survive`: with `lem:persist` over `[t₀, t]`, `t - t₀ ≤ Λ⁻²`, `K ≤ K₀` and
  `R = √(8064 K₀)/Λ`, the leakage is `1/4032` and `Π(t) + Θ ≥ 1/2017`.
-/

open MeasureTheory Set intervalIntegral Real

namespace Untwisting

/-- The bump at time `t₀`: in a material coordinate with arclength `S` (`S' = ν > 0`) measured
from the bump's centre. -/
theorem bump_weight {S ν κ : ℝ → ℝ} {c d R lam : ℝ} (hcd : c ≤ d) (hlam : 0 < lam)
    (hR : 0 < R) (hρR : 1 / (1344 * lam) ≤ R / 1344)
    (hS : ∀ x, HasDerivAt S (ν x) x) (hν : ∀ x, 0 < ν x) (hcν : Continuous ν)
    (hcκ : Continuous κ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hbump : ∀ x, |S x| ≤ 1 / (1344 * lam) → lam / 2 ≤ κ x)
    (hc : S c < -(1 / (1344 * lam))) (hd : 1 / (1344 * lam) < S d) :
    (1 - 1 / 1344 ^ 2) / 1344 ≤ ∫ x in c..d, max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) := by
  set ρ := 1 / (1344 * lam)
  have hρ : 0 < ρ := by positivity
  have hmono : StrictMono S := strictMono_of_deriv_pos (fun x => by rw [(hS x).deriv]; exact hν x)
  have hScont : Continuous S := continuous_iff_continuousAt.mpr fun x => (hS x).continuousAt
  -- the bump arc `[a', b']`, where `S = ±ρ`
  obtain ⟨a', ha', hSa⟩ := intermediate_value_Ioo hcd hScont.continuousOn ⟨hc, by linarith⟩
  obtain ⟨b', hb', hSb⟩ := intermediate_value_Ioo hcd hScont.continuousOn ⟨by linarith, hd⟩
  have hab : a' ≤ b' := (hmono.lt_iff_lt.mp (by rw [hSa, hSb]; linarith)).le
  -- the integrand is nonnegative, so restrict to the bump
  have hF0 : ∀ x, 0 ≤ max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) :=
    fun x => mul_nonneg (le_max_right _ _) (mul_nonneg (hκ0 x) (hν x).le)
  have hcF : Continuous (fun x => max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x)) :=
    ((continuous_const.sub ((hScont.pow 2).div_const _)).max continuous_const).mul (hcκ.mul hcν)
  have hsub : ∫ x in a'..b', max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x)
      ≤ ∫ x in c..d, max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) :=
    intervalIntegral.integral_mono_interval ha'.1.le hab hb'.2.le
      (Filter.Eventually.of_forall hF0) (hcF.intervalIntegrable _ _)
  refine le_trans ?_ hsub
  -- on the bump, the integrand is at least `(1 - 1344⁻²) (λ/2) ν`
  have hpt : ∀ x ∈ Icc a' b', (1 - 1 / 1344 ^ 2) * (lam / 2) * ν x
      ≤ max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) := by
    intro x hx
    have hSx : |S x| ≤ ρ := by
      rw [abs_le]
      exact ⟨by rw [← hSa]; exact hmono.monotone hx.1, by rw [← hSb]; exact hmono.monotone hx.2⟩
    have hw : 1 - 1 / 1344 ^ 2 ≤ 1 - S x ^ 2 / R ^ 2 := by
      have h1 : S x ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSx 2
      have h2 : ρ ^ 2 ≤ (R / 1344) ^ 2 := pow_le_pow_left₀ hρ.le hρR 2
      have : S x ^ 2 / R ^ 2 ≤ 1 / 1344 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc S x ^ 2 ≤ (R / 1344) ^ 2 := h1.trans h2
          _ = 1 / 1344 ^ 2 * R ^ 2 := by ring
      linarith
    have hκx := hbump x hSx
    have hνx := hν x
    calc (1 - 1 / 1344 ^ 2) * (lam / 2) * ν x ≤ (1 - S x ^ 2 / R ^ 2) * (κ x * ν x) := by
          rw [mul_assoc]
          exact mul_le_mul hw (mul_le_mul_of_nonneg_right hκx hνx.le) (by positivity)
            (by norm_num at hw ⊢; linarith)
      _ ≤ max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hκ0 x) hνx.le)
  have hm : ∫ x in a'..b', (1 - 1 / 1344 ^ 2) * (lam / 2) * ν x
      ≤ ∫ x in a'..b', max (1 - S x ^ 2 / R ^ 2) 0 * (κ x * ν x) :=
    intervalIntegral.integral_mono_on hab ((continuous_const.mul hcν).intervalIntegrable _ _)
      (hcF.intervalIntegrable _ _) hpt
  -- `∫_{a'}^{b'} ν = S(b') - S(a') = 2ρ`
  have hν2 : ∫ x in a'..b', ν x = 2 * ρ := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hS x) (hcν.intervalIntegrable _ _), hSa, hSb]
    ring
  rw [intervalIntegral.integral_const_mul, hν2] at hm
  have e : (1 - 1 / 1344 ^ 2) * (lam / 2) * (2 * ρ) = (1 - 1 / 1344 ^ 2) / 1344 := by
    simp only [ρ]; field_simp
  linarith

/-- `cor:survive`: the bump survives to time `t`, up to the dissipation inside its window. -/
theorem survive {P0 Pt Θ intK K₀ Λ R t₀ t : ℝ} (hK₀ : 0 < K₀) (hΛ : 0 < Λ)
    (hR : R = Real.sqrt (8064 * K₀) * Λ⁻¹)
    (hbump : (1 - 1 / 1344 ^ 2) / 1344 ≤ P0)
    (hpersist : P0 - 2 / R ^ 2 * intK - Θ ≤ Pt)
    (hK : intK ≤ K₀ * (t - t₀)) (htt : t - t₀ ≤ Λ⁻¹ ^ 2) :
    1 / 2017 ≤ Pt + Θ := by
  have hR2 : R ^ 2 = 8064 * K₀ * Λ⁻¹ ^ 2 := by
    rw [hR, mul_pow, Real.sq_sqrt (by positivity)]
  have hRpos : 0 < R ^ 2 := by rw [hR2]; positivity
  -- the leakage `(2/R²) ∫ K ≤ 2 K₀ Λ⁻² / R² = 1/4032`
  have hleak : 2 / R ^ 2 * intK ≤ 1 / 4032 := by
    have h1 : intK ≤ K₀ * Λ⁻¹ ^ 2 := hK.trans (mul_le_mul_of_nonneg_left htt hK₀.le)
    calc 2 / R ^ 2 * intK ≤ 2 / R ^ 2 * (K₀ * Λ⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4032 := by rw [hR2]; field_simp; ring
  have := survive_const
  linarith

end Untwisting
