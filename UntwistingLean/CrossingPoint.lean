import Mathlib
import UntwistingLean.Bumps
import UntwistingLean.Persist
import UntwistingLean.Survive

/-!
# Step 3 of `prop:crossing`: each chosen point has a bump, which survives

Material coordinate `x`, time `r`, arclength `S(x, r)` (`S_x = ν > 0`, `S_t = St`). For a
material centre `q`, the window functional of `lem:persist` is
`Π_q(r) = ∫_c^d (1 - (S(x,r) - S(q,r))²/R²)⁺ κ ν dx` and the dissipation inside the window is
`Θ_q(r₁, r₂) = ∫_{r₁}^{r₂} ∫_{|S - S(q)| < R} κ τ² ν dx dr`.

`crossing_point`: let `κτ(p, t) = 84 Λ²` with `Λ ≥ Λ₀ > 0` and `Λ₀⁻² ≤ t`, let `[a, b]` be the arc
`I_t(p, 4/Λ)`, and `R = √(8064 K₀)/Λ₀`. If `K ≤ K₀` and the windows about the points of `[a, b]`
lie inside `[c, d]` and carry at most `K(r)` at the times `r ∈ [t - Λ₀⁻², t]`, then some
`q ∈ [a, b]` and `t₀ ∈ [t - Λ₀⁻², t]` have `Π_q(t) + Θ_q(t₀, t) ≥ 1/2017`.

The only condition not visible in the paper is `K₀ ≥ 1/4032`, used for `1/κ₀ ≤ R` (the bump's
radius `1/(1344 κ₀)` is at most `R/1344`). It holds since `K₀ ≥ K ≥ 2π` (Fenchel).
-/

open MeasureTheory Set intervalIntegral Real

namespace Untwisting

/-- The window functional `Π_q(r)` of `lem:persist`, centred at the material point `q`. -/
noncomputable def winPi (S κ ν : ℝ → ℝ → ℝ) (c d R q r : ℝ) : ℝ :=
  ∫ x in c..d, max (1 - (S x r - S q r) ^ 2 / R ^ 2) 0 * (κ x r * ν x r)

/-- The dissipation `Θ_q(r₁, r₂)` inside the window about `q`. -/
noncomputable def winTheta (S κ τ ν : ℝ → ℝ → ℝ) (c d R q r₁ r₂ : ℝ) : ℝ :=
  ∫ r in r₁..r₂, ∫ x in c..d, {x | 0 < 1 - (S x r - S q r) ^ 2 / R ^ 2}.indicator
    (fun x => κ x r * τ x r ^ 2 * ν x r) x

variable {S St ν κ κs κss τ Qf : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {c d p t Λ Λ₀ K₀ a b : ℝ}

theorem crossing_point (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (ht : Λ₀⁻¹ ^ 2 ≤ t) (hcd : c ≤ d)
    (hK₀ : 1 / 4032 ≤ K₀)
    (hcS : Continuous (Function.uncurry S)) (hcSt : Continuous (Function.uncurry St))
    (hcν : Continuous (Function.uncurry ν)) (hcκ : Continuous (Function.uncurry κ))
    (hcκs : Continuous (Function.uncurry κs)) (hcκss : Continuous (Function.uncurry κss))
    (hcτ : Continuous (Function.uncurry τ)) (hcK : Continuous K)
    (hν : ∀ x r, 0 < ν x r) (hκ : ∀ x r, 0 < κ x r)
    (hxS : ∀ x r, HasDerivAt (fun x => S x r) (ν x r) x)
    (htS : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => S x r) (St x r) r)
    (hxκ : ∀ x r, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x)
    (hxκs : ∀ x r, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x)
    (hF12 : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => κ x r * ν x r)
      ((κss x r - κ x r * τ x r ^ 2) * ν x r) r)
    (hF3 : ∀ r t', r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|)
    (hF4 : ∀ q x r, (S x r - S q r) * (St x r - St q r) ≤ 0)
    (harc : ∀ y t' L, 0 < L → 1 / 8 * L⁻¹ ^ 2 ≤ t' → t' ≤ t →
      (∀ r ∈ Icc (t' - 1 / 8 * L⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < L⁻¹ → κ x r ≤ L) →
      |κs y t'| ≤ 42 * L ^ 2 ∧ Qf y t' ≤ 42 * L ^ 2)
    (hQ : Qf p t = 84 * Λ ^ 2)
    (ha : S a t = S p t - 4 * Λ⁻¹) (hb : S b t = S p t + 4 * Λ⁻¹)
    (hwin : ∀ q ∈ Icc a b, ∀ r ∈ Icc (t - Λ₀⁻¹ ^ 2) t,
      S c r - S q r < -(√(8064 * K₀) * Λ₀⁻¹) ∧ √(8064 * K₀) * Λ₀⁻¹ < S d r - S q r)
    (hKwin : ∀ q ∈ Icc a b, ∀ r ∈ Icc (t - Λ₀⁻¹ ^ 2) t,
      ∫ x in c..d, {x | 0 < 1 - (S x r - S q r) ^ 2 / (√(8064 * K₀) * Λ₀⁻¹) ^ 2}.indicator
        (fun x => κ x r * ν x r) x ≤ K r)
    (hKK₀ : ∀ r ∈ Icc (t - Λ₀⁻¹ ^ 2) t, K r ≤ K₀) :
    ∃ t₀ ∈ Icc (t - Λ₀⁻¹ ^ 2) t, ∃ q ∈ Icc a b,
      1 / 2017 ≤ winPi S κ ν c d (√(8064 * K₀) * Λ₀⁻¹) q t
        + winTheta S κ τ ν c d (√(8064 * K₀) * Λ₀⁻¹) q t₀ t := by
  have hΛpos : 0 < Λ := hΛ₀.trans_le hΛ
  have hK₀pos : 0 < K₀ := by linarith
  have hinv : Λ⁻¹ ≤ Λ₀⁻¹ := inv_anti₀ hΛ₀ hΛ
  have hinv2 : Λ⁻¹ ^ 2 ≤ Λ₀⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
  -- Step 3a: the bump (`lem:bumps`)
  obtain ⟨t₀, ht₀, q, hq, hκ₀, hbump⟩ := bumps (S := S) (κ := κ) (κs := κs) (ν := ν) (Qf := Qf)
    hΛpos (hinv2.trans ht) hcS hcκ (fun x r => (hκ x r).le) hxS hν hxκ hF3 harc hQ ha hb
  have ht₀' : t₀ ∈ Icc (t - Λ₀⁻¹ ^ 2) t := ⟨by linarith [ht₀.1], ht₀.2⟩
  refine ⟨t₀, ht₀', q, hq, ?_⟩
  set R := √(8064 * K₀) * Λ₀⁻¹ with hRdef
  have hRpos : 0 < R := by positivity
  set κ₀ := κ q t₀
  have hκ₀pos : 0 < κ₀ := hκ q t₀
  -- `1/κ₀ ≤ R`: `κ₀ > Λ/√2 ≥ Λ₀/√2` and `√(8064 K₀) ≥ √2`
  have hρR : 1 / (1344 * κ₀) ≤ R / 1344 := by
    have h2 : √2 ≤ √(8064 * K₀) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : 0 < √2 := by positivity
    have h1 : Λ₀ / √2 < κ₀ := lt_of_le_of_lt (div_le_div_of_nonneg_right hΛ hs2.le) hκ₀
    have h3 : 1 / κ₀ ≤ R := by
      rw [div_le_iff₀ hκ₀pos, hRdef]
      have : Λ₀ ≤ √2 * κ₀ := by rw [div_lt_iff₀ hs2] at h1; linarith
      calc (1 : ℝ) = Λ₀ * Λ₀⁻¹ := (mul_inv_cancel₀ hΛ₀.ne').symm
        _ ≤ (√2 * κ₀) * Λ₀⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (√(8064 * K₀) * κ₀) * Λ₀⁻¹ := by gcongr
        _ = √(8064 * K₀) * Λ₀⁻¹ * κ₀ := by ring
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hκ₀pos] at h3
    linarith
  have hρpos : 0 < 1 / (1344 * κ₀) := by positivity
  have hρle : 1 / (1344 * κ₀) ≤ R := by linarith
  -- Step 3b: the bump's weight at time `t₀`
  have ec : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (fun x => f x t₀) :=
    fun hf => hf.comp (continuous_id.prodMk continuous_const)
  have hw0 := hwin q hq t₀ ht₀'
  have hP0 := bump_weight (S := fun x => S x t₀ - S q t₀) (ν := fun x => ν x t₀)
    (κ := fun x => κ x t₀) (c := c) (d := d) (R := R) (lam := κ₀) hcd hκ₀pos hRpos hρR
    (fun x => (hxS x t₀).sub_const _) (fun x => hν x t₀) (ec hcν) (ec hcκ)
    (fun x => (hκ x t₀).le) (fun x hx => hbump x hx) (by linarith [hw0.1]) (by linarith [hw0.2])
  -- Step 3c: persistence over `[t₀, t]`
  have hcSq : Continuous (Function.uncurry fun x r => S x r - S q r) :=
    hcS.sub (hcS.comp (continuous_const.prodMk continuous_snd))
  have hcStq : Continuous (Function.uncurry fun x r => St x r - St q r) :=
    hcSt.sub (hcSt.comp (continuous_const.prodMk continuous_snd))
  have hsub : Icc t₀ t ⊆ Icc (t - Λ₀⁻¹ ^ 2) t := fun r hr => ⟨by linarith [ht₀'.1, hr.1], hr.2⟩
  have hIoo : ∀ {r}, r ∈ Ioo t₀ t → r ∈ Ioo 0 t := fun hr =>
    ⟨by linarith [ht₀'.1, hr.1], hr.2⟩
  have hpers := persist (S := fun x r => S x r - S q r) (St := fun x r => St x r - St q r)
    (ν := ν) (κ := κ) (κs := κs) (κss := κss) (τ := τ) (c := c) (d := d) (R := R) (K := K)
    ht₀.2 hcd hRpos hν hκ hcSq hcStq hcν hcκ hcκs hcκss hcτ hcK
    (fun x r => (hxS x r).sub_const _)
    (fun x r hr => (htS x r (hIoo hr)).sub (htS q r (hIoo hr))) (hF4 q)
    hxκ hxκs (fun x r hr => hF12 x r (hIoo hr)) (fun r hr => hwin q hq r (hsub hr))
    (fun r hr => hKwin q hq r (hsub hr))
  -- Step 3d: `cor:survive`
  have hintK : ∫ r in t₀..t, K r ≤ K₀ * (t - t₀) := by
    have := intervalIntegral.integral_mono_on ht₀.2 (hcK.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (μ := volume) t₀ t) (fun r hr => hKK₀ r (hsub hr))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have := survive (P0 := winPi S κ ν c d R q t₀) (Pt := winPi S κ ν c d R q t)
    (Θ := winTheta S κ τ ν c d R q t₀ t) (intK := ∫ r in t₀..t, K r) (t₀ := t₀) (t := t)
    hK₀pos hΛ₀ rfl hP0 hpers hintK (by linarith [ht₀'.1])
  exact this

end Untwisting
