import Mathlib
import UntwistingLean.ArcLipschitz

/-!
# Point picking: large twist forces a curvature bump (`lem:bumps`)

Material coordinate `x`, time `r`, arclength `S(x, r)` (strictly increasing in `x`, `S_x = ν`).
Distances along the curve shrink in time (F3). The interior estimate `prop:arc` is a hypothesis
`harc`, at every scale `L`: if `κ ≤ L` on the arcs of radius `1/L` about `y` throughout the
last `L⁻²/8` units of time before `t'`, then `|κ_s|(y, t') ≤ 42L²` and `κτ(y, t') ≤ 42L²`.

Suppose `κτ(p, t) = 84Λ²`, `t ≥ Λ⁻²`, and the arc `I_t(p, 4/Λ)` is `[a, b]`. Then there are
`t₀ ∈ [t - Λ⁻², t]` and `q₀ ∈ [a, b]` with `κ₀ = κ(q₀, t₀) > Λ/√2`, and `κ ≥ κ₀/2` on the arc of
radius `1/(1344 κ₀)` about `q₀` at time `t₀`: a bump of height `κ₀`.
-/

open Set Filter Topology Real

namespace Untwisting

variable {S κ κs ν Qf : ℝ → ℝ → ℝ} {p t Λ a b : ℝ}

set_option maxHeartbeats 1000000 in
theorem bumps (hΛ : 0 < Λ) (ht : Λ⁻¹ ^ 2 ≤ t)
    (hcS : Continuous (Function.uncurry S)) (hcκ : Continuous (Function.uncurry κ))
    (hκ0 : ∀ x r, 0 ≤ κ x r)
    (hxS : ∀ x r, HasDerivAt (fun x => S x r) (ν x r) x) (hν : ∀ x r, 0 < ν x r)
    (hxκ : ∀ x r, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x)
    (hF3 : ∀ r t', r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|)
    (harc : ∀ y t' L, 0 < L → 1 / 8 * L⁻¹ ^ 2 ≤ t' → t' ≤ t →
      (∀ r ∈ Icc (t' - 1 / 8 * L⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < L⁻¹ → κ x r ≤ L) →
      |κs y t'| ≤ 42 * L ^ 2 ∧ Qf y t' ≤ 42 * L ^ 2)
    (hQ : Qf p t = 84 * Λ ^ 2)
    (ha : S a t = S p t - 4 * Λ⁻¹) (hb : S b t = S p t + 4 * Λ⁻¹) :
    ∃ t₀ ∈ Icc (t - Λ⁻¹ ^ 2) t, ∃ q₀ ∈ Icc a b, Λ / √2 < κ q₀ t₀ ∧
      ∀ y, |S y t₀ - S q₀ t₀| ≤ 1 / (1344 * κ q₀ t₀) → κ q₀ t₀ / 2 ≤ κ y t₀ := by
  have hl : 0 < Λ⁻¹ := inv_pos.mpr hΛ
  have hlΛ : Λ * Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ.ne'
  have hmono : ∀ r, StrictMono (fun x => S x r) := fun r =>
    strictMono_of_deriv_pos (fun x => by rw [(hxS x r).deriv]; exact hν x r)
  -- (F3) for ordered points, without absolute values
  have hF3' : ∀ r t', r ≤ t' → ∀ x y, x ≤ y → S y t' - S x t' ≤ S y r - S x r := by
    intro r t' hrt x y hxy
    have h := hF3 r t' hrt y x
    rw [abs_of_nonneg (sub_nonneg.mpr ((hmono t').monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr ((hmono r).monotone hxy))] at h
    exact h
  have hab : a < b := (hmono t).lt_iff_lt.mp (by rw [ha, hb]; linarith)
  -- Step 1: large `κτ` forces `κ > Λ` near `p`, shortly before `t`
  obtain ⟨r₁, hr₁, x₁, hx₁, hκx₁⟩ : ∃ r₁ ∈ Icc (t - 1 / 8 * Λ⁻¹ ^ 2) t, ∃ x₁,
      |S x₁ r₁ - S p r₁| < Λ⁻¹ ∧ Λ < κ x₁ r₁ := by
    by_contra hno
    push Not at hno
    have := (harc p t Λ hΛ (by nlinarith [sq_nonneg Λ⁻¹]) le_rfl (fun r hr x hx => hno r hr x hx)).2
    rw [hQ] at this
    nlinarith [sq_pos_of_pos hΛ]
  -- Step 2: the parabolic distance to the boundary of the box, and the maximiser of `κ 𝔡`
  set T₀ := t - Λ⁻¹ ^ 2
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ → ℝ → ℝ, δ = fun x r => min (S x r - S a r) (S b r - S x r) :=
    ⟨_, rfl⟩
  obtain ⟨𝔡, h𝔡def⟩ : ∃ 𝔡 : ℝ → ℝ → ℝ, 𝔡 = fun x r => min (δ x r) (√(8 * (r - T₀))) := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun q => κ q.1 q.2 * 𝔡 q.1 q.2 := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hfdef, h𝔡def, hδdef]
    exact hcκ.mul ((((hcS.comp (continuous_fst.prodMk continuous_snd)).sub
    (hcS.comp (continuous_const.prodMk continuous_snd))).min
    ((hcS.comp (continuous_const.prodMk continuous_snd)).sub
      (hcS.comp (continuous_fst.prodMk continuous_snd)))).min
    ((continuous_const.mul (continuous_snd.sub continuous_const)).sqrt))
  set K := Icc a b ×ˢ Icc T₀ t
  have hT₀t : T₀ ≤ t := by simp only [T₀]; nlinarith [sq_nonneg Λ⁻¹]
  obtain ⟨⟨q₀, t₀⟩, hmK, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(a, t), ⟨left_mem_Icc.mpr hab.le, right_mem_Icc.mpr hT₀t⟩⟩ hfc.continuousOn
  obtain ⟨hq₀, ht₀⟩ := hmK
  -- `x₁` is in the box, and `f(x₁, r₁) > 2`
  have hx₁t : |S x₁ t - S p t| < Λ⁻¹ := (hF3 r₁ t hr₁.2 x₁ p).trans_lt hx₁
  have hx₁ab : x₁ ∈ Icc a b := by
    rw [abs_lt] at hx₁t
    exact ⟨((hmono t).lt_iff_lt.mp (by rw [ha]; linarith)).le,
      ((hmono t).lt_iff_lt.mp (by rw [hb]; linarith)).le⟩
  have hr₁K : r₁ ∈ Icc T₀ t := ⟨by simp only [T₀]; nlinarith [hr₁.1, sq_nonneg Λ⁻¹], hr₁.2⟩
  have hδx₁ : 3 * Λ⁻¹ ≤ δ x₁ r₁ := by
    rw [abs_lt] at hx₁t
    have h1 := hF3' r₁ t hr₁.2 a x₁ hx₁ab.1
    have h2 := hF3' r₁ t hr₁.2 x₁ b hx₁ab.2
    rw [hδdef]; apply le_min <;> linarith
  have hsq7 : √7 * Λ⁻¹ ≤ √(8 * (r₁ - T₀)) := by
    rw [show √7 * Λ⁻¹ = √(7 * Λ⁻¹ ^ 2) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hl.le]]
    apply Real.sqrt_le_sqrt; simp only [T₀]; nlinarith [hr₁.1]
  have h7 : √7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7' : 2 < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf₁ : 2 < f (x₁, r₁) := by
    rw [hfdef]
    have h𝔡 : √7 * Λ⁻¹ ≤ 𝔡 x₁ r₁ := by rw [h𝔡def]; exact le_min (by nlinarith) hsq7
    calc (2 : ℝ) < √7 := h7'
      _ = Λ * (√7 * Λ⁻¹) := by rw [mul_comm Λ, mul_assoc, mul_comm Λ⁻¹, hlΛ, mul_one]
      _ ≤ κ x₁ r₁ * 𝔡 x₁ r₁ := mul_le_mul hκx₁.le h𝔡 (by positivity) (hκ0 _ _)
  set κ₀ := κ q₀ t₀
  set 𝔡₀ := 𝔡 q₀ t₀
  have hf₀ : 2 < κ₀ * 𝔡₀ := by
    have := hf₁.trans_le (hmax ⟨hx₁ab, hr₁K⟩); rw [hfdef] at this; exact this
  have h𝔡t : 𝔡₀ ≤ √(8 * (t₀ - T₀)) := by simp only [𝔡₀, h𝔡def]; exact min_le_right _ _
  have h𝔡8 : 𝔡₀ ≤ √8 * Λ⁻¹ := by
    refine h𝔡t.trans ?_
    rw [show √8 * Λ⁻¹ = √(8 * Λ⁻¹ ^ 2) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hl.le]]
    apply Real.sqrt_le_sqrt; simp only [T₀]; nlinarith [ht₀.2]
  have hκ₀0 : 0 < κ₀ := by
    by_contra h; push Not at h
    have := le_antisymm h (hκ0 q₀ t₀)
    rw [this, zero_mul] at hf₀; linarith
  have h𝔡₀0 : 0 < 𝔡₀ := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h hκ₀0.le
    linarith
  have hκ₀Λ : Λ / √2 < κ₀ := by
    have h8 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hs2 : 0 < √2 := by positivity
    rw [div_lt_iff₀ hs2]
    have : 2 < κ₀ * (2 * √2 * Λ⁻¹) := hf₀.trans_le (by rw [← h8]; exact mul_le_mul_of_nonneg_left h𝔡8 hκ₀0.le)
    have h3 : κ₀ * (2 * √2 * Λ⁻¹) * Λ = 2 * (κ₀ * √2) := by
      rw [show κ₀ * (2 * √2 * Λ⁻¹) * Λ = 2 * (κ₀ * √2) * (Λ⁻¹ * Λ) by ring, inv_mul_cancel₀ hΛ.ne',
        mul_one]
    nlinarith
  have hroom : 2 / κ₀ < 𝔡₀ := by rw [div_lt_iff₀ hκ₀0]; linarith
  -- Step 3: near the maximiser, `κ ≤ 2κ₀`
  have hδ₀ : 𝔡₀ ≤ δ q₀ t₀ := by simp only [𝔡₀, h𝔡def]; exact min_le_left _ _
  have hstep3 : ∀ q r, |S q t₀ - S q₀ t₀| < 3 / (8 * κ₀) →
      r ∈ Icc (t₀ - 1 / (128 * κ₀ ^ 2)) t₀ → κ q r ≤ 2 * κ₀ := by
    intro q r hq hr
    have h38 : 3 / (8 * κ₀) < 3 / 16 * 𝔡₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have := hroom; rw [div_lt_iff₀ hκ₀0] at this; nlinarith
    rw [abs_lt] at hq
    have hδa : 𝔡₀ ≤ S q₀ t₀ - S a t₀ := hδ₀.trans (by rw [hδdef]; exact min_le_left _ _)
    have hδb : 𝔡₀ ≤ S b t₀ - S q₀ t₀ := hδ₀.trans (by rw [hδdef]; exact min_le_right _ _)
    have hqa : a ≤ q := ((hmono t₀).lt_iff_lt.mp (by linarith)).le
    have hqb : q ≤ b := ((hmono t₀).lt_iff_lt.mp (by linarith)).le
    -- space: `δ(q, r) ≥ δ(q, t₀) ≥ (13/16) 𝔡₀`
    have hδq : 13 / 16 * 𝔡₀ ≤ δ q r := by
      have h1 := hF3' r t₀ hr.2 a q hqa
      have h2 := hF3' r t₀ hr.2 q b hqb
      rw [hδdef]; apply le_min <;> linarith
    -- time: `8(r - T₀) ≥ (63/64) 𝔡₀²`
    have hκ2 : 1 / (16 * κ₀ ^ 2) < 𝔡₀ ^ 2 / 64 := by
      have : 2 / κ₀ < 𝔡₀ := hroom
      have h4 : (2 / κ₀) ^ 2 < 𝔡₀ ^ 2 := pow_lt_pow_left₀ this (by positivity) (by norm_num)
      rw [div_pow] at h4
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ (by positivity)] at h4
      nlinarith
    have h𝔡sq : 𝔡₀ ^ 2 ≤ 8 * (t₀ - T₀) := by
      have := pow_le_pow_left₀ h𝔡₀0.le h𝔡t 2
      rwa [Real.sq_sqrt (by linarith [ht₀.1])] at this
    have htime : 63 / 64 * 𝔡₀ ^ 2 ≤ 8 * (r - T₀) := by
      have : 8 * (r - T₀) = 8 * (t₀ - T₀) - 8 * (t₀ - r) := by ring
      have hr8 : 8 * (t₀ - r) ≤ 1 / (16 * κ₀ ^ 2) := by
        have e : 8 * (1 / (128 * κ₀ ^ 2)) = 1 / (16 * κ₀ ^ 2) := by field_simp; ring
        linarith [hr.1]
      linarith
    have hrK : r ∈ Icc T₀ t := ⟨by have := sq_nonneg 𝔡₀; linarith, hr.2.trans ht₀.2⟩
    have htq : 1 / 2 * 𝔡₀ ≤ √(8 * (r - T₀)) := by
      rw [show 1 / 2 * 𝔡₀ = √((1 / 2 * 𝔡₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have e : (1 / 2 * 𝔡₀) ^ 2 = 1 / 4 * 𝔡₀ ^ 2 := by ring
      rw [e]; have := sq_nonneg 𝔡₀; linarith
    have h𝔡q : 1 / 2 * 𝔡₀ ≤ 𝔡 q r := by rw [h𝔡def]; exact le_min (by linarith) htq
    have hfq : f (q, r) ≤ f (q₀, t₀) := hmax (show (q, r) ∈ K from ⟨⟨hqa, hqb⟩, hrK⟩)
    rw [hfdef] at hfq
    -- `κ(q, r) 𝔡(q, r) ≤ κ₀ 𝔡₀` and `𝔡(q, r) ≥ 𝔡₀/2`
    by_contra hcon; push Not at hcon
    have h1 : κ q r * (1 / 2 * 𝔡₀) ≤ κ q r * 𝔡 q r := mul_le_mul_of_nonneg_left h𝔡q (hκ0 q r)
    have h2 : 2 * κ₀ * (1 / 2 * 𝔡₀) < κ q r * (1 / 2 * 𝔡₀) :=
      mul_lt_mul_of_pos_right hcon (by positivity)
    have hfq' : κ q r * 𝔡 q r ≤ κ₀ * 𝔡₀ := hfq
    have e : 2 * κ₀ * (1 / 2 * 𝔡₀) = κ₀ * 𝔡₀ := by ring
    linarith
  -- Step 4: the interior estimate at scale `4κ₀`
  have hT₀0 : 0 ≤ T₀ := by simp only [T₀]; linarith
  have hstep4 : ∀ y, |S y t₀ - S q₀ t₀| < 1 / (8 * κ₀) → |κs y t₀| ≤ 672 * κ₀ ^ 2 := by
    intro y hy
    have hL : 0 < 4 * κ₀ := by positivity
    have hinv : (4 * κ₀)⁻¹ = 1 / (4 * κ₀) := (one_div _).symm
    have e1 : 1 / 8 * (4 * κ₀)⁻¹ ^ 2 = 1 / (128 * κ₀ ^ 2) := by field_simp; ring
    have htime : 1 / 8 * (4 * κ₀)⁻¹ ^ 2 ≤ t₀ := by
      have h𝔡sq : 𝔡₀ ^ 2 ≤ 8 * (t₀ - T₀) := by
        have := pow_le_pow_left₀ h𝔡₀0.le h𝔡t 2
        rwa [Real.sq_sqrt (by linarith [ht₀.1])] at this
      have hk2 : 0 < κ₀ ^ 2 := by positivity
      have h4 : 4 < 𝔡₀ ^ 2 * κ₀ ^ 2 := by
        have := pow_lt_pow_left₀ hroom (by positivity) two_ne_zero
        rw [div_pow, div_lt_iff₀ hk2] at this; linarith
      have h6 : 𝔡₀ ^ 2 * κ₀ ^ 2 ≤ 8 * (t₀ - T₀) * κ₀ ^ 2 := mul_le_mul_of_nonneg_right h𝔡sq hk2.le
      have h7 : 8 * (t₀ - T₀) * κ₀ ^ 2 ≤ 8 * t₀ * κ₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hk2.le
      rw [e1, div_le_iff₀ (by positivity)]
      linarith
    have := (harc y t₀ (4 * κ₀) hL htime ht₀.2 (fun r hr x hx => by
      have h1 : |S x t₀ - S y t₀| ≤ |S x r - S y r| := hF3 r t₀ hr.2 x y
      have h2 : |S x t₀ - S q₀ t₀| < 3 / (8 * κ₀) := by
        calc |S x t₀ - S q₀ t₀| ≤ |S x t₀ - S y t₀| + |S y t₀ - S q₀ t₀| := abs_sub_le _ _ _
          _ < 1 / (4 * κ₀) + 1 / (8 * κ₀) := by rw [← hinv]; linarith
          _ = 3 / (8 * κ₀) := by field_simp; ring
      have hr' : r ∈ Icc (t₀ - 1 / (128 * κ₀ ^ 2)) t₀ := by
        refine ⟨?_, hr.2⟩
        have := hr.1; rw [e1] at this; exact this
      have := hstep3 x r h2 hr'
      linarith)).1
    calc |κs y t₀| ≤ 42 * (4 * κ₀) ^ 2 := this
      _ = 672 * κ₀ ^ 2 := by ring
  -- Step 5: the bump
  refine ⟨t₀, ⟨ht₀.1, ht₀.2⟩, q₀, hq₀, hκ₀Λ, fun y hy => ?_⟩
  have hρ : 1 / (1344 * κ₀) < 1 / (8 * κ₀) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hlip := lipschitz_arclength (κ := fun x => κ x t₀) (κs := fun x => κs x t₀)
    (S := fun x => S x t₀) (ν := fun x => ν x t₀) (C := 672 * κ₀ ^ 2) (x₀ := q₀) (y := y)
    (fun x => hxκ x t₀) (fun x => hxS x t₀) (fun x => hν x t₀) (fun z hz => by
      apply hstep4
      have : |S z t₀ - S q₀ t₀| ≤ |S y t₀ - S q₀ t₀| := by
        rw [mem_uIcc] at hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr ((hmono t₀).monotone h1)),
            abs_of_nonneg (sub_nonneg.mpr ((hmono t₀).monotone (h1.trans h2)))]
          linarith [(hmono t₀).monotone h2]
        · rw [abs_of_nonpos (sub_nonpos.mpr ((hmono t₀).monotone h2)),
            abs_of_nonpos (sub_nonpos.mpr ((hmono t₀).monotone (h1.trans h2)))]
          linarith [(hmono t₀).monotone h1]
      linarith)
  have hC : 672 * κ₀ ^ 2 * |S y t₀ - S q₀ t₀| ≤ κ₀ / 2 := by
    calc 672 * κ₀ ^ 2 * |S y t₀ - S q₀ t₀| ≤ 672 * κ₀ ^ 2 * (1 / (1344 * κ₀)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = κ₀ / 2 := by field_simp; ring
  have := (abs_le.mp (hlip.trans hC)).1
  linarith

end Untwisting
