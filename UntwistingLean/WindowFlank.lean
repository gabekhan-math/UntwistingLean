import Mathlib
import UntwistingLean.WindowII
import UntwistingLean.Flank

/-!
# One flank of the Dirichlet bound in a window (`lem:static` (ii); Window Theorem (b))

In the normal form `ψ(0) = -id`, `ψ'(0) = b`, `|ψ''| ≤ A` (with `ψ''` continuous, as in a
holomorphic window), on the side `[y₁, y'']`, `y₁ = d/b`, the hypotheses of `lem:oneflank` hold
with `A = 83` and `δ = A y''/b`, given the outer endpoint bound `ζ(y'') ≤ 41 bd` (the output of
`lem:parity` with `Q_e(y'') < 20d`) and `δ, A d/b² ≤ 1/1000`:
* length: `κ ≥ b y (1 - δ/2)`, so `∫ 1/κ ≤ (1 + δ) Ξ/b`, `Ξ = log(y''/y₁)`;
* inner endpoint: `κ(y₁) ≤ (√2 + ε/2) d`, `ζ(y₁) ≥ (1 - 1.6 ε) bd`, `ε = A d/b²`;
* outer endpoint: `τ(y'') ≤ 41 d/(b y''² (1 - δ/2)²)`;
so `τ(y₁)/τ(y'') ≥ (y''/y₁)²/83`, and `∫ κ (τ'/τ)² ≥ b(4Ξ - 4 log 83)/(1 + δ)`.
The torsion is `τ = ζ/κ²`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

/-- The torsion `τ = ζ/κ²` and its derivative. -/
noncomputable def tauW (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ := (star (ψ x) * ψ' x).im / ‖ψ x‖ ^ 2

noncomputable def tauW' (ψ ψ' ψ'' : ℝ → ℂ) (x : ℝ) : ℝ :=
  ((star (ψ x) * ψ'' x).im * ‖ψ x‖ ^ 2
    - (star (ψ x) * ψ' x).im * (2 * (star (ψ x) * ψ' x).re)) / (‖ψ x‖ ^ 2) ^ 2

lemma hasDerivAt_tauW {ψ ψ' ψ'' : ℝ → ℂ} {x : ℝ} (h1 : HasDerivAt ψ (ψ' x) x)
    (h2 : HasDerivAt ψ' (ψ'' x) x) (hx : ψ x ≠ 0) :
    HasDerivAt (tauW ψ ψ') (tauW' ψ ψ' ψ'' x) x :=
  (hasDerivAt_zeta h1 h2).div (hasDerivAt_normSq h1) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))

set_option maxHeartbeats 4000000 in
/-- `lem:static` (ii), one side. -/
theorem flank_window {ψ ψ' ψ'' : ℝ → ℂ} {A b d y'' : ℝ} (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hy : d / b < y'') (hyℓ : y'' ≤ b / (4 * A)) (hδ : A * y'' / b ≤ 1 / 1000)
    (hε : A * d / b ^ 2 ≤ 1 / 1000)
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (h2c : ContinuousOn ψ'' (Icc (-(b / (4 * A))) (b / (4 * A))))
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ))
    (hζ : ∀ y ∈ Icc (d / b) y'', 0 < (star (ψ y) * ψ' y).im)
    (hout : (star (ψ y'') * ψ' y'').im ≤ 41 * b * d)
    (hΞ : log 83 ≤ 2 * log (y'' / (d / b))) :
    b / (1 + A * y'' / b) * (4 * log (y'' / (d / b)) - 4 * log 83)
      ≤ ∫ x in (d / b)..y'', ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2 := by
  set ℓ := b / (4 * A)
  set y₁ := d / b
  set δ := A * y'' / b
  set ε := A * d / b ^ 2
  have hy₁ : 0 < y₁ := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hsub : Icc y₁ y'' ⊆ Icc (-ℓ) ℓ := Icc_subset_Icc (by linarith) hyℓ
  have hy''0 : 0 < y'' := hy₁.trans hy
  have hδ0 : 0 ≤ δ := by positivity
  have hq : 0 < 1 - δ / 2 := by linarith
  have hqne : 1 - δ / 2 ≠ 0 := hq.ne'
  have hε0 : 0 ≤ ε := by positivity
  have hdb : d ≤ b ^ 2 / (32 * A) := by
    rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)] at hε; nlinarith
  -- `κ ≥ b x (1 - δ/2)` on the side
  have hκlow : ∀ x ∈ Icc y₁ y'', b * x * (1 - δ / 2) ≤ ‖ψ x‖ := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hy₁ hx.1
    have hT := normal_taylor hℓ0 h1 h2 hB hψ0 hψ'0 (hsub hx)
    have hk := norm_le_insert' (-((d : ℂ) * Complex.I) + (x : ℂ) * (b : ℂ)) (ψ x)
    rw [norm_model, norm_sub_rev] at hk
    have hρ : b * x ≤ √(b ^ 2 * x ^ 2 + d ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg d]
    have hAx : A * x ^ 2 / 2 ≤ b * x * (δ / 2) := by
      have : A * x ^ 2 ≤ A * x * y'' := by
        have := mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ A * x)
        linarith [show A * x ^ 2 = A * x * x by ring]
      have e : b * x * (δ / 2) = A * x * y'' / 2 := by simp only [δ]; field_simp
      linarith
    linarith
  have hκpos : ∀ x ∈ Icc y₁ y'', 0 < ‖ψ x‖ := fun x hx =>
    lt_of_lt_of_le (mul_pos (mul_pos hb (lt_of_lt_of_le hy₁ hx.1)) hq) (hκlow x hx)
  -- continuity
  have hψc : ContinuousOn ψ (Icc y₁ y'') := fun x hx => (h1 x (hsub hx)).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (Icc y₁ y'') := fun x hx => (h2 x (hsub hx)).continuousAt.continuousWithinAt
  have hψ''c : ContinuousOn ψ'' (Icc y₁ y'') := h2c.mono hsub
  have hκc : ContinuousOn (fun x => ‖ψ x‖) (Icc y₁ y'') := hψc.norm
  have hκ2ne : ∀ x ∈ Icc y₁ y'', ‖ψ x‖ ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hκpos x hx).ne'
  have hζc : ContinuousOn (fun x => (star (ψ x) * ψ' x).im) (Icc y₁ y'') :=
    Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ'c)
  have hτc : ContinuousOn (tauW ψ ψ') (Icc y₁ y'') := hζc.div (hκc.pow 2) hκ2ne
  have hτ'c : ContinuousOn (tauW' ψ ψ' ψ'') (Icc y₁ y'') := by
    refine ContinuousOn.div ?_ ((hκc.pow 2).pow 2) fun x hx => pow_ne_zero 2 (hκ2ne x hx)
    exact ((Complex.continuous_im.comp_continuousOn (hψc.star.mul hψ''c)).mul (hκc.pow 2)).sub
      (hζc.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hψc.star.mul hψ'c))))
  have hτpos : ∀ x ∈ Icc y₁ y'', 0 < tauW ψ ψ' x := fun x hx =>
    div_pos (hζ x hx) (pow_pos (hκpos x hx) 2)
  have hτd : ∀ x ∈ Ioo y₁ y'', HasDerivAt (tauW ψ ψ') (tauW' ψ ψ' ψ'' x) x := fun x hx =>
    hasDerivAt_tauW (h1 x (hsub (Ioo_subset_Icc_self hx))) (h2 x (hsub (Ioo_subset_Icc_self hx)))
      (norm_pos_iff.1 (hκpos x (Ioo_subset_Icc_self hx)))
  -- the length condition
  have hlen : ∫ x in y₁..y'', 1 / ‖ψ x‖ ≤ (1 + δ) * log (y'' / y₁) / b := by
    have hcI : ContinuousOn (fun x => (1 + δ) / b * x⁻¹) (Icc y₁ y'') := fun x hx =>
      (continuousAt_const.mul (continuousAt_inv₀ (lt_of_lt_of_le hy₁ hx.1).ne')).continuousWithinAt
    have hmono := integral_mono_on (f := fun x => 1 / ‖ψ x‖) hy.le
      ((continuousOn_const.div hκc fun x hx => (hκpos x hx).ne').intervalIntegrable_of_Icc hy.le)
      (hcI.intervalIntegrable_of_Icc (μ := volume) hy.le) (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hy₁ hx.1
        have h := hκlow x hx
        show 1 / ‖ψ x‖ ≤ (1 + δ) / b * x⁻¹
        rw [div_le_iff₀ (hκpos x hx)]
        have h3 : 1 ≤ (1 + δ) * (1 - δ / 2) := by nlinarith
        calc (1 : ℝ) ≤ (1 + δ) * (1 - δ / 2) := h3
          _ = (1 + δ) / b * x⁻¹ * (b * x * (1 - δ / 2)) := by field_simp
          _ ≤ (1 + δ) / b * x⁻¹ * ‖ψ x‖ :=
              mul_le_mul_of_nonneg_left h (by positivity))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy₁ (hy₁.trans hy)] at hmono
    calc _ ≤ _ := hmono
      _ = (1 + δ) * log (y'' / y₁) / b := by ring
  -- the endpoint ratio
  have hy₁mem : y₁ ∈ Icc y₁ y'' := ⟨le_rfl, hy.le⟩
  have hy''mem : y'' ∈ Icc y₁ y'' := ⟨hy.le, le_rfl⟩
  have hratio : (83 : ℝ)⁻¹ * (y'' / y₁) ^ 2 ≤ tauW ψ ψ' y₁ / tauW ψ ψ' y'' := by
    -- inner endpoint
    have hζ1 : (1 - 1.6 * ε) * (b * d) ≤ (star (ψ y₁) * ψ' y₁).im := by
      have h := zeta_dev_right (φ := ψ) hℓ0 hA.le hb hd h1 h2 hB hψ0 hψ'0 hy₁.le (hsub hy₁mem).2
      have e : A * (d * y₁ + b * y₁ ^ 2 / 2 + A * y₁ ^ 3 / 6) = ε * (1.5 + ε / 6) * (b * d) := by
        simp only [y₁, ε]; field_simp; ring
      rw [e] at h
      have h3 : ε * (1.5 + ε / 6) ≤ 1.6 * ε := by nlinarith
      have hbd : 0 < b * d := by positivity
      have := mul_le_mul_of_nonneg_right h3 hbd.le
      linarith [(abs_le.1 h).1]
    have hκ1 : ‖ψ y₁‖ ≤ (√2 + ε / 2) * d := by
      have hT := normal_taylor hℓ0 h1 h2 hB hψ0 hψ'0 (hsub hy₁mem)
      have hk := norm_le_insert' (ψ y₁) (-((d : ℂ) * Complex.I) + (y₁ : ℂ) * (b : ℂ))
      rw [norm_model] at hk
      have e1 : √(b ^ 2 * y₁ ^ 2 + d ^ 2) = √2 * d := by
        have : b ^ 2 * y₁ ^ 2 + d ^ 2 = 2 * d ^ 2 := by simp only [y₁]; field_simp; ring
        rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq hd.le]
      have e2 : A * y₁ ^ 2 / 2 = ε / 2 * d := by simp only [y₁, ε]; field_simp
      rw [e1] at hk; rw [e2] at hT
      linarith
    -- outer endpoint
    have hκ'' := hκlow y'' hy''mem
    have hκ''0 : 0 < b * y'' * (1 - δ / 2) := mul_pos (mul_pos hb hy''0) hq
    have hτ1 : (1 - 1.6 * ε) * b / ((√2 + ε / 2) ^ 2 * d) ≤ tauW ψ ψ' y₁ := by
      unfold tauW
      have hk0 := hκpos y₁ hy₁mem
      have hk2 : ‖ψ y₁‖ ^ 2 ≤ ((√2 + ε / 2) * d) ^ 2 := pow_le_pow_left₀ hk0.le hκ1 2
      calc (1 - 1.6 * ε) * b / ((√2 + ε / 2) ^ 2 * d)
          = (1 - 1.6 * ε) * (b * d) / ((√2 + ε / 2) * d) ^ 2 := by field_simp
        _ ≤ (star (ψ y₁) * ψ' y₁).im / ((√2 + ε / 2) * d) ^ 2 :=
            div_le_div_of_nonneg_right hζ1 (by positivity)
        _ ≤ (star (ψ y₁) * ψ' y₁).im / ‖ψ y₁‖ ^ 2 :=
            div_le_div_of_nonneg_left (hζ y₁ hy₁mem).le (by positivity) hk2
    have hτ2 : tauW ψ ψ' y'' ≤ 41 * b * d / (b * y'' * (1 - δ / 2)) ^ 2 := by
      unfold tauW
      have hk2 : (b * y'' * (1 - δ / 2)) ^ 2 ≤ ‖ψ y''‖ ^ 2 := pow_le_pow_left₀ hκ''0.le hκ'' 2
      calc (star (ψ y'') * ψ' y'').im / ‖ψ y''‖ ^ 2 ≤ 41 * b * d / ‖ψ y''‖ ^ 2 :=
            div_le_div_of_nonneg_right hout (by positivity)
        _ ≤ 41 * b * d / (b * y'' * (1 - δ / 2)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hk2
    have hτ2pos := hτpos y'' hy''mem
    rw [le_div_iff₀ hτ2pos]
    -- `(1/83)(y''/y₁)² τ(y'') ≤ τ(y₁)`
    have h5 : √2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hnum : 41 * (√2 + ε / 2) ^ 2 ≤ 83 * ((1 - 1.6 * ε) * (1 - δ / 2) ^ 2) := by
      have : √2 + ε / 2 ≤ 1.41472 := by linarith
      have h6 : (√2 + ε / 2) ^ 2 ≤ 1.41472 ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      have h7 : (1 - 1.6 / 1000) * (1 - 1 / 2000) ^ 2 ≤ (1 - 1.6 * ε) * (1 - δ / 2) ^ 2 := by
        apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
          (by norm_num) (by linarith)
      nlinarith
    calc (83 : ℝ)⁻¹ * (y'' / y₁) ^ 2 * tauW ψ ψ' y''
        ≤ (83 : ℝ)⁻¹ * (y'' / y₁) ^ 2 * (41 * b * d / (b * y'' * (1 - δ / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hτ2 (by positivity)
      _ = 41 * b / (83 * d * (1 - δ / 2) ^ 2) := by
          simp only [y₁]; field_simp
      _ ≤ (1 - 1.6 * ε) * b / ((√2 + ε / 2) ^ 2 * d) := by
          rw [div_le_div_iff₀ (mul_pos (by positivity) (pow_pos hq 2)) (by positivity)]
          have hbd : 0 < b * d := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hnum hbd.le]
      _ ≤ tauW ψ ψ' y₁ := hτ1
  exact oneflank hy₁ hy hb hδ0 (by norm_num) hΞ hκc (fun x hx => hκpos x hx) hτc hτpos hτd hτ'c
    hlen hratio

end Untwisting
