import Mathlib

/-!
# Landau's inequality on the line

Used in the proof of `lem:interp` of `untwisting-v5.tex`: if `|f| ≤ A` and `|f''| ≤ B` on `ℝ`,
then `|f'| ≤ 2 √(A B)`. The proof is the paper's. Taylor's theorem gives
`|f'(y)| ≤ 2A/ρ + Bρ/2` for every `ρ > 0`; then optimise in `ρ`.
-/

open Set

namespace Untwisting

/-- If `x ≤ a/ρ + bρ` for every `ρ > 0`, with `a, b ≥ 0`, then `x ≤ 2√(ab)`. -/
lemma le_two_sqrt_of_forall {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ρ > 0, x ≤ a / ρ + b * ρ) : x ≤ 2 * Real.sqrt (a * b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · -- `a = 0`: `x ≤ bρ` for every `ρ > 0`
    simp only [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have := h (x / (2 * (b + 1))) (by positivity)
    rw [zero_div, zero_add, mul_div_assoc', le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · -- `b = 0`: `x ≤ a/ρ` for every `ρ > 0`
    simp only [mul_zero, Real.sqrt_zero]
    by_contra hx
    push Not at hx
    have := h (2 * (a + 1) / x) (by positivity)
    rw [zero_mul, add_zero, div_div_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  -- `a, b > 0`: take `ρ = √(a/b)`
  have hρ : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha' hb')
  have h1 := h _ hρ
  have e1 : a / Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [div_eq_iff hρ.ne', ← Real.sqrt_mul (by positivity)]
    rw [show a * b * (a / b) = a ^ 2 by field_simp, Real.sqrt_sq ha'.le]
  have e2 : b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [show a * b = b ^ 2 * (a / b) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hb'.le]
  linarith

/-- Taylor: `|f(y+ρ) - f(y) - ρ f'(y)| ≤ Bρ²/2` for `ρ ≥ 0`. -/
lemma taylor_two {f f' f'' : ℝ → ℝ} {B : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hB : ∀ x, |f'' x| ≤ B) (y ρ : ℝ) (hρ : 0 ≤ ρ) :
    |f (y + ρ) - f y - ρ * f' y| ≤ B * ρ ^ 2 / 2 := by
  -- `f'` is `B`-Lipschitz
  have hlip : ∀ u v, |f' v - f' u| ≤ B * |v - u| := by
    intro u v
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f') (C := B) (s := univ)
      (fun x _ => (hf' x).differentiableAt)
      (fun x _ => by rw [(hf' x).deriv, Real.norm_eq_abs]; exact hB x) convex_univ
      (mem_univ u) (mem_univ v)
    simpa [Real.norm_eq_abs] using this
  -- `φ_s(h) = Bh²/2 - s (f(y+h) - f(y) - h f'(y))` is monotone on `[0, ∞)` for `s = ±1`
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      0 ≤ B * ρ ^ 2 / 2 - s * (f (y + ρ) - f y - ρ * f' y) := by
    intro s hs
    set φ : ℝ → ℝ := fun h => B * h ^ 2 / 2 - s * (f (y + h) - f y - h * f' y)
    have hφd : ∀ h, HasDerivAt φ (B * h - s * (f' (y + h) - f' y)) h := by
      intro h
      have h1 : HasDerivAt (fun h => f (y + h)) (f' (y + h)) h := (hf (y + h)).comp_const_add y h
      have h2 := ((h1.sub_const (f y)).sub ((hasDerivAt_id' h).mul_const (f' y))).const_mul s
      have h3 : HasDerivAt (fun h : ℝ => B * h ^ 2 / 2) (B * h) h := by
        have := ((hasDerivAt_pow 2 h).const_mul B).div_const 2
        convert this using 1; push_cast; ring
      show HasDerivAt (fun h => B * h ^ 2 / 2 - s * (f (y + h) - f y - h * f' y)) _ h
      exact (h3.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn φ (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun h _ => (hφd h).continuousAt.continuousWithinAt
      · exact fun h _ => (hφd h).differentiableAt.differentiableWithinAt
      · intro h hh
        rw [interior_Ici] at hh
        have hh' : 0 < h := hh
        rw [(hφd h).deriv]
        have hl := hlip y (y + h)
        rw [show y + h - y = h by ring, abs_of_pos hh'] at hl
        rcases hs with rfl | rfl
        · have := (abs_le.mp hl).2; linarith
        · have := (abs_le.mp hl).1; linarith
    have := hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hρ) hρ
    simpa [φ] using this
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- Landau's inequality: if `|f| ≤ A` and `|f''| ≤ B` on `ℝ`, then `|f'| ≤ 2√(AB)`. -/
theorem landau {f f' f'' : ℝ → ℝ} {A B : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |f'' x| ≤ B)
    (y : ℝ) : |f' y| ≤ 2 * Real.sqrt (A * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- `|f'(y)| ≤ 2A/ρ + (B/2)ρ` for every `ρ > 0`
  have hρ : ∀ ρ > 0, |f' y| ≤ (2 * A) / ρ + (B / 2) * ρ := by
    intro ρ hρ
    have ht := taylor_two hf hf' hB y ρ hρ.le
    have h1 := hA (y + ρ)
    have h2 := hA y
    have : |ρ * f' y| ≤ 2 * A + B * ρ ^ 2 / 2 := by
      calc |ρ * f' y| = |(f (y + ρ) - f y) - (f (y + ρ) - f y - ρ * f' y)| := by ring_nf
        _ ≤ |f (y + ρ) - f y| + |f (y + ρ) - f y - ρ * f' y| := abs_sub _ _
        _ ≤ (|f (y + ρ)| + |f y|) + B * ρ ^ 2 / 2 := by gcongr; exact abs_sub _ _
        _ ≤ 2 * A + B * ρ ^ 2 / 2 := by linarith
    rw [abs_mul, abs_of_pos hρ] at this
    rw [div_add' _ _ _ hρ.ne', le_div_iff₀ hρ]
    nlinarith
  have := le_two_sqrt_of_forall (by positivity) (by positivity) hρ
  rwa [show 2 * A * (B / 2) = A * B by ring] at this

end Untwisting
