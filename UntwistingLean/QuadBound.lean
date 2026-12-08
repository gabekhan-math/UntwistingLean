import Mathlib
import UntwistingLean.CoreDissipation

/-!
# Sharp normal-form bounds `|Y + d|, |ζ - d| ≤ s²/2`

If `|f'(t)| ≤ |t|` on `[-r, r]`, then `|f(s) - f(0)| ≤ s²/2` there (the functions `s²/2 ∓ (f - f(0))`
are monotone on `[0, s]`). With `f = Y` (using `|Y'(t)| ≤ |t|`) and `f = ζ` (using `ζ' = t Y''`)
this gives the sharp bounds used in the proof of `lem:corebound` (i).
-/

open Set Real

namespace Untwisting

lemma quad_bound_pos {f f' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ x ∈ Icc 0 s, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Icc 0 s, |f' x| ≤ x) :
    |f s - f 0| ≤ s ^ 2 / 2 := by
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → 0 ≤ s ^ 2 / 2 - c * (f s - f 0) := by
    intro c hc
    have hmono : MonotoneOn (fun t => t ^ 2 / 2 - c * (f t - f 0)) (Icc 0 s) := by
      have hd : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => t ^ 2 / 2 - c * (f t - f 0)) (t - c * f' t) t := by
        intro t ht
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          convert this using 1; push_cast; ring
        exact (h1.sub (((hf t ht).sub_const (f 0)).const_mul c)).congr_deriv (by ring)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hd t (interior_subset ht)).deriv]
        have := abs_le.mp (hb t (interior_subset ht))
        rcases hc with rfl | rfl <;> linarith [this.1, this.2]
    have := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    simpa using this
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith

lemma quad_bound {f f' : ℝ → ℝ} {r s : ℝ} (hs : |s| ≤ r)
    (hf : ∀ x ∈ Icc (-r) r, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Icc (-r) r, |f' x| ≤ |x|) :
    |f s - f 0| ≤ s ^ 2 / 2 := by
  rcases le_total 0 s with h0 | h0
  · apply quad_bound_pos h0
    · intro x hx; exact hf x ⟨by linarith [hs, abs_nonneg s, hx.1], by linarith [(abs_le.mp hs).2, hx.2]⟩
    · intro x hx
      have := hb x ⟨by linarith [hs, abs_nonneg s, hx.1], by linarith [(abs_le.mp hs).2, hx.2]⟩
      rwa [abs_of_nonneg hx.1] at this
  · -- reflect
    have := quad_bound_pos (f := fun t => f (-t)) (f' := fun t => -f' (-t)) (s := -s) (by linarith)
      (fun x hx => ((hf (-x) ⟨by linarith [hs, neg_le_abs s, hx.2], by linarith [hx.1, abs_nonneg s,
        hs]⟩).comp x (hasDerivAt_neg x)).congr_deriv (by ring))
      (fun x hx => by
        have := hb (-x) ⟨by linarith [hs, neg_le_abs s, hx.2], by linarith [hx.1, hs, abs_nonneg s]⟩
        rw [abs_neg, abs_of_nonneg hx.1] at this
        rwa [abs_neg])
    simpa using this

variable {d : ℝ} {Y Y' Y'' : ℝ → ℝ}

/-- The sharp normal-form bounds `|Y(s) + d| ≤ s²/2` and `|ζ(s) - d| ≤ s²/2` on `|s| ≤ 1/2`. -/
lemma normal_form_sharp
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0) (s : ℝ) (hs : |s| ≤ 1 / 2) :
    |Y s + d| ≤ s ^ 2 / 2 ∧ |(s * Y' s - Y s) - d| ≤ s ^ 2 / 2 := by
  -- `|Y'(x)| ≤ |x|`
  have hY'b : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y' x| ≤ |x| := by
    intro x hx
    have hx2 : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx.1, hx.2⟩
    have := mvt_segment (f := Y') (f' := Y'') (C := 1) hx2 hY'
      (fun y hy => hY'' y (by
        have := (abs_le_of_mem_uIcc hy).trans hx2
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩))
    rwa [hY'0, sub_zero, one_mul] at this
  constructor
  · have := quad_bound hs hY hY'b
    rwa [hY0, sub_neg_eq_add] at this
  · have hζd : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        HasDerivAt (fun x => x * Y' x - Y x) (x * Y'' x) x := fun x hx =>
      (((hasDerivAt_id' x).mul (hY' x hx)).sub (hY x hx)).congr_deriv (by ring)
    have := quad_bound (f := fun x => x * Y' x - Y x) hs hζd (fun x hx => by
      rw [abs_mul]
      calc |x| * |Y'' x| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (hY'' x hx) (abs_nonneg _)
        _ = |x| := mul_one _)
    simpa [hY0] using this

end Untwisting
