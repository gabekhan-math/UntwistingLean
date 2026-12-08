import Mathlib

/-!
# The core bound `τ(±d) ≥ 1/(4d)` (`lem:corebound` (iii))

In the linear model `ψ = s + iY` at time `0`, with the normal form `Y(0) = -d`, `Y_s(0) = 0` and
`|Y_ss| ≤ 1` on `|s| ≤ 1/2`: the twist density is `ζ = s Y_s - Y`, `κ² = s² + Y²` and `τ = ζ/κ²`.
Then `τ(±d) ≥ 1/(4d)` when `d ≤ 1/100`.

The proof uses the mean value theorem twice: `|Y_s(t)| ≤ |t|`, hence `|Y(s) + d| ≤ s²`; and
`ζ_s = s Y_ss`, hence `|ζ(s) - d| ≤ s²`. (The paper's `s²/2` is not needed.)
-/

open Set Real

namespace Untwisting

variable {d : ℝ} {Y Y' Y'' : ℝ → ℝ}

/-- The mean value bound on a segment `[0, t]` (either orientation) inside `[-1/2, 1/2]`. -/
lemma mvt_segment {f f' : ℝ → ℝ} {C t : ℝ} (ht : |t| ≤ 1 / 2)
    (hf : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ uIcc 0 t, |f' x| ≤ C) : |f t - f 0| ≤ C * |t| := by
  have hsub : uIcc 0 t ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro x hx
    rcases abs_le.mp ht with ⟨h1, h2⟩
    rw [mem_uIcc] at hx
    constructor <;> rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f')
    (s := uIcc 0 t) (C := C)
    (fun x hx => (hf x (hsub hx)).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx) (convex_uIcc 0 t)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

lemma abs_le_of_mem_uIcc {t x : ℝ} (hx : x ∈ uIcc 0 t) : |x| ≤ |t| := by
  rw [mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

/-- `lem:corebound` (iii). -/
theorem core_tau (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0) (s : ℝ) (hs : s = d ∨ s = -d) :
    1 / (4 * d) ≤ (s * Y' s - Y s) / (s ^ 2 + Y s ^ 2) := by
  have hsd : |s| = d := by rcases hs with rfl | rfl <;> simp [abs_of_pos hd]
  have hs2 : |s| ≤ 1 / 2 := by rw [hsd]; linarith
  have hseg : ∀ x ∈ uIcc 0 s, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro x hx
    have := (abs_le_of_mem_uIcc hx).trans hs2
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  -- `|Y'(x)| ≤ |x|` on `[0, s]`
  have hY'x : ∀ x ∈ uIcc 0 s, |Y' x| ≤ |s| := by
    intro x hx
    have hxs := abs_le_of_mem_uIcc hx
    have hx2 : |x| ≤ 1 / 2 := hxs.trans hs2
    have := mvt_segment (f := Y') (f' := Y'') (C := 1) hx2 hY'
      (fun y hy => hY'' y (by
        have := (abs_le_of_mem_uIcc hy).trans hx2
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩))
    rw [hY'0, sub_zero, one_mul] at this
    exact this.trans hxs
  -- `|Y(s) + d| ≤ d²`
  have hYs : |Y s + d| ≤ d ^ 2 := by
    have := mvt_segment (f := Y) (f' := Y') (C := |s|) hs2 hY hY'x
    rw [hY0, sub_neg_eq_add, hsd] at this
    nlinarith
  -- `ζ' = x Y''`, so `|ζ(s) - d| ≤ d²`
  have hζd : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun x => x * Y' x - Y x) (x * Y'' x) x := by
    intro x hx
    have := ((hasDerivAt_id' x).mul (hY' x hx)).sub (hY x hx)
    exact this.congr_deriv (by ring)
  have hζs : |(s * Y' s - Y s) - d| ≤ d ^ 2 := by
    have := mvt_segment (f := fun x => x * Y' x - Y x) (f' := fun x => x * Y'' x) (C := |s|)
      hs2 hζd (fun x hx => by
        rw [abs_mul]
        have h1 := abs_le_of_mem_uIcc hx
        have h2 := hY'' x (hseg x hx)
        calc |x| * |Y'' x| ≤ |s| * 1 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
          _ = |s| := mul_one _)
    simp only [zero_mul, hY0, zero_sub, neg_neg] at this
    rw [hsd] at this
    nlinarith
  -- conclude: `ζ ≥ d - d²` and `s² + Y² ≤ d² + (d + d²)²`
  have hζlow : d - d ^ 2 ≤ s * Y' s - Y s := by linarith [(abs_le.mp hζs).1]
  have hYlow : |Y s| ≤ d + d ^ 2 := by
    have := abs_sub_abs_le_abs_sub (Y s) (-d)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hd] at this
    linarith
  have hκ2 : s ^ 2 + Y s ^ 2 ≤ d ^ 2 + (d + d ^ 2) ^ 2 := by
    have : s ^ 2 = d ^ 2 := by rw [← sq_abs, hsd]
    have : Y s ^ 2 ≤ (d + d ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hYlow 2
    linarith
  have hκ0 : 0 < s ^ 2 + Y s ^ 2 := by
    have : 0 < s ^ 2 := by rw [← sq_abs, hsd]; positivity
    positivity
  rw [div_le_div_iff₀ (by positivity) hκ0, one_mul]
  have : 0 ≤ d - d ^ 2 := by nlinarith
  calc s ^ 2 + Y s ^ 2 ≤ d ^ 2 + (d + d ^ 2) ^ 2 := hκ2
    _ ≤ (d - d ^ 2) * (4 * d) := by nlinarith
    _ ≤ (s * Y' s - Y s) * (4 * d) := by nlinarith

end Untwisting
