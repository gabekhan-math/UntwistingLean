import Mathlib
import UntwistingLean.Landau

/-!
# Interpolation on short intervals (`lem:interp` (ii), the `h_y` part)

Let `h(y, t)` be defined on `ℝ × I`, `I = [t₀, t₀ + δ]`, with `h(·, t₀) = 0`, and with `|h_t|` and
`|h_yy|` bounded by `K`. Then, with `α = 1/2`:
* `|h_y(y,t) - h_y(y,t')| ≤ 3K |t - t'|^{1/2}` (Landau's inequality for `h(·,t) - h(·,t')`);
* `|h_y| ≤ 3K δ^{1/2}`;
* `|h_y(y,t) - h_y(y',t)| ≤ √6 K δ^{1/4} |y - y'|^{1/2}`. The paper states `6`.

Together these give `‖h_y‖_{E_0(I)} ≤ 12 δ^{(1-α)/2} ‖h‖_{E_1(I)}`, as in the paper. The first
fact used, `|f(y) - f(y')| ≤ (2 sup|f|)^{1/2} (sup|f'|)^{1/2} |y - y'|^{1/2}`, is `holder_half`.
-/

open Set Real

namespace Untwisting

/-- `|f(y) - f(y')| ≤ √(2A · B |y - y'|)` if `|f| ≤ A` and `|f'| ≤ B`. -/
lemma holder_half {f f' : ℝ → ℝ} {A B : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |f' x| ≤ B) (y y' : ℝ) :
    |f y - f y'| ≤ √(2 * A * (B * |y - y'|)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : |f y - f y'| ≤ 2 * A := by
    calc |f y - f y'| ≤ |f y| + |f y'| := abs_sub _ _
      _ ≤ 2 * A := by linarith [hA y, hA y']
  have h2 : |f y - f y'| ≤ B * |y - y'| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := B) (s := univ)
      (fun x _ => (hf x).differentiableAt)
      (fun x _ => by rw [(hf x).deriv, Real.norm_eq_abs]; exact hB x) convex_univ
      (mem_univ y') (mem_univ y)
    simpa [Real.norm_eq_abs] using this
  rw [← Real.sqrt_sq (abs_nonneg (f y - f y'))]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

variable {h hy hyy ht : ℝ → ℝ → ℝ} {t₀ δ K : ℝ}

/-- The time-Hölder bound for `h_y`, by Landau's inequality. -/
theorem hy_time_holder (hK : 0 ≤ K)
    (hdy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → HasDerivAt (fun y => h y t) (hy y t) y)
    (hdyy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → HasDerivAt (fun y => hy y t) (hyy y t) y)
    (hdt : ∀ y t, t ∈ Icc t₀ (t₀ + δ) →
      HasDerivWithinAt (fun t => h y t) (ht y t) (Icc t₀ (t₀ + δ)) t)
    (hbt : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → |ht y t| ≤ K)
    (hbyy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → |hyy y t| ≤ K)
    (y t t' : ℝ) (ht1 : t ∈ Icc t₀ (t₀ + δ)) (ht2 : t' ∈ Icc t₀ (t₀ + δ)) :
    |hy y t - hy y t'| ≤ 3 * K * √|t - t'| := by
  -- `D = h(·,t) - h(·,t')` has `|D| ≤ K|t - t'|` and `|D''| ≤ 2K`
  have hD : ∀ x, |h x t - h x t'| ≤ K * |t - t'| := by
    intro x
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun t => h x t) (f' := fun t => ht x t) (C := K) (s := Icc t₀ (t₀ + δ))
      (fun s hs => hdt x s hs) (fun s hs => by rw [Real.norm_eq_abs]; exact hbt x s hs)
      (convex_Icc _ _) ht2 ht1
    simpa [Real.norm_eq_abs] using this
  have hl := landau (f := fun x => h x t - h x t') (f' := fun x => hy x t - hy x t')
    (f'' := fun x => hyy x t - hyy x t') (A := K * |t - t'|) (B := 2 * K)
    (fun x => (hdy x t ht1).sub (hdy x t' ht2)) (fun x => (hdyy x t ht1).sub (hdyy x t' ht2))
    hD (fun x => by
      calc |hyy x t - hyy x t'| ≤ |hyy x t| + |hyy x t'| := abs_sub _ _
        _ ≤ 2 * K := by linarith [hbyy x t ht1, hbyy x t' ht2]) y
  refine hl.trans ?_
  -- `2 √(2K² |t - t'|) = 2√2 K √|t - t'| ≤ 3K √|t - t'|`
  have e : K * |t - t'| * (2 * K) = K ^ 2 * (2 * |t - t'|) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK, Real.sqrt_mul (by norm_num)]
  have h2 : √2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have : 0 ≤ K * √|t - t'| := by positivity
  nlinarith

/-- `lem:interp` (ii) for `h_y`: the sup bound and the two Hölder bounds. -/
theorem interp_hy (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hdy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → HasDerivAt (fun y => h y t) (hy y t) y)
    (hdyy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → HasDerivAt (fun y => hy y t) (hyy y t) y)
    (hdt : ∀ y t, t ∈ Icc t₀ (t₀ + δ) →
      HasDerivWithinAt (fun t => h y t) (ht y t) (Icc t₀ (t₀ + δ)) t)
    (hbt : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → |ht y t| ≤ K)
    (hbyy : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → |hyy y t| ≤ K)
    (h0 : ∀ y, h y t₀ = 0) :
    (∀ y t, t ∈ Icc t₀ (t₀ + δ) → |hy y t| ≤ 3 * K * √δ) ∧
    (∀ y t t', t ∈ Icc t₀ (t₀ + δ) → t' ∈ Icc t₀ (t₀ + δ) →
      |hy y t - hy y t'| ≤ 3 * K * √|t - t'|) ∧
    (∀ y y' t, t ∈ Icc t₀ (t₀ + δ) →
      |hy y t - hy y' t| ≤ √6 * K * √(√δ) * √|y - y'|) := by
  have ht0 : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
  -- `h_y(·, t₀) = 0`, since `h(·, t₀) = 0`
  have hy0 : ∀ y, hy y t₀ = 0 := by
    intro y
    have h1 := hdy y t₀ ht0
    have h2 : HasDerivAt (fun y => h y t₀) 0 y := by
      simp only [h0]; exact hasDerivAt_const y 0
    exact h1.unique h2
  have htime := fun y t t' h1 h2 => hy_time_holder hK hdy hdyy hdt hbt hbyy y t t' h1 h2
  have hsup : ∀ y t, t ∈ Icc t₀ (t₀ + δ) → |hy y t| ≤ 3 * K * √δ := by
    intro y t ht'
    have := htime y t t₀ ht' ht0
    rw [hy0, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    rw [abs_of_nonneg (by linarith [ht'.1])]; linarith [ht'.2]
  refine ⟨hsup, htime, ?_⟩
  intro y y' t ht'
  have := holder_half (f := fun y => hy y t) (f' := fun y => hyy y t) (A := 3 * K * √δ) (B := K)
    (fun x => hdyy x t ht') (fun x => hsup x t ht') (fun x => hbyy x t ht') y y'
  refine this.trans (le_of_eq ?_)
  have e : 2 * (3 * K * √δ) * (K * |y - y'|) = 6 * K ^ 2 * √δ * |y - y'| := by ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hK]

end Untwisting
