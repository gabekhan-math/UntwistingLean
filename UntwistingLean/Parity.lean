import Mathlib
import UntwistingLean.MonotoneArc

/-!
# Parity (`lem:parity`)

At one time, write `ψ = X + iY` with `X = by + R_X`, `Y = -d + R_Y`, `R(0) = R'(0) = 0`,
`|R''| ≤ A`, `|R'''| ≤ A₃` on `[-ℓ, ℓ]`. Then `ζ = XY' - YX' = bQ + dR_X' + Quad` with
`Q = yY' - Y`, and the even part of `Quad` is fourth order:
`|Quad_e| ≤ (5/6) A A₃ y⁴`. Consequently, if `ζ(±y) > 0`,
* (i) `Q_e ≥ -(½ d A₃ y² + A A₃ y⁴)/b`;
* (ii) `ζ(±y) ≤ ζ(y) + ζ(-y) ≤ 2bQ_e + d A₃ y² + 2 A A₃ y⁴`.

The three one-variable bounds (`R_bounds`): `|R| ≤ Ay²/2`, `|R'| ≤ A|y|`,
`|R'(y) + R'(-y)| ≤ A₃ y²` and `|R(y) - R(-y)| ≤ A₃ |y|³/3`.
-/

open Set Real

namespace Untwisting

/-- Real Taylor bounds from the complex ones. -/
lemma real_taylor2 {f f' f'' : ℝ → ℝ} {A ℓ : ℝ} (h1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt f' (f'' t) t) (hA : ∀ t ∈ Icc (-ℓ) ℓ, |f'' t| ≤ A)
    {c y : ℝ} (hc : c ∈ Icc (-ℓ) ℓ) (hy : y ∈ Icc (-ℓ) ℓ) :
    |f y - f c - (y - c) * f' c| ≤ A * (y - c) ^ 2 / 2 ∧ |f' y - f' c| ≤ A * |y - c| := by
  have k1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt (fun t => (f t : ℂ)) (f' t : ℂ) t :=
    fun t ht => (h1 t ht).ofReal_comp
  have k2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt (fun t => (f' t : ℂ)) (f'' t : ℂ) t :=
    fun t ht => (h2 t ht).ofReal_comp
  have k3 : ∀ t ∈ Icc (-ℓ) ℓ, ‖(f'' t : ℂ)‖ ≤ A := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hA t ht
  have a := taylor2 (ψ := fun t => (f t : ℂ)) (ψ' := fun t => (f' t : ℂ)) k1 k2 k3 hc hy
  have b' := deriv_lip (ψ' := fun t => (f' t : ℂ)) k2 k3 hc hy
  constructor
  · have e : (f y : ℂ) - (f c : ℂ) - ((y - c : ℝ) : ℂ) * (f' c : ℂ) = ((f y - f c - (y - c) * f' c : ℝ) : ℂ) := by
      push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at a
  · have e : (f' y : ℂ) - (f' c : ℂ) = ((f' y - f' c : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at b'

/-- The one-variable bounds for a remainder `R` with `R(0) = R'(0) = 0`. -/
lemma R_bounds {R R' R'' R''' : ℝ → ℝ} {A A₃ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt R (R' t) t) (h2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt R' (R'' t) t)
    (h3 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt R'' (R''' t) t)
    (hA : ∀ t ∈ Icc (-ℓ) ℓ, |R'' t| ≤ A) (hA₃ : ∀ t ∈ Icc (-ℓ) ℓ, |R''' t| ≤ A₃)
    (hR0 : R 0 = 0) (hR'0 : R' 0 = 0) {y : ℝ} (hy : y ∈ Icc (-ℓ) ℓ) :
    |R y| ≤ A * y ^ 2 / 2 ∧ |R' y| ≤ A * |y| ∧ |R' y + R' (-y)| ≤ A₃ * y ^ 2 ∧
      |R y - R (-y)| ≤ A₃ * |y| ^ 3 / 3 := by
  have h0 : (0 : ℝ) ∈ Icc (-ℓ) ℓ := ⟨by linarith, hℓ⟩
  have hmem : ∀ t ∈ Icc (-ℓ) ℓ, -t ∈ Icc (-ℓ) ℓ := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨t1, t2⟩ := real_taylor2 h1 h2 hA h0 hy
  rw [hR0, hR'0] at t1
  rw [hR'0] at t2
  simp only [sub_zero, mul_zero] at t1 t2
  -- `g(t) = R'(t) + R'(-t)`: `g(0) = g'(0) = 0`, `|g''| ≤ 2A₃`
  have g1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt (fun t => R' t + R' (-t)) (R'' t - R'' (-t)) t :=
    fun t ht => ((h2 t ht).add ((h2 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t))).congr_deriv
      (by simp; ring)
  have g2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt (fun t => R'' t - R'' (-t)) (R''' t + R''' (-t)) t :=
    fun t ht => ((h3 t ht).sub ((h3 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t))).congr_deriv
      (by simp)
  have g3 : ∀ t ∈ Icc (-ℓ) ℓ, |R''' t + R''' (-t)| ≤ 2 * A₃ := fun t ht =>
    (abs_add_le _ _).trans (by linarith [hA₃ t ht, hA₃ (-t) (hmem t ht)])
  obtain ⟨u1, -⟩ := real_taylor2 g1 g2 g3 h0 hy
  simp only [neg_zero, hR'0, add_zero, sub_self, mul_zero, sub_zero] at u1
  have hg : ∀ t ∈ Icc (-ℓ) ℓ, |R' t + R' (-t)| ≤ A₃ * t ^ 2 := fun t ht => by
    obtain ⟨v1, -⟩ := real_taylor2 g1 g2 g3 h0 ht
    simp only [neg_zero, hR'0, add_zero, sub_self, mul_zero, sub_zero] at v1
    linarith
  refine ⟨t1, t2, by linarith, ?_⟩
  -- `h(t) = R(t) - R(-t)` is odd with `h' = g`, so integrate `|g| ≤ A₃ t²` from `0`
  have key : ∀ s, 0 ≤ s → s ≤ ℓ → |R s - R (-s)| ≤ A₃ * s ^ 3 / 3 := by
    intro s hs0 hsℓ
    have hsub : Icc 0 s ⊆ Icc (-ℓ) ℓ := Icc_subset_Icc (by linarith) hsℓ
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => R t - R (-t)) (f' := fun t => R' t + R' (-t))
      (B := fun t => A₃ * t ^ 3 / 3) (B' := fun t => A₃ * t ^ 2) (a := 0) (b := s)
      (fun t ht => (((h1 t (hsub ht)).sub ((h1 (-t) (hmem t (hsub ht))).scomp t
        (hasDerivAt_neg' t))).continuousAt).continuousWithinAt)
      (fun t ht => (((h1 t (hsub (Ico_subset_Icc_self ht))).sub ((h1 (-t)
        (hmem t (hsub (Ico_subset_Icc_self ht)))).scomp t (hasDerivAt_neg' t))).congr_deriv
        (by simp)).hasDerivWithinAt)
      (by simp [hR0])
      (fun t => by
        have := ((hasDerivAt_pow 3 t).const_mul A₃).div_const 3
        refine this.congr_deriv ?_; push_cast; ring)
      (fun t ht => by
        rw [Real.norm_eq_abs]; exact hg t (hsub (Ico_subset_Icc_self ht)))
    have := this ⟨hs0, le_rfl⟩
    simpa [Real.norm_eq_abs] using this
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]; exact key y hy0 hy.2
  · have := key (-y) (by linarith) (by linarith [hy.1])
    rw [neg_neg, abs_sub_comm] at this
    rw [abs_of_nonpos hy0]
    calc |R y - R (-y)| ≤ A₃ * (-y) ^ 3 / 3 := this
      _ = A₃ * (-y) ^ 3 / 3 := rfl

set_option maxHeartbeats 2000000 in
/-- `lem:parity`: `|ζ(y) + ζ(-y) - 2bQ_e(y)| ≤ d A₃ y² + (5/3) A A₃ y⁴`, where
`ζ = XY' - YX'`, `X = bt + R_X`, `Y = -d + R_Y`, `Q_e = y Y_e' - Y_e`. -/
theorem parity {RX RX₁ RX₂ RX₃ RY RY₁ RY₂ RY₃ : ℝ → ℝ} {A A₃ ℓ b d : ℝ} (hℓ : 0 ≤ ℓ)
    (hA : 0 ≤ A) (hA₃ : 0 ≤ A₃) (hd : 0 ≤ d)
    (hx1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RX (RX₁ t) t) (hx2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RX₁ (RX₂ t) t)
    (hx3 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RX₂ (RX₃ t) t)
    (hy1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RY (RY₁ t) t) (hy2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RY₁ (RY₂ t) t)
    (hy3 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt RY₂ (RY₃ t) t)
    (hxA : ∀ t ∈ Icc (-ℓ) ℓ, |RX₂ t| ≤ A) (hxA₃ : ∀ t ∈ Icc (-ℓ) ℓ, |RX₃ t| ≤ A₃)
    (hyA : ∀ t ∈ Icc (-ℓ) ℓ, |RY₂ t| ≤ A) (hyA₃ : ∀ t ∈ Icc (-ℓ) ℓ, |RY₃ t| ≤ A₃)
    (hx0 : RX 0 = 0) (hx'0 : RX₁ 0 = 0) (hy0 : RY 0 = 0) (hy'0 : RY₁ 0 = 0)
    {y : ℝ} (hy : y ∈ Icc (-ℓ) ℓ) :
    |((b * y + RX y) * RY₁ y - (-d + RY y) * (b + RX₁ y))
        + ((b * (-y) + RX (-y)) * RY₁ (-y) - (-d + RY (-y)) * (b + RX₁ (-y)))
        - 2 * b * (y * ((RY₁ y - RY₁ (-y)) / 2) - (-d + (RY y + RY (-y)) / 2))|
      ≤ d * A₃ * y ^ 2 + 5 / 3 * A * A₃ * y ^ 4 := by
  have hmy : -y ∈ Icc (-ℓ) ℓ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨ax1, ax2, ax3, ax4⟩ := R_bounds hℓ hx1 hx2 hx3 hxA hxA₃ hx0 hx'0 hy
  obtain ⟨bx1, bx2, -, -⟩ := R_bounds hℓ hx1 hx2 hx3 hxA hxA₃ hx0 hx'0 hmy
  obtain ⟨ay1, ay2, ay3, ay4⟩ := R_bounds hℓ hy1 hy2 hy3 hyA hyA₃ hy0 hy'0 hy
  obtain ⟨by1, by2, -, -⟩ := R_bounds hℓ hy1 hy2 hy3 hyA hyA₃ hy0 hy'0 hmy
  rw [abs_neg] at bx2 by2
  have hy2 : (-y) ^ 2 = y ^ 2 := by ring
  rw [hy2] at bx1 by1
  set Xe := (RX y + RX (-y)) / 2
  set Xo := (RX y - RX (-y)) / 2
  set Xe' := (RX₁ y - RX₁ (-y)) / 2
  set Xo' := (RX₁ y + RX₁ (-y)) / 2
  set Ye := (RY y + RY (-y)) / 2
  set Yo := (RY y - RY (-y)) / 2
  set Ye' := (RY₁ y - RY₁ (-y)) / 2
  set Yo' := (RY₁ y + RY₁ (-y)) / 2
  have e : ((b * y + RX y) * RY₁ y - (-d + RY y) * (b + RX₁ y))
        + ((b * (-y) + RX (-y)) * RY₁ (-y) - (-d + RY (-y)) * (b + RX₁ (-y)))
        - 2 * b * (y * ((RY₁ y - RY₁ (-y)) / 2) - (-d + (RY y + RY (-y)) / 2))
      = 2 * d * Xo' + 2 * (Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe') := by
    simp only [Xe, Xo, Xe', Xo', Ye, Yo, Ye', Yo']; ring
  rw [e]
  have hay : |y| ^ 2 = y ^ 2 := sq_abs y
  have bXe : |Xe| ≤ A * y ^ 2 / 2 := by
    simp only [Xe]; rw [abs_div, abs_two]; linarith [abs_add_le (RX y) (RX (-y))]
  have bYe : |Ye| ≤ A * y ^ 2 / 2 := by
    simp only [Ye]; rw [abs_div, abs_two]; linarith [abs_add_le (RY y) (RY (-y))]
  have bXe' : |Xe'| ≤ A * |y| := by
    simp only [Xe']; rw [abs_div, abs_two]; linarith [abs_sub (RX₁ y) (RX₁ (-y))]
  have bYe' : |Ye'| ≤ A * |y| := by
    simp only [Ye']; rw [abs_div, abs_two]; linarith [abs_sub (RY₁ y) (RY₁ (-y))]
  have bXo' : |Xo'| ≤ A₃ * y ^ 2 / 2 := by
    simp only [Xo']; rw [abs_div, abs_two]; linarith
  have bYo' : |Yo'| ≤ A₃ * y ^ 2 / 2 := by
    simp only [Yo']; rw [abs_div, abs_two]; linarith
  have bXo : |Xo| ≤ A₃ * |y| ^ 3 / 6 := by
    simp only [Xo]; rw [abs_div, abs_two]; linarith
  have bYo : |Yo| ≤ A₃ * |y| ^ 3 / 6 := by
    simp only [Yo]; rw [abs_div, abs_two]; linarith
  have hy4 : |y| ^ 4 = y ^ 4 := by rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, hay]; ring
  have p1 : |Xe * Yo'| ≤ A * y ^ 2 / 2 * (A₃ * y ^ 2 / 2) := by
    rw [abs_mul]; exact mul_le_mul bXe bYo' (abs_nonneg _) (by positivity)
  have p2 : |Xo * Ye'| ≤ A₃ * |y| ^ 3 / 6 * (A * |y|) := by
    rw [abs_mul]; exact mul_le_mul bXo bYe' (abs_nonneg _) (by positivity)
  have p3 : |Ye * Xo'| ≤ A * y ^ 2 / 2 * (A₃ * y ^ 2 / 2) := by
    rw [abs_mul]; exact mul_le_mul bYe bXo' (abs_nonneg _) (by positivity)
  have p4 : |Yo * Xe'| ≤ A₃ * |y| ^ 3 / 6 * (A * |y|) := by
    rw [abs_mul]; exact mul_le_mul bYo bXe' (abs_nonneg _) (by positivity)
  have p5 : |2 * d * Xo'| ≤ 2 * d * (A₃ * y ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * d)]
    exact mul_le_mul_of_nonneg_left bXo' (by positivity)
  have e2 : A₃ * |y| ^ 3 / 6 * (A * |y|) = A * A₃ * y ^ 4 / 6 := by rw [← hy4]; ring
  rw [e2] at p2 p4
  have hq : |Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe'|
      ≤ |Xe * Yo'| + |Xo * Ye'| + |Ye * Xo'| + |Yo * Xe'| := by
    have := abs_sub (Xe * Yo' + Xo * Ye' - Ye * Xo') (Yo * Xe')
    have := abs_sub (Xe * Yo' + Xo * Ye') (Ye * Xo')
    have := abs_add_le (Xe * Yo') (Xo * Ye')
    linarith
  calc |2 * d * Xo' + 2 * (Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe')|
      ≤ |2 * d * Xo'| + |2 * (Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe')| := abs_add_le _ _
    _ = |2 * d * Xo'| + 2 * |Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe'| := by
        rw [abs_mul 2 (Xe * Yo' + Xo * Ye' - Ye * Xo' - Yo * Xe'), abs_two]
    _ ≤ d * A₃ * y ^ 2 + 5 / 3 * A * A₃ * y ^ 4 := by nlinarith

/-- `lem:parity` (i) and (ii) from the even-part bound: if `ζ(y), ζ(-y) > 0`, then
`b Q_e ≥ -(½ d A₃ y² + A A₃ y⁴)` and `ζ(±y) ≤ 2bQ_e + d A₃ y² + 2 A A₃ y⁴`. -/
theorem parity_cor {zp zm bQ d A A₃ y : ℝ} (hA : 0 ≤ A) (hA₃ : 0 ≤ A₃)
    (hp : 0 < zp) (hm : 0 < zm)
    (h : |zp + zm - 2 * bQ| ≤ d * A₃ * y ^ 2 + 5 / 3 * A * A₃ * y ^ 4) :
    -(1 / 2 * d * A₃ * y ^ 2 + A * A₃ * y ^ 4) ≤ bQ ∧
      zp ≤ 2 * bQ + d * A₃ * y ^ 2 + 2 * A * A₃ * y ^ 4 ∧
      zm ≤ 2 * bQ + d * A₃ * y ^ 2 + 2 * A * A₃ * y ^ 4 := by
  have h4 : 0 ≤ A * A₃ * y ^ 4 := by positivity
  have h1 := (abs_le.1 h).1
  have h2 := (abs_le.1 h).2
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Untwisting
