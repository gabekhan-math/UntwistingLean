import Mathlib

/-!
# Horizontally separated zeros of a twisted curvature lie above the axis (`lem:horiz`)

On the real segment, with `ψ = φ ∏_j (ξ - z_j)` and `z_j = x_j + i y_j`,
`Im(ψ'/ψ) = ∑_j y_j/|ξ - z_j|² + Im(φ'/φ)` (`im_logDeriv_prod`; this is (eq:twist), since
`ν τ = ∂_ξ arg ψ = Im(ψ'/ψ)`). If the zeros are horizontally separated by `g`, have heights
`|y_j| ≤ ȳ` with `(k-1) ȳ²/g² ≤ 1/4` and `|Im(φ'/φ)| ≤ h_*` with `h_* ȳ ≤ 1/4`, and the
twist is positive at the points `x_j`, then every `y_j > 0` (`horiz`). At a zero below the axis
its own Lorentzian contributes `1/y_j ≤ -1/ȳ`, which the others cannot compensate.
-/

open Complex

namespace Untwisting

/-- `Im (ξ - z)⁻¹ = y/((ξ - x)² + y²)`. -/
lemma im_inv_real_sub (ξ : ℝ) (z : ℂ) :
    ((ξ : ℂ) - z)⁻¹.im = z.im / ((ξ - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

/-- The derivative of `∏_{i ∈ s} (w - z_i)` away from the `z_i`. -/
lemma hasDerivAt_prod_sub {ι : Type*} (s : Finset ι) (z : ι → ℂ) {w : ℂ}
    (hw : ∀ i ∈ s, w ≠ z i) :
    HasDerivAt (fun v => ∏ i ∈ s, (v - z i))
      ((∏ i ∈ s, (w - z i)) * ∑ i ∈ s, (w - z i)⁻¹) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const w (1 : ℂ)
  | insert a s ha ih =>
    have hwa : w - z a ≠ 0 := sub_ne_zero.2 (hw a (Finset.mem_insert_self a s))
    have h2 := ((hasDerivAt_id' w).sub_const (z a)).mul
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine h2.congr_deriv ?_
    field_simp

/-- The key inequality: at the real part of a zero below the axis the twist is negative. -/
lemma twist_neg_at_low_zero {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {j : ι} (hj : j ∈ s)
    {g yb hs Q : ℝ} (hg : 0 < g) (hsep : ∀ i ∈ s, i ≠ j → g ≤ |x j - x i|)
    (hy : ∀ i ∈ s, |y i| ≤ yb) (hk : ((s.card : ℝ) - 1) * yb ^ 2 / g ^ 2 ≤ 1 / 4)
    (hhs : hs * yb ≤ 1 / 4) (hQ : Q ≤ hs) (hyj : y j < 0) :
    (∑ i ∈ s, y i / ((x j - x i) ^ 2 + y i ^ 2)) + Q < 0 := by
  classical
  have hyb : 0 < yb := lt_of_lt_of_le (abs_pos.2 hyj.ne) (hy j hj)
  have hyj' : -yb ≤ y j := by have := hy j hj; rw [abs_le] at this; linarith
  rw [← Finset.add_sum_erase s _ hj]
  -- the own term is `1/y_j ≤ -1/ȳ`
  have hown : y j / ((x j - x j) ^ 2 + y j ^ 2) ≤ -(1 / yb) := by
    have e : y j / ((x j - x j) ^ 2 + y j ^ 2) = 1 / y j := by
      rw [sub_self, zero_pow two_ne_zero, zero_add]
      have : y j ≠ 0 := hyj.ne
      field_simp
    rw [e, div_le_iff_of_neg hyj]
    have e2 : -(1 / yb) * y j = -y j / yb := by ring
    rw [e2, div_le_one hyb]
    linarith
  -- each other term is at most `ȳ/g²`
  have hg2 : 0 < g ^ 2 := by positivity
  have hother : ∀ i ∈ s.erase j, y i / ((x j - x i) ^ 2 + y i ^ 2) ≤ yb / g ^ 2 := by
    intro i hi
    obtain ⟨hij, his⟩ := Finset.mem_erase.1 hi
    have hd : g ^ 2 ≤ (x j - x i) ^ 2 := by
      rw [← sq_abs (x j - x i)]
      exact pow_le_pow_left₀ hg.le (hsep i his hij) 2
    rcases le_or_gt (y i) 0 with hyi | hyi
    · have : y i / ((x j - x i) ^ 2 + y i ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hyi (by positivity)
      have : 0 ≤ yb / g ^ 2 := by positivity
      linarith
    · calc y i / ((x j - x i) ^ 2 + y i ^ 2) ≤ y i / (x j - x i) ^ 2 :=
            div_le_div_of_nonneg_left hyi.le (lt_of_lt_of_le hg2 hd)
              (le_add_of_nonneg_right (sq_nonneg _))
        _ ≤ yb / g ^ 2 := by
            have := hy i his
            rw [abs_of_pos hyi] at this
            exact div_le_div₀ hyb.le this hg2 hd
  have hsum : ∑ i ∈ s.erase j, y i / ((x j - x i) ^ 2 + y i ^ 2)
      ≤ ((s.card : ℝ) - 1) * (yb / g ^ 2) := by
    have := Finset.sum_le_card_nsmul (s.erase j) _ _ hother
    rw [Finset.card_erase_of_mem hj, nsmul_eq_mul] at this
    have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨j, hj⟩
    rw [Nat.cast_sub h1, Nat.cast_one] at this
    exact this
  -- `(k - 1) ȳ/g² ≤ 1/(4ȳ)` and `h_* ≤ 1/(4ȳ)`
  have h1 : ((s.card : ℝ) - 1) * (yb / g ^ 2) ≤ 1 / 4 / yb := by
    rw [le_div_iff₀ hyb]
    calc ((s.card : ℝ) - 1) * (yb / g ^ 2) * yb = ((s.card : ℝ) - 1) * yb ^ 2 / g ^ 2 := by ring
      _ ≤ 1 / 4 := hk
  have h2 : hs ≤ 1 / 4 / yb := by rw [le_div_iff₀ hyb]; exact hhs
  have h3 : -(1 / yb) + 1 / 4 / yb + 1 / 4 / yb < 0 := by
    have : -(1 / yb) + 1 / 4 / yb + 1 / 4 / yb = -(1 / 2 / yb) := by ring
    rw [this, neg_lt_zero]; positivity
  linarith

/-- `lem:horiz`: horizontally separated zeros of a twisted `ψ = φ ∏ (ξ - z_j)` lie above the
axis. -/
theorem horiz {ι : Type*} (s : Finset ι) (z : ι → ℂ) (φ : ℂ → ℂ) {g yb hs : ℝ} (hg : 0 < g)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g ≤ |(z j).re - (z i).re|)
    (hy : ∀ i ∈ s, |(z i).im| ≤ yb) (hk : ((s.card : ℝ) - 1) * yb ^ 2 / g ^ 2 ≤ 1 / 4)
    (hhs : hs * yb ≤ 1 / 4)
    (hφ : ∀ j ∈ s, DifferentiableAt ℂ φ ((z j).re) ∧ φ ((z j).re) ≠ 0 ∧
      (deriv φ ((z j).re) / φ ((z j).re)).im ≤ hs)
    (hreal : ∀ j ∈ s, (z j).im ≠ 0)
    (htw : ∀ j ∈ s, 0 < (deriv (fun w => φ w * ∏ i ∈ s, (w - z i)) ((z j).re)
      / (φ ((z j).re) * ∏ i ∈ s, (((z j).re : ℂ) - z i))).im) :
    ∀ j ∈ s, 0 < (z j).im := by
  intro j hj
  by_contra hle
  have hyj : (z j).im < 0 := lt_of_le_of_ne (not_lt.1 hle) (hreal j hj)
  obtain ⟨hφd, hφ0, hφQ⟩ := hφ j hj
  have htwj := htw j hj
  set ξ : ℝ := (z j).re
  have hw : ∀ i ∈ s, (ξ : ℂ) ≠ z i := fun i hi h => by
    apply hreal i hi
    rw [← h, Complex.ofReal_im]
  have hP0 : ∏ i ∈ s, ((ξ : ℂ) - z i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hw i hi)
  have hd : HasDerivAt (fun w => φ w * ∏ i ∈ s, (w - z i)) _ (ξ : ℂ) :=
    hφd.hasDerivAt.mul (hasDerivAt_prod_sub s z hw)
  have e : deriv (fun w => φ w * ∏ i ∈ s, (w - z i)) ξ / (φ ξ * ∏ i ∈ s, ((ξ : ℂ) - z i))
      = deriv φ ξ / φ ξ + ∑ i ∈ s, ((ξ : ℂ) - z i)⁻¹ := by
    rw [hd.deriv]
    field_simp
  rw [e, Complex.add_im, Complex.im_sum] at htwj
  simp only [im_inv_real_sub] at htwj
  have := twist_neg_at_low_zero s (fun i => (z i).re) (fun i => (z i).im) hj hg
    (fun i hi hij => hsep i hi j hj hij) hy hk hhs hφQ hyj
  linarith

end Untwisting
