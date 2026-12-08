import Mathlib
import UntwistingLean.CoreIIPointwise
import UntwistingLean.QuadBound

/-!
# The static bound on the weighted dissipation (`lem:corebound` (i))

In the linear model with the normal form `Y(0) = -d`, `Y_s(0) = 0`, `|Y_ss| ≤ 1` on `|s| ≤ 1/2`,
twisted (`ζ > 0`), with `L = log(1/d)`, `L ≥ 11` and `L³ d ≤ 0.016` (both hold for `d ≤ 10⁻⁵`), and a
threshold `θ ≤ 1/2` with `θ² L ≤ 1`:
`∫_{|s| < θ} κ τ² (log u - 2)⁺ ds ≤ 6 log(1/d) + 3`.
Since `κ ≥ |s|`, the super-flat part `I^θ` lies in `|s| < θ`, so this bounds `II_loc`.

The near zone `|s| ≤ L d` contributes at most `6L (1 + 6L²d) ≤ 6L + 0.58`, and the tail at most
`6/L + (3/2) L θ² ≤ 0.55 + 1.5`.
-/

open Set Real intervalIntegral MeasureTheory

namespace Untwisting

/-- `∫_{-a}^{a} d²/(s²+d²)^{3/2} = 2a/√(a²+d²) ≤ 2`. -/
lemma integral_core_model_le {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    ∫ s in (-a)..a, d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3 ≤ 2 := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + d ^ 2 := fun s => by positivity
  have hS : ∀ s : ℝ, 0 < √(s ^ 2 + d ^ 2) := fun s => Real.sqrt_pos.mpr (hpos s)
  have hd' : ∀ s ∈ uIcc (-a) a,
      HasDerivAt (fun s => s / √(s ^ 2 + d ^ 2)) (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) s := by
    intro s _
    have h3 : HasDerivAt (fun y => y ^ 2 + d ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (d ^ 2)
    have := (hasDerivAt_id s).div (h3.sqrt (hpos s).ne') (hS s).ne'
    refine this.congr_deriv ?_
    have hS2 : √(s ^ 2 + d ^ 2) ^ 2 = s ^ 2 + d ^ 2 := Real.sq_sqrt (hpos s).le
    have := hS s
    simp only [id]
    field_simp
    rw [hS2]; ring
  have hcont : Continuous (fun s : ℝ => d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      (fun s => (pow_pos (hS s) 3).ne')
  rw [integral_eq_sub_of_hasDerivAt hd' (hcont.intervalIntegrable _ _)]
  have e : √((-a) ^ 2 + d ^ 2) = √(a ^ 2 + d ^ 2) := by rw [neg_sq]
  rw [e]
  have h1 : a ≤ √(a ^ 2 + d ^ 2) :=
    (Real.le_sqrt ha (by positivity)).mpr (by nlinarith [sq_nonneg d])
  rw [show a / √(a ^ 2 + d ^ 2) - -a / √(a ^ 2 + d ^ 2) = 2 * (a / √(a ^ 2 + d ^ 2)) by ring]
  have : a / √(a ^ 2 + d ^ 2) ≤ 1 := by rw [div_le_one (hS a)]; exact h1
  linarith

/-- The tail bound `g(s) = 3L (2d²/|s|³ + |s|/2)`. -/
noncomputable def tailBound (L d s : ℝ) : ℝ := 3 * L * (2 * d ^ 2 / |s| ^ 3 + |s| / 2)

lemma integral_tailBound {L d a θ : ℝ} (ha : 0 < a) (haθ : a ≤ θ) :
    ∫ s in a..θ, tailBound L d s = 3 * L * (d ^ 2 / a ^ 2 - d ^ 2 / θ ^ 2 + θ ^ 2 / 4 - a ^ 2 / 4) := by
  have hpos : ∀ s ∈ uIcc a θ, 0 < s := by
    intro s hs; rw [uIcc_of_le haθ] at hs; exact ha.trans_le hs.1
  have hcongr : EqOn (tailBound L d) (fun s => 3 * L * (2 * d ^ 2 / s ^ 3 + s / 2)) (uIcc a θ) := by
    intro s hs; simp only [tailBound, abs_of_pos (hpos s hs)]
  rw [integral_congr hcongr]
  have hd : ∀ s ∈ uIcc a θ, HasDerivAt (fun s => 3 * L * (-(d ^ 2) / s ^ 2 + s ^ 2 / 4))
      (3 * L * (2 * d ^ 2 / s ^ 3 + s / 2)) s := by
    intro s hs
    have hs0 := (hpos s hs).ne'
    have h1 : HasDerivAt (fun s : ℝ => -(d ^ 2) / s ^ 2) (2 * d ^ 2 / s ^ 3) s := by
      have := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)
      have := this.const_mul (-(d ^ 2))
      refine this.congr_deriv ?_
      field_simp; ring
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (s / 2) s := by
      have := (hasDerivAt_pow 2 s).div_const 4
      refine this.congr_deriv ?_; push_cast; ring
    have := (h1.add h2).const_mul (3 * L)
    simpa [div_eq_mul_inv] using this
  rw [integral_eq_sub_of_hasDerivAt hd]
  · have ha0 := ha.ne'
    have hθ0 : θ ≠ 0 := (ha.trans_le haθ).ne'
    field_simp; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.add _ (continuousOn_id.div_const 2)
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun s hs => pow_ne_zero 3 (hpos s hs).ne')

lemma integral_tailBound_neg {L d a θ : ℝ} :
    ∫ s in (-θ)..(-a), tailBound L d s = ∫ s in a..θ, tailBound L d s := by
  have := intervalIntegral.integral_comp_neg (a := a) (b := θ) (fun s => tailBound L d s)
  rw [← this]
  congr 1; ext s; simp [tailBound]

variable {d : ℝ} {Y Y' Y'' : ℝ → ℝ}

/-- `lem:corebound` (i). -/
theorem core_II {θ : ℝ} (hd : 0 < d) (hL : 11 ≤ log (1 / d)) (hL3 : log (1 / d) ^ 3 * d ≤ 0.016)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hθL : θ ^ 2 * log (1 / d) ≤ 1)
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0)
    (hζ : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 0 < x * Y' x - Y x) :
    ∫ s in (-θ)..θ, IIden s (Y s) (s * Y' s - Y s) ≤ 6 * log (1 / d) + 3 := by
  set L := log (1 / d) with hLdef
  set F : ℝ → ℝ := fun s => IIden s (Y s) (s * Y' s - Y s)
  have hL0 : 0 < L := by linarith
  have hL3' : (11 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hLd0 : 0 < L * d := mul_pos hL0 hd
  have hLd : L * d ≤ 1 / 2 := by
    have hL2 : (121 : ℝ) ≤ L ^ 2 := by nlinarith
    have h1 : L * d * 121 ≤ L * d * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hLd0.le
    have e : L * d * L ^ 2 = L ^ 3 * d := by ring
    linarith
  have hF0 : ∀ s, 0 ≤ F s := fun s => IIden_nonneg _ _ _
  have hIcc : ∀ s, |s| ≤ 1 / 2 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun s hs =>
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  -- continuity of `F` on `[-1/2, 1/2]`
  have hFc : ContinuousOn F (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have hYc : ContinuousOn Y (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      fun x hx => (hY x hx).continuousAt.continuousWithinAt
    have hY'c : ContinuousOn Y' (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      fun x hx => (hY' x hx).continuousAt.continuousWithinAt
    have hden : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 0 < x ^ 2 + Y x ^ 2 := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | h
      · rw [hY0]; have := pow_pos hd 2; nlinarith
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (Y x)]
    have hK : ContinuousOn (fun x => x ^ 2 + Y x ^ 2) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      (continuousOn_id.pow 2).add (hYc.pow 2)
    have hz : ContinuousOn (fun x => x * Y' x - Y x) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      (continuousOn_id.mul hY'c).sub hYc
    have hq : ContinuousOn (fun x => (x * Y' x - Y x) / (x ^ 2 + Y x ^ 2)) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      hz.div hK (fun x hx => (hden x hx).ne')
    have hu : ContinuousOn (fun x => (x * Y' x - Y x) / (x ^ 2 + Y x ^ 2) ^ 2)
        (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      hz.div (hK.pow 2) (fun x hx => (pow_pos (hden x hx) 2).ne')
    have hlog : ContinuousOn (fun x => log ((x * Y' x - Y x) / (x ^ 2 + Y x ^ 2) ^ 2))
        (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      hu.log (fun x hx => (div_pos (hζ x hx) (pow_pos (hden x hx) 2)).ne')
    exact (hK.sqrt.mul (hq.pow 2)).mul (ContinuousOn.sup (hlog.sub continuousOn_const) continuousOn_const)
  have hFi : ∀ a b, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 → IntervalIntegrable F volume a b :=
    fun a b ha hab hb => (hFc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  -- the pointwise bounds, from the sharp normal-form bounds
  have hnf := normal_form_sharp hY hY' hY'' hY0 hY'0
  have hnear : ∀ s ∈ Icc (-(L * d)) (L * d),
      F s ≤ 3 * L * ((1 + 6 * (L ^ 2 * d)) * (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)) := by
    intro s hs
    have hs' : |s| ≤ L * d := abs_le.mpr ⟨hs.1, hs.2⟩
    obtain ⟨h1, h2⟩ := hnf s (hs'.trans hLd)
    exact IIden_near hd hLdef hL hL3 rfl hs' h1 h2 (hζ s (hIcc s (hs'.trans hLd)))
  have htail : ∀ s, L * d ≤ |s| → |s| ≤ 1 / 2 → F s ≤ tailBound L d s := by
    intro s h1 h2
    obtain ⟨hy, hz⟩ := hnf s h2
    exact IIden_tail hd hLdef hL hL3 h1 hy hz (hζ s (hIcc s h2))
  -- the near zone
  have hnear_int : ∫ s in (-(L * d))..(L * d), F s ≤ 6 * L + 0.6 := by
    have hc : Continuous (fun s : ℝ => 3 * L * ((1 + 6 * (L ^ 2 * d)) *
        (d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.div
        ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
        (fun s => (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne')))
    have hm := integral_mono_on (by linarith) (hFi _ _ (by linarith) (by linarith) hLd)
      (hc.intervalIntegrable _ _) hnear
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have h2 := integral_core_model_le (a := L * d) hd hLd0.le
    have hη : L * (L ^ 2 * d) ≤ 0.016 := by nlinarith
    have : 3 * L * ((1 + 6 * (L ^ 2 * d)) * ∫ s in (-(L * d))..(L * d), d ^ 2 / √(s ^ 2 + d ^ 2) ^ 3)
        ≤ 3 * L * ((1 + 6 * (L ^ 2 * d)) * 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  rcases le_total θ (L * d) with hθLd | hθLd
  · -- `θ ≤ L d`: only the near zone
    have := intervalIntegral.integral_mono_interval (μ := volume) (f := F) (c := -(L * d))
      (d := L * d) (a := -θ) (b := θ) (by linarith) (by linarith) hθLd
      (Filter.Eventually.of_forall hF0) (hFi _ _ (by linarith) (by linarith) hLd)
    linarith
  · -- `θ > L d`: near zone plus two tails
    have hsplit : ∫ s in (-θ)..θ, F s = (∫ s in (-θ)..(-(L * d)), F s)
        + (∫ s in (-(L * d))..(L * d), F s) + ∫ s in (L * d)..θ, F s := by
      rw [integral_add_adjacent_intervals (hFi _ _ (by linarith) (by linarith) (by linarith))
          (hFi _ _ (by linarith) (by linarith) hLd),
        integral_add_adjacent_intervals (hFi _ _ (by linarith) (by linarith) hLd)
          (hFi _ _ (by linarith) hθLd hθ)]
    have htb : ∀ a b, a ≤ b → (∀ s ∈ Icc a b, s ≠ 0) →
        IntervalIntegrable (tailBound L d) volume a b := by
      intro a b hab h0
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add _ (continuous_abs.continuousOn.div_const 2)
      exact continuousOn_const.div (continuous_abs.continuousOn.pow 3)
        (fun s hs => pow_ne_zero 3 (abs_ne_zero.mpr (h0 s hs)))
    have hR : ∫ s in (L * d)..θ, F s ≤ ∫ s in (L * d)..θ, tailBound L d s :=
      integral_mono_on hθLd (hFi _ _ (by linarith) hθLd hθ)
        (htb _ _ hθLd (fun s hs => (hLd0.trans_le hs.1).ne'))
        (fun s hs => htail s (by rw [abs_of_pos (hLd0.trans_le hs.1)]; exact hs.1)
          (by rw [abs_of_pos (hLd0.trans_le hs.1)]; exact hs.2.trans hθ))
    have hLft : ∫ s in (-θ)..(-(L * d)), F s ≤ ∫ s in (-θ)..(-(L * d)), tailBound L d s := by
      apply integral_mono_on (by linarith) (hFi _ _ (by linarith) (by linarith) (by linarith))
      · exact htb _ _ (by linarith) (fun s hs => by linarith [hs.2])
      · intro s hs
        have hsn : s < 0 := by linarith [hs.2]
        exact htail s (by rw [abs_of_neg hsn]; linarith [hs.2])
          (by rw [abs_of_neg hsn]; linarith [hs.1])
    rw [integral_tailBound_neg] at hLft
    have hT := integral_tailBound (L := L) (d := d) hLd0 hθLd
    -- the tail: `3L (1/L² + θ²/4)`
    have hTb : ∫ s in (L * d)..θ, tailBound L d s ≤ 3 / L + 3 / 4 * (θ ^ 2 * L) := by
      rw [hT]
      have h1 : d ^ 2 / (L * d) ^ 2 = 1 / L ^ 2 := by field_simp
      rw [h1]
      have h2 : 0 ≤ d ^ 2 / θ ^ 2 := by positivity
      have h3 : 0 ≤ (L * d) ^ 2 / 4 := by positivity
      have h4 : 3 * L * (1 / L ^ 2) = 3 / L := by field_simp
      nlinarith
    have h6 : 3 / L ≤ 3 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    rw [hsplit]
    nlinarith

end Untwisting
