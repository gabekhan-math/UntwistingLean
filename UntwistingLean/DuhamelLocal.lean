import Mathlib
import UntwistingLean.FutureGapSide

/-!
# `lem:lin` with local hypotheses

`gap_prediction_cut` asks for the solution `Y` on all of `ℝ`. A window only gives it on `|y| < 1`.
Since `χ = 0` on the open set `|y| > ℓ`, also `χ' = χ'' = 0` there (`chi_vanish`), so `Ỹ = χ Y` and
its derivatives vanish near every `|y| ≥ ℓ'`, whatever `Y` is there. So every hypothesis on `Y` is
needed only on `|y| < ℓ'`, for any `ℓ' > ℓ` (`gap_prediction_loc`). The side conditions of the
future-gap formula are derived (`futuregap_side`), so no integrability hypotheses remain.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

lemma deriv_zero_of_eventually_zero {g g' : ℝ → ℝ} {y : ℝ} (hg : HasDerivAt g (g' y) y)
    (h0 : g =ᶠ[𝓝 y] fun _ => 0) : g' y = 0 :=
  hg.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0)

lemma far_open (ℓ : ℝ) : IsOpen {y : ℝ | ℓ < |y|} := isOpen_lt continuous_const continuous_abs

/-- Beyond `ℓ`, `χ' = χ'' = 0`. -/
lemma chi_vanish {χ χ' χ'' : ℝ → ℝ} {ℓ : ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y)
    (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y) (hχout : ∀ y, ℓ < |y| → χ y = 0) {y : ℝ}
    (hy : ℓ < |y|) : χ' y = 0 ∧ χ'' y = 0 := by
  have hn : {y : ℝ | ℓ < |y|} ∈ 𝓝 y := (far_open ℓ).mem_nhds hy
  have h1 : ∀ z, ℓ < |z| → χ' z = 0 := fun z hz =>
    deriv_zero_of_eventually_zero (hχ z)
      (Filter.mem_of_superset ((far_open ℓ).mem_nhds hz) fun w hw => hχout w hw)
  exact ⟨h1 y hy, deriv_zero_of_eventually_zero (hχ' y)
    (Filter.mem_of_superset hn fun w hw => h1 w hw)⟩

set_option maxHeartbeats 8000000 in
/-- `lem:lin` (b)+(c) with the cutoff, all hypotheses on `Y` only on `|y| < ℓ'`. -/
theorem gap_prediction_loc {d h B ℓ ℓ' A₀ A₂ A₄ C₁ C₂ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ)
    (hℓ' : ℓ < ℓ') (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂) (hA₄ : 0 ≤ A₄) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB0 : 0 ≤ B)
    {χ χ' χ'' : ℝ → ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hcχ'' : Continuous χ'') (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hC₁b : ∀ y, |χ' y| ≤ C₁) (hC₂b : ∀ y, |χ'' y| ≤ C₂)
    (hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0) (hχc : χ 0 = 1)
    (hχout : ∀ y, ℓ < |y| → χ y = 0)
    {Y Yy Yyy N : ℝ → ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 h, ∀ y, |y| < ℓ' → HasDerivAt (fun y => Y y r) (Yy y r) y)
    (hYy : ∀ r ∈ Icc 0 h, ∀ y, |y| < ℓ' → HasDerivAt (fun y => Yy y r) (Yyy y r) y)
    (hYt : ∀ r ∈ Ioo 0 h, ∀ y, |y| < ℓ' → HasDerivAt (fun r => Y y r) (Yyy y r + N y r) r)
    (hcY : ContinuousOn (Function.uncurry Y) ({y | |y| < ℓ'} ×ˢ Icc 0 h))
    (hcYy : ContinuousOn (Function.uncurry Yy) ({y | |y| < ℓ'} ×ˢ Icc 0 h))
    (hcN : ContinuousOn (Function.uncurry N) ({y | |y| < ℓ'} ×ˢ Icc 0 h))
    (hB : ∀ y, |y| < ℓ' → ∀ r ∈ Icc 0 h,
      |Y y r| ≤ B ∧ |Yy y r| ≤ B ∧ |Yyy y r| ≤ B ∧ |N y r| ≤ B)
    (hN : ∀ y, ∀ r ∈ Icc 0 h, |y| ≤ ℓ → |N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4)
    (hY0 : Y 0 0 = -d) (hY'0 : Yy 0 0 = 0) :
    |-Y 0 h - (d - ∫ s, ((s * cutYy χ χ' Y Yy s 0 - cutY χ Y s 0
      + ((-s) * cutYy χ χ' Y Yy (-s) 0 - cutY χ Y (-s) 0)) / 2 - d) / s ^ 2 * Phi h s)|
      ≤ h * (A₀ + 5 * A₂ * h + 250 * A₄ * h ^ 2
        + (C₂ + 2 * C₁) * B * (√2 * exp (-(ℓ ^ 2 / (32 * h))))) := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hℓ'0 : 0 < ℓ' := hℓ.trans hℓ'
  set Yt := cutY χ Y
  set Yty := cutYy χ χ' Y Yy
  set Ytyy : ℝ → ℝ → ℝ := fun y r => χ'' y * Y y r + 2 * (χ' y * Yy y r) + χ y * Yyy y r
  set f : ℝ → ℝ → ℝ := fun y r => χ y * N y r - χ'' y * Y y r - 2 * (χ' y * Yy y r)
  have hcχ : Continuous χ := continuous_iff_continuousAt.2 fun y => (hχ y).continuousAt
  have hcχ' : Continuous χ' := continuous_iff_continuousAt.2 fun y => (hχ' y).continuousAt
  have hvan := fun y (hy : ℓ < |y|) => chi_vanish hχ hχ' hχout hy
  -- near a far point everything vanishes
  have hfar0 : ∀ y r, ℓ < |y| → Yt y r = 0 ∧ Yty y r = 0 ∧ Ytyy y r = 0 ∧ f y r = 0 := by
    intro y r hy
    obtain ⟨e1, e2⟩ := hvan y hy
    have e0 := hχout y hy
    simp only [Yt, Yty, Ytyy, f, cutY, cutYy, e0, e1, e2]; simp
  have hfarN : ∀ y, ℓ' ≤ |y| → {z : ℝ | ℓ < |z|} ∈ 𝓝 y := fun y hy =>
    (far_open ℓ).mem_nhds (hℓ'.trans_le hy)
  have hd1 : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yt y r) (Yty y r) y := by
    intro r hr y
    by_cases hy : |y| < ℓ'
    · exact (hχ y).mul (hY r hr y hy)
    · push Not at hy
      rw [(hfar0 y r (hℓ'.trans_le hy)).2.1]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hfarN y hy) fun z hz => (hfar0 z r hz).1)
  have hd2 : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yty y r) (Ytyy y r) y := by
    intro r hr y
    by_cases hy : |y| < ℓ'
    · have := ((hχ' y).mul (hY r hr y hy)).add ((hχ y).mul (hYy r hr y hy))
      exact this.congr_deriv (by simp only [Ytyy]; ring)
    · push Not at hy
      rw [(hfar0 y r (hℓ'.trans_le hy)).2.2.1]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hfarN y hy) fun z hz => (hfar0 z r hz).2.1)
  have hdt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Yt y r) (Ytyy y r + f y r) r := by
    intro r hr y
    by_cases hy : |y| < ℓ'
    · have := (hYt r hr y hy).const_mul (χ y)
      exact this.congr_deriv (by simp only [Ytyy, f]; ring)
    · push Not at hy
      have hy' : ℓ < |y| := hℓ'.trans_le hy
      obtain ⟨-, -, e3, e4⟩ := hfar0 y r hy'
      rw [e3, e4, add_zero]
      have : (fun r => Yt y r) = fun _ => 0 := funext fun r => (hfar0 y r hy').1
      rw [this]; exact hasDerivAt_const r 0
  -- continuity, by a local argument
  have hloc : ∀ g : ℝ → ℝ → ℝ, (∀ y r, ℓ < |y| → g y r = 0) →
      ContinuousOn (Function.uncurry g) ({y | |y| < ℓ'} ×ˢ Icc 0 h) →
      ContinuousOn (Function.uncurry g) (univ ×ˢ Icc 0 h) := by
    intro g hg0 hgc
    refine continuousOn_of_locally_continuousOn fun q hq => ?_
    by_cases hy : |q.1| < ℓ'
    · refine ⟨{y : ℝ | |y| < ℓ'} ×ˢ univ,
        (isOpen_lt continuous_abs continuous_const).prod isOpen_univ, ⟨hy, mem_univ _⟩, ?_⟩
      refine hgc.mono fun p hp => ⟨hp.2.1, hp.1.2⟩
    · push Not at hy
      refine ⟨{y : ℝ | ℓ < |y|} ×ˢ univ, (far_open ℓ).prod isOpen_univ,
        ⟨hℓ'.trans_le hy, mem_univ _⟩, ?_⟩
      exact continuousOn_const.congr fun p hp => hg0 p.1 p.2 hp.2.1
  have hfstl : ∀ g : ℝ → ℝ, Continuous g →
      ContinuousOn (fun p : ℝ × ℝ => g p.1) ({y | |y| < ℓ'} ×ˢ Icc 0 h) := fun g hg =>
    (hg.comp continuous_fst).continuousOn
  have hcYt : ContinuousOn (Function.uncurry Yt) (univ ×ˢ Icc 0 h) :=
    hloc Yt (fun y r hy => (hfar0 y r hy).1) ((hfstl χ hcχ).mul hcY)
  have hcf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 h) :=
    hloc f (fun y r hy => (hfar0 y r hy).2.2.2)
      ((((hfstl χ hcχ).mul hcN).sub ((hfstl χ'' hcχ'').mul hcY)).sub
        (continuousOn_const.mul ((hfstl χ' hcχ').mul hcYy)))
  -- uniform bounds
  set B' := (C₂ + 2 * C₁ + 2) * B
  have hB'0 : 0 ≤ B' := by positivity
  have hB' : ∀ y, ∀ r ∈ Icc 0 h, |Yt y r| ≤ B' ∧ |Yty y r| ≤ B' ∧ |Ytyy y r| ≤ B' ∧ |f y r| ≤ B' := by
    intro y r hr
    by_cases hy : |y| < ℓ'
    · obtain ⟨b1, b2, b3, b4⟩ := hB y hy r hr
      have c0 : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ0 y)]; exact hχ1 y
      have p1 : |χ y * Y y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Y y r)]
      have p2 : |χ' y * Y y r| ≤ C₁ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₁b y) b1 (abs_nonneg _) hC₁
      have p3 : |χ y * Yy y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Yy y r)]
      have p4 : |χ'' y * Y y r| ≤ C₂ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₂b y) b1 (abs_nonneg _) hC₂
      have p5 : |χ' y * Yy y r| ≤ C₁ * B := by
        rw [abs_mul]; exact mul_le_mul (hC₁b y) b2 (abs_nonneg _) hC₁
      have p6 : |χ y * Yyy y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (Yyy y r)]
      have p7 : |χ y * N y r| ≤ B := by rw [abs_mul]; nlinarith [abs_nonneg (N y r)]
      have hCB : 0 ≤ C₁ * B := mul_nonneg hC₁ hB0
      have hCB2 : 0 ≤ C₂ * B := mul_nonneg hC₂ hB0
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Yt, cutY, B']; nlinarith
      · simp only [Yty, cutYy, B']
        have := abs_add_le (χ' y * Y y r) (χ y * Yy y r); nlinarith
      · simp only [Ytyy, B']
        have h1 := abs_add_le (χ'' y * Y y r + 2 * (χ' y * Yy y r)) (χ y * Yyy y r)
        have h2 := abs_add_le (χ'' y * Y y r) (2 * (χ' y * Yy y r))
        rw [abs_mul (2 : ℝ), abs_two] at h2
        nlinarith
      · simp only [f, B']
        have h1 := abs_sub (χ y * N y r - χ'' y * Y y r) (2 * (χ' y * Yy y r))
        have h2 := abs_sub (χ y * N y r) (χ'' y * Y y r)
        rw [abs_mul (2 : ℝ), abs_two] at h1
        nlinarith
    · push Not at hy
      obtain ⟨e1, e2, e3, e4⟩ := hfar0 y r (hℓ'.trans_le hy)
      rw [e1, e2, e3, e4, abs_zero]; exact ⟨hB'0, hB'0, hB'0, hB'0⟩
  -- the forcing bound
  have hE : 0 ≤ (C₂ + 2 * C₁) * B := by positivity
  have hf : ∀ y, ∀ r ∈ Icc 0 h, |f y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4
      + (C₂ + 2 * C₁) * B * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y := by
    intro y r hr
    have hq : 0 ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4 := by positivity
    have hind0 : 0 ≤ (C₂ + 2 * C₁) * B * (farSet ℓ).indicator (fun _ => (1 : ℝ)) y := by
      apply mul_nonneg hE; apply indicator_nonneg; intros; norm_num
    by_cases hyl : |y| ≤ ℓ
    · obtain ⟨b1, b2, -, -⟩ := hB y (hyl.trans_lt hℓ') r hr
      have hcut : |χ'' y * Y y r + 2 * (χ' y * Yy y r)| ≤ (C₂ + 2 * C₁) * B := by
        have h2 := abs_add_le (χ'' y * Y y r) (2 * (χ' y * Yy y r))
        rw [abs_mul (2 : ℝ), abs_two, abs_mul, abs_mul] at h2
        have := mul_le_mul (hC₂b y) b1 (abs_nonneg _) hC₂
        have := mul_le_mul (hC₁b y) b2 (abs_nonneg _) hC₁
        nlinarith
      have hfe : f y r = χ y * N y r - (χ'' y * Y y r + 2 * (χ' y * Yy y r)) := by
        simp only [f]; ring
      have c0 : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ0 y)]; exact hχ1 y
      have hNy := hN y r hr hyl
      have p7 : |χ y * N y r| ≤ A₀ + A₂ * y ^ 2 + A₄ * y ^ 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg (N y r)]
      by_cases hyf : y ∈ farSet ℓ
      · rw [indicator_of_mem hyf, mul_one, hfe]
        have := abs_sub (χ y * N y r) (χ'' y * Y y r + 2 * (χ' y * Yy y r))
        linarith
      · rw [indicator_of_notMem hyf, mul_zero, add_zero, hfe]
        obtain ⟨e1, e2⟩ := hχin y (lt_of_not_ge hyf)
        rw [e1, e2]; simpa using p7
    · push Not at hyl
      rw [(hfar0 y r hyl).2.2.2, abs_zero]; linarith
  -- the normal form of `Ỹ`
  have hYt0 : Yt 0 0 = -d := by simp only [Yt, cutY, hχc, one_mul, hY0]
  have hYty0 : Yty 0 0 = 0 := by
    have := (hχin 0 (by rw [abs_zero]; linarith)).1
    simp only [Yty, cutYy, this, zero_mul, hχc, one_mul, hY'0, add_zero]
  have hYth : Yt 0 h = Y 0 h := by simp only [Yt, cutY, hχc, one_mul]
  have hside := futuregap_side (d := d) hh (Y₀ := fun s => Yt s 0) (Y₁ := fun s => Yty s 0)
    (Y₂ := fun s => Ytyy s 0) (fun s => hd1 0 h0 s) (fun s => hd2 0 h0 s)
    (fun s => (hB' s 0 h0).1) (fun s => (hB' s 0 h0).2.2.1) hYt0 hYty0
  rw [← hYth]
  exact gap_prediction_far hh hℓ.le hA₀ hA₂ hA₄ hE hd1 hd2 hdt hcYt hcf hB' hf hYt0 hYty0
    hside.1 hside.2

end Untwisting
