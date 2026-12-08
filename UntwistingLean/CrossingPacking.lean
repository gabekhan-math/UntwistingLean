import Mathlib
import UntwistingLean.PeriodicSum
import UntwistingLean.CrossingPoint
import UntwistingLean.Covering

/-!
# Steps 4–5 of `prop:crossing`: disjoint windows and the packing bound

The closed curve in a `1`-periodic material coordinate: `κ, ν, τ` are `1`-periodic in `x`, and
`S(x + n, r) = S(x, r) + n L(r)`. Total curvature `K(r) = ∫_{x₀}^{x₀+1} κ ν dx`, and (F2) in the
integrated form `∫_{r₀}^{t} ∫ κ τ² ν = K(r₀) - K(t)`.

`crossing_packing`: if the points of `F` are `Δ₀ = 2(R + 4/Λ₀)` apart along `γ_t` (in the circular
sense), `κτ ≥ 84 Λ₀²` at each of them, `2R < L(r)` and `K(r) ≤ K₀` for `r ∈ [t - Λ₀⁻², t]`, then
`#F ≤ 2017 K₀`. This is Steps 3–5 of the paper. The window hypotheses of `crossing_point` are
derived here: the window `[c, d]` about the bump arc `[a, b]` is `[a - 1, b + 1]`, and each window
carries at most `K(r)` because it does not overlap its own translates.
-/

open MeasureTheory Set intervalIntegral Real
open scoped ENNReal

namespace Untwisting

/-- `sum_windows_le` for real-valued continuous integrands and bounded windows. -/
theorem sum_windows_le_real {ι : Type*} (F : Finset ι) (W : ι → Set ℝ)
    (hW : ∀ i, MeasurableSet (W i)) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hgp : ∀ x (n : ℤ), g (x + n) = g x) {c d : ι → ℝ} (hWb : ∀ i, W i ⊆ Icc (c i) (d i))
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, ∀ n m : ℤ, (i, n) ≠ (j, m) →
      Disjoint {y : ℝ | y + (n : ℝ) ∈ W i} {y : ℝ | y + (m : ℝ) ∈ W j}) (x₀ : ℝ) :
    ∑ i ∈ F, ∫ x in W i, g x ≤ ∫ x in Ioc x₀ (x₀ + 1), g x := by
  have hint : ∀ {A : Set ℝ}, A ⊆ Icc (x₀ - 1) (x₀ + 1) ∨ True → ∀ {a b : ℝ}, A ⊆ Icc a b →
      (∫ x in A, g x) = (∫⁻ x in A, ENNReal.ofReal (g x)).toReal ∧
        (∫⁻ x in A, ENNReal.ofReal (g x)) ≠ ⊤ := by
    intro A _ a b hA
    have hi : IntegrableOn g A := (hg.integrableOn_Icc (a := a) (b := b)).mono_set hA
    exact ⟨integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
      hi.aestronglyMeasurable, hi.lintegral_lt_top.ne⟩
  have hD := hint (A := Ioc x₀ (x₀ + 1)) (Or.inr trivial) Ioc_subset_Icc_self
  rw [hD.1, Finset.sum_congr rfl fun i _ => (hint (Or.inr trivial) (hWb i)).1,
    ← ENNReal.toReal_sum fun i _ => (hint (Or.inr trivial) (hWb i)).2]
  exact ENNReal.toReal_mono hD.2 (sum_windows_le F W hW
    (f := fun x => ENNReal.ofReal (g x)) (fun x n => by simp only [hgp]) hdisj)

/-- An interval integral of an indicator of a set inside `(c, d]`. -/
lemma integral_indicator_window {W : Set ℝ} {g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hW : MeasurableSet W) (hWcd : W ⊆ Ioc c d) :
    ∫ x in c..d, W.indicator g x = ∫ x in W, g x := by
  rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_indicator hW, Measure.restrict_restrict hW,
    inter_eq_left.mpr hWcd]

/-- The window integrand is integrable in time. -/
lemma intervalIntegrable_window {φ g : ℝ → ℝ → ℝ} (hcφ : Continuous (Function.uncurry φ))
    (hcg : Continuous (Function.uncurry g)) {c d : ℝ} (hcd : c ≤ d) (r₁ r₂ : ℝ) :
    IntervalIntegrable (fun r => ∫ x in c..d, {x | 0 < φ x r}.indicator (fun x => g x r) x)
      volume r₁ r₂ := by
  obtain ⟨M, hM⟩ := ((isCompact_uIcc (a := c) (b := d)).prod
    (isCompact_uIcc (a := r₁) (b := r₂))).exists_bound_of_continuousOn hcg.continuousOn
  set F : ℝ × ℝ → ℝ := fun p => {q : ℝ × ℝ | 0 < φ q.2 q.1}.indicator (fun q => g q.2 q.1) p
  have hF : StronglyMeasurable F := by
    apply StronglyMeasurable.indicator
    · exact (hcg.comp continuous_swap).stronglyMeasurable
    · exact measurableSet_lt measurable_const (hcφ.comp continuous_swap).measurable
  have hDeq : (fun r => ∫ x in c..d, {x | 0 < φ x r}.indicator (fun x => g x r) x)
      = fun r => ∫ x, F (r, x) ∂(volume.restrict (Ioc c d)) := by
    funext r
    simp only [F, intervalIntegral.integral_of_le hcd, Set.indicator_apply, mem_ofPred_eq]
  have hmeas : AEStronglyMeasurable
      (fun r => ∫ x in c..d, {x | 0 < φ x r}.indicator (fun x => g x r) x) volume := by
    rw [hDeq]; exact (hF.integral_prod_right').aestronglyMeasurable
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M * |d - c|)
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne hmeas ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  by_cases hxw : x ∈ {x | 0 < φ x r}
  · rw [Set.indicator_of_mem hxw]
    exact hM (x, r) ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc hr⟩
  · rw [Set.indicator_of_notMem hxw, norm_zero]
    exact (norm_nonneg _).trans (hM (x, r) ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc hr⟩)

/-- The window about `q` at time `r`. -/
def win (S : ℝ → ℝ → ℝ) (R q r : ℝ) : Set ℝ := {x | 0 < 1 - (S x r - S q r) ^ 2 / R ^ 2}

lemma mem_win {S : ℝ → ℝ → ℝ} {R q r x : ℝ} (hR : 0 < R) :
    x ∈ win S R q r ↔ |S x r - S q r| < R := by
  simp only [win, mem_ofPred_eq, sub_pos, div_lt_one (by positivity : (0 : ℝ) < R ^ 2)]
  rw [sq_lt_sq, abs_of_pos hR]

lemma win_subset {S : ℝ → ℝ → ℝ} {R q r c d : ℝ} (hR : 0 < R) (hmono : StrictMono (S · r))
    (hc : S c r - S q r < -R) (hd : R < S d r - S q r) : win S R q r ⊆ Ioo c d := by
  intro x hx
  rw [mem_win hR, abs_lt] at hx
  constructor
  · by_contra h; have := hmono.monotone (not_lt.mp h); linarith
  · by_contra h; have := hmono.monotone (not_lt.mp h); linarith

/-- Two windows, shifted by `n` and `m` periods, are disjoint if their centres are `2R` apart
after the shift. -/
lemma win_disjoint {S : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {R q q' r : ℝ} (hR : 0 < R)
    (hSper : ∀ x (n : ℤ), S (x + n) r = S x r + n * L r) {n m : ℤ}
    (hsep : 2 * R ≤ |S q r - S q' r + ((m - n : ℤ) : ℝ) * L r|) :
    Disjoint {y : ℝ | y + (n : ℝ) ∈ win S R q r} {y : ℝ | y + (m : ℝ) ∈ win S R q' r} := by
  rw [Set.disjoint_left]
  intro y hy hy'
  simp only [mem_ofPred_eq, mem_win hR, hSper] at hy hy'
  have : |S q r - S q' r + ((m - n : ℤ) : ℝ) * L r| < 2 * R := by
    have e : S q r - S q' r + ((m - n : ℤ) : ℝ) * L r
        = (S y r + m * L r - S q' r) - (S y r + n * L r - S q r) := by push_cast; ring
    rw [e]
    calc _ ≤ |S y r + m * L r - S q' r| + |S y r + n * L r - S q r| := abs_sub _ _
      _ < R + R := add_lt_add hy' hy
      _ = 2 * R := by ring
  linarith

/-- Arclength at a fixed time is onto `ℝ`. -/
lemma exists_S_eq {S : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {r : ℝ} (hc : Continuous (S · r)) (hL : 0 < L r)
    (hSper : ∀ x (n : ℤ), S (x + n) r = S x r + n * L r) (v : ℝ) : ∃ x, S x r = v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|v - S 0 r| / L r)
  rw [div_lt_iff₀ hL] at hn
  have h1 := hSper 0 (-(n : ℤ))
  have h2 := hSper 0 (n : ℤ)
  simp only [zero_add, Int.cast_neg, Int.cast_natCast] at h1 h2
  have hv := abs_lt.mp hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -(n : ℝ) ≤ n by linarith) hc.continuousOn
    (show v ∈ Icc (S (-(n : ℝ)) r) (S (n : ℝ) r) by
      constructor <;> simp only [h1, h2] <;> nlinarith)
  exact ⟨x, hx⟩

/-- A window does not overlap its own translates when `2R < L`. -/
lemma self_sep {a L R : ℝ} {n m : ℤ} (hnm : n ≠ m) (hL : 2 * R < L) (hR : 0 < R) :
    2 * R ≤ |a - a + ((m - n : ℤ) : ℝ) * L| := by
  have hk : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hnm))
    rw [← Int.cast_abs]; exact_mod_cast this
  rw [sub_self, zero_add, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)]
  nlinarith

/-- `Π_q(r) ≤ ∫_{window} κ ν`. -/
lemma winPi_le {S κ ν : ℝ → ℝ → ℝ} {c d R q r : ℝ} (hcd : c ≤ d) (hR : 0 < R)
    (hcS : Continuous (S · r)) (hcκ : Continuous (κ · r)) (hcν : Continuous (ν · r))
    (hg0 : ∀ x, 0 ≤ κ x r * ν x r) (hsub : win S R q r ⊆ Ioo c d) :
    winPi S κ ν c d R q r ≤ ∫ x in win S R q r, κ x r * ν x r := by
  have hφc : Continuous fun x => 1 - (S x r - S q r) ^ 2 / R ^ 2 :=
    continuous_const.sub (((hcS.sub continuous_const).pow 2).div_const _)
  have hWm : MeasurableSet (win S R q r) := measurableSet_lt measurable_const hφc.measurable
  have e : (fun x => max (1 - (S x r - S q r) ^ 2 / R ^ 2) 0 * (κ x r * ν x r))
      = (win S R q r).indicator (fun x => (1 - (S x r - S q r) ^ 2 / R ^ 2) * (κ x r * ν x r)) := by
    funext x
    by_cases hx : x ∈ win S R q r
    · rw [indicator_of_mem hx, max_eq_left (le_of_lt hx)]
    · rw [indicator_of_notMem hx, max_eq_right (not_lt.mp hx), zero_mul]
  unfold winPi
  rw [e, integral_indicator_window hcd hWm (hsub.trans Ioo_subset_Ioc_self)]
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (win S R q r) := fun hf =>
    (hf.integrableOn_Icc (a := c) (b := d)).mono_set (hsub.trans Ioo_subset_Icc_self)
  refine setIntegral_mono_on (hint (hφc.mul (hcκ.mul hcν))) (hint (hcκ.mul hcν)) hWm ?_
  intro x _
  have : 0 ≤ (S x r - S q r) ^ 2 / R ^ 2 := by positivity
  nlinarith [hg0 x]

variable {S St ν κ κs κss τ Qf : ℝ → ℝ → ℝ} {L : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- Steps 3–5 of `prop:crossing`: the packing bound `#F ≤ 2017 K₀`. -/
theorem crossing_packing (F : Finset ℝ) {t Λ₀ K₀ x₀ : ℝ} (hΛ₀ : 0 < Λ₀) (ht : Λ₀⁻¹ ^ 2 ≤ t)
    (hK₀ : 1 / 4032 ≤ K₀)
    (hcS : Continuous (Function.uncurry S)) (hcSt : Continuous (Function.uncurry St))
    (hcν : Continuous (Function.uncurry ν)) (hcκ : Continuous (Function.uncurry κ))
    (hcκs : Continuous (Function.uncurry κs)) (hcκss : Continuous (Function.uncurry κss))
    (hcτ : Continuous (Function.uncurry τ))
    (hν : ∀ x r, 0 < ν x r) (hκ : ∀ x r, 0 < κ x r)
    (hper : ∀ x r (n : ℤ), κ (x + n) r = κ x r ∧ ν (x + n) r = ν x r ∧ τ (x + n) r = τ x r)
    (hSper : ∀ x r (n : ℤ), S (x + n) r = S x r + n * L r)
    (hxS : ∀ x r, HasDerivAt (fun x => S x r) (ν x r) x)
    (htS : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => S x r) (St x r) r)
    (hxκ : ∀ x r, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x)
    (hxκs : ∀ x r, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x)
    (hF12 : ∀ x, ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => κ x r * ν x r)
      ((κss x r - κ x r * τ x r ^ 2) * ν x r) r)
    (hF3 : ∀ r t', r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|)
    (hF4 : ∀ q x r, (S x r - S q r) * (St x r - St q r) ≤ 0)
    (harc : ∀ y t' L, 0 < L → 1 / 8 * L⁻¹ ^ 2 ≤ t' → t' ≤ t →
      (∀ r ∈ Icc (t' - 1 / 8 * L⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < L⁻¹ → κ x r ≤ L) →
      |κs y t'| ≤ 42 * L ^ 2 ∧ Qf y t' ≤ 42 * L ^ 2)
    (hL : ∀ r ∈ Icc (t - Λ₀⁻¹ ^ 2) t, 2 * (√(8064 * K₀) * Λ₀⁻¹) < L r)
    (hKK₀ : ∀ r ∈ Icc (t - Λ₀⁻¹ ^ 2) t, ∫ x in x₀..x₀ + 1, κ x r * ν x r ≤ K₀)
    (hF2 : ∫ r in (t - Λ₀⁻¹ ^ 2)..t, ∫ x in x₀..x₀ + 1, κ x r * τ x r ^ 2 * ν x r
      = (∫ x in x₀..x₀ + 1, κ x (t - Λ₀⁻¹ ^ 2) * ν x (t - Λ₀⁻¹ ^ 2))
        - ∫ x in x₀..x₀ + 1, κ x t * ν x t)
    (hQ : ∀ p ∈ F, 84 * Λ₀ ^ 2 ≤ Qf p t)
    (hsep : ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → ∀ k : ℤ,
      2 * (√(8064 * K₀) * Λ₀⁻¹ + 4 * Λ₀⁻¹) ≤ |S p t - S p' t + k * L t|) :
    (F.card : ℝ) ≤ 2017 * K₀ := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = √(8064 * K₀) * Λ₀⁻¹ := ⟨_, rfl⟩
  rw [← hRdef] at hL hsep
  have hRpos : 0 < R := by rw [hRdef]; have : 0 < K₀ := by linarith
                           positivity
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = t - Λ₀⁻¹ ^ 2 := ⟨_, rfl⟩
  rw [← hr₀] at hL hKK₀ hF2
  have hr₀t : r₀ ≤ t := by rw [hr₀]; linarith [sq_nonneg Λ₀⁻¹]
  have htI : t ∈ Icc r₀ t := ⟨hr₀t, le_rfl⟩
  have hLt : 0 < L t := by linarith [hL t htI]
  have hmono : ∀ r, StrictMono (S · r) := fun r =>
    strictMono_of_deriv_pos (fun x => by rw [(hxS x r).deriv]; exact hν x r)
  have ecx : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → ∀ r, Continuous (f · r) :=
    fun hf r => hf.comp (continuous_id.prodMk continuous_const)
  -- total curvature and total dissipation at time `r`
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ → ℝ, Kt = fun r => ∫ x in x₀..x₀ + 1, κ x r * ν x r := ⟨_, rfl⟩
  have hcK : Continuous Kt := by
    rw [hKt]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => κ x r * ν x r) ((hcκ.comp continuous_swap).mul (hcν.comp continuous_swap)) _ _
  have hKtIoc : ∀ r, Kt r = ∫ x in Ioc x₀ (x₀ + 1), κ x r * ν x r := fun r => by
    rw [hKt]; exact intervalIntegral.integral_of_le (by linarith)
  have hWm : ∀ q r, MeasurableSet (win S R q r) := fun q r =>
    measurableSet_lt measurable_const
      (continuous_const.sub ((((ecx hcS r).sub continuous_const).pow 2).div_const _)).measurable
  have hperκν : ∀ r x (n : ℤ), κ (x + n) r * ν (x + n) r = κ x r * ν x r := fun r x n => by
    rw [(hper x r n).1, (hper x r n).2.1]
  have hperD : ∀ r x (n : ℤ), κ (x + n) r * τ (x + n) r ^ 2 * ν (x + n) r
      = κ x r * τ x r ^ 2 * ν x r := fun r x n => by
    rw [(hper x r n).1, (hper x r n).2.1, (hper x r n).2.2]
  -- Step 3 at each chosen point
  have key : ∀ p ∈ F, ∃ a b t₀ q : ℝ, q ∈ Icc a b ∧ t₀ ∈ Icc r₀ t ∧
      |S q t - S p t| ≤ 4 * Λ₀⁻¹ ∧
      (∀ r ∈ Icc r₀ t, S (a - 1) r - S q r < -R ∧ R < S (b + 1) r - S q r) ∧
      1 / 2017 ≤ winPi S κ ν (a - 1) (b + 1) R q t + winTheta S κ τ ν (a - 1) (b + 1) R q t₀ t := by
    intro p hp
    have hQp := hQ p hp
    obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = √(Qf p t / 84) := ⟨_, rfl⟩
    have hΛ : Λ₀ ≤ Λ := by
      rw [hΛdef]; exact Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hΛpos : 0 < Λ := hΛ₀.trans_le hΛ
    have hQΛ : Qf p t = 84 * Λ ^ 2 := by
      rw [hΛdef, Real.sq_sqrt (div_nonneg (by nlinarith [sq_nonneg Λ₀]) (by norm_num))]; ring
    have hinv : Λ⁻¹ ≤ Λ₀⁻¹ := inv_anti₀ hΛ₀ hΛ
    have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hΛpos
    obtain ⟨a, ha⟩ := exists_S_eq (ecx hcS t) hLt (fun x n => hSper x t n) (S p t - 4 * Λ⁻¹)
    obtain ⟨b, hb⟩ := exists_S_eq (ecx hcS t) hLt (fun x n => hSper x t n) (S p t + 4 * Λ⁻¹)
    have hab : a ≤ b := (hmono t).le_iff_le.mp (by simp only [ha, hb]; linarith)
    have hwin : ∀ q ∈ Icc a b, ∀ r ∈ Icc r₀ t,
        S (a - 1) r - S q r < -R ∧ R < S (b + 1) r - S q r := by
      intro q hq r hr
      have hLr := hL r hr
      have e1 : S (a - 1) r = S a r - L r := by
        have := hSper a r (-1); push_cast at this
        rw [show a - 1 = a + -1 by ring, this]; ring
      have e2 : S (b + 1) r = S b r + L r := by
        have := hSper b r 1; push_cast at this
        rw [this]; ring
      have h1 := (hmono r).monotone hq.1
      have h2 := (hmono r).monotone hq.2
      constructor <;> linarith
    have hKwin : ∀ q ∈ Icc a b, ∀ r ∈ Icc r₀ t,
        ∫ x in (a - 1)..(b + 1), {x | 0 < 1 - (S x r - S q r) ^ 2 / R ^ 2}.indicator
          (fun x => κ x r * ν x r) x ≤ Kt r := by
      intro q hq r hr
      obtain ⟨h1, h2⟩ := hwin q hq r hr
      have hsub := win_subset hRpos (hmono r) h1 h2
      change ∫ x in (a - 1)..(b + 1), (win S R q r).indicator (fun x => κ x r * ν x r) x ≤ Kt r
      rw [integral_indicator_window (by linarith) (hWm q r) (hsub.trans Ioo_subset_Ioc_self),
        hKtIoc]
      have := sum_windows_le_real {()} (fun _ => win S R q r) (fun _ => hWm q r)
        (g := fun x => κ x r * ν x r) ((ecx hcκ r).mul (ecx hcν r))
        (fun x => (mul_pos (hκ x r) (hν x r)).le) (hperκν r) (c := fun _ => a - 1)
        (d := fun _ => b + 1) (fun _ => hsub.trans Ioo_subset_Icc_self) (by
          intro i _ j _ n m hne
          have hnm : n ≠ m := fun h => hne (by rw [h])
          exact win_disjoint hRpos (fun x k => hSper x r k) (self_sep hnm (hL r hr) hRpos)) x₀
      simpa using this
    obtain ⟨t₀, ht₀, q, hq, hsurv⟩ := crossing_point (S := S) (St := St) (ν := ν) (κ := κ)
      (κs := κs) (κss := κss) (τ := τ) (Qf := Qf) (K := Kt) (c := a - 1) (d := b + 1) (p := p)
      (t := t) (Λ := Λ) (Λ₀ := Λ₀) (K₀ := K₀) (a := a) (b := b)
      hΛ₀ hΛ ht (by linarith) hK₀ hcS hcSt hcν hcκ hcκs hcκss hcτ hcK hν hκ hxS htS hxκ hxκs
      hF12 hF3 hF4 harc hQΛ ha hb
      (by rw [← hRdef, ← hr₀]; exact hwin) (by rw [← hRdef, ← hr₀]; exact hKwin)
      (by rw [← hr₀]; intro r hr; rw [hKt]; exact hKK₀ r hr)
    rw [← hRdef, ← hr₀] at *
    refine ⟨a, b, t₀, q, hq, ht₀, ?_, hwin q hq, hsurv⟩
    have h1 := (hmono t).monotone hq.1
    have h2 := (hmono t).monotone hq.2
    rw [abs_le]; constructor <;> linarith
  choose a b t₀ q hq ht₀ hqp hwin hsurv using key
  -- Step 4: the windows are disjoint at every time in `[r₀, t]`
  have hdisj : ∀ r ∈ Icc r₀ t, ∀ i ∈ F.attach, ∀ j ∈ F.attach, ∀ n m : ℤ, (i, n) ≠ (j, m) →
      Disjoint {y : ℝ | y + (n : ℝ) ∈ win S R (q i.1 i.2) r}
        {y : ℝ | y + (m : ℝ) ∈ win S R (q j.1 j.2) r} := by
    intro r hr i _ j _ n m hne
    apply win_disjoint hRpos (fun x k => hSper x r k)
    by_cases hij : i = j
    · subst hij
      exact self_sep (fun h => hne (by rw [h])) (hL r hr) hRpos
    · have hp : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have tri : ∀ X Y Z : ℝ, |X| ≤ |X + Y - Z| + |Y| + |Z| := fun X Y Z => by
        calc |X| = |(X + Y - Z) - Y + Z| := by ring_nf
          _ ≤ |X + Y - Z - Y| + |Z| := abs_add_le _ _
          _ ≤ |X + Y - Z| + |Y| + |Z| := by gcongr; exact abs_sub _ _
      have hs := hsep i.1 i.2 j.1 j.2 hp (m - n)
      have e1 : S (q j.1 j.2 + ((-(m - n) : ℤ) : ℝ)) r
          = S (q j.1 j.2) r + ((-(m - n) : ℤ) : ℝ) * L r := hSper _ r _
      have e2 : S (q j.1 j.2 + ((-(m - n) : ℤ) : ℝ)) t
          = S (q j.1 j.2) t + ((-(m - n) : ℤ) : ℝ) * L t := hSper _ t _
      have h3 := hF3 r t hr.2 (q i.1 i.2) (q j.1 j.2 + ((-(m - n) : ℤ) : ℝ))
      rw [e1, e2] at h3
      have h4 := tri (S i.1 t - S j.1 t + ((m - n : ℤ) : ℝ) * L t) (S (q i.1 i.2) t - S i.1 t)
        (S (q j.1 j.2) t - S j.1 t)
      have e3 : S i.1 t - S j.1 t + ((m - n : ℤ) : ℝ) * L t + (S (q i.1 i.2) t - S i.1 t)
          - (S (q j.1 j.2) t - S j.1 t)
          = S (q i.1 i.2) t - (S (q j.1 j.2) t + ((-(m - n) : ℤ) : ℝ) * L t) := by push_cast; ring
      have e4 : S (q i.1 i.2) r - (S (q j.1 j.2) r + ((-(m - n) : ℤ) : ℝ) * L r)
          = S (q i.1 i.2) r - S (q j.1 j.2) r + ((m - n : ℤ) : ℝ) * L r := by push_cast; ring
      rw [e3] at h4
      rw [e4] at h3
      have hY := hqp i.1 i.2
      have hZ := hqp j.1 j.2
      linarith
  -- Step 5: the packing bound
  have hcd : ∀ i : F, a i.1 i.2 - 1 ≤ b i.1 i.2 + 1 := fun i => by
    linarith [(hq i.1 i.2).1, (hq i.1 i.2).2]
  have hsubW : ∀ i : F, ∀ r ∈ Icc r₀ t, win S R (q i.1 i.2) r ⊆ Ioo (a i.1 i.2 - 1) (b i.1 i.2 + 1) :=
    fun i r hr => win_subset hRpos (hmono r) (hwin i.1 i.2 r hr).1 (hwin i.1 i.2 r hr).2
  have hPw : ∑ i ∈ F.attach, winPi S κ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2) t ≤ Kt t := by
    calc ∑ i ∈ F.attach, winPi S κ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2) t
        ≤ ∑ i ∈ F.attach, ∫ x in win S R (q i.1 i.2) t, κ x t * ν x t :=
          Finset.sum_le_sum fun i _ => winPi_le (hcd i) hRpos (ecx hcS t) (ecx hcκ t) (ecx hcν t)
            (fun x => (mul_pos (hκ x t) (hν x t)).le) (hsubW i t htI)
      _ ≤ ∫ x in Ioc x₀ (x₀ + 1), κ x t * ν x t :=
          sum_windows_le_real F.attach (fun i => win S R (q i.1 i.2) t) (fun i => hWm _ t)
            ((ecx hcκ t).mul (ecx hcν t)) (fun x => (mul_pos (hκ x t) (hν x t)).le) (hperκν t)
            (c := fun i => a i.1 i.2 - 1) (d := fun i => b i.1 i.2 + 1)
            (fun i => (hsubW i t htI).trans Ioo_subset_Icc_self) (hdisj t htI) x₀
      _ = Kt t := (hKtIoc t).symm
  obtain ⟨h, hhdef⟩ : ∃ h : F → ℝ → ℝ, h = fun i r => ∫ x in (a i.1 i.2 - 1)..(b i.1 i.2 + 1),
      {x | 0 < 1 - (S x r - S (q i.1 i.2) r) ^ 2 / R ^ 2}.indicator
        (fun x => κ x r * τ x r ^ 2 * ν x r) x := ⟨_, rfl⟩
  have hcD : Continuous (Function.uncurry fun x r => κ x r * τ x r ^ 2 * ν x r) :=
    (hcκ.mul (hcτ.pow 2)).mul hcν
  have hhint : ∀ i, IntervalIntegrable (h i) volume r₀ t := fun i => by
    rw [hhdef]
    have hc1 : Continuous fun p : ℝ × ℝ => S p.1 p.2 - S (q i.1 i.2) p.2 :=
      hcS.sub (hcS.comp (continuous_const.prodMk continuous_snd))
    have hcφ : Continuous (Function.uncurry fun x r => 1 - (S x r - S (q i.1 i.2) r) ^ 2 / R ^ 2) :=
      continuous_const.sub ((hc1.pow 2).div_const _)
    exact intervalIntegrable_window hcφ hcD (hcd i) r₀ t
  have hh0 : ∀ i r, 0 ≤ h i r := fun i r => by
    rw [hhdef]
    exact intervalIntegral.integral_nonneg (hcd i) (fun x _ => indicator_nonneg
      (fun x _ => mul_nonneg (mul_nonneg (hκ x r).le (sq_nonneg _)) (hν x r).le) x)
  have hstep1 : ∀ i : F, winTheta S κ τ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2)
      (t₀ i.1 i.2) t ≤ ∫ r in r₀..t, h i r := fun i => by
    have := intervalIntegral.integral_mono_interval (ht₀ i.1 i.2).1 (ht₀ i.1 i.2).2 le_rfl
      (Filter.Eventually.of_forall (hh0 i)) (hhint i)
    rw [hhdef] at this ⊢
    exact this
  have hcDt : Continuous fun r => ∫ x in x₀..x₀ + 1, κ x r * τ x r ^ 2 * ν x r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => κ x r * τ x r ^ 2 * ν x r) (hcD.comp continuous_swap) _ _
  have hstep2 : ∀ r ∈ Icc r₀ t, ∑ i ∈ F.attach, h i r
      ≤ ∫ x in x₀..x₀ + 1, κ x r * τ x r ^ 2 * ν x r := by
    intro r hr
    have e : ∀ i : F, h i r = ∫ x in win S R (q i.1 i.2) r, κ x r * τ x r ^ 2 * ν x r := fun i => by
      rw [hhdef]
      exact integral_indicator_window (hcd i) (hWm _ r) ((hsubW i r hr).trans Ioo_subset_Ioc_self)
    rw [Finset.sum_congr rfl fun i _ => e i, intervalIntegral.integral_of_le (by linarith)]
    exact sum_windows_le_real F.attach (fun i => win S R (q i.1 i.2) r) (fun i => hWm _ r)
      (g := fun x => κ x r * τ x r ^ 2 * ν x r) (ecx hcD r)
      (fun x => mul_nonneg (mul_nonneg (hκ x r).le (sq_nonneg _)) (hν x r).le) (hperD r)
      (c := fun i => a i.1 i.2 - 1) (d := fun i => b i.1 i.2 + 1)
      (fun i => (hsubW i r hr).trans Ioo_subset_Icc_self) (hdisj r hr) x₀
  have hTh : ∑ i ∈ F.attach, winTheta S κ τ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2)
      (t₀ i.1 i.2) t ≤ Kt r₀ - Kt t := by
    calc _ ≤ ∑ i ∈ F.attach, ∫ r in r₀..t, h i r := Finset.sum_le_sum fun i _ => hstep1 i
      _ = ∫ r in r₀..t, ∑ i ∈ F.attach, h i r :=
          (intervalIntegral.integral_finsetSum fun i _ => hhint i).symm
      _ ≤ ∫ r in r₀..t, ∫ x in x₀..x₀ + 1, κ x r * τ x r ^ 2 * ν x r :=
          intervalIntegral.integral_mono_on hr₀t (by
              have := IntervalIntegrable.sum F.attach fun i _ => hhint i
              convert this using 1; funext r; simp [Finset.sum_apply])
            (hcDt.intervalIntegrable _ _) hstep2
      _ = Kt r₀ - Kt t := by rw [hF2, hKt]
  have hpack := packing_bound F.attach
    (Pw := fun i => winPi S κ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2) t)
    (Th := fun i => winTheta S κ τ ν (a i.1 i.2 - 1) (b i.1 i.2 + 1) R (q i.1 i.2) (t₀ i.1 i.2) t)
    (K₀ := K₀) (fun i _ => hsurv i.1 i.2) hPw hTh (by rw [hKt]; exact hKK₀ r₀ ⟨le_rfl, hr₀t⟩)
  rwa [Finset.card_attach] at hpack

end Untwisting
