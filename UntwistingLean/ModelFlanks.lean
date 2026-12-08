import Mathlib
import UntwistingLean.Flank

/-!
# The two flanks of a model near-miss (`thm:model` (b), static half)

In the linear model (`b = 1`), suppose that `κ ≥ |s|` on the flanks, that the core gives
`τ(±d) ≥ 1/(4d)` (`lem:corebound` (iii)), and that at some `ρ ≥ d^{1/4}` the profile has come back
down, `τ(±ρ) ≤ 40d/ρ²` (from `ζ(±ρ) < 40d`, as `lem:modelwindow` provides). Then the Dirichlet
integral over the two flanks `[d, ρ]` and `[-ρ, -d]` is at least `6 log(1/d) - 42`.

This is `lem:oneflank` with `b = 1`, `δ = 0` and `A = 160` on each flank, as in the paper's proof
of `thm:model` (b). The paper assumes `d ≤ 10⁻⁵`; `d ≤ 1/100` is enough here.
-/

open MeasureTheory intervalIntegral Set Real

namespace Untwisting

lemma log_160_le : log 160 ≤ 21 / 4 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h5 : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
  have hq : (1.25 : ℝ) ≤ exp (1 / 4) := by linarith [add_one_le_exp (1 / 4 : ℝ)]
  have : exp (21 / 4) = exp 5 * exp (1 / 4) := by rw [← exp_add]; norm_num
  rw [this, h5]
  have : (2.718 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  nlinarith

/-- One flank `[d, ρ]` with `κ ≥ s`: the Dirichlet integral is at least `4 log(ρ/d) - 4 log 160`. -/
lemma model_flank {d ρ : ℝ} {κ τ τ' : ℝ → ℝ} (hd : 0 < d) (hρ : d < ρ)
    (hlog : log 160 ≤ 2 * log (ρ / d))
    (hκc : ContinuousOn κ (Icc d ρ)) (hκ : ∀ x ∈ Icc d ρ, x ≤ κ x)
    (hτc : ContinuousOn τ (Icc d ρ)) (hτ : ∀ x ∈ Icc d ρ, 0 < τ x)
    (hτd : ∀ x ∈ Ioo d ρ, HasDerivAt τ (τ' x) x) (hτ'c : ContinuousOn τ' (Icc d ρ))
    (hcore : 1 / (4 * d) ≤ τ d) (hend : τ ρ ≤ 40 * d / ρ ^ 2) :
    4 * log (ρ / d) - 4 * log 160 ≤ ∫ x in d..ρ, κ x * (τ' x / τ x) ^ 2 := by
  have hκpos : ∀ x ∈ Icc d ρ, 0 < κ x := fun x hx => by linarith [hκ x hx, hx.1]
  -- `∫ 1/κ ≤ ∫ 1/s = log(ρ/d)`
  have hlen : ∫ x in d..ρ, 1 / κ x ≤ (1 + 0) * log (ρ / d) / 1 := by
    rw [add_zero, one_mul, div_one, ← integral_one_div_of_pos hd (hd.trans hρ)]
    apply integral_mono_on hρ.le
    · exact (continuousOn_const.div hκc (fun x hx => (hκpos x hx).ne')).intervalIntegrable_of_Icc
        hρ.le
    · exact (continuousOn_const.div continuousOn_id
        (fun x (hx : x ∈ Icc d ρ) => (hd.trans_le hx.1).ne')).intervalIntegrable_of_Icc hρ.le
    · intro x hx
      exact one_div_le_one_div_of_le (hd.trans_le hx.1) (hκ x hx)
  -- `τ(d)/τ(ρ) ≥ (ρ/d)²/160`
  have hτρ := hτ ρ ⟨hρ.le, le_rfl⟩
  have hratio : (160 : ℝ)⁻¹ * (ρ / d) ^ 2 ≤ τ d / τ ρ := by
    rw [le_div_iff₀ hτρ]
    have hρ0 : 0 < ρ := hd.trans hρ
    calc (160 : ℝ)⁻¹ * (ρ / d) ^ 2 * τ ρ ≤ (160 : ℝ)⁻¹ * (ρ / d) ^ 2 * (40 * d / ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hend (by positivity)
      _ = 1 / (4 * d) := by field_simp; ring
      _ ≤ τ d := hcore
  have := oneflank hd hρ one_pos le_rfl (by norm_num : (1 : ℝ) ≤ 160) hlog hκc hκpos hτc hτ hτd
    hτ'c hlen hratio
  simpa using this

/-- `thm:model` (b), static half: the two flanks together give at least `6 log(1/d) - 42`. -/
theorem model_flanks {d ρ : ℝ} {κ τ τ' : ℝ → ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hρ : d ^ (1 / 4 : ℝ) ≤ ρ)
    (hκc : ContinuousOn κ (Icc (-ρ) ρ)) (hκ : ∀ x ∈ Icc (-ρ) ρ, |x| ≤ κ x)
    (hτc : ContinuousOn τ (Icc (-ρ) ρ)) (hτ : ∀ x ∈ Icc (-ρ) ρ, 0 < τ x)
    (hτd : ∀ x ∈ Ioo (-ρ) ρ, HasDerivAt τ (τ' x) x) (hτ'c : ContinuousOn τ' (Icc (-ρ) ρ))
    (hcoreR : 1 / (4 * d) ≤ τ d) (hcoreL : 1 / (4 * d) ≤ τ (-d))
    (hendR : τ ρ ≤ 40 * d / ρ ^ 2) (hendL : τ (-ρ) ≤ 40 * d / ρ ^ 2) :
    6 * log (1 / d) - 42 ≤
      (∫ x in d..ρ, κ x * (τ' x / τ x) ^ 2) + ∫ x in (-ρ)..(-d), κ x * (τ' x / τ x) ^ 2 := by
  -- `ρ/d ≥ d^{-3/4}`, so `log(ρ/d) ≥ (3/4) log(1/d)`
  have hd14 : 0 < d ^ (1 / 4 : ℝ) := rpow_pos_of_pos hd _
  have hdlt : d < d ^ (1 / 4 : ℝ) := by
    have : d ^ (1 : ℝ) < d ^ (1 / 4 : ℝ) :=
      rpow_lt_rpow_of_exponent_gt hd (by linarith) (by norm_num)
    simpa using this
  have hdρ : d < ρ := hdlt.trans_le hρ
  have hΞ : 3 / 4 * log (1 / d) ≤ log (ρ / d) := by
    calc 3 / 4 * log (1 / d) = 1 / 4 * log d - log d := by rw [one_div, log_inv]; ring
      _ = log (d ^ (1 / 4 : ℝ) / d) := by rw [log_div hd14.ne' hd.ne', log_rpow hd]
      _ ≤ log (ρ / d) := log_le_log (by positivity) (div_le_div_of_nonneg_right hρ hd.le)
  have hL : log 100 ≤ log (1 / d) :=
    log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
  have hl100 : 7 / 2 ≤ log 100 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    have : exp (7 / 2) ≤ exp 4 := exp_le_exp.mpr (by norm_num)
    have h4 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    have : exp 1 ^ 4 ≤ (2.7183 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le (by linarith) 4
    nlinarith
  have h160 := log_160_le
  have hlog : log 160 ≤ 2 * log (ρ / d) := by linarith
  -- the right flank
  have hsub : Icc d ρ ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) le_rfl
  have hR := model_flank hd hdρ hlog (hκc.mono hsub)
    (fun x hx => (le_abs_self x).trans (hκ x (hsub hx))) (hτc.mono hsub)
    (fun x hx => hτ x (hsub hx))
    (fun x hx => hτd x ⟨by linarith [hx.1], hx.2⟩) (hτ'c.mono hsub) hcoreR hendR
  -- the left flank, by reflection `s ↦ -s`
  have hmap : ∀ x ∈ Icc d ρ, -x ∈ Icc (-ρ) ρ := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hL' := model_flank (κ := fun x => κ (-x)) (τ := fun x => τ (-x)) (τ' := fun x => -τ' (-x))
    hd hdρ hlog
    (hκc.comp continuousOn_neg (fun x hx => hmap x hx))
    (fun x hx => by
      have := hκ (-x) (hmap x hx); rw [abs_neg, abs_of_pos (hd.trans_le hx.1)] at this; exact this)
    (hτc.comp continuousOn_neg (fun x hx => hmap x hx))
    (fun x hx => hτ (-x) (hmap x hx))
    (fun x hx => by
      exact ((hτd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
        (hasDerivAt_neg x)).congr_deriv (by ring))
    ((hτ'c.comp continuousOn_neg (fun x hx => hmap x hx)).neg)
    (by simpa using hcoreL) (by simpa using hendL)
  have hrefl : ∫ x in d..ρ, κ (-x) * (-τ' (-x) / τ (-x)) ^ 2
      = ∫ x in (-ρ)..(-d), κ x * (τ' x / τ x) ^ 2 := by
    have := intervalIntegral.integral_comp_neg (a := d) (b := ρ)
      (fun x => κ x * (τ' x / τ x) ^ 2)
    rw [← this]
    congr 1; ext x; simp only [neg_div, neg_sq]
  rw [hrefl] at hL'
  linarith

end Untwisting
