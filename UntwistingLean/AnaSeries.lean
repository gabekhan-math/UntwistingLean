import Mathlib

/-!
# Double power series on the unit polydisc (stage (e), part 1)

Mathlib has no Osgood or Hartogs lemma, so a function on `ℂ × ℂ` given by a double power series
is made analytic through a `FormalMultilinearSeries`:
* `mono n a`: the monomial `z^a w^(n-a)` as a continuous multilinear map, of norm `≤ 1`;
* `dser c`: the series `p_n = ∑_{a ≤ n} c_{a,n-a} mono n a`;
* `dser_analytic`: if `|c_{ab}| ≤ K` then `(dser c).sum` is analytic on the unit polydisc;
* `dser_sum`: there it equals `∑'_a ∑'_b c_{ab} z^a w^b`.
-/

open scoped NNReal ENNReal
open Finset Metric

namespace Untwisting
namespace Ana

/-- The monomial `z^a w^(n-a)` as a continuous multilinear map on `ℂ × ℂ`. -/
noncomputable def mono (n a : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    (fun i : Fin n => if (i : ℕ) < a then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma mono_apply (n a : ℕ) (ha : a ≤ n) (v : ℂ × ℂ) :
    mono n a (fun _ => v) = v.1 ^ a * v.2 ^ (n - a) := by
  unfold mono
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have e : ∀ i : Fin n, ((if (i : ℕ) < a then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ) v) = (fun k : ℕ => if k < a then v.1 else v.2) i := by
    intro i; split_ifs with h <;> simp [h]
  simp only [e]
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => if k < a then v.1 else v.2) n,
    ← prod_range_mul_prod_Ico _ ha]
  rw [prod_congr rfl (fun k hk => if_pos (mem_range.1 hk)),
    prod_congr rfl (fun k hk => if_neg (by rw [mem_Ico] at hk; omega))]
  simp

lemma norm_mono_le (n a : ℕ) : ‖mono n a‖ ≤ 1 := by
  unfold mono
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos h
  have h2 : ∏ i : Fin n, ‖(if (i : ℕ) < a then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    split_ifs
    · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
    · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The double power series `∑ c_{ab} z^a w^b`, graded by `a + b`. -/
noncomputable def dser (c : ℕ → ℕ → ℂ) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n => ∑ a ∈ range (n + 1), c a (n - a) • mono n a

lemma dser_apply (c : ℕ → ℕ → ℂ) (n : ℕ) (v : ℂ × ℂ) :
    dser c n (fun _ => v) = ∑ a ∈ range (n + 1), c a (n - a) * (v.1 ^ a * v.2 ^ (n - a)) := by
  unfold dser
  rw [ContinuousMultilinearMap.sum_apply]
  refine sum_congr rfl fun a ha => ?_
  rw [ContinuousMultilinearMap.smul_apply, mono_apply n a (by rw [mem_range] at ha; omega),
    smul_eq_mul]

lemma norm_dser_le {c : ℕ → ℕ → ℂ} {K : ℝ} (hc : ∀ a b, ‖c a b‖ ≤ K) (n : ℕ) :
    ‖dser c n‖ ≤ (n + 1) * K := by
  unfold dser
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ range (n + 1), ‖c a (n - a) • mono n a‖ ≤ ∑ a ∈ range (n + 1), K :=
        sum_le_sum fun a _ => by
          rw [norm_smul]
          calc ‖c a (n - a)‖ * ‖mono n a‖ ≤ K * 1 :=
                mul_le_mul (hc _ _) (norm_mono_le n a) (norm_nonneg _)
                  ((norm_nonneg _).trans (hc 0 0))
            _ = K := mul_one K
    _ = (n + 1) * K := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma one_le_radius {c : ℕ → ℕ → ℂ} {K : ℝ} (hc : ∀ a b, ‖c a b‖ ≤ K) :
    (1 : ℝ≥0∞) ≤ (dser c).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  refine (dser c).le_radius_of_summable ?_
  have hs : Summable fun n : ℕ => ((n : ℝ) ^ 1 * (r : ℝ) ^ n + (r : ℝ) ^ n) * K := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg r.2]; exact hr1)
    have h2 := summable_geometric_of_lt_one r.2 hr1
    exact (h1.add h2).mul_right K
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.2 n))
    (fun n => ?_) hs
  have := norm_dser_le hc n
  have hr0 : 0 ≤ (r : ℝ) ^ n := pow_nonneg r.2 n
  calc ‖dser c n‖ * (r : ℝ) ^ n ≤ ((n + 1) * K) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right this hr0
    _ = _ := by ring

lemma ball_one_eq : ball (0 : ℂ × ℂ) 1 = ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
  rw [← ball_prod_same]; rfl

/-- **Analyticity on the unit polydisc.** -/
lemma dser_analytic {c : ℕ → ℕ → ℂ} {K : ℝ} (hc : ∀ a b, ‖c a b‖ ≤ K) :
    AnalyticOnNhd ℂ (dser c).sum (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  intro v hv
  have hr := one_le_radius hc
  have hp := (dser c).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)
  refine hp.analyticAt_of_mem ?_
  rw [← ball_one_eq] at hv
  rw [Metric.mem_eball, edist_zero_right]
  have : ‖v‖ < 1 := by simpa using hv
  calc (‖v‖₊ : ℝ≥0∞) < 1 := by exact_mod_cast this
    _ ≤ _ := hr

/-- **The value as an iterated double sum.** -/
lemma dser_sum {c : ℕ → ℕ → ℂ} {K : ℝ} (hc : ∀ a b, ‖c a b‖ ≤ K) {v : ℂ × ℂ}
    (hv : v ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    (dser c).sum v = ∑' a, ∑' b, c a b * (v.1 ^ a * v.2 ^ b) := by
  have h1 : ‖v.1‖ < 1 := by simpa using hv.1
  have h2 : ‖v.2‖ < 1 := by simpa using hv.2
  set f : ℕ × ℕ → ℂ := fun p => c p.1 p.2 * (v.1 ^ p.1 * v.2 ^ p.2) with hf
  have hsum : Summable f := by
    have hg1 := summable_geometric_of_lt_one (norm_nonneg v.1) h1
    have hg2 := summable_geometric_of_lt_one (norm_nonneg v.2) h2
    have hprod : Summable fun p : ℕ × ℕ => ‖v.1‖ ^ p.1 * ‖v.2‖ ^ p.2 :=
      hg1.mul_of_nonneg hg2 (fun _ => pow_nonneg (norm_nonneg _) _)
        (fun _ => pow_nonneg (norm_nonneg _) _)
    refine Summable.of_norm_bounded (hprod.mul_left K) fun p => ?_
    simp only [hf, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc _ _) (by positivity)
  have e1 : (dser c).sum v = ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl := by
    unfold FormalMultilinearSeries.sum
    refine tsum_congr fun n => ?_
    rw [dser_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [e1]
  have e2 : ∑' p, f p = ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl := by
    conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
    exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hsum).tsum_sigma'
      (fun n => (hasSum_fintype _).summable)
  rw [← e2, hsum.tsum_prod']
  exact fun a => hsum.comp_injective (Prod.mk_right_injective a)

end Ana
end Untwisting
