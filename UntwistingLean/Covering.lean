import Mathlib

/-!
# The counting in `prop:crossing` (Steps 2, 5 and 6)

The curve at time `t` is parametrised by arclength on `[0, L]`.

* `covering_bound` (Step 2): if `0 ≤ κ ≤ 2k` on `S ⊆ [0, L]`, there is a finite `Δ`-separated set
  `F ⊆ S` with `∫_S κ ≤ 4kΔ · #F`. Take `F` maximal. It exists because a `Δ`-separated set in
  `[0, L]` has at most `(L + Δ)/Δ` points, by disjoint intervals. Maximality means the arcs of
  radius `Δ` about `F` cover `S`.
* `packing_bound` (Step 5): if each chosen point keeps `Π_i + Θ_i ≥ 1/2017`, with `∑ Π_i ≤ K(t)`
  and `∑ Θ_i ≤ K(t - Λ₀⁻²) - K(t) ≤ K₀ - K(t)`, then `#F ≤ 2017 K₀`.
* `one_scale` (Step 6): together, `∫_S κ ≤ 4kΔ · 2017 K₀`.

Steps 3–4 (each chosen point has a bump that survives in its own window, and the windows are
disjoint) are flow estimates; here they enter as the hypothesis of `packing_bound`.
-/

open MeasureTheory Set Finset

namespace Untwisting

/-- A `Δ`-separated finite set. -/
def Separated (Δ : ℝ) (F : Finset ℝ) : Prop := ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → Δ ≤ |p - p'|

/-- A `Δ`-separated set in `[0, L]` has at most `(L + Δ)/Δ` points. -/
lemma card_le_of_separated {L Δ : ℝ} (hL0 : 0 ≤ L) (hΔ : 0 < Δ) {F : Finset ℝ} (hF : ↑F ⊆ Icc 0 L)
    (hsep : Separated Δ F) : (F.card : ℝ) * Δ ≤ L + Δ := by
  -- the intervals `(p - Δ/2, p + Δ/2)` are disjoint and lie in `(-Δ/2, L + Δ/2)`
  have hdisj : (F : Set ℝ).PairwiseDisjoint fun p => Ioo (p - Δ / 2) (p + Δ / 2) := by
    intro p hp p' hp' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases le_abs'.mp (hsep p hp p' hp' hne) with h | h <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hsub : (⋃ p ∈ F, Ioo (p - Δ / 2) (p + Δ / 2)) ⊆ Ioo (-(Δ / 2)) (L + Δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    have := hF hp
    exact ⟨by linarith [this.1, hx.1], by linarith [this.2, hx.2]⟩
  have hmeas := measure_biUnion_finset (μ := volume) hdisj (fun p _ => measurableSet_Ioo)
  have hle := measure_mono (μ := volume) hsub
  rw [hmeas] at hle
  simp only [Real.volume_Ioo] at hle
  have e : ∀ p : ℝ, p + Δ / 2 - (p - Δ / 2) = Δ := fun p => by ring
  simp only [e, Finset.sum_const, nsmul_eq_mul] at hle
  rw [show L + Δ / 2 - -(Δ / 2) = L + Δ by ring] at hle
  have hL : 0 ≤ L + Δ := by linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp hle

/-- Step 2: the covering bound. -/
theorem covering_bound {S : Set ℝ} {κ : ℝ → ℝ} {L k Δ : ℝ} (hL0 : 0 ≤ L) (hS : S ⊆ Icc 0 L)
    (hSm : MeasurableSet S) (hΔ : 0 < Δ) (hκ0 : ∀ x ∈ S, 0 ≤ κ x) (hκk : ∀ x ∈ S, κ x ≤ 2 * k)
    (hint : IntegrableOn κ S) :
    ∃ F : Finset ℝ, ↑F ⊆ S ∧ Separated Δ F ∧ ∫ x in S, κ x ≤ 4 * k * Δ * F.card := by
  -- the achievable cardinalities are bounded
  set A := {n : ℕ | ∃ F : Finset ℝ, ↑F ⊆ S ∧ Separated Δ F ∧ F.card = n}
  have hA0 : 0 ∈ A := ⟨∅, by simp, by simp [Separated], rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨⌊(L + Δ) / Δ⌋₊, fun n ⟨F, hFS, hsep, hn⟩ => ?_⟩
    have := card_le_of_separated hL0 hΔ (hFS.trans hS) hsep
    rw [← hn]
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]; exact this
  obtain ⟨F, hFS, hsep, hcard⟩ := Nat.sSup_mem ⟨0, hA0⟩ hbdd
  refine ⟨F, hFS, hsep, ?_⟩
  -- maximality: every point of `S` is within `Δ` of `F`
  have hcover : ∀ x ∈ S, ∃ p ∈ F, |x - p| < Δ := by
    intro x hx
    by_contra h
    push Not at h
    have hxF : x ∉ F := fun hxF => by have := h x hxF; simp at this; linarith
    have hmem : (insert x F).card ∈ A := by
      refine ⟨insert x F, ?_, ?_, rfl⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hx hFS
      · intro p hp p' hp' hne
        rw [Finset.mem_insert] at hp hp'
        rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
        · exact absurd rfl hne
        · exact h p' hp'
        · rw [abs_sub_comm]; exact h p hp
        · exact hsep p hp p' hp' hne
    have := le_csSup hbdd hmem
    rw [Finset.card_insert_of_notMem hxF, ← hcard] at this
    omega
  -- integrate: `∫_S κ ≤ ∑_p ∫_{S ∩ (p-Δ, p+Δ)} κ ≤ #F · 2k · 2Δ`
  have hk : 0 ≤ k ∨ F = ∅ := by
    rcases F.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · exact Or.inr h
    · left; have := hκk p (hFS hp); have := hκ0 p (hFS hp); linarith
  set B : ℝ → Set ℝ := fun p => Ioo (p - Δ) (p + Δ)
  have hind : ∀ x ∈ S, κ x ≤ ∑ p ∈ F, (B p).indicator κ x := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hcover x hx
    have hxB : x ∈ B p := by
      simp only [B, Set.mem_Ioo]; constructor <;> linarith [(abs_lt.mp hxp).1, (abs_lt.mp hxp).2]
    calc κ x = (B p).indicator κ x := (Set.indicator_of_mem hxB κ).symm
      _ ≤ ∑ q ∈ F, (B q).indicator κ x := by
          apply Finset.single_le_sum (f := fun q => (B q).indicator κ x) _ hp
          intro q _
          by_cases hq : x ∈ B q
          · rw [Set.indicator_of_mem hq]; exact hκ0 x hx
          · rw [Set.indicator_of_notMem hq]
  have hintB : ∀ p ∈ F, IntegrableOn ((B p).indicator κ) S :=
    fun p _ => hint.indicator measurableSet_Ioo
  calc ∫ x in S, κ x ≤ ∫ x in S, ∑ p ∈ F, (B p).indicator κ x :=
        setIntegral_mono_on hint (integrable_finsetSum _ hintB) hSm hind
    _ = ∑ p ∈ F, ∫ x in S, (B p).indicator κ x := integral_finsetSum _ hintB
    _ ≤ ∑ _p ∈ F, 4 * k * Δ := by
        apply Finset.sum_le_sum
        intro p hp
        have hk0 : 0 ≤ k := by
          rcases hk with h | h
          · exact h
          · rw [h] at hp; simp at hp
        rw [setIntegral_indicator measurableSet_Ioo]
        calc ∫ x in S ∩ B p, κ x ≤ ∫ x in S ∩ B p, 2 * k :=
              setIntegral_mono_on (hint.mono_set Set.inter_subset_left)
                (integrableOn_const (by
                  exact ((measure_mono Set.inter_subset_right).trans_lt measure_Ioo_lt_top).ne))
                (hSm.inter measurableSet_Ioo) (fun x hx => hκk x hx.1)
          _ = volume.real (S ∩ B p) * (2 * k) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ (2 * Δ) * (2 * k) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              calc volume.real (S ∩ B p) ≤ volume.real (B p) :=
                    measureReal_mono Set.inter_subset_right measure_Ioo_lt_top.ne
                _ = 2 * Δ := by simp only [B, Real.volume_real_Ioo]; rw [max_eq_left (by linarith)]; ring
          _ = 4 * k * Δ := by ring
    _ = 4 * k * Δ * F.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Step 5: the packing bound. -/
theorem packing_bound {ι : Type*} (F : Finset ι) {Pw Th : ι → ℝ} {Kt Kprev K₀ : ℝ}
    (hsurv : ∀ i ∈ F, 1 / 2017 ≤ Pw i + Th i) (hPw : ∑ i ∈ F, Pw i ≤ Kt)
    (hTh : ∑ i ∈ F, Th i ≤ Kprev - Kt) (hK : Kprev ≤ K₀) : (F.card : ℝ) ≤ 2017 * K₀ := by
  have h1 : (F.card : ℝ) * (1 / 2017) ≤ ∑ i ∈ F, (Pw i + Th i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hsurv
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- Step 6: one curvature scale. If every `Δ`-separated subset of `S` has at most `2017 K₀`
points (which is what Steps 3–5 give), then `∫_S κ ≤ 4kΔ · 2017 K₀`. -/
theorem one_scale {S : Set ℝ} {κ : ℝ → ℝ} {L k Δ K₀ : ℝ} (hL0 : 0 ≤ L) (hS : S ⊆ Icc 0 L)
    (hSm : MeasurableSet S) (hΔ : 0 < Δ) (hκ0 : ∀ x ∈ S, 0 ≤ κ x) (hκk : ∀ x ∈ S, κ x ≤ 2 * k)
    (hint : IntegrableOn κ S) (hk : 0 ≤ k)
    (hpack : ∀ F : Finset ℝ, ↑F ⊆ S → Separated Δ F → (F.card : ℝ) ≤ 2017 * K₀) :
    ∫ x in S, κ x ≤ 4 * k * Δ * (2017 * K₀) := by
  obtain ⟨F, hFS, hsep, hcov⟩ := covering_bound hL0 hS hSm hΔ hκ0 hκk hint
  exact hcov.trans (mul_le_mul_of_nonneg_left (hpack F hFS hsep) (by positivity))

end Untwisting
