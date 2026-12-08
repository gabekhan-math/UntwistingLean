import Mathlib
import UntwistingLean.ArgumentPrinciple

/-!
# Zeros cannot cross the real axis without touching it (the last step of `thm:finite`)

`zeros_cross`: let `Ψ(σ, z)` be jointly continuous, analytic in `z` on a neighbourhood of the
closed disc `B = D̄(p, ρ)` for `σ ∈ [T₁, T₂]`, with no zeros on the boundary circle and no real
zeros in `B`. If at `σ = T₁` every zero in `B` lies above the axis, then so does every zero at
`σ = T₂`. (In `thm:finite`: `Ψ = ψ`, no real zeros is (W4), all zeros above the axis at `-T` is
`lem:horiz`, and a zero below the axis at `+T` comes from `one_zero_near`.)

The paper uses Hurwitz's theorem and the continuity of `min Im z_j(σ)`. Here the proof is by
connectedness of `[T₁, T₂]`:
* "every zero in `B` is above the axis" is an open condition (`above_open`): `Ψ ≠ 0` on the
  compact set `B ∩ {Im ≤ 0}` persists, by the tube lemma;
* its failure is open (`below_open`): a zero below the axis lies in a small disc below the axis
  whose boundary carries no zero, and Rouché keeps a zero in that disc for nearby `σ`.
-/

open Complex Metric Set Filter Topology

namespace Untwisting

/-- A zero `u` of finite order in `D̄(c, R)` makes the zero count positive. -/
lemma zeroCount_pos {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    {u : ℂ} (hu : u ∈ closedBall c R) (hfu : f u = 0) (hne : ¬ ∀ᶠ z in 𝓝 u, f z = 0) :
    0 < zeroCount f c R := by
  set D := MeromorphicOn.divisor f (closedBall c R)
  have hfin := D.finiteSupport (isCompact_closedBall c R)
  have hDu : 0 < D u := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu]
    have h1 : analyticOrderAt f u ≠ ⊤ := fun h => hne (analyticOrderAt_eq_top.mp h)
    have h2 : analyticOrderAt f u ≠ 0 := fun h => by
      rcases analyticOrderAt_eq_zero.mp h with h | h
      · exact h (hf u hu)
      · exact h hfu
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h1
    rw [← hm] at h2 ⊢
    have : m ≠ 0 := by intro h0; apply h2; rw [h0]; rfl
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold zeroCount
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · have hu' : u ∈ hfin.toFinset := by simp [D, hDu.ne']
    exact lt_of_lt_of_le hDu
      (Finset.single_le_sum (fun i _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf i) hu')
  · intro x hx
    simpa [D] using hx

variable {Ψ : ℝ → ℂ → ℂ} {p : ℂ} {ρ : ℝ}

/-- "Every zero in `B` lies above the axis" persists. -/
lemma above_open (hc : Continuous (Function.uncurry Ψ)) {σ₀ : ℝ}
    (h0 : ∀ z ∈ closedBall p ρ, Ψ σ₀ z = 0 → 0 < z.im) :
    ∀ᶠ σ in 𝓝 σ₀, ∀ z ∈ closedBall p ρ, Ψ σ z = 0 → 0 < z.im := by
  set K := closedBall p ρ ∩ {z : ℂ | z.im ≤ 0}
  have hK : IsCompact K :=
    (isCompact_closedBall p ρ).inter_right (isClosed_le Complex.continuous_im continuous_const)
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := σ₀)
    (P := fun σ z => Ψ σ z ≠ 0) fun z hz => by
      have hne : Ψ σ₀ z ≠ 0 := fun h => by linarith [h0 z hz.1 h, show z.im ≤ 0 from hz.2]
      exact hc.continuousAt.eventually_ne hne
  filter_upwards [hev] with σ hσ z hz hz0
  by_contra hle
  push Not at hle
  exact hσ z ⟨hz, hle⟩ hz0

/-- A zero below the axis persists. -/
lemma below_open (hρ : 0 < ρ) (hc : Continuous (Function.uncurry Ψ)) {σ₀ : ℝ}
    (han₀ : AnalyticOnNhd ℂ (Ψ σ₀) (closedBall p ρ))
    (hbd₀ : ∀ z ∈ sphere p ρ, Ψ σ₀ z ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall p ρ) (hzero : Ψ σ₀ z₀ = 0) (him : z₀.im < 0) :
    ∀ᶠ σ in 𝓝 σ₀, AnalyticOnNhd ℂ (Ψ σ) (closedBall p ρ) →
      ∃ z ∈ closedBall p ρ, Ψ σ z = 0 ∧ z.im < 0 := by
  -- `z₀` is inside the open disc
  have hz₀b : dist z₀ p < ρ := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact h
    · exact absurd hzero (hbd₀ z₀ (mem_sphere.2 h))
  -- `z₀` is an isolated zero
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, Ψ σ₀ z ≠ 0 := by
    rcases (han₀ z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := han₀.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall p ρ).isPreconnected hz₀ h
      have hpρ : p + ρ ∈ sphere p ρ := by simp [abs_of_pos hρ]
      exact hbd₀ _ hpρ (this (sphere_subset_closedBall hpρ))
    · exact h
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hiso)
  -- a small disc about `z₀`, inside `B` and below the axis
  set r := min (r₁ / 2) (min ((ρ - dist z₀ p) / 2) (-z₀.im / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hsubB : closedBall z₀ r ⊆ closedBall p ρ := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    have h1 : r ≤ (ρ - dist z₀ p) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [dist_triangle z z₀ p]
  have hbelow : ∀ z ∈ closedBall z₀ r, z.im < 0 := fun z hz => by
    have h1 : r ≤ -z₀.im / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h2
    have h3 : ‖z - z₀‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    have := (abs_le.1 (h2.trans h3)).2
    linarith
  have hsph : ∀ z ∈ sphere z₀ r, Ψ σ₀ z ≠ 0 := fun z hz => by
    have h1 : dist z z₀ = r := hz
    refine hr₁' (by linarith [min_le_left (r₁ / 2) (min ((ρ - dist z₀ p) / 2) (-z₀.im / 2))])
      fun h => ?_
    rw [h, dist_self] at h1
    linarith
  -- the zero count of `Ψ σ₀` on the small disc is positive
  have hpos : 0 < zeroCount (Ψ σ₀) z₀ r := by
    refine zeroCount_pos (han₀.mono hsubB) (mem_closedBall_self hr.le) hzero fun hev => ?_
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, False := by
      filter_upwards [hiso, nhdsWithin_le_nhds hev] with z h h' using h h'
    exact (Filter.eventually_false_iff_eq_bot.1 h1 |>.symm ▸ inferInstance : (⊥ : Filter ℂ).NeBot).ne rfl
  -- nearby `σ` keep the same count (Rouché)
  have hev := (isCompact_sphere z₀ r).eventually_forall_of_forall_eventually (x₀ := σ₀)
    (P := fun σ z => ‖Ψ σ z - Ψ σ₀ z‖ < ‖Ψ σ₀ z‖) fun z hz => by
      have hcz : ContinuousAt (fun q : ℝ × ℂ => ‖Ψ q.1 q.2 - Ψ σ₀ q.2‖ - ‖Ψ σ₀ q.2‖)
          (σ₀, z) :=
        ((hc.continuousAt.sub ((hc.comp (continuous_const.prodMk continuous_snd)).continuousAt)).norm.sub
          ((hc.comp (continuous_const.prodMk continuous_snd)).continuousAt.norm))
      have h0 : ‖Ψ σ₀ z - Ψ σ₀ z‖ - ‖Ψ σ₀ z‖ < 0 := by
        rw [sub_self, norm_zero, zero_sub, neg_lt_zero]; exact norm_pos_iff.2 (hsph z hz)
      filter_upwards [hcz.eventually (gt_mem_nhds h0)] with q hq
      linarith
  filter_upwards [hev] with σ hσ hanσ
  have hR := rouche hr (hanσ.mono hsubB) (han₀.mono hsubB) hσ
  obtain ⟨z, hz, hz0⟩ := exists_zero_of_zeroCount_ne_zero (hanσ.mono hsubB) (by omega)
  exact ⟨z, hsubB hz, hz0, hbelow z hz⟩

/-- Zeros cannot cross the real axis without a real zero. -/
theorem zeros_cross {T₁ T₂ : ℝ} (hρ : 0 < ρ) (hT : T₁ ≤ T₂)
    (hc : Continuous (Function.uncurry Ψ))
    (han : ∀ σ ∈ Icc T₁ T₂, AnalyticOnNhd ℂ (Ψ σ) (closedBall p ρ))
    (hbd : ∀ σ ∈ Icc T₁ T₂, ∀ z ∈ sphere p ρ, Ψ σ z ≠ 0)
    (hreal : ∀ σ ∈ Icc T₁ T₂, ∀ z ∈ closedBall p ρ, z.im = 0 → Ψ σ z ≠ 0)
    (hstart : ∀ z ∈ closedBall p ρ, Ψ T₁ z = 0 → 0 < z.im) :
    ∀ z ∈ closedBall p ρ, Ψ T₂ z = 0 → 0 < z.im := by
  set S := {σ : ℝ | ∀ z ∈ closedBall p ρ, Ψ σ z = 0 → 0 < z.im}
  by_contra hend
  set u := interior S
  set v := interior {σ : ℝ | σ ∈ Icc T₁ T₂ → σ ∉ S}
  have hcover : Icc T₁ T₂ ⊆ u ∪ v := by
    intro σ hσ
    by_cases hS : σ ∈ S
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (above_open hc hS))
    · right
      simp only [S, mem_ofPred_eq, not_forall] at hS
      obtain ⟨z₀, hz₀, hzero, him⟩ := hS
      push Not at him
      have him' : z₀.im < 0 :=
        lt_of_le_of_ne him fun h => hreal σ hσ z₀ hz₀ h hzero
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [below_open hρ hc (han σ hσ) (hbd σ hσ) hz₀ hzero him'] with σ' h hσ' hS'
      obtain ⟨z, hz, hz0, hzim⟩ := h (han σ' hσ')
      linarith [hS' z hz hz0]
  obtain ⟨σ, hσI, hσu, hσv⟩ := isPreconnected_Icc u v isOpen_interior isOpen_interior hcover
    ⟨T₁, ⟨le_rfl, hT⟩, mem_interior_iff_mem_nhds.2 (above_open hc hstart)⟩
    ⟨T₂, ⟨hT, le_rfl⟩, by
      refine mem_interior_iff_mem_nhds.2 ?_
      simp only [not_forall] at hend
      obtain ⟨z₀, hz₀, hzero, him⟩ := hend
      push Not at him
      have him' : z₀.im < 0 :=
        lt_of_le_of_ne him fun h => hreal T₂ ⟨hT, le_rfl⟩ z₀ hz₀ h hzero
      filter_upwards [below_open hρ hc (han T₂ ⟨hT, le_rfl⟩) (hbd T₂ ⟨hT, le_rfl⟩) hz₀ hzero
        him'] with σ' h hσ' hS'
      obtain ⟨z, hz, hz0, hzim⟩ := h (han σ' hσ')
      linarith [hS' z hz hz0]⟩
  exact interior_subset hσv hσI (interior_subset hσu)

end Untwisting
