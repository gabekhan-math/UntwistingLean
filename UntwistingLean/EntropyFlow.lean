import Mathlib
import UntwistingLean.RecordSliceFlow
import UntwistingLean.EntropyDerivative

/-!
# The entropy inequality for a closed twisted flow on `[0, T]` (`lem:entropy`)

`IntervalFlowE` adds to `IntervalFlow` what the entropy needs: `τ > 0`, the arclength derivatives
of `τ`, and (F1)–(F2) for `ν`, `κ`, `τ` separately, on `(0, T)`. Then, for `t ∈ (0, T]`,
`E(0) + 𝒟(t) - II(t) ≤ E(t)` with
`E(r) = ∫ κ log(τ/κ²) ds`, `𝒟(t) = ∫₀ᵗ ∫ κ (τ_s/τ)² ds dr`, `II(t) = ∫₀ᵗ ∫ κ τ² (log u - 2)⁺ ds dr`.
The proof freezes time outside `[0, T]`, applies `entropy_derivative` at interior times, and
integrates (`entropy_integrated'`).
-/

open MeasureTheory Set Real Filter Topology intervalIntegral

namespace Untwisting

/-- A closed twisted flow on `[0, T]` with the evolution of `τ`. -/
structure IntervalFlowE extends IntervalFlow where
  τs : ℝ → ℝ → ℝ
  τss : ℝ → ℝ → ℝ
  hcτs : ContinuousOn (Function.uncurry τs) (univ ×ˢ Icc 0 T)
  hcτss : ContinuousOn (Function.uncurry τss) (univ ×ˢ Icc 0 T)
  hτ : ∀ x, ∀ r ∈ Icc 0 T, 0 < τ x r
  hpκs : ∀ x, ∀ r ∈ Icc 0 T, κs (x + 1) r = κs x r
  hpτs : ∀ x, ∀ r ∈ Icc 0 T, τs (x + 1) r = τs x r
  hxτ : ∀ x, ∀ r ∈ Icc 0 T, HasDerivAt (fun x => τ x r) (ν x r * τs x r) x
  hxτs : ∀ x, ∀ r ∈ Icc 0 T, HasDerivAt (fun x => τs x r) (ν x r * τss x r) x
  hF1 : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => ν x r) (-κ x r ^ 2 * ν x r) r
  hF2κ : ∀ x, ∀ r ∈ Ioo 0 T,
    HasDerivAt (fun r => κ x r) (κss x r + κ x r ^ 3 - κ x r * τ x r ^ 2) r
  hF2τ : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => τ x r) (τss x r + 2 * (κs x r / κ x r) * τs x r
    + (2 * κ x r ^ 2 + 2 * (κss x r / κ x r - (κs x r / κ x r) ^ 2)) * τ x r) r

namespace IntervalFlowE

variable (G : IntervalFlowE)

/-- The entropy `E(r) = ∫ κ log(τ/κ²) ds` over one period. -/
noncomputable def E (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, G.κ x r * log (G.τ x r / G.κ x r ^ 2) * G.ν x r

/-- The Dirichlet term `𝒟(t)`. -/
noncomputable def Dir (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, G.κ x r * (G.τs x r / G.τ x r) ^ 2 * G.ν x r

/-- The weighted dissipation `II(t)`. -/
noncomputable def II (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
    G.κ x r * G.τ x r ^ 2 * max (log (G.τ x r / G.κ x r ^ 2) - 2) 0 * G.ν x r

set_option maxHeartbeats 1000000 in
/-- `lem:entropy` in integrated form: `E(0) + 𝒟(t) - II(t) ≤ E(t)`. -/
theorem entropy_ineq {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ G.T) :
    G.E 0 + G.Dir t - G.II t ≤ G.E t := by
  set F := G.toIntervalFlow
  -- the frozen functions
  set κ' := F.fr G.κ
  set τ' := F.fr G.τ
  set ν' := F.fr G.ν
  set κs' := F.fr G.κs
  set κss' := F.fr G.κss
  set τs' := F.fr G.τs
  set τss' := F.fr G.τss
  have hT := F.hT
  have cm : ∀ r, clampT F.T r ∈ Icc 0 F.T := clampT_mem hT
  have hκ' : ∀ x r, 0 < κ' x r := fun x r => G.hκ x _ (cm r)
  have hτ' : ∀ x r, 0 < τ' x r := fun x r => G.hτ x _ (cm r)
  have hcκ' := F.continuous_fr G.hcκ
  have hcτ' := F.continuous_fr G.hcτ
  have hcν' := F.continuous_fr G.hcν
  have hcκs' := F.continuous_fr G.hcκs
  have hcκss' := F.continuous_fr G.hcκss
  have hcτs' := F.continuous_fr G.hcτs
  have hcτss' := F.continuous_fr G.hcτss
  -- interior derivatives of the frozen functions
  have tder : ∀ {f : ℝ → ℝ → ℝ} {x r g' : ℝ}, r ∈ Ioo 0 F.T →
      HasDerivAt (fun r => f x r) g' r →
      HasDerivAt (fun r => F.fr f x r) g' r := fun hr h =>
    h.congr_of_eventuallyEq (F.fr_eventuallyEq _ _ hr)
  have hm : ∀ {f : ℝ → ℝ → ℝ} {x r : ℝ}, r ∈ Ioo 0 F.T → F.fr f x r = f x r :=
    fun hr => F.fr_of_mem _ (Ioo_subset_Icc_self hr)
  have hder := fun t₀ (ht₀ : t₀ ∈ Ioo 0 F.T) => entropy_derivative (κ := κ') (τ := τ') (ν := ν')
    (κs := κs') (κss := κss') (τs := τs') (τss := τss') (P := 1) t₀ isOpen_Ioo ht₀ hκ' hτ'
    hcκ' hcτ' hcν' hcκs' hcκss' hcτs' hcτss'
    (fun x r => (F.per1 (cm r) x).1) (fun x r => (F.per1 (cm r) x).2.2)
    (fun x r => G.hpκs x _ (cm r)) (fun x r => G.hpτs x _ (cm r))
    (fun x r => G.hxκ x _ (cm r)) (fun x r => G.hxκs x _ (cm r))
    (fun x r => G.hxτ x _ (cm r)) (fun x r => G.hxτs x _ (cm r))
    (fun x r hr => by
      have := tder (f := G.ν) hr (G.hF1 x r hr)
      simp only [ν', κ', hm hr]; exact this)
    (fun x r hr => by
      have := tder (f := G.κ) hr (G.hF2κ x r hr)
      simp only [κ', κss', τ', hm hr]; exact this)
    (fun x r hr => by
      have := tder (f := G.τ) hr (G.hF2τ x r hr)
      simp only [κ', κs', κss', τ', τs', τss', hm hr]; exact this)
  -- continuity of the time integrands
  have pc : ∀ {g : ℝ → ℝ → ℝ}, Continuous (Function.uncurry g) →
      Continuous fun r => ∫ x in (0 : ℝ)..1, g x r := fun {g} hg =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => g x r)
      (show Continuous (Function.uncurry fun r x => g x r) from hg.comp continuous_swap) _ _
  have hcL : Continuous fun p : ℝ × ℝ => log (τ' p.1 p.2 / κ' p.1 p.2 ^ 2) :=
    (hcτ'.div (hcκ'.pow 2) fun p => (pow_pos (hκ' p.1 p.2) 2).ne').log
      fun p => (div_pos (hτ' p.1 p.2) (pow_pos (hκ' p.1 p.2) 2)).ne'
  have hcB : Continuous fun p : ℝ × ℝ => τs' p.1 p.2 / τ' p.1 p.2 :=
    hcτs'.div hcτ' fun p => (hτ' p.1 p.2).ne'
  set E' : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, κ' x r * log (τ' x r / κ' x r ^ 2) * ν' x r
  set Ed : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, (κ' x r * (τs' x r / τ' x r) ^ 2
    + κ' x r * τ' x r ^ 2 * (2 - log (τ' x r / κ' x r ^ 2))) * ν' x r
  set d : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, κ' x r * (τs' x r / τ' x r) ^ 2 * ν' x r
  set i : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1,
    κ' x r * τ' x r ^ 2 * max (log (τ' x r / κ' x r ^ 2) - 2) 0 * ν' x r
  have hcE : Continuous E' := pc ((hcκ'.mul hcL).mul hcν')
  have hcEd : Continuous Ed :=
    pc (((hcκ'.mul (hcB.pow 2)).add ((hcκ'.mul (hcτ'.pow 2)).mul (continuous_const.sub hcL))).mul hcν')
  have hcd : Continuous d := pc ((hcκ'.mul (hcB.pow 2)).mul hcν')
  have hci : Continuous i :=
    pc (((hcκ'.mul (hcτ'.pow 2)).mul ((hcL.sub continuous_const).max continuous_const)).mul hcν')
  have hint := entropy_integrated' (E := E') (E' := Ed) (d := d) (i := i) ht0 hcE.continuousOn
    (fun r hr => hder r ⟨hr.1, hr.2.trans_le htT⟩) (hcEd.intervalIntegrable _ _) hcd hci
    (fun r _ => by
      simp only [d, i, Ed]
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x _ => ?_
        · exact ((((hcκ'.mul (hcB.pow 2)).mul hcν').sub (((hcκ'.mul (hcτ'.pow 2)).mul
            ((hcL.sub continuous_const).max continuous_const)).mul hcν')).comp
            (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        · exact ((((hcκ'.mul (hcB.pow 2)).add ((hcκ'.mul (hcτ'.pow 2)).mul
            (continuous_const.sub hcL))).mul hcν').comp
            (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        · have h2 := two_sub_log_ge (log (τ' x r / κ' x r ^ 2))
          have hw : 0 ≤ κ' x r * τ' x r ^ 2 * ν' x r :=
            mul_nonneg (mul_nonneg (hκ' x r).le (sq_nonneg _)) (F.hν x _ (cm r)).le
          nlinarith [mul_le_mul_of_nonneg_left h2 hw]
      · exact ((((hcκ'.mul (hcB.pow 2)).mul hcν')).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      · exact ((((hcκ'.mul (hcτ'.pow 2)).mul ((hcL.sub continuous_const).max
          continuous_const)).mul hcν').comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  -- back to the original functions on `[0, t]`
  have h0 : (0 : ℝ) ∈ Icc 0 F.T := ⟨le_rfl, hT⟩
  have htm : t ∈ Icc 0 F.T := ⟨ht0, htT⟩
  have eE : ∀ r ∈ Icc 0 F.T, E' r = G.E r := fun r hr => by
    simp only [E', E, κ', τ', ν', F.fr_of_mem _ hr]
  have eint : ∀ {f : ℝ → ℝ} {g : ℝ → ℝ}, (∀ r ∈ Icc 0 F.T, f r = g r) →
      ∫ r in (0 : ℝ)..t, f r = ∫ r in (0 : ℝ)..t, g r := fun h =>
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht0] at hr; exact h r ⟨hr.1, hr.2.trans htT⟩
  have ed : ∫ r in (0 : ℝ)..t, d r = G.Dir t := eint fun r hr => by
    simp only [d, κ', τ', ν', τs', F.fr_of_mem _ hr]
  have ei : ∫ r in (0 : ℝ)..t, i r = G.II t := eint fun r hr => by
    simp only [i, κ', τ', ν', F.fr_of_mem _ hr]
  rw [eE 0 h0, eE t htm, ed, ei] at hint
  exact hint

/-- The record slice at a record time `t`, with `E₀ = E(0)`, `𝒟 = 𝒟(t)`, `II = II(t)`: every
field is now derived from the flow (the entropy by `entropy_ineq`). -/
noncomputable def recordSlice {t m K₀ B ω L₀ p : ℝ}
    (ht0 : 0 < t) (htT : t ≤ G.T) (htω : t ≤ ω) (hm1 : 1 ≤ m) (htm : 1 / (8 * m) ≤ t)
    (hp : G.κ p t = √m) (hmax : ∀ x, ∀ r ∈ Icc 0 t, G.κ x r ≤ √m)
    (hK₀ : 1 / 4032 ≤ K₀) (hL₀ : G.L t ≤ L₀) (hB : L₀ / √t ≤ B)
    (hLmono : ∀ r ∈ Icc 0 t, G.L t ≤ G.L r)
    (hKK₀ : ∀ r ∈ Icc 0 t, ∫ x in (0 : ℝ)..0 + 1, G.κ x r * G.ν x r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in (0 : ℝ)..0 + 1, G.κ x r * G.τ x r ^ 2 * G.ν x r
        = (∫ x in (0 : ℝ)..0 + 1, G.κ x r₁ * G.ν x r₁) - ∫ x in (0 : ℝ)..0 + 1, G.κ x r₂ * G.ν x r₂)
    (hKlow : 1 / 42 ≤ ∫ x in (0 : ℝ)..0 + 1, G.κ x t * G.ν x t) :
    RecordSlice K₀ (68 * (C₁ K₀ + C₂ K₀)) B ω L₀ (G.E 0) m (G.II t) (G.Dir t) :=
  G.toIntervalFlow.toRecordSlice ht0 htT htω hm1 htm (fun x => G.hτ x t ⟨ht0.le, htT⟩) hp hmax
    hK₀ hL₀ hB hLmono hKK₀ hF2 hKlow (by
      have := G.entropy_ineq ht0.le htT
      rw [zero_add]
      exact this)

end IntervalFlowE

end Untwisting
