import Mathlib
import UntwistingLean.Freeze
import UntwistingLean.EntropyDropAsymptotics

/-!
# `prop:crossing` in arclength, in the form used by `RecordSlice`

At a time `t ∈ (0, T]`, arclength from a material point `x₀`, `σ(x) = S(x, t) - S(x₀, t)`, is an
order isomorphism `ℝ ≃o ℝ` taking one period `[x₀, x₀ + 1]` onto `[0, L(t)]`. In arclength,
`κ̂(s) = κ(σ⁻¹ s, t)` and `v̂(s) = τ/κ (σ⁻¹ s, t)`:
* `crossing_arclength`: `∫_{[0,L] ∩ {v̂ ≥ V}} κ̂ log v̂ ds ≤ 68 (C₁ + C₂)(1 + log V)(1 + log⁺(M t V) + L₀/√t)/√V`
  (change of variables on measurable sets, `integral_image_eq_integral_abs_deriv_smul`);
* `crossing_le_crossErr`: at a time `t ≤ ω` with `L₀/√t ≤ B`, `M = m` and `V = m^c`, the right
  side is at most `crossErr (68 (C₁ + C₂)) c B ω m`, the form of the field `RecordSlice.hX`.
-/

open MeasureTheory Set Real

namespace Untwisting

namespace IntervalFlow

variable (F : IntervalFlow)

lemma S_strictMono {t : ℝ} (ht : t ∈ Icc 0 F.T) : StrictMono (F.S · t) :=
  strictMono_of_deriv_pos (fun x => by rw [(F.hxS x t ht).deriv]; exact F.hν x t ht)

lemma S_surjective {t : ℝ} (ht : t ∈ Icc 0 F.T) (hL : 0 < F.L t) : Function.Surjective (F.S · t) := by
  intro v
  have hc : Continuous (F.S · t) :=
    continuous_iff_continuousAt.mpr fun x => (F.hxS x t ht).continuousAt
  exact exists_S_eq (S := fun x _ => F.S x t) (L := fun _ => F.L t) (r := 0) hc hL
    (fun x n => F.hSper x t ht n) v

/-- Arclength from `x₀` at time `t`, as an order isomorphism. -/
noncomputable def arc {t : ℝ} (x₀ : ℝ) (ht : t ∈ Icc 0 F.T) (hL : 0 < F.L t) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x => F.S x t - F.S x₀ t)
    (fun _ _ h => by simp only; linarith [F.S_strictMono ht h])
    (fun v => by
      obtain ⟨x, hx⟩ := F.S_surjective ht hL (v + F.S x₀ t)
      exact ⟨x, by simp only [hx]; ring⟩)

lemma arc_apply {t x₀ : ℝ} (ht : t ∈ Icc 0 F.T) (hL : 0 < F.L t) (x : ℝ) :
    F.arc x₀ ht hL x = F.S x t - F.S x₀ t := by
  rfl

theorem crossing_arclength {x₀ t V M L₀ K₀ : ℝ} (ht0 : 0 < t) (htT : t ≤ F.T)
    (hV : 1 ≤ V) (hK₀ : 1 / 4032 ≤ K₀) (hM : ∀ x, F.κ x t ^ 2 ≤ M) (hL₀ : F.L t ≤ L₀)
    (hLt : 0 < F.L t) (hLmono : ∀ r ∈ Icc 0 t, F.L t ≤ F.L r)
    (hKK₀ : ∀ r ∈ Icc 0 t, ∫ x in x₀..x₀ + 1, F.κ x r * F.ν x r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, F.κ x r * F.τ x r ^ 2 * F.ν x r
        = (∫ x in x₀..x₀ + 1, F.κ x r₁ * F.ν x r₁) - ∫ x in x₀..x₀ + 1, F.κ x r₂ * F.ν x r₂) :
    let e := F.arc x₀ ⟨ht0.le, htT⟩ hLt
    ∫ s in Icc 0 (F.L t) ∩ {s | V ≤ F.τ (e.symm s) t / F.κ (e.symm s) t},
        F.κ (e.symm s) t * Real.log (F.τ (e.symm s) t / F.κ (e.symm s) t)
      ≤ 68 * (C₁ K₀ + C₂ K₀) * (1 + Real.log V)
          * (1 + max (Real.log (M * t * V)) 0 + L₀ / √t) / √V := by
  intro e
  have htm : t ∈ Icc 0 F.T := ⟨ht0.le, htT⟩
  have he : ∀ x, e x = F.S x t - F.S x₀ t := F.arc_apply htm hLt
  set v : ℝ → ℝ := fun x => F.τ x t / F.κ x t
  have hcv : Continuous v := by
    have ec : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 F.T) →
        Continuous (f · t) := fun hf =>
      hf.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, htm⟩
    exact (ec F.hcτ).div (ec F.hcκ) (fun x => (F.hκ x t htm).ne')
  set A := Icc x₀ (x₀ + 1) ∩ {x | V ≤ v x}
  have hAm : MeasurableSet A := measurableSet_Icc.inter (measurableSet_le measurable_const hcv.measurable)
  -- the image of `A` under arclength
  have hend : e x₀ = 0 ∧ e (x₀ + 1) = F.L t := by
    rw [he, he, sub_self]
    have := F.hSper x₀ t htm 1
    push_cast at this
    exact ⟨rfl, by rw [this]; ring⟩
  have himg : e '' A = Icc 0 (F.L t) ∩ {s | V ≤ F.τ (e.symm s) t / F.κ (e.symm s) t} := by
    rw [OrderIso.image_eq_preimage_symm, preimage_inter, OrderIso.preimage_Icc,
      OrderIso.symm_symm, hend.1, hend.2]
    rfl
  -- change of variables
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := e) (f' := fun x => F.ν x t) hAm
    (fun x _ => by
      have h := (F.hxS x t htm).sub_const (F.S x₀ t)
      have : (e : ℝ → ℝ) = fun x => F.S x t - F.S x₀ t := funext he
      rw [this]; exact h.hasDerivWithinAt)
    e.injective.injOn (fun s => F.κ (e.symm s) t * Real.log (F.τ (e.symm s) t / F.κ (e.symm s) t))
  rw [himg] at hcov
  rw [hcov]
  simp only [OrderIso.symm_apply_apply, smul_eq_mul]
  -- back to the material coordinate, and `Icc` vs `Ioc`
  have hae : (A : Set ℝ) =ᵐ[volume] ({x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ F.τ x t / F.κ x t} : Set ℝ) := by
    have : ({x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ F.τ x t / F.κ x t} : Set ℝ)
        = Ioc x₀ (x₀ + 1) ∩ {x | V ≤ v x} := rfl
    rw [this]
    exact (Ioc_ae_eq_Icc.symm).inter (Filter.Eventually.of_forall fun _ => Iff.rfl)
  rw [setIntegral_congr_set hae]
  have h := F.crossing_interval (x₀ := x₀) (V := V) (M := M) (L₀ := L₀) ht0 htT hV hK₀ hM hL₀
    hLmono hKK₀ hF2
  refine le_trans (le_of_eq ?_) h
  refine setIntegral_congr_fun ?_ fun x hx => ?_
  · exact measurableSet_Ioc.inter (measurableSet_le measurable_const hcv.measurable)
  · rw [abs_of_pos (F.hν x t htm)]
    ring

end IntervalFlow

/-- The crossing bound has the form of `RecordSlice.hX`. -/
theorem crossing_le_crossErr {K₀ m c t ω L₀ B : ℝ} (hm : 0 < m) (ht : 0 < t) (htω : t ≤ ω)
    (hB : L₀ / √t ≤ B) (hV : 1 ≤ m ^ c) (hK₀ : 0 ≤ C₁ K₀ + C₂ K₀) :
    68 * (C₁ K₀ + C₂ K₀) * (1 + Real.log (m ^ c))
        * (1 + max (Real.log (m * t * m ^ c)) 0 + L₀ / √t) / √(m ^ c)
      ≤ crossErr (68 * (C₁ K₀ + C₂ K₀)) c B ω m := by
  rw [crossErr]
  have hV0 : 0 < m ^ c := by linarith
  have hlog : max (Real.log (m * t * m ^ c)) 0 ≤ max 0 (Real.log (m * ω * m ^ c)) := by
    rw [max_comm]
    apply max_le_max le_rfl
    apply Real.log_le_log (by positivity)
    gcongr
  have h1 : 0 ≤ 1 + Real.log (m ^ c) := by linarith [Real.log_nonneg hV]
  gcongr

end Untwisting
