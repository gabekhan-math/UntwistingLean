import Mathlib
import UntwistingLean.CrossingArclength
import UntwistingLean.RecordPlateau
import UntwistingLean.TopLevel

/-!
# A record slice from a flow

At a record time `t` of a closed flow on `[0, T]` (`κ ≤ √m` on `[0, t]`, `κ(p, t) = √m`), the
data `RecordSlice` of `TopLevel.lean` are produced in the arclength chart based at the material point
`x₀` with `p` at arclength `L/2`:
* the plateau (`lem:record`) from `prop:arc` at scale `√m` (gradient `|κ_s| ≤ 42 m`);
* the total curvature bound and the crossing estimate (`crossing_arclength`, `crossing_le_crossErr`);
* the entropy inequality, from its material form.
The arclength derivative of `κ̂ = κ ∘ σ⁻¹` is `κ_s ∘ σ⁻¹` (inverse function rule).
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

namespace IntervalFlow

variable (F : IntervalFlow)

lemma ec {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 F.T)) {t : ℝ}
    (ht : t ∈ Icc 0 F.T) : Continuous (f · t) :=
  hf.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, ht⟩

/-- `∫ ν` over one period is the length. -/
lemma integral_ν {t : ℝ} (ht : t ∈ Icc 0 F.T) (x₀ : ℝ) : ∫ x in x₀..x₀ + 1, F.ν x t = F.L t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F.hxS x t ht)
    ((F.ec F.hcν ht).intervalIntegrable _ _)]
  have := F.hSper x₀ t ht 1
  push_cast at this
  rw [this]; ring

/-- Integrals of periodic integrands over one period do not depend on the base point. -/
lemma period_shift {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x) (a b : ℝ) :
    ∫ x in a..a + 1, f x = ∫ x in b..b + 1, f x :=
  Function.Periodic.intervalIntegral_add_eq hf a b

/-- Change of variables over one period into the arclength chart. -/
lemma integral_chart {t x₀ : ℝ} (ht : t ∈ Icc 0 F.T) (hL : 0 < F.L t) (h : ℝ → ℝ) :
    ∫ s in Icc 0 (F.L t), h ((F.arc x₀ ht hL).symm s)
      = ∫ x in Icc x₀ (x₀ + 1), h x * F.ν x t := by
  set e := F.arc x₀ ht hL
  have he : ∀ x, e x = F.S x t - F.S x₀ t := F.arc_apply ht hL
  have hend : e x₀ = 0 ∧ e (x₀ + 1) = F.L t := by
    rw [he, he, sub_self]
    have := F.hSper x₀ t ht 1
    push_cast at this
    exact ⟨rfl, by rw [this]; ring⟩
  have himg : e '' Icc x₀ (x₀ + 1) = Icc 0 (F.L t) := by
    rw [OrderIso.image_eq_preimage_symm, OrderIso.preimage_Icc, OrderIso.symm_symm, hend.1, hend.2]
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := e) (f' := fun x => F.ν x t)
    (s := Icc x₀ (x₀ + 1)) measurableSet_Icc
    (fun x _ => by
      have : (e : ℝ → ℝ) = fun x => F.S x t - F.S x₀ t := funext he
      rw [this]; exact ((F.hxS x t ht).sub_const _).hasDerivWithinAt)
    e.injective.injOn (fun s => h (e.symm s))
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [OrderIso.symm_apply_apply, smul_eq_mul, abs_of_pos (F.hν x t ht)]
  ring

/-- The arclength derivative of `κ̂ = κ ∘ σ⁻¹` is `κ_s ∘ σ⁻¹`. -/
lemma hasDerivAt_chart {t x₀ : ℝ} (ht : t ∈ Icc 0 F.T) (hL : 0 < F.L t) (s : ℝ) :
    HasDerivAt (fun s => F.κ ((F.arc x₀ ht hL).symm s) t)
      (F.κs ((F.arc x₀ ht hL).symm s) t) s := by
  set e := F.arc x₀ ht hL
  have he : (e : ℝ → ℝ) = fun x => F.S x t - F.S x₀ t := funext (F.arc_apply ht hL)
  set x := e.symm s
  have hνx := F.hν x t ht
  have hinv : HasDerivAt e.symm (F.ν x t)⁻¹ s := by
    refine HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt ?_ hνx.ne'
      (Eventually.of_forall fun y => e.apply_symm_apply y)
    rw [he]; exact (F.hxS x t ht).sub_const _
  have h2 := (F.hxκ x t ht).comp s hinv
  have e2 : F.ν x t * F.κs x t * (F.ν x t)⁻¹ = F.κs x t := by field_simp
  rw [e2] at h2
  exact h2

lemma per1 {r : ℝ} (hr : r ∈ Icc 0 F.T) (x : ℝ) :
    F.κ (x + 1) r = F.κ x r ∧ F.ν (x + 1) r = F.ν x r ∧ F.τ (x + 1) r = F.τ x r := by
  have := F.hper x r hr 1
  simpa only [Int.cast_one] using this

lemma Icc_eq_interval {f : ℝ → ℝ} (x₀ : ℝ) :
    ∫ x in Icc x₀ (x₀ + 1), f x = ∫ x in x₀..x₀ + 1, f x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- The record slice at a record time `t` with `m = M̄_t`. -/
noncomputable def toRecordSlice {t m K₀ B ω L₀ E₀ II D p : ℝ}
    (ht0 : 0 < t) (htT : t ≤ F.T) (htω : t ≤ ω) (hm1 : 1 ≤ m) (htm : 1 / (8 * m) ≤ t)
    (hτ : ∀ x, 0 < F.τ x t) (hp : F.κ p t = √m) (hmax : ∀ x, ∀ r ∈ Icc 0 t, F.κ x r ≤ √m)
    (hK₀ : 1 / 4032 ≤ K₀) (hL₀ : F.L t ≤ L₀) (hB : L₀ / √t ≤ B)
    (hLmono : ∀ r ∈ Icc 0 t, F.L t ≤ F.L r)
    (hKK₀ : ∀ r ∈ Icc 0 t, ∫ x in (0 : ℝ)..0 + 1, F.κ x r * F.ν x r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in (0 : ℝ)..0 + 1, F.κ x r * F.τ x r ^ 2 * F.ν x r
        = (∫ x in (0 : ℝ)..0 + 1, F.κ x r₁ * F.ν x r₁) - ∫ x in (0 : ℝ)..0 + 1, F.κ x r₂ * F.ν x r₂)
    (hKlow : 1 / 42 ≤ ∫ x in (0 : ℝ)..0 + 1, F.κ x t * F.ν x t)
    (hent : E₀ + D - II ≤ ∫ x in (0 : ℝ)..0 + 1, F.κ x t * log (F.τ x t / F.κ x t ^ 2) * F.ν x t) :
    RecordSlice K₀ (68 * (C₁ K₀ + C₂ K₀)) B ω L₀ E₀ m II D := by
  have htm' : t ∈ Icc 0 F.T := ⟨ht0.le, htT⟩
  have hsub : ∀ {r}, r ∈ Icc 0 t → r ∈ Icc 0 F.T := fun hr => ⟨hr.1, hr.2.trans htT⟩
  have hm : 0 < m := by linarith
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hLt : 0 < F.L t := by
    rw [← F.integral_ν htm' 0]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on ((F.ec F.hcν htm').intervalIntegrable _ _)
      (fun x _ => F.hν x t htm') (by norm_num)
  -- the base point: `p` sits at arclength `L/2`
  let x₀ := Classical.choose (F.S_surjective htm' hLt (F.S p t - F.L t / 2))
  have hx₀ : F.S x₀ t = F.S p t - F.L t / 2 :=
    Classical.choose_spec (F.S_surjective htm' hLt (F.S p t - F.L t / 2))
  let e := F.arc x₀ htm' hLt
  have he : ∀ x, e x = F.S x t - F.S x₀ t := F.arc_apply htm' hLt
  have hep : e.symm (F.L t / 2) = p := by
    rw [OrderIso.symm_apply_eq, he, hx₀]; ring
  -- continuity in the chart
  have hcκt := F.ec F.hcκ htm'
  have hcτt := F.ec F.hcτ htm'
  have hcνt := F.ec F.hcν htm'
  have hκt : ∀ x, 0 < F.κ x t := fun x => F.hκ x t htm'
  have hcκh : Continuous fun s => F.κ (e.symm s) t := hcκt.comp e.symm.continuous
  have hcvh : Continuous fun s => F.τ (e.symm s) t / F.κ (e.symm s) t :=
    (hcτt.comp e.symm.continuous).div hcκh fun s => (hκt _).ne'
  have hvpos : ∀ x, 0 < F.τ x t / F.κ x t := fun x => div_pos (hτ x) (hκt x)
  -- shifting the base point from `0` to `x₀`
  have hshift : ∀ {r} (hr : r ∈ Icc 0 F.T) {g : ℝ → ℝ → ℝ → ℝ → ℝ},
      ∫ x in (0 : ℝ)..0 + 1, g (F.κ x r) (F.τ x r) (F.ν x r) r
        = ∫ x in x₀..x₀ + 1, g (F.κ x r) (F.τ x r) (F.ν x r) r := by
    intro r hr g
    refine period_shift (f := fun x => g (F.κ x r) (F.τ x r) (F.ν x r) r) (fun x => ?_) 0 x₀
    obtain ⟨h1, h2, h3⟩ := F.per1 hr x
    simp only [h1, h2, h3]
  have hKK₀' : ∀ r ∈ Icc 0 t, ∫ x in x₀..x₀ + 1, F.κ x r * F.ν x r ≤ K₀ := fun r hr => by
    have := hKK₀ r hr
    rwa [hshift (hsub hr) (g := fun k _ n _ => k * n)] at this
  have hF2' : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, F.κ x r * F.τ x r ^ 2 * F.ν x r
        = (∫ x in x₀..x₀ + 1, F.κ x r₁ * F.ν x r₁) - ∫ x in x₀..x₀ + 1, F.κ x r₂ * F.ν x r₂ := by
    intro r₁ r₂ h1 h12 h2
    have := hF2 r₁ r₂ h1 h12 h2
    rw [hshift (hsub ⟨h1, h12.trans h2⟩) (g := fun k _ n _ => k * n),
      hshift (hsub ⟨h1.trans h12, h2⟩) (g := fun k _ n _ => k * n)] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h12] at hr
    exact (hshift (hsub ⟨h1.trans hr.1, hr.2.trans h2⟩) (g := fun k τ n _ => k * τ ^ 2 * n)).symm
  -- the gradient bound at the record time (`prop:arc` at scale `√m`)
  have hgrad : ∀ x, |F.κs x t| ≤ 42 * m := by
    intro x
    have hwin : 1 / 8 * (√m)⁻¹ ^ 2 = 1 / (8 * m) := by
      rw [inv_pow, Real.sq_sqrt hm.le]; ring
    have := (F.harc x t (√m) hsm (by rw [hwin]; exact htm) htT (fun r hr y _ => by
      rw [hwin] at hr
      exact hmax y r ⟨by linarith [hr.1, show 0 < 1 / (8 * m) by positivity], hr.2⟩)).1
    rwa [Real.sq_sqrt hm.le] at this
  -- the plateau
  have hplat := record_plateau (κ := fun s => F.κ (e.symm s) t) (κ' := fun s => F.κs (e.symm s) t)
    (p := F.L t / 2) hm (F.hasDerivAt_chart htm' hLt) (fun s => hgrad _) (by simp only [hep, hp])
  -- the length is at least `1/(42 √m)`
  have hLlow : 1 / (84 * √m) ≤ F.L t / 2 := by
    have h1 : ∫ x in (0 : ℝ)..0 + 1, F.κ x t * F.ν x t ≤ √m * F.L t := by
      rw [← F.integral_ν htm' 0, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num) ((hcκt.mul hcνt).intervalIntegrable _ _)
        ((hcνt.const_mul _).intervalIntegrable _ _) fun x _ =>
          mul_le_mul_of_nonneg_right (hmax x t ⟨ht0.le, le_rfl⟩) (F.hν x t htm').le
    have h2 : 1 / 42 ≤ √m * F.L t := hKlow.trans h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : F.L t * (84 * √m) = 84 * (√m * F.L t) := by ring
    rw [e]; linarith
  have hK₀pos : 0 < K₀ := by linarith
  have hc0 : 0 < 1 / (336 * K₀) := by positivity
  have hV1 : 1 ≤ m ^ (1 / (336 * K₀)) := Real.one_le_rpow hm1 hc0.le
  have hC0 : 0 ≤ C₁ K₀ + C₂ K₀ := by rw [C₁, C₂]; positivity
  have hδ : 0 < 1 / (84 * √m) := by positivity
  -- the crossing estimate
  have hcross := F.crossing_arclength (x₀ := x₀) (V := m ^ (1 / (336 * K₀))) (M := m) (L₀ := L₀)
    ht0 htT hV1 hK₀
    (fun x => by
      have := hmax x t ⟨ht0.le, le_rfl⟩
      calc F.κ x t ^ 2 ≤ √m ^ 2 := pow_le_pow_left₀ (hκt x).le this 2
        _ = m := Real.sq_sqrt hm.le)
    hL₀ hLt hLmono hKK₀' hF2'
  exact {
    L := F.L t
    κ := fun s => F.κ (e.symm s) t
    v := fun s => F.τ (e.symm s) t / F.κ (e.symm s) t
    A := Icc (F.L t / 2 - 1 / (84 * √m)) (F.L t / 2 + 1 / (84 * √m))
    X := 68 * (C₁ K₀ + C₂ K₀) * (1 + Real.log (m ^ (1 / (336 * K₀))))
      * (1 + max (Real.log (m * t * m ^ (1 / (336 * K₀)))) 0 + L₀ / √t) / √(m ^ (1 / (336 * K₀)))
    hL := hLt.le
    hLL := hL₀
    hκ := fun s _ => hκt _
    hv := fun s _ => hvpos _
    hvm := hcvh.measurable
    hA := Icc_subset_Icc (by linarith) (by linarith)
    hAm := measurableSet_Icc
    hplat := hplat.1
    hAK := by
      have := hplat.2
      rwa [intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc] at this
    hK := by
      rw [F.integral_chart htm' hLt (fun x => F.κ x t), Icc_eq_interval]
      exact hKK₀' t ⟨ht0.le, le_rfl⟩
    hintv := ((hcκh.mul (hcvh.log fun s => (hvpos _).ne'))).integrableOn_Icc
    hintk := ((hcκh.mul (hcκh.log fun s => (hκt _).ne'))).integrableOn_Icc
    hintκ := hcκh.integrableOn_Icc
    hcross := hcross
    hX := crossing_le_crossErr hm ht0 htω hB hV1 hC0
    hent := by
      rw [F.integral_chart htm' hLt (fun x => F.κ x t * log (F.τ x t / F.κ x t)),
        F.integral_chart htm' hLt (fun x => F.κ x t * log (F.κ x t)), Icc_eq_interval,
        Icc_eq_interval]
      have c1 : Continuous fun x => F.κ x t * log (F.τ x t / F.κ x t) * F.ν x t :=
        (hcκt.mul ((hcτt.div hcκt fun x => (hκt x).ne').log fun x => (hvpos x).ne')).mul hcνt
      have c2 : Continuous fun x => F.κ x t * log (F.κ x t) * F.ν x t :=
        (hcκt.mul (hcκt.log fun x => (hκt x).ne')).mul hcνt
      rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
      rw [hshift htm' (g := fun k τ n _ => k * log (τ / k ^ 2) * n)] at hent
      refine hent.trans (le_of_eq (intervalIntegral.integral_congr fun x _ => ?_))
      rw [Real.log_div (hτ x).ne' (pow_pos (hκt x) 2).ne', Real.log_div (hτ x).ne' (hκt x).ne',
        Real.log_pow]
      push_cast; ring }

end IntervalFlow

end Untwisting
