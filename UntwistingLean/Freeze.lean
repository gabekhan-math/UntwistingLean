import Mathlib
import UntwistingLean.CrossingBand
import UntwistingLean.Crossing

/-!
# A flow on `[0, T]` gives a `CurveFlow`

`IntervalFlow` states every hypothesis of `CurveFlow` only at times in `[0, T]` (time derivatives
on `(0, T)`). Freezing time outside `[0, T]`, `f̃(x, r) = f(x, c(r))` with
`c(r) = max 0 (min r T)`, turns it into a `CurveFlow` with the same values on `[0, T]`
(`IntervalFlow.toCurveFlow`). So `crossing` applies to a closed curve shortening flow on `[0, ω)`
at every `t ∈ (0, T]`, `T < ω`.
-/

open Set Filter Topology

namespace Untwisting

/-- The clamp `c(r) = max 0 (min r T)`. -/
noncomputable def clampT (T r : ℝ) : ℝ := max 0 (min r T)

lemma clampT_mem {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : clampT T r ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampT_of_mem {T r : ℝ} (hr : r ∈ Icc 0 T) : clampT T r = r := by
  simp [clampT, min_eq_left hr.2, max_eq_right hr.1]

lemma clampT_mono (T : ℝ) : Monotone (clampT T) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

lemma continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The closed-curve flow, with all hypotheses on `[0, T]` only. -/
structure IntervalFlow where
  T : ℝ
  hT : 0 ≤ T
  S : ℝ → ℝ → ℝ
  St : ℝ → ℝ → ℝ
  ν : ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ
  κs : ℝ → ℝ → ℝ
  κss : ℝ → ℝ → ℝ
  τ : ℝ → ℝ → ℝ
  L : ℝ → ℝ
  hcS : ContinuousOn (Function.uncurry S) (univ ×ˢ Icc 0 T)
  hcSt : ContinuousOn (Function.uncurry St) (univ ×ˢ Icc 0 T)
  hcν : ContinuousOn (Function.uncurry ν) (univ ×ˢ Icc 0 T)
  hcκ : ContinuousOn (Function.uncurry κ) (univ ×ˢ Icc 0 T)
  hcκs : ContinuousOn (Function.uncurry κs) (univ ×ˢ Icc 0 T)
  hcκss : ContinuousOn (Function.uncurry κss) (univ ×ˢ Icc 0 T)
  hcτ : ContinuousOn (Function.uncurry τ) (univ ×ˢ Icc 0 T)
  hν : ∀ x, ∀ r ∈ Icc 0 T, 0 < ν x r
  hκ : ∀ x, ∀ r ∈ Icc 0 T, 0 < κ x r
  hper : ∀ x, ∀ r ∈ Icc 0 T, ∀ n : ℤ,
    κ (x + n) r = κ x r ∧ ν (x + n) r = ν x r ∧ τ (x + n) r = τ x r
  hSper : ∀ x, ∀ r ∈ Icc 0 T, ∀ n : ℤ, S (x + n) r = S x r + n * L r
  hxS : ∀ x, ∀ r ∈ Icc 0 T, HasDerivAt (fun x => S x r) (ν x r) x
  htS : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => S x r) (St x r) r
  hxκ : ∀ x, ∀ r ∈ Icc 0 T, HasDerivAt (fun x => κ x r) (ν x r * κs x r) x
  hxκs : ∀ x, ∀ r ∈ Icc 0 T, HasDerivAt (fun x => κs x r) (ν x r * κss x r) x
  hF12 : ∀ x, ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => κ x r * ν x r)
    ((κss x r - κ x r * τ x r ^ 2) * ν x r) r
  hF3 : ∀ r ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, r ≤ t' → ∀ x y, |S x t' - S y t'| ≤ |S x r - S y r|
  hF4 : ∀ q x, ∀ r ∈ Icc 0 T, (S x r - S q r) * (St x r - St q r) ≤ 0
  harc : ∀ y t' Lm, 0 < Lm → 1 / 8 * Lm⁻¹ ^ 2 ≤ t' → t' ≤ T →
    (∀ r ∈ Icc (t' - 1 / 8 * Lm⁻¹ ^ 2) t', ∀ x, |S x r - S y r| < Lm⁻¹ → κ x r ≤ Lm) →
    |κs y t'| ≤ 42 * Lm ^ 2 ∧ κ y t' * τ y t' ≤ 42 * Lm ^ 2

namespace IntervalFlow

variable (F : IntervalFlow)

/-- Freeze a function of `(x, r)` outside `[0, T]`. -/
noncomputable def fr (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x r => f x (clampT F.T r)

lemma fr_of_mem (f : ℝ → ℝ → ℝ) {x r : ℝ} (hr : r ∈ Icc 0 F.T) : F.fr f x r = f x r := by
  simp only [fr, clampT_of_mem hr]

lemma continuous_fr {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 F.T)) :
    Continuous (Function.uncurry (F.fr f)) := by
  have : Function.uncurry (F.fr f) = Function.uncurry f ∘ fun p => (p.1, clampT F.T p.2) := rfl
  rw [this]
  exact hf.comp_continuous (continuous_fst.prodMk ((continuous_clampT _).comp continuous_snd))
    fun p => ⟨mem_univ _, clampT_mem F.hT _⟩

/-- In the interior, the frozen function agrees with the original near `r`. -/
lemma fr_eventuallyEq (f : ℝ → ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 F.T) :
    (fun r => F.fr f x r) =ᶠ[𝓝 r] fun r => f x r := by
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with r' hr' using F.fr_of_mem f hr'

/-- The frozen flow is a `CurveFlow` with horizon `T`. -/
noncomputable def toCurveFlow : CurveFlow where
  T := F.T
  S := F.fr F.S
  St := F.fr F.St
  ν := F.fr F.ν
  κ := F.fr F.κ
  κs := F.fr F.κs
  κss := F.fr F.κss
  τ := F.fr F.τ
  L := fun r => F.L (clampT F.T r)
  hcS := F.continuous_fr F.hcS
  hcSt := F.continuous_fr F.hcSt
  hcν := F.continuous_fr F.hcν
  hcκ := F.continuous_fr F.hcκ
  hcκs := F.continuous_fr F.hcκs
  hcκss := F.continuous_fr F.hcκss
  hcτ := F.continuous_fr F.hcτ
  hν := fun x r => F.hν x _ (clampT_mem F.hT r)
  hκ := fun x r => F.hκ x _ (clampT_mem F.hT r)
  hper := fun x r n => F.hper x _ (clampT_mem F.hT r) n
  hSper := fun x r n => F.hSper x _ (clampT_mem F.hT r) n
  hxS := fun x r => F.hxS x _ (clampT_mem F.hT r)
  htS := fun x r hr => by
    have h := F.htS x r hr
    rw [← F.fr_of_mem F.St (Ioo_subset_Icc_self hr)] at h
    exact h.congr_of_eventuallyEq (F.fr_eventuallyEq F.S x hr)
  hxκ := fun x r => F.hxκ x _ (clampT_mem F.hT r)
  hxκs := fun x r => F.hxκs x _ (clampT_mem F.hT r)
  hF12 := fun x r hr => by
    have h := F.hF12 x r hr
    have hm := Ioo_subset_Icc_self hr
    rw [← F.fr_of_mem F.κss hm, ← F.fr_of_mem F.κ hm, ← F.fr_of_mem F.τ hm,
      ← F.fr_of_mem F.ν hm] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with r' hr'
    simp only [F.fr_of_mem _ hr']
  hF3 := fun r t' h x y =>
    F.hF3 _ (clampT_mem F.hT r) _ (clampT_mem F.hT t') (clampT_mono F.T h) x y
  hF4 := fun q x r => F.hF4 q x _ (clampT_mem F.hT r)
  harc := fun y t' Lm hL h1 h2 hwin => by
    have ht' : t' ∈ Icc 0 F.T := ⟨le_trans (by positivity) h1, h2⟩
    have hwin' : ∀ r ∈ Icc (t' - 1 / 8 * Lm⁻¹ ^ 2) t', ∀ x, |F.S x r - F.S y r| < Lm⁻¹ →
        F.κ x r ≤ Lm := by
      intro r hr x hx
      have hrm : r ∈ Icc 0 F.T := ⟨by linarith [hr.1], hr.2.trans h2⟩
      have := hwin r hr x (by rwa [F.fr_of_mem F.S hrm, F.fr_of_mem F.S hrm])
      rwa [F.fr_of_mem F.κ hrm] at this
    have := F.harc y t' Lm hL h1 h2 hwin'
    simp only [F.fr_of_mem _ ht']
    exact this

open MeasureTheory intervalIntegral Real in
/-- `prop:crossing` for a closed flow given on `[0, T]`, at a time `t ∈ (0, T]`. All hypotheses
concern times in `[0, t]`. -/
theorem crossing_interval (F : IntervalFlow) {x₀ t V M L₀ K₀ : ℝ} (ht0 : 0 < t) (htT : t ≤ F.T)
    (hV : 1 ≤ V) (hK₀ : 1 / 4032 ≤ K₀) (hM : ∀ x, F.κ x t ^ 2 ≤ M) (hL₀ : F.L t ≤ L₀)
    (hLmono : ∀ r ∈ Icc 0 t, F.L t ≤ F.L r)
    (hKK₀ : ∀ r ∈ Icc 0 t, ∫ x in x₀..x₀ + 1, F.κ x r * F.ν x r ≤ K₀)
    (hF2 : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ t →
      ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, F.κ x r * F.τ x r ^ 2 * F.ν x r
        = (∫ x in x₀..x₀ + 1, F.κ x r₁ * F.ν x r₁) - ∫ x in x₀..x₀ + 1, F.κ x r₂ * F.ν x r₂) :
    ∫ x in {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ F.τ x t / F.κ x t},
        F.κ x t * Real.log (F.τ x t / F.κ x t) * F.ν x t
      ≤ 68 * (C₁ K₀ + C₂ K₀) * (1 + Real.log V)
          * (1 + max (Real.log (M * t * V)) 0 + L₀ / √t) / √V := by
  have htm : t ∈ Icc 0 F.T := ⟨ht0.le, htT⟩
  have hsub : ∀ {r}, r ∈ Icc 0 t → r ∈ Icc 0 F.T := fun hr => ⟨hr.1, hr.2.trans htT⟩
  have h := crossing F.toCurveFlow (x₀ := x₀) (V := V) (M := M) (L₀ := L₀) ht0 htT hV hK₀
    (fun x => by
      show F.fr F.κ x t ^ 2 ≤ M
      rw [F.fr_of_mem _ htm]; exact hM x)
    (by show F.L (clampT F.T t) ≤ L₀; rw [clampT_of_mem htm]; exact hL₀)
    (fun r hr => by
      show F.L (clampT F.T t) ≤ F.L (clampT F.T r)
      rw [clampT_of_mem htm]
      rcases le_or_gt 0 r with h0 | h0
      · rw [clampT_of_mem (hsub ⟨h0, hr⟩)]; exact hLmono r ⟨h0, hr⟩
      · rw [show clampT F.T r = 0 by simp [clampT, min_eq_left (h0.le.trans F.hT), h0.le]]
        exact hLmono 0 ⟨le_rfl, ht0.le⟩)
    (fun r hr => by
      show ∫ x in x₀..x₀ + 1, F.fr F.κ x r * F.fr F.ν x r ≤ K₀
      simp only [F.fr_of_mem _ (hsub hr)]; exact hKK₀ r hr)
    (fun r₁ r₂ h1 h12 h2 => by
      show ∫ r in r₁..r₂, ∫ x in x₀..x₀ + 1, F.fr F.κ x r * F.fr F.τ x r ^ 2 * F.fr F.ν x r
        = (∫ x in x₀..x₀ + 1, F.fr F.κ x r₁ * F.fr F.ν x r₁)
          - ∫ x in x₀..x₀ + 1, F.fr F.κ x r₂ * F.fr F.ν x r₂
      rw [intervalIntegral.integral_congr (g := fun r => ∫ x in x₀..x₀ + 1,
        F.κ x r * F.τ x r ^ 2 * F.ν x r) (fun r hr => by
          have hr' : r ∈ Icc 0 F.T := by
            rw [uIcc_of_le h12] at hr; exact hsub ⟨h1.trans hr.1, hr.2.trans h2⟩
          simp only [F.fr_of_mem _ hr'])]
      simp only [F.fr_of_mem _ (hsub ⟨h1, h12.trans h2⟩), F.fr_of_mem _ (hsub ⟨h1.trans h12, h2⟩)]
      exact hF2 r₁ r₂ h1 h12 h2)
  have e1 : {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ F.toCurveFlow.τ x t / F.toCurveFlow.κ x t}
      = {x | x ∈ Ioc x₀ (x₀ + 1) ∧ V ≤ F.τ x t / F.κ x t} := by
    ext x; simp only [toCurveFlow, mem_ofPred_eq, F.fr_of_mem _ htm]
  rw [e1] at h
  simpa only [toCurveFlow, F.fr_of_mem _ htm] using h

end IntervalFlow

end Untwisting
