import Mathlib
import UntwistingLean.EntropyFlow

/-!
# Consequences of (F1)–(F2) for a closed flow on `[0, T]`

* `K_deriv`: `K'(r) = -∫ κ τ² ds` at interior times (the `κ_ss` term integrates to `0` over a
  period), and `F2_integrated`: `∫_{r₁}^{r₂} ∫ κ τ² ds dr = K(r₁) - K(r₂)`;
* `K_le`: `K(r) ≤ K(0)`; `L_antitone`: `L' = -∫ κ² ds ≤ 0`.
* `recordSlice'`: the record slice with `K₀ = K(0)`, using these; what is left at a record time is
  its definition, `t ≥ 1/(8m)`, the bounds `L ≤ L₀`, `L₀/√t ≤ B`, `t ≤ ω`, and `K(t) ≥ 1/42`.
-/

open MeasureTheory Set Real Filter Topology intervalIntegral

namespace Untwisting

/-- Differentiating `∫_a^b g(x, t) dx` at a time `t₀` in an open set where `g` is differentiable. -/
theorem hasDerivAt_param {g g' : ℝ → ℝ → ℝ} (hcg : Continuous (Function.uncurry g))
    (hcg' : Continuous (Function.uncurry g')) {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hd : ∀ x, ∀ t ∈ U, HasDerivAt (fun t => g x t) (g' x t) t) (a b : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, g x t) (∫ x in a..b, g' x t₀) t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have hsU : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ U := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_Icc (a := t₀ - ε / 2) (b := t₀ + ε / 2))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => g' p.1 p.2) hcg'.continuousOn
  have ec : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → ∀ t, Continuous (f · t) :=
    fun hf t => hf.comp (continuous_id.prodMk continuous_const)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b)
    (F := fun t x => g x t) (F' := fun t x => g' x t) (x₀ := t₀)
    (s := Icc (t₀ - ε / 2) (t₀ + ε / 2)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (ec hcg t).aestronglyMeasurable)
    ((ec hcg t₀).intervalIntegrable _ _) (ec hcg' t₀).aestronglyMeasurable
    (Eventually.of_forall fun x hx t ht => hC (x, t) ⟨uIoc_subset_uIcc hx, ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ t ht => hd x t (hsU ht))
  exact this.2

namespace IntervalFlowE

variable (G : IntervalFlowE)

/-- Total curvature over one period. -/
noncomputable def Kt (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, G.κ x r * G.ν x r

/-- Total dissipation rate over one period. -/
noncomputable def Dt (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, G.κ x r * G.τ x r ^ 2 * G.ν x r

lemma cm (r : ℝ) : clampT G.T r ∈ Icc 0 G.T := clampT_mem G.hT r

/-- `K` and `D` agree on `[0, T]` with continuous functions (their frozen versions). -/
lemma Kt_continuousOn : ContinuousOn G.Kt (Icc 0 G.T) := by
  set F := G.toIntervalFlow
  have hc : Continuous fun r => ∫ x in (0 : ℝ)..1, F.fr G.κ x r * F.fr G.ν x r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => F.fr G.κ x r * F.fr G.ν x r)
      (((F.continuous_fr G.hcκ).mul (F.continuous_fr G.hcν)).comp continuous_swap) _ _
  refine hc.continuousOn.congr fun r hr => ?_
  simp only [Kt, F.fr_of_mem _ hr]

lemma Dt_continuousOn : ContinuousOn G.Dt (Icc 0 G.T) := by
  set F := G.toIntervalFlow
  have cκ : Continuous fun p : ℝ × ℝ => F.fr G.κ p.2 p.1 := (F.continuous_fr G.hcκ).comp continuous_swap
  have cτ : Continuous fun p : ℝ × ℝ => F.fr G.τ p.2 p.1 := (F.continuous_fr G.hcτ).comp continuous_swap
  have cν : Continuous fun p : ℝ × ℝ => F.fr G.ν p.2 p.1 := (F.continuous_fr G.hcν).comp continuous_swap
  have c3 : Continuous fun p : ℝ × ℝ => F.fr G.κ p.2 p.1 * F.fr G.τ p.2 p.1 ^ 2 * F.fr G.ν p.2 p.1 :=
    (cκ.mul (cτ.pow 2)).mul cν
  have hc : Continuous fun r => ∫ x in (0 : ℝ)..1, F.fr G.κ x r * F.fr G.τ x r ^ 2 * F.fr G.ν x r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => F.fr G.κ x r * F.fr G.τ x r ^ 2 * F.fr G.ν x r) c3 _ _
  refine hc.continuousOn.congr fun r hr => ?_
  simp only [Dt, F.fr_of_mem _ hr]

lemma Dt_nonneg {r : ℝ} (hr : r ∈ Icc 0 G.T) : 0 ≤ G.Dt r :=
  intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
    mul_nonneg (mul_nonneg (G.hκ x r hr).le (sq_nonneg _)) (G.hν x r hr).le

/-- `K'(r) = -∫ κ τ² ds` at interior times. -/
theorem K_deriv {r : ℝ} (hr : r ∈ Ioo 0 G.T) : HasDerivAt G.Kt (-G.Dt r) r := by
  set F := G.toIntervalFlow
  have hrm := Ioo_subset_Icc_self hr
  have cκ : Continuous fun p : ℝ × ℝ => F.fr G.κ p.1 p.2 := F.continuous_fr G.hcκ
  have cτ : Continuous fun p : ℝ × ℝ => F.fr G.τ p.1 p.2 := F.continuous_fr G.hcτ
  have cν : Continuous fun p : ℝ × ℝ => F.fr G.ν p.1 p.2 := F.continuous_fr G.hcν
  have cκss : Continuous fun p : ℝ × ℝ => F.fr G.κss p.1 p.2 := F.continuous_fr G.hcκss
  have hcg : Continuous fun p : ℝ × ℝ => F.fr G.κ p.1 p.2 * F.fr G.ν p.1 p.2 := cκ.mul cν
  have hcg' : Continuous fun p : ℝ × ℝ =>
      (F.fr G.κss p.1 p.2 - F.fr G.κ p.1 p.2 * F.fr G.τ p.1 p.2 ^ 2) * F.fr G.ν p.1 p.2 :=
    (cκss.sub (cκ.mul (cτ.pow 2))).mul cν
  have h := hasDerivAt_param (g := fun x r => F.fr G.κ x r * F.fr G.ν x r)
    (g' := fun x r => (F.fr G.κss x r - F.fr G.κ x r * F.fr G.τ x r ^ 2) * F.fr G.ν x r)
    hcg hcg' isOpen_Ioo hr (fun x t ht => by
      have := G.hF12 x t ht
      refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Icc_mem_nhds ht.1 ht.2] with t' ht' using by simp only [F.fr_of_mem _ ht']
      · simp only [F.fr_of_mem _ (Ioo_subset_Icc_self ht)]) 0 1
  -- near `r`, the frozen total curvature is `K`
  have hev : (fun t => ∫ x in (0 : ℝ)..1, F.fr G.κ x t * F.fr G.ν x t) =ᶠ[𝓝 r] G.Kt := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht
    simp only [Kt, F.fr_of_mem _ ht]
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [F.fr_of_mem _ hrm]
  -- `∫ κ_ss ν = 0` over a period
  have hcκss := F.ec G.hcκss hrm
  have hcν := F.ec G.hcν hrm
  have hcκ := F.ec G.hcκ hrm
  have hcτ := F.ec G.hcτ hrm
  have hzero : ∫ x in (0 : ℝ)..1, G.κss x r * G.ν x r = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G.κs x r) (a := 0) (b := 1)
      (fun x _ => G.hxκs x r hrm) ((hcν.mul hcκss).intervalIntegrable _ _)
    have hp := G.hpκs 0 r hrm
    rw [zero_add] at hp
    simp only [hp, sub_self] at this
    rw [← this]; congr 1; funext x; ring
  have hsplit : ∫ x in (0 : ℝ)..1, (G.κss x r - G.κ x r * G.τ x r ^ 2) * G.ν x r
      = (∫ x in (0 : ℝ)..1, G.κss x r * G.ν x r) - G.Dt r := by
    have i1 : Continuous fun x => G.κss x r * G.ν x r := hcκss.mul hcν
    have i2 : Continuous fun x => G.κ x r * G.τ x r ^ 2 * G.ν x r := (hcκ.mul (hcτ.pow 2)).mul hcν
    rw [Dt, ← intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)]
    congr 1; funext x; ring
  rw [hsplit, hzero, zero_sub]

/-- (F2) in integrated form. -/
theorem F2_integrated {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ G.T) :
    ∫ r in r₁..r₂, G.Dt r = G.Kt r₁ - G.Kt r₂ := by
  have hsub : Icc r₁ r₂ ⊆ Icc 0 G.T := Icc_subset_Icc h1 h2
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h12
    (G.Kt_continuousOn.mono hsub)
    (fun r hr => (G.K_deriv ⟨h1.trans_lt hr.1, hr.2.trans_le h2⟩).hasDerivWithinAt)
    ((G.Dt_continuousOn.mono hsub).neg.intervalIntegrable_of_Icc h12)
  rw [intervalIntegral.integral_neg] at this
  linarith

theorem K_le {r : ℝ} (hr : r ∈ Icc 0 G.T) : G.Kt r ≤ G.Kt 0 := by
  have := G.F2_integrated le_rfl hr.1 hr.2
  have h0 : 0 ≤ ∫ r' in (0 : ℝ)..r, G.Dt r' :=
    intervalIntegral.integral_nonneg hr.1 fun r' hr' => G.Dt_nonneg ⟨hr'.1, hr'.2.trans hr.2⟩
  linarith

/-- `L' = -∫ κ² ds ≤ 0`: the length is non-increasing on `[0, T]`. -/
theorem L_antitone {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ G.T) :
    G.L r₂ ≤ G.L r₁ := by
  set F := G.toIntervalFlow
  have hsub : Icc r₁ r₂ ⊆ Icc 0 G.T := Icc_subset_Icc h1 h2
  set Lt : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, G.ν x r
  have hLt : ∀ r ∈ Icc 0 G.T, Lt r = G.L r := fun r hr => by
    have := F.integral_ν hr 0; rw [zero_add] at this; exact this
  have cκ : Continuous fun p : ℝ × ℝ => F.fr G.κ p.1 p.2 := F.continuous_fr G.hcκ
  have cν : Continuous fun p : ℝ × ℝ => F.fr G.ν p.1 p.2 := F.continuous_fr G.hcν
  have cν' : Continuous fun p : ℝ × ℝ => F.fr G.ν p.2 p.1 := cν.comp continuous_swap
  have cd : Continuous fun p : ℝ × ℝ => -F.fr G.κ p.1 p.2 ^ 2 * F.fr G.ν p.1 p.2 :=
    ((cκ.pow 2).neg).mul cν
  have cd' : Continuous fun p : ℝ × ℝ => -F.fr G.κ p.2 p.1 ^ 2 * F.fr G.ν p.2 p.1 :=
    cd.comp continuous_swap
  -- continuity and interior derivative of `Lt`
  have hcL : ContinuousOn Lt (Icc 0 G.T) := by
    have hc : Continuous fun r => ∫ x in (0 : ℝ)..1, F.fr G.ν x r :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r x => F.fr G.ν x r) cν' _ _
    refine hc.continuousOn.congr fun r hr => ?_
    simp only [Lt, F.fr_of_mem _ hr]
  set Ld : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, -G.κ x r ^ 2 * G.ν x r
  have hcLd : ContinuousOn Ld (Icc 0 G.T) := by
    have hc : Continuous fun r => ∫ x in (0 : ℝ)..1, -F.fr G.κ x r ^ 2 * F.fr G.ν x r :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r x => -F.fr G.κ x r ^ 2 * F.fr G.ν x r) cd' _ _
    refine hc.continuousOn.congr fun r hr => ?_
    simp only [Ld, F.fr_of_mem _ hr]
  have hder : ∀ r ∈ Ioo 0 G.T, HasDerivAt Lt (Ld r) r := by
    intro r hr
    have h := hasDerivAt_param (g := fun x r => F.fr G.ν x r)
      (g' := fun x r => -F.fr G.κ x r ^ 2 * F.fr G.ν x r) cν cd isOpen_Ioo hr (fun x t ht => by
        refine ((G.hF1 x t ht).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Icc_mem_nhds ht.1 ht.2] with t' ht' using by simp only [F.fr_of_mem _ ht']
        · simp only [F.fr_of_mem _ (Ioo_subset_Icc_self ht)]) 0 1
    have hev : (fun t => ∫ x in (0 : ℝ)..1, F.fr G.ν x t) =ᶠ[𝓝 r] Lt := by
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht
      simp only [Lt, F.fr_of_mem _ ht]
    refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp only [Ld, F.fr_of_mem _ (Ioo_subset_Icc_self hr)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h12 (hcL.mono hsub)
    (fun r hr => (hder r ⟨h1.trans_lt hr.1, hr.2.trans_le h2⟩).hasDerivWithinAt)
    ((hcLd.mono hsub).intervalIntegrable_of_Icc h12)
  have hneg : ∫ r in r₁..r₂, Ld r ≤ 0 := by
    have hpos : 0 ≤ ∫ r in r₁..r₂, -Ld r := intervalIntegral.integral_nonneg h12 fun r hr' => by
      have hr := hsub hr'
      simp only [Ld]
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => by
        have := (G.hν x r hr).le
        nlinarith [sq_nonneg (G.κ x r)]
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  rw [← hLt r₁ (hsub ⟨le_rfl, h12⟩), ← hLt r₂ (hsub ⟨h12, le_rfl⟩)]
  linarith

/-- The record slice at a record time, with `K₀ = K(0)`. What remains assumed: the definition of a
record time (`κ ≤ √m` on `[0, t]`, `κ(p, t) = √m`), `t ≥ 1/(8m)`, `t ≤ ω`, the bounds `L ≤ L₀`,
`L₀/√t ≤ B`, and `K(t) ≥ 1/42` (Fenchel). -/
noncomputable def recordSlice' {t m B ω L₀ p : ℝ}
    (ht0 : 0 < t) (htT : t ≤ G.T) (htω : t ≤ ω) (hm1 : 1 ≤ m) (htm : 1 / (8 * m) ≤ t)
    (hp : G.κ p t = √m) (hmax : ∀ x, ∀ r ∈ Icc 0 t, G.κ x r ≤ √m)
    (hL₀ : G.L t ≤ L₀) (hB : L₀ / √t ≤ B) (hKlow : 1 / 42 ≤ G.Kt t) :
    RecordSlice (G.Kt 0) (68 * (C₁ (G.Kt 0) + C₂ (G.Kt 0))) B ω L₀ (G.E 0) m (G.II t) (G.Dir t) :=
  have htm' : t ∈ Icc 0 G.T := ⟨ht0.le, htT⟩
  G.recordSlice ht0 htT htω hm1 htm hp hmax
    (by have := G.K_le htm'; linarith)
    hL₀ hB
    (fun r hr => G.L_antitone hr.1 hr.2 htT)
    (fun r hr => by rw [zero_add]; exact G.K_le ⟨hr.1, hr.2.trans htT⟩)
    (fun r₁ r₂ h1 h12 h2 => by
      rw [zero_add]; exact G.F2_integrated h1 h12 (h2.trans htT))
    (by rw [zero_add]; exact hKlow)

end IntervalFlowE

end Untwisting
