import UntwistingLean.FlowBudget
import UntwistingLean.Charging

/-!
# Assembling Step 3 on the flow, first part: the split of `II`

`II_le_split`: if at almost every time the weighted dissipation at super-flat points (`κ < θ`) is at
most the Dirichlet integral plus `g(r)`, with `g` integrable, then
`II(t) ≤ W₁ K(0) + W₂ (K(r₁) - K(t)) + 𝒟(t) + ∫ g`, where `W₁, W₂` bound the weight at the points with
`κ ≥ θ` before and after `r₁` (as in `IIge_le`). The time integrand of `II^≥` (discontinuous in `r`)
never has to be integrated: only its majorant `W₁ D + W₂ 1_{r > r₁} D` is.
-/

open Set Filter Topology Real MeasureTheory

namespace Untwisting

namespace OmegaFlow
variable (Φ : OmegaFlow)

/-- The Dirichlet time integrand is continuous on `[0, t]`. -/
lemma dir_continuousOn {t : ℝ} (ht : t ∈ Ico 0 Φ.ω) :
    ContinuousOn (fun r => ∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r)
      (Icc 0 t) := by
  set G := Φ.restrict t ht.1 ht.2
  set F := G.toIntervalFlow
  have cκ : Continuous fun p : ℝ × ℝ => F.fr G.κ p.2 p.1 := (F.continuous_fr G.hcκ).comp continuous_swap
  have cτ : Continuous fun p : ℝ × ℝ => F.fr G.τ p.2 p.1 := (F.continuous_fr G.hcτ).comp continuous_swap
  have cτs : Continuous fun p : ℝ × ℝ => F.fr G.τs p.2 p.1 :=
    (F.continuous_fr G.hcτs).comp continuous_swap
  have cν : Continuous fun p : ℝ × ℝ => F.fr G.ν p.2 p.1 := (F.continuous_fr G.hcν).comp continuous_swap
  have hτ0 : ∀ p : ℝ × ℝ, F.fr G.τ p.2 p.1 ≠ 0 := fun p => by
    simp only [IntervalFlow.fr]
    exact (G.hτ _ _ (G.cm p.1)).ne'
  have c3 : Continuous fun p : ℝ × ℝ =>
      F.fr G.κ p.2 p.1 * (F.fr G.τs p.2 p.1 / F.fr G.τ p.2 p.1) ^ 2 * F.fr G.ν p.2 p.1 :=
    (cκ.mul ((cτs.div cτ hτ0).pow 2)).mul cν
  have hc : Continuous fun r => ∫ x in (0 : ℝ)..1,
      F.fr G.κ x r * (F.fr G.τs x r / F.fr G.τ x r) ^ 2 * F.fr G.ν x r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => F.fr G.κ x r * (F.fr G.τs x r / F.fr G.τ x r) ^ 2 * F.fr G.ν x r) c3 _ _
  refine hc.continuousOn.congr fun r hr => ?_
  simp only [F.fr_of_mem _ hr]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The split of `II`.** -/
theorem II_le_split {t θ r₁ W₁ W₂ : ℝ} (ht : t ∈ Ico 0 Φ.ω) (hr₁ : r₁ ∈ Icc 0 t) (hW₁ : 0 ≤ W₁)
    (hW₂ : 0 ≤ W₂)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 r₁, θ ≤ Φ.κ x r →
      max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W₁)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc r₁ t, θ ≤ Φ.κ x r →
      max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W₂)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 t))
    (hsf : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)),
      (∫ x in (0 : ℝ)..1, if Φ.κ x r < θ then Φ.IIden x r * Φ.ν x r else 0)
        ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g r) :
    Φ.II t ≤ W₁ * Φ.Kt 0 + W₂ * (Φ.Kt r₁ - Φ.Kt t) + Φ.Dir t + ∫ r in Ioc 0 t, g r := by
  set G := Φ.restrict t ht.1 ht.2
  have hI : Icc 0 t ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right ht.2
  set fII : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, Φ.IIden x r * Φ.ν x r
  set fge : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, if θ ≤ Φ.κ x r then Φ.IIden x r * Φ.ν x r else 0
  set fsf : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, if Φ.κ x r < θ then Φ.IIden x r * Φ.ν x r else 0
  set fD : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r
  have hden0 : ∀ r ∈ Icc 0 t, ∀ x, 0 ≤ Φ.IIden x r * Φ.ν x r := fun r hr x => by
    have := Φ.hκ x r (hI hr); have := Φ.hν x r (hI hr)
    unfold OmegaFlow.IIden; have := le_max_right (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0; positivity
  -- splitting the inner integral
  have hsplit : ∀ r ∈ Icc 0 t, fII r = fge r + fsf r := by
    intro r hr
    have hrr := hI hr
    have hc : Continuous fun x => Φ.IIden x r * Φ.ν x r :=
      (Φ.continuous_IIden hrr).mul (Φ.slice_cont Φ.hcν hrr)
    have hκc := Φ.slice_cont Φ.hcκ hrr
    have hi1 : IntervalIntegrable (fun x => if θ ≤ Φ.κ x r then Φ.IIden x r * Φ.ν x r else 0)
        volume 0 1 := by
      refine (hc.intervalIntegrable 0 1).mono_fun ?_ (Eventually.of_forall fun x => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const hκc.measurable) hc.measurable
          measurable_const).aestronglyMeasurable
      · beta_reduce; split_ifs <;> simp [abs_of_nonneg (hden0 r hr x)] <;> positivity
    have hi2 : IntervalIntegrable (fun x => if Φ.κ x r < θ then Φ.IIden x r * Φ.ν x r else 0)
        volume 0 1 := by
      refine (hc.intervalIntegrable 0 1).mono_fun ?_ (Eventually.of_forall fun x => ?_)
      · exact (Measurable.ite (measurableSet_lt hκc.measurable measurable_const) hc.measurable
          measurable_const).aestronglyMeasurable
      · beta_reduce; split_ifs <;> simp [abs_of_nonneg (hden0 r hr x)] <;> positivity
    simp only [fII, fge, fsf]
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    by_cases h : θ ≤ Φ.κ x r
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  -- the part with `κ ≥ θ`, as in `IIge_le`
  have hge : ∀ r ∈ Ioc 0 t, fge r ≤ W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r := by
    intro r hr
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hrr := hI hr'
    have hin : ∀ W, 0 ≤ W →
        (∀ x ∈ Icc (0 : ℝ) 1, θ ≤ Φ.κ x r → max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W) →
        fge r ≤ W * G.Dt r := by
      intro W hW hw
      have hle : ∀ x ∈ Icc (0 : ℝ) 1, (if θ ≤ Φ.κ x r then Φ.IIden x r * Φ.ν x r else 0)
          ≤ W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := by
        intro x hx
        have hκ := Φ.hκ x r hrr
        have hν := Φ.hν x r hrr
        have hp : 0 ≤ Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r :=
          mul_nonneg (mul_nonneg hκ.le (sq_nonneg _)) hν.le
        split_ifs with hθ
        · unfold OmegaFlow.IIden
          calc Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r
              = max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := by
                ring
            _ ≤ W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := mul_le_mul_of_nonneg_right (hw x hx hθ) hp
        · exact mul_nonneg hW hp
      have cκ := Φ.slice_cont Φ.hcκ hrr
      have cτ := Φ.slice_cont Φ.hcτ hrr
      have cν := Φ.slice_cont Φ.hcν hrr
      have hint : IntervalIntegrable (fun x => W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r)) volume 0 1 :=
        (continuous_const.mul ((cκ.mul (cτ.pow 2)).mul cν)).intervalIntegrable 0 1
      have eD : W * G.Dt r = ∫ x in (0 : ℝ)..1, W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) :=
        (intervalIntegral.integral_const_mul _ _).symm
      rw [eD]
      simp only [fge]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) hint.1 ?_
      · show (0 : ℝ) ≤ if θ ≤ Φ.κ x r then Φ.IIden x r * Φ.ν x r else 0
        split_ifs
        · exact hden0 r hr' x
        · exact le_rfl
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun x hx => hle x ⟨hx.1.le, hx.2⟩)
    have hD0 := G.Dt_nonneg hr'
    by_cases hrr1 : r ≤ r₁
    · have h := hin W₁ hW₁ fun x hx hθ => h1 x hx r ⟨hr.1.le, hrr1⟩ hθ
      have e : (Ioi r₁).indicator G.Dt r = 0 := indicator_of_notMem (by simpa using hrr1) _
      rw [e]; linarith
    · push Not at hrr1
      have h := hin W₂ hW₂ fun x hx hθ => h2 x hx r ⟨hrr1, hr.2⟩ hθ
      have e : (Ioi r₁).indicator G.Dt r = G.Dt r := indicator_of_mem hrr1 _
      rw [e]; nlinarith [mul_nonneg hW₁ hD0]
  -- integrability of the majorant
  have hDi : IntegrableOn G.Dt (Ioc 0 t) :=
    (G.Dt_continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hDi2 : IntegrableOn ((Ioi r₁).indicator G.Dt) (Ioc 0 t) := hDi.indicator measurableSet_Ioi
  have hfDi : IntegrableOn fD (Ioc 0 t) :=
    ((Φ.dir_continuousOn ht).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmaj : IntegrableOn (fun r => W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r + fD r + g r)
      (Ioc 0 t) := (((hDi.const_mul W₁).add (hDi2.const_mul W₂)).add hfDi).add hg
  -- the pointwise bound
  have hpt : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)),
      fII r ≤ W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r + fD r + g r := by
    filter_upwards [hsf, ae_restrict_mem measurableSet_Ioc] with r hr hrI
    rw [hsplit r ⟨hrI.1.le, hrI.2⟩]
    have := hge r hrI
    simp only [fsf, fD] at hr ⊢
    linarith
  have hK : 0 ≤ Φ.Kt t := Φ.Kt_nonneg (hI ⟨ht.1, le_rfl⟩)
  have eII : Φ.II t = ∫ r in Ioc 0 t, fII r := by
    unfold OmegaFlow.II; rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    simp only [fII, OmegaFlow.IIden]
  have eD : Φ.Dir t = ∫ r in Ioc 0 t, fD r := by
    unfold OmegaFlow.Dir; rw [intervalIntegral.integral_of_le ht.1]
  have hF0 : ∫ r in Ioc 0 t, G.Dt r = Φ.Kt 0 - Φ.Kt t := by
    rw [← intervalIntegral.integral_of_le ht.1]; exact G.F2_integrated le_rfl ht.1 le_rfl
  have hF1 : ∫ r in Ioc r₁ t, G.Dt r = Φ.Kt r₁ - Φ.Kt t := by
    rw [← intervalIntegral.integral_of_le hr₁.2]; exact G.F2_integrated hr₁.1 hr₁.2 le_rfl
  have e2 : ∫ r in Ioc 0 t, (Ioi r₁).indicator G.Dt r = ∫ r in Ioc r₁ t, G.Dt r := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_of_le_right hr₁.1]
  have hfII0 : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] fII :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => hden0 r ⟨hr.1.le, hr.2⟩ x)
  calc Φ.II t = ∫ r in Ioc 0 t, fII r := eII
    _ ≤ ∫ r in Ioc 0 t, (W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r + fD r + g r) :=
        integral_mono_of_nonneg hfII0 hmaj hpt
    _ = W₁ * (∫ r in Ioc 0 t, G.Dt r) + W₂ * (∫ r in Ioc r₁ t, G.Dt r) + Φ.Dir t
          + ∫ r in Ioc 0 t, g r := by
        rw [integral_add (f := fun r => W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r + fD r) (g := g)
            (((hDi.const_mul W₁).add (hDi2.const_mul W₂)).add hfDi) hg,
          integral_add (f := fun r => W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r) (g := fD)
            ((hDi.const_mul W₁).add (hDi2.const_mul W₂)) hfDi,
          integral_add (f := fun r => W₁ * G.Dt r) (g := fun r => W₂ * (Ioi r₁).indicator G.Dt r)
            (hDi.const_mul W₁) (hDi2.const_mul W₂), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, e2, eD]
    _ = W₁ * (Φ.Kt 0 - Φ.Kt t) + W₂ * (Φ.Kt r₁ - Φ.Kt t) + Φ.Dir t + ∫ r in Ioc 0 t, g r := by
        rw [hF0, hF1]
    _ ≤ _ := by nlinarith

theorem II_D_little_o {N : ℝ} (hN : 0 ≤ N) {t m p : ℕ → ℝ} (ht : ∀ j, t j ∈ Ioo 0 Φ.ω)
    (hp : ∀ j, Φ.κ (p j) (t j) = √(m j))
    (hrec : ∀ j, ∀ x, ∀ r ∈ Icc 0 (t j), Φ.κ x r ≤ √(m j)) (hm : Tendsto m atTop atTop)
    (g : ℕ → ℝ → ℝ)
    (hg : ∀ᶠ j in atTop, IntegrableOn (g j) (Ioc 0 (t j)) ∧
      ∀ᵐ r ∂(volume.restrict (Ioc 0 (t j))),
        (∫ x in (0 : ℝ)..1, if Φ.κ x r < (8 * m j) ^ (-N) then Φ.IIden x r * Φ.ν x r else 0)
          ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g j r) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      Φ.II (t j) - Φ.Dir (t j) - ∫ r in Ioc 0 (t j), g j r ≤ ε * log (m j) := by
  have hω := Φ.hω
  set Kinf := sInf (Φ.Kt '' Ico 0 Φ.ω)
  have hne : (Φ.Kt '' Ico 0 Φ.ω).Nonempty := ⟨_, 0, ⟨le_rfl, hω⟩, rfl⟩
  have hbdd : BddBelow (Φ.Kt '' Ico 0 Φ.ω) := ⟨0, by
    rintro _ ⟨r, hr, rfl⟩; exact Φ.Kt_nonneg hr⟩
  have hinf : ∀ r ∈ Ico 0 Φ.ω, Kinf ≤ Φ.Kt r := fun r hr => csInf_le hbdd ⟨r, hr, rfl⟩
  have hcu : ContinuousOn (Function.uncurry fun x r => Φ.τ x r / Φ.κ x r ^ 2)
      (univ ×ˢ Ico 0 Φ.ω) :=
    Φ.hcτ.div (Φ.hcκ.pow 2) fun q hq => pow_ne_zero 2 (Φ.hκ q.1 q.2 hq.2).ne'
  have hperu : ∀ x, ∀ r ∈ Ico 0 Φ.ω, ∀ n : ℤ,
      Φ.τ (x + n) r / Φ.κ (x + n) r ^ 2 = Φ.τ x r / Φ.κ x r ^ 2 := fun x r hr n => by
    obtain ⟨h1, -, h3⟩ := Φ.hper x r hr n
    rw [h1, h3]
  refine budget_little_o' (II := fun j => Φ.II (t j) - Φ.Dir (t j) - ∫ r in Ioc 0 (t j), g j r) (M := m)
    (Θ := fun r₁ => Φ.Kt r₁ - Kinf) (R := Ioo 0 Φ.ω) (c := 1 + 6 * N) (by linarith) hm ?_
    (fun r₁ hr => by have := hinf r₁ ⟨hr.1.le, hr.2⟩; linarith) ?_
  · -- the split at a fixed `r₁`
    intro r₁ hr₁
    obtain ⟨pu, su, -, hU⟩ := Φ.exists_max_of hcu hperu hr₁.1.le hr₁.2
    obtain ⟨p₀, s₀, -, hC₀⟩ := Φ.exists_max hr₁.1.le hr₁.2
    set W₁ := max (log (Φ.τ pu su / Φ.κ pu su ^ 2)) 0
    refine ⟨W₁ * Φ.Kt 0, ?_⟩
    filter_upwards [hm.eventually_gt_atTop (Φ.κ p₀ s₀ ^ 2), hm.eventually_ge_atTop 8,
      hm.eventually_ge_atTop (1 / (8 * r₁)), hg] with j hjC hj8 hjr hgj
    have hm0 : 0 < m j := by linarith
    -- the record time is after `r₁`
    have htr : r₁ < t j := by
      by_contra h
      push Not at h
      have h1 := hC₀ (p j) (t j) ⟨(ht j).1.le, h⟩
      rw [hp j] at h1
      have h2 : m j ≤ Φ.κ p₀ s₀ ^ 2 := by
        have := Real.sq_sqrt hm0.le
        nlinarith [Real.sqrt_nonneg (m j)]
      linarith
    have hlog : 0 ≤ log (m j) := log_nonneg (by linarith)
    set W₂ := (1 + 6 * N) * log (m j) + 4
    have hW₂ : 0 ≤ W₂ := by positivity
    have htj : t j ∈ Ico 0 Φ.ω := ⟨(ht j).1.le, (ht j).2⟩
    have hsplit := Φ.II_le_split (θ := (8 * m j) ^ (-N)) (W₁ := W₁) (W₂ := W₂) htj
      ⟨hr₁.1.le, htr.le⟩ (le_max_right _ _) hW₂
      (fun x _ r hr _ => by
        have hrr : r ∈ Ico 0 Φ.ω := ⟨hr.1, lt_of_le_of_lt hr.2 hr₁.2⟩
        have hu : 0 < Φ.τ x r / Φ.κ x r ^ 2 :=
          div_pos (Φ.hτ x r hrr) (pow_pos (Φ.hκ x r hrr) 2)
        have := log_le_log hu (hU x r hr)
        exact max_le_max (by linarith) le_rfl)
      (fun x _ r hr hθ => by
        have hrr : r ∈ Ico 0 Φ.ω := ⟨hr₁.1.le.trans hr.1.le, lt_of_le_of_lt hr.2 (ht j).2⟩
        have hsq : (√(m j))⁻¹ ^ 2 = 1 / m j := by
          rw [inv_pow, Real.sq_sqrt hm0.le, one_div]
        have hr8 : 1 / (8 * m j) ≤ r₁ := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by linarith [hr₁.1])] at hjr
          nlinarith
        have h8 : 1 / 8 * (√(m j))⁻¹ ^ 2 = 1 / (8 * m j) := by rw [hsq]; field_simp
        have harc := Φ.harc x r (√(m j)) (Real.sqrt_pos.2 hm0)
          (by rw [h8]; linarith [hr.1]) hrr.2
          (fun r' hr' x' _ => hrec j x' r' ⟨by rw [h8] at hr'; linarith [hr'.1, hr.1], hr'.2.trans hr.2⟩)
        have hkt : Φ.κ x r * Φ.τ x r ≤ 42 * m j := by
          have := harc.2; rwa [Real.sq_sqrt hm0.le] at this
        have hw := weight_not_superflat (Φ.hκ x r hrr) (Φ.hτ x r hrr) hj8 hN hkt hθ
        exact max_le (by linarith) hW₂) hgj.1 hgj.2
    have hK := hinf (t j) htj
    have : W₂ * (Φ.Kt r₁ - Φ.Kt (t j)) ≤ (Φ.Kt r₁ - Kinf) * ((1 + 6 * N) * log (m j) + 4) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hW₂
    linarith
  · -- the tail is small near `ω`
    intro η hη
    obtain ⟨a, ⟨r, hr, rfl⟩, ha⟩ := Real.lt_sInf_add_pos hne hη
    refine ⟨max r (Φ.ω / 2), ⟨by positivity, max_lt hr.2 (by linarith)⟩, ?_⟩
    have := Φ.Kt_anti hr.1 (le_max_left r (Φ.ω / 2)) (max_lt hr.2 (by linarith))
    linarith

end OmegaFlow

end Untwisting
