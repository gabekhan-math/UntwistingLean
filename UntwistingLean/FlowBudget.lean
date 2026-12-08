import Mathlib
import UntwistingLean.OmegaFlow
import UntwistingLean.Budget

/-!
# `lem:budget` for the flow

For a flow on `[0, ω)` and an exponent `N ≥ 0`, let
`II^≥(t, θ) = ∫₀ᵗ ∫_{κ ≥ θ} κ τ² (log u - 2)⁺ ds dr` be the weighted dissipation at points that are
not super-flat (`θ = θ_t = (8 M̄_t)^{-N}`).

* `IIge_le` (Step 3, splitting in time): if the weight is `≤ W₁` before `r₁` and `≤ W₂` after,
  then `II^≥ ≤ W₁ K(0) + W₂ (K(r₁) - K(t))`. No measurability is needed: the integrands are
  non-negative and are compared with integrable majorants.
* `Kt_anti`: `K` is non-increasing on `[0, ω)`.
* `budget`: along record times with records `m_j → ∞`, `II^≥(t_j, (8 m_j)^{-N}) = o(log m_j)`.
  The weight before `r₁` is bounded by compactness, the weight after `r₁` by `prop:arc` at
  scale `√m_j` and `weight_not_superflat`, and the dissipation after `r₁` by the tail
  `K(r₁) - inf K`, which is small for `r₁` near `ω`.
* `Step3`, `false`: THE TOP-LEVEL THEOREM. A closed twisted flow on `[0, ω)` cannot stay twisted
  up to its singular time, given the estimates of `AccountingCore` (the near-miss theory and the
  Part 2 split) at its record times. `lem:closing` and `lem:budget` are proved from the flow.
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

/-- `budget_little_o` with the constant `A` chosen separately for each `r₁`. -/
theorem budget_little_o' {II : ℕ → ℝ} {M : ℕ → ℝ} {Θ : ℝ → ℝ} {R : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : Tendsto M atTop atTop)
    (hsplit : ∀ r₁ ∈ R, ∃ A : ℝ, ∀ᶠ j in atTop, II j ≤ A + Θ r₁ * (c * log (M j) + 4))
    (hΘ0 : ∀ r₁ ∈ R, 0 ≤ Θ r₁) (htail : ∀ η > 0, ∃ r₁ ∈ R, Θ r₁ ≤ η) :
    ∀ ε > 0, ∀ᶠ j in atTop, II j ≤ ε * log (M j) := by
  classical
  choose! A hA using hsplit
  exact budget_little_o hc hM hA hΘ0 htail

namespace OmegaFlow

variable (Φ : OmegaFlow)

/-- The weighted dissipation at points with `κ ≥ θ`. -/
noncomputable def IIge (t θ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
    if θ ≤ Φ.κ x r then
      Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r
    else 0

/-- A continuous `1`-periodic function attains its maximum over `ℝ × [0, T]`. -/
lemma exists_max_of {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 Φ.ω))
    (hper : ∀ x, ∀ r ∈ Ico 0 Φ.ω, ∀ n : ℤ, f (x + n) r = f x r) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T < Φ.ω) : ∃ p t, t ∈ Icc 0 T ∧ ∀ x, ∀ r ∈ Icc 0 T, f x r ≤ f p t := by
  have hI : Icc 0 T ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right hT
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc 0 T).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT0⟩⟩
  obtain ⟨⟨p, t⟩, hpt, hmax⟩ := hK.exists_isMaxOn hne (hf.mono (prod_mono (subset_univ _) hI))
  refine ⟨p, t, hpt.2, fun x r hr => ?_⟩
  have hfx : f x r = f (Int.fract x) r := by
    have := hper (Int.fract x) r (hI hr) ⌊x⌋
    rw [Int.fract_add_floor] at this
    exact this
  rw [hfx]
  exact isMaxOn_iff.mp hmax (Int.fract x, r) ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hr⟩

lemma Kt_nonneg {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : 0 ≤ Φ.Kt r := by linarith [Φ.Kt_ge_one hr]

/-- `K` is non-increasing on `[0, ω)`. -/
lemma Kt_anti {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (hr' : r' < Φ.ω) : Φ.Kt r' ≤ Φ.Kt r := by
  set G := Φ.restrict r' (hr.trans hrr) hr'
  have h := G.F2_integrated hr hrr le_rfl
  have h0 : 0 ≤ ∫ s in r..r', G.Dt s :=
    intervalIntegral.integral_nonneg hrr fun s hs => G.Dt_nonneg ⟨hr.trans hs.1, hs.2⟩
  have e1 : G.Kt r = Φ.Kt r := rfl
  have e2 : G.Kt r' = Φ.Kt r' := rfl
  linarith

/-- Step 3 of `lem:budget`: splitting the time interval at `r₁`. -/
theorem IIge_le {t θ r₁ W₁ W₂ : ℝ} (ht : t ∈ Ico 0 Φ.ω) (hr₁ : r₁ ∈ Icc 0 t) (hW₁ : 0 ≤ W₁)
    (hW₂ : 0 ≤ W₂)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 r₁, θ ≤ Φ.κ x r →
      max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W₁)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc r₁ t, θ ≤ Φ.κ x r →
      max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W₂) :
    Φ.IIge t θ ≤ W₁ * Φ.Kt 0 + W₂ * (Φ.Kt r₁ - Φ.Kt t) := by
  set G := Φ.restrict t ht.1 ht.2
  have hI : Icc 0 t ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right ht.2
  set f : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..1,
    if θ ≤ Φ.κ x r then
      Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r
    else 0
  -- the integrand in `x` is non-negative
  have hpt0 : ∀ r ∈ Icc 0 t, ∀ x, 0 ≤ (if θ ≤ Φ.κ x r then
      Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r else 0) := by
    intro r hr x
    have hκ := Φ.hκ x r (hI hr)
    have hν := Φ.hν x r (hI hr)
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hκ.le (sq_nonneg _)) (le_max_right _ _)) hν.le
    · exact le_rfl
  have hf0 : ∀ r ∈ Icc 0 t, 0 ≤ f r := fun r hr =>
    intervalIntegral.integral_nonneg zero_le_one fun x _ => hpt0 r hr x
  -- the inner integral at one time
  have hin : ∀ r ∈ Icc 0 t, ∀ W, 0 ≤ W →
      (∀ x ∈ Icc (0 : ℝ) 1, θ ≤ Φ.κ x r → max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 ≤ W) →
      f r ≤ W * G.Dt r := by
    intro r hr W hW hw
    have hrr := hI hr
    have hle : ∀ x ∈ Icc (0 : ℝ) 1, (if θ ≤ Φ.κ x r then
        Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r else 0)
          ≤ W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := by
      intro x hx
      have hκ := Φ.hκ x r hrr
      have hν := Φ.hν x r hrr
      have hp : 0 ≤ Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r :=
        mul_nonneg (mul_nonneg hκ.le (sq_nonneg _)) hν.le
      split_ifs with hθ
      · calc Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r
            = max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := by
              ring
          _ ≤ W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) := mul_le_mul_of_nonneg_right (hw x hx hθ) hp
      · exact mul_nonneg hW hp
    have cκ : Continuous fun x => Φ.κ x r :=
      Φ.hcκ.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hrr⟩
    have cτ : Continuous fun x => Φ.τ x r :=
      Φ.hcτ.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hrr⟩
    have cν : Continuous fun x => Φ.ν x r :=
      Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hrr⟩
    have hint : IntervalIntegrable (fun x => W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r)) volume 0 1 :=
      (continuous_const.mul ((cκ.mul (cτ.pow 2)).mul cν)).intervalIntegrable 0 1
    have eD : W * G.Dt r = ∫ x in (0 : ℝ)..1, W * (Φ.κ x r * Φ.τ x r ^ 2 * Φ.ν x r) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [eD]
    simp only [f]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_of_nonneg (Eventually.of_forall (hpt0 r hr)) hint.1 ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun x hx => hle x ⟨hx.1.le, hx.2⟩)
  -- the majorant in time
  have hDi : IntegrableOn G.Dt (Ioc 0 t) :=
    (G.Dt_continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hDi2 : IntegrableOn ((Ioi r₁).indicator G.Dt) (Ioc 0 t) := hDi.indicator measurableSet_Ioi
  have hgi : IntegrableOn (fun r => W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r) (Ioc 0 t) :=
    (hDi.const_mul W₁).add (hDi2.const_mul W₂)
  have hfg : ∀ r ∈ Ioc 0 t, f r ≤ W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r := by
    intro r hr
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hD0 := G.Dt_nonneg hr'
    by_cases hrr : r ≤ r₁
    · have h := hin r hr' W₁ hW₁ fun x hx hθ => h1 x hx r ⟨hr.1.le, hrr⟩ hθ
      have e : (Ioi r₁).indicator G.Dt r = 0 := indicator_of_notMem (by simpa using hrr) _
      rw [e]
      linarith
    · push Not at hrr
      have h := hin r hr' W₂ hW₂ fun x hx hθ => h2 x hx r ⟨hrr, hr.2⟩ hθ
      have e : (Ioi r₁).indicator G.Dt r = G.Dt r := indicator_of_mem hrr _
      rw [e]
      nlinarith [mul_nonneg hW₁ hD0]
  have hK : 0 ≤ Φ.Kt t := Φ.Kt_nonneg (hI ⟨ht.1, le_rfl⟩)
  have eII : Φ.IIge t θ = ∫ r in Ioc 0 t, f r := intervalIntegral.integral_of_le ht.1
  have hF0 : ∫ r in Ioc 0 t, G.Dt r = Φ.Kt 0 - Φ.Kt t := by
    rw [← intervalIntegral.integral_of_le ht.1]; exact G.F2_integrated le_rfl ht.1 le_rfl
  have hF1 : ∫ r in Ioc r₁ t, G.Dt r = Φ.Kt r₁ - Φ.Kt t := by
    rw [← intervalIntegral.integral_of_le hr₁.2]; exact G.F2_integrated hr₁.1 hr₁.2 le_rfl
  have e2 : ∫ r in Ioc 0 t, (Ioi r₁).indicator G.Dt r = ∫ r in Ioc r₁ t, G.Dt r := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_of_le_right hr₁.1]
  calc Φ.IIge t θ = ∫ r in Ioc 0 t, f r := eII
    _ ≤ ∫ r in Ioc 0 t, (W₁ * G.Dt r + W₂ * (Ioi r₁).indicator G.Dt r) :=
        integral_mono_of_nonneg
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun r hr => hf0 r ⟨hr.1.le, hr.2⟩)) hgi
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hfg))
    _ = W₁ * (∫ r in Ioc 0 t, G.Dt r) + W₂ * ∫ r in Ioc r₁ t, G.Dt r := by
        rw [integral_add (hDi.const_mul W₁) (hDi2.const_mul W₂), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, e2]
    _ = W₁ * (Φ.Kt 0 - Φ.Kt t) + W₂ * (Φ.Kt r₁ - Φ.Kt t) := by rw [hF0, hF1]
    _ ≤ W₁ * Φ.Kt 0 + W₂ * (Φ.Kt r₁ - Φ.Kt t) := by nlinarith

/-- `lem:budget` along record times: if `κ ≤ √m_j` on `[0, t_j]` with equality at `(p_j, t_j)`
and `m_j → ∞`, then the weighted dissipation at points with `κ ≥ (8 m_j)^{-N}` is
`o(log m_j)`. -/
theorem budget {N : ℝ} (hN : 0 ≤ N) {t m p : ℕ → ℝ} (ht : ∀ j, t j ∈ Ioo 0 Φ.ω)
    (hp : ∀ j, Φ.κ (p j) (t j) = √(m j))
    (hrec : ∀ j, ∀ x, ∀ r ∈ Icc 0 (t j), Φ.κ x r ≤ √(m j)) (hm : Tendsto m atTop atTop) :
    ∀ ε > 0, ∀ᶠ j in atTop, Φ.IIge (t j) ((8 * m j) ^ (-N)) ≤ ε * log (m j) := by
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
  refine budget_little_o' (II := fun j => Φ.IIge (t j) ((8 * m j) ^ (-N))) (M := m)
    (Θ := fun r₁ => Φ.Kt r₁ - Kinf) (R := Ioo 0 Φ.ω) (c := 1 + 6 * N) (by linarith) hm ?_
    (fun r₁ hr => by have := hinf r₁ ⟨hr.1.le, hr.2⟩; linarith) ?_
  · -- the split at a fixed `r₁`
    intro r₁ hr₁
    obtain ⟨pu, su, -, hU⟩ := Φ.exists_max_of hcu hperu hr₁.1.le hr₁.2
    obtain ⟨p₀, s₀, -, hC₀⟩ := Φ.exists_max hr₁.1.le hr₁.2
    set W₁ := max (log (Φ.τ pu su / Φ.κ pu su ^ 2)) 0
    refine ⟨W₁ * Φ.Kt 0, ?_⟩
    filter_upwards [hm.eventually_gt_atTop (Φ.κ p₀ s₀ ^ 2), hm.eventually_ge_atTop 8,
      hm.eventually_ge_atTop (1 / (8 * r₁))] with j hjC hj8 hjr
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
    have hsplit := Φ.IIge_le (θ := (8 * m j) ^ (-N)) (W₁ := W₁) (W₂ := W₂) htj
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
        exact max_le (by linarith) hW₂)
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

/-- What is still assumed: at any sequence of record times with records `m_j → ∞`, the
estimates of `AccountingCore` (the Part 2 split, `prop:charged`, `lem:slopes`, `prop:deficit`,
`lem:hyst`, `lem:leftover`) hold with `M̄ = 8 m_j`, `II = II(t_j)`, `𝒟 = 𝒟(t_j)` and
`II^≥ = II^≥(t_j, (8 m_j)^{-N})`. -/
def Step3 : Prop :=
  ∀ t m : ℕ → ℝ, (∀ j, t j ∈ Ioo 0 Φ.ω) → (∀ j, Φ.IsRecord (t j) (m j)) →
    Tendsto m atTop atTop →
    ∃ A : AccountingCore, (∀ j, A.M j = 8 * m j) ∧ (∀ j, A.II j = Φ.II (t j)) ∧
      (∀ j, A.D j = Φ.Dir (t j)) ∧ ∀ j, A.IIge j = Φ.IIge (t j) ((8 * m j) ^ (-A.N))

/-- `thm:main`, given `Step3`: a closed twisted flow cannot stay twisted up to its singular
time. `lem:budget` and `lem:closing` are proved from the flow. -/
theorem false (h3 : Φ.Step3) : False := by
  obtain ⟨t, m, p, ht, hp, hmax, hmj⟩ := Φ.exists_records
  have hω := Φ.hω
  have hq : 0 < 1 / (4 * Φ.ω) := by positivity
  have hjm : ∀ j : ℕ, (j : ℝ) ≤ m j := fun j => by linarith [hmj j]
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hjm tendsto_natCast_atTop_atTop
  have hm1 : ∀ j, 1 ≤ m j := fun j => by have := (j : ℕ).cast_nonneg (α := ℝ); linarith [hmj j]
  have e : 1 / (8 * (Φ.ω / 2)) = 1 / (4 * Φ.ω) := by ring
  obtain ⟨C, hC⟩ := Φ.entropy_drop (τ₀ := Φ.ω / 2) (by positivity) ht hp hmax hm1
    (fun j => by rw [e]; have := (j : ℕ).cast_nonneg (α := ℝ); linarith [hmj j]) hm
  have ht' : ∀ j, t j ∈ Ioo 0 Φ.ω := fun j => ⟨by linarith [(ht j).1], (ht j).2⟩
  obtain ⟨A, hM, hII, hD, hIIge⟩ := h3 t m ht' (fun j => ⟨⟨p j, hp j⟩, hmax j⟩) hm
  have hbud := Φ.budget A.hN ht' hp hmax hm
  have hbudget : ∀ ε > 0, ∀ᶠ j in atTop, A.IIge j ≤ ε * Real.log (A.M j) := by
    intro ε hε
    filter_upwards [hbud ε hε] with j hj
    rw [hIIge j, hM j]
    have : Real.log (m j) ≤ Real.log (8 * m j) :=
      Real.log_le_log (by linarith [hm1 j]) (by linarith [hm1 j])
    nlinarith
  exact Accounting.false { A with budget := hbudget, closing := ⟨C, by
    filter_upwards [hC] with j hj
    rw [hM j, hII j, hD j, show 8 * m j / 8 = m j by ring]
    exact hj⟩ }

end OmegaFlow

end Untwisting
