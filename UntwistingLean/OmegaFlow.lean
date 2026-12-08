import Mathlib
import UntwistingLean.ArcFlow

/-!
# A twisted flow up to its singular time: restrictions, record times, the entropy drop

* `restrict`: the flow on `[0, T]`, `T < ω`, as an `IntervalFlowE` (the field `hF12` of
  `IntervalFlow` is derived from (F1) and (F2) by the product rule; `harc` is `OmegaFlow.harc`,
  proved in `ArcFlow.lean`);
* `exists_max`: on `[0, T]` the curvature attains its maximum (compactness and periodicity),
  so every `T < ω` has a record time `t ≤ T` whose record is at least `max κ` on `[0, T]`;
* `exists_records`: record times `t_j ∈ (ω/2, ω)` with `m_j = M̄_{t_j} → ∞`;
* `entropy_drop`: `lem:closing` along any such sequence, with every hypothesis of the record
  slice proved from the flow (`K₀ = K(0)`, `L₀ = L(0)`, `E₀ = E(0)`, `B = L(0)/√(ω/2)`).
The top-level theorem `OmegaFlow.false` is in `FlowBudget.lean`.
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

namespace OmegaFlow

variable (Φ : OmegaFlow)

/-- The flow on `[0, T]`, `T < ω`. -/
noncomputable def restrict (T : ℝ) (hT0 : 0 ≤ T) (hT : T < Φ.ω) : IntervalFlowE :=
  have hI : Icc 0 T ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right hT
  have hO : Ioo 0 T ⊆ Ioo 0 Φ.ω := Ioo_subset_Ioo_right hT.le
  have hP : univ ×ˢ Icc 0 T ⊆ univ ×ˢ Ico 0 Φ.ω := prod_mono subset_rfl hI
  { T := T, hT := hT0, S := Φ.S, St := Φ.St, ν := Φ.ν, κ := Φ.κ, κs := Φ.κs, κss := Φ.κss,
    τ := Φ.τ, L := Φ.L, τs := Φ.τs, τss := Φ.τss,
    hcS := Φ.hcS.mono hP, hcSt := Φ.hcSt.mono hP, hcν := Φ.hcν.mono hP,
    hcκ := Φ.hcκ.mono hP, hcκs := Φ.hcκs.mono hP, hcκss := Φ.hcκss.mono hP,
    hcτ := Φ.hcτ.mono hP, hcτs := Φ.hcτs.mono hP, hcτss := Φ.hcτss.mono hP,
    hν := fun x r hr => Φ.hν x r (hI hr),
    hκ := fun x r hr => Φ.hκ x r (hI hr),
    hτ := fun x r hr => Φ.hτ x r (hI hr),
    hper := fun x r hr => Φ.hper x r (hI hr),
    hpκs := fun x r hr => Φ.hpκs x r (hI hr),
    hpτs := fun x r hr => Φ.hpτs x r (hI hr),
    hSper := fun x r hr => Φ.hSper x r (hI hr),
    hxS := fun x r hr => Φ.hxS x r (hI hr),
    htS := fun x r hr => Φ.htS x r (hO hr),
    hxκ := fun x r hr => Φ.hxκ x r (hI hr),
    hxκs := fun x r hr => Φ.hxκs x r (hI hr),
    hxτ := fun x r hr => Φ.hxτ x r (hI hr),
    hxτs := fun x r hr => Φ.hxτs x r (hI hr),
    hF1 := fun x r hr => Φ.hF1 x r (hO hr),
    hF2κ := fun x r hr => Φ.hF2κ x r (hO hr),
    hF2τ := fun x r hr => Φ.hF2τ x r (hO hr),
    hF12 := fun x r hr =>
      ((Φ.hF2κ x r (hO hr)).mul (Φ.hF1 x r (hO hr))).congr_deriv (by ring),
    hF3 := fun r hr t' ht' h x y => Φ.F3 (hI hr) (hI ht') h x y,
    hF4 := fun q x r hr => Φ.F4 q x (hI hr),
    harc := fun y t' Lm h1 h2 h3 h4 => Φ.harc y t' Lm h1 h2 (lt_of_le_of_lt h3 hT) h4 }

/-- Total curvature, entropy, Dirichlet term and weighted dissipation of the flow. -/
noncomputable def Kt (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, Φ.κ x r * Φ.ν x r

/-- Weak Fenchel: `K(r) ≥ 1`. -/
lemma Kt_ge_one {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : 1 ≤ Φ.Kt r := by
  have ec : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 Φ.ω) →
      Continuous (f · r) := fun hf =>
    hf.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hr⟩
  exact weak_fenchel (T := fun x => Φ.Tg x r) (T' := fun x => Φ.Tgs x r)
    (fun x => Φ.hTg x r hr) (fun x => Φ.hTgx x r hr) (fun x => Φ.hTgs x r hr) (Φ.hcTgs r hr)
    (fun x => Φ.hν x r hr) (ec Φ.hcν) (ec Φ.hcκ) (Φ.hclosed r hr)

noncomputable def E (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Φ.κ x r * log (Φ.τ x r / Φ.κ x r ^ 2) * Φ.ν x r

noncomputable def Dir (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r

noncomputable def II (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
    Φ.κ x r * Φ.τ x r ^ 2 * max (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0 * Φ.ν x r

/-- `t` is a record time with record `m`: `κ ≤ √m` on `[0, t]`, with equality at some point at
time `t`. -/
def IsRecord (t m : ℝ) : Prop :=
  (∃ p, Φ.κ p t = √m) ∧ ∀ x, ∀ r ∈ Icc 0 t, Φ.κ x r ≤ √m

/-- The curvature attains its maximum over `ℝ × [0, T]`. -/
lemma exists_max {T : ℝ} (hT0 : 0 ≤ T) (hT : T < Φ.ω) :
    ∃ p t, t ∈ Icc 0 T ∧ ∀ x, ∀ r ∈ Icc 0 T, Φ.κ x r ≤ Φ.κ p t := by
  have hI : Icc 0 T ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right hT
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc 0 T).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT0⟩⟩
  have hc : ContinuousOn (Function.uncurry Φ.κ) (Icc 0 1 ×ˢ Icc 0 T) :=
    Φ.hcκ.mono (prod_mono (subset_univ _) hI)
  obtain ⟨⟨p, t⟩, hpt, hmax⟩ := hK.exists_isMaxOn hne hc
  refine ⟨p, t, hpt.2, fun x r hr => ?_⟩
  have hfx : Φ.κ x r = Φ.κ (Int.fract x) r := by
    have := (Φ.hper (Int.fract x) r (hI hr) ⌊x⌋).1
    rw [Int.fract_add_floor] at this
    exact this
  rw [hfx]
  exact isMaxOn_iff.mp hmax (Int.fract x, r)
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hr⟩

/-- Record times `t_j ∈ (ω/2, ω)` with records `m_j ≥ j + 1 + 1/(4ω)`, so `m_j → ∞`. -/
theorem exists_records : ∃ (t m p : ℕ → ℝ), (∀ j, t j ∈ Ioo (Φ.ω / 2) Φ.ω) ∧
    (∀ j, Φ.κ (p j) (t j) = √(m j)) ∧ (∀ j, ∀ x, ∀ r ∈ Icc 0 (t j), Φ.κ x r ≤ √(m j)) ∧
    (∀ j : ℕ, (j : ℝ) + 1 + 1 / (4 * Φ.ω) ≤ m j) := by
  have hω := Φ.hω
  obtain ⟨p₀, t₀, -, hC₀⟩ := Φ.exists_max (T := Φ.ω / 2) (by positivity) (by linarith)
  set C₀ := Φ.κ p₀ t₀
  set c : ℕ → ℝ := fun j => (j : ℝ) + 1 + 1 / (4 * Φ.ω) + |C₀|
  have hc1 : ∀ j, 1 ≤ c j := fun j => by
    simp only [c]; have := abs_nonneg C₀; have : (0 : ℝ) ≤ j := j.cast_nonneg
    have : 0 < 1 / (4 * Φ.ω) := by positivity
    linarith
  have key : ∀ j : ℕ, ∃ t p, t ∈ Ioo (Φ.ω / 2) Φ.ω ∧ c j ≤ Φ.κ p t ∧
      ∀ x, ∀ r ∈ Icc 0 t, Φ.κ x r ≤ Φ.κ p t := by
    intro j
    obtain ⟨x, r, hr, hxr⟩ := Φ.hsing (c j)
    obtain ⟨p, t, ht, hmax⟩ := Φ.exists_max hr.1 hr.2
    have hcp : c j ≤ Φ.κ p t := hxr.trans (hmax x r ⟨hr.1, le_rfl⟩)
    refine ⟨t, p, ⟨?_, lt_of_le_of_lt ht.2 hr.2⟩, hcp,
      fun x' r' hr' => hmax x' r' ⟨hr'.1, hr'.2.trans ht.2⟩⟩
    by_contra h
    push Not at h
    have h1 := hC₀ p t ⟨ht.1, h⟩
    have : C₀ < c j := by
      simp only [c]
      have := le_abs_self C₀
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      have : 0 < 1 / (4 * Φ.ω) := by positivity
      linarith
    linarith
  choose t p ht hc hmax using key
  have hκp : ∀ j, 0 < Φ.κ (p j) (t j) := fun j =>
    Φ.hκ _ _ ⟨by linarith [(ht j).1], (ht j).2⟩
  refine ⟨t, fun j => Φ.κ (p j) (t j) ^ 2, p, ht, fun j => (Real.sqrt_sq (hκp j).le).symm,
    fun j x r hr => by rw [Real.sqrt_sq (hκp j).le]; exact hmax j x r hr, fun j => ?_⟩
  have h1 := hc1 j
  have h2 := hc j
  have : c j ≤ Φ.κ (p j) (t j) ^ 2 := by nlinarith
  have := abs_nonneg C₀
  have e : c j = (j : ℝ) + 1 + 1 / (4 * Φ.ω) + |C₀| := rfl
  linarith

/-- `lem:closing` for the flow, along any sequence of record times `t_j ∈ (τ₀, ω)` with records
`m_j → ∞`, `m_j ≥ 1` and `m_j ≥ 1/(8τ₀)`. Every hypothesis of the record slice is proved from the
flow, with `K₀ = K(0)`, `L₀ = L(0)`, `E₀ = E(0)` and `B = L(0)/√τ₀`. -/
theorem entropy_drop {t m p : ℕ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (ht : ∀ j, t j ∈ Ioo τ₀ Φ.ω) (hp : ∀ j, Φ.κ (p j) (t j) = √(m j))
    (hmax : ∀ j, ∀ x, ∀ r ∈ Icc 0 (t j), Φ.κ x r ≤ √(m j))
    (hm1 : ∀ j, 1 ≤ m j) (hmτ : ∀ j, 1 / (8 * τ₀) ≤ m j) (hm : Tendsto m atTop atTop) :
    ∃ C, ∀ᶠ j in atTop, Real.log (m j) / 336 - C ≤ Φ.II (t j) - Φ.Dir (t j) := by
  have hω := Φ.hω
  have h0 : (0 : ℝ) ∈ Ico 0 Φ.ω := ⟨le_rfl, hω⟩
  have hK0 : 0 < Φ.Kt 0 := by
    linarith [Φ.Kt_ge_one h0]
  have hL0 : 0 < Φ.L 0 := by
    have h := Φ.hSper 0 0 h0 1
    have hmono : Φ.S 0 0 < Φ.S (0 + ((1 : ℤ) : ℝ)) 0 :=
      (Φ.restrict 0 le_rfl hω).toIntervalFlow.S_strictMono ⟨le_rfl, le_rfl⟩ (by norm_num)
    rw [h] at hmono
    push_cast at hmono
    linarith
  have hCx : 0 ≤ 68 * (C₁ (Φ.Kt 0) + C₂ (Φ.Kt 0)) := by unfold C₁ C₂; positivity
  have hB : 0 ≤ Φ.L 0 / √τ₀ := by positivity
  refine ⟨_, closing_of_slices (K₀ := Φ.Kt 0) (Bt := Φ.L 0 / √τ₀) (L₀ := Φ.L 0) (E₀ := Φ.E 0)
    (II := fun j => Φ.II (t j)) (D := fun j => Φ.Dir (t j)) hK0 hCx hB hω hm (fun j _ => ?_)⟩
  have ht0 : 0 < t j := hτ₀.trans (ht j).1
  set G := Φ.restrict (t j) ht0.le (ht j).2
  have htm : 1 / (8 * m j) ≤ t j := by
    have hm0 : 0 < m j := by linarith [hm1 j]
    have h1 := hmτ j
    rw [div_le_iff₀ (by positivity)] at h1
    have : 1 / (8 * m j) ≤ τ₀ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(ht j).1]
  have hL : G.L (t j) ≤ Φ.L 0 := G.L_antitone le_rfl ht0.le le_rfl
  have hBj : Φ.L 0 / √(t j) ≤ Φ.L 0 / √τ₀ :=
    div_le_div_of_nonneg_left hL0.le (Real.sqrt_pos.2 hτ₀) (Real.sqrt_le_sqrt (ht j).1.le)
  have hKlow : 1 / 42 ≤ G.Kt (t j) := by
    have := Φ.Kt_ge_one ⟨ht0.le, (ht j).2⟩
    change 1 / 42 ≤ Φ.Kt (t j)
    linarith
  exact G.recordSlice' (p := p j) ht0 le_rfl (ht j).2.le (hm1 j) htm (hp j) (hmax j) hL hBj hKlow

end OmegaFlow

end Untwisting

