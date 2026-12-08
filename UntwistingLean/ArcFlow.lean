import Mathlib
import UntwistingLean.OmegaFlowBase

/-!
# `prop:arc` for the flow

`OmegaFlow.harc`: if `κ ≤ Λ` on the arc `|S - S(p)| < Λ⁻¹` throughout `[t₁ - Λ⁻²/8, t₁]`, then
`|κ_s| ≤ 42 Λ²` and `κ τ ≤ 42 Λ²` at `(p, t₁)`. Proof: rescale parabolically to `Λ = 1` and
apply `interior_estimate_arc` to `ρ = κ²`, `P = |∇k|² = κ_s² + κ²τ²`,
`Q = |∇²k|² = (κ_ss - κτ²)² + (2τκ_s + κτ_s)²`.

* `F7_rho`, `F7_P`: the evolution identities (F7), `Hρ = -2P + 2ρ²` and
  `HP = -2Q + 8κ²κ_s² + 6κ⁴τ² ≤ -2Q + 8ρP`, from (F2), the torsion equation and the evolution of
  `κ_s` (checked symbolically as well);
* `cs_rho`, `cs_P`: `|ρ_s| ≤ 2√(ρP)` and `|P_s| ≤ 2√(PQ)` (Cauchy–Schwarz in the normal plane);
* the arc condition gives `ρ ≤ 1`, and with `St_sub_eq` the tangential drift `|Δ| ≤ |S|`;
* the arc lies inside `[p - n, p + n]` for `n` beyond `1/(Λ min L)` (periodicity).
No length condition `L > 2Λ⁻¹` is needed: in the material coordinate the arc may wrap around.
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

/-- (F7) for `ρ = κ²`. -/
lemma F7_rho (κ κs κss τ : ℝ) :
    2 * κ * (κss + κ ^ 3 - κ * τ ^ 2) - (2 * κs ^ 2 + 2 * κ * κss)
      = -2 * (κs ^ 2 + κ ^ 2 * τ ^ 2) + 2 * (κ ^ 2) ^ 2 := by ring

/-- (F7) for `P = κ_s² + κ²τ²`, as an inequality. -/
lemma F7_P (κ κs κss κsss τ τs τss : ℝ) (hκ : 0 < κ) :
    (2 * κs * (κsss + 4 * κ ^ 2 * κs - κs * τ ^ 2 - 2 * κ * τ * τs)
      + 2 * κ * (κss + κ ^ 3 - κ * τ ^ 2) * τ ^ 2
      + 2 * κ ^ 2 * τ * (τss + 2 * (κs / κ) * τs
        + (2 * κ ^ 2 + 2 * (κss / κ - (κs / κ) ^ 2)) * τ))
    - (2 * κss ^ 2 + 2 * κs * κsss + 2 * κs ^ 2 * τ ^ 2 + 2 * κ * κss * τ ^ 2
      + 8 * κ * κs * τ * τs + 2 * κ ^ 2 * τs ^ 2 + 2 * κ ^ 2 * τ * τss)
    ≤ -2 * ((κss - κ * τ ^ 2) ^ 2 + (2 * τ * κs + κ * τs) ^ 2)
      + 8 * κ ^ 2 * (κs ^ 2 + κ ^ 2 * τ ^ 2) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have e : (2 * κs * (κsss + 4 * κ ^ 2 * κs - κs * τ ^ 2 - 2 * κ * τ * τs)
      + 2 * κ * (κss + κ ^ 3 - κ * τ ^ 2) * τ ^ 2
      + 2 * κ ^ 2 * τ * (τss + 2 * (κs / κ) * τs
        + (2 * κ ^ 2 + 2 * (κss / κ - (κs / κ) ^ 2)) * τ))
    - (2 * κss ^ 2 + 2 * κs * κsss + 2 * κs ^ 2 * τ ^ 2 + 2 * κ * κss * τ ^ 2
      + 8 * κ * κs * τ * τs + 2 * κ ^ 2 * τs ^ 2 + 2 * κ ^ 2 * τ * τss)
    = -2 * ((κss - κ * τ ^ 2) ^ 2 + (2 * τ * κs + κ * τs) ^ 2)
      + 8 * κ ^ 2 * κs ^ 2 + 6 * κ ^ 4 * τ ^ 2 := by
    field_simp
    ring
  rw [e]
  nlinarith [sq_nonneg (κ ^ 2 * τ)]

/-- `|ρ_s| ≤ 2√(ρP)`. -/
lemma cs_rho (κ κs τ : ℝ) : |2 * κ * κs| ≤ 2 * √(κ ^ 2 * (κs ^ 2 + κ ^ 2 * τ ^ 2)) := by
  have : |κ * κs| ≤ √(κ ^ 2 * (κs ^ 2 + κ ^ 2 * τ ^ 2)) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (κ ^ 2 * τ), sq_nonneg κ])
  rw [mul_assoc, abs_mul, abs_two]
  linarith

/-- `|P_s| ≤ 2√(PQ)`. -/
lemma cs_P (κ κs κss τ τs : ℝ) :
    |2 * κs * κss + 2 * κ * κs * τ ^ 2 + 2 * κ ^ 2 * τ * τs|
      ≤ 2 * √((κs ^ 2 + κ ^ 2 * τ ^ 2)
        * ((κss - κ * τ ^ 2) ^ 2 + (2 * τ * κs + κ * τs) ^ 2)) := by
  have e : 2 * κs * κss + 2 * κ * κs * τ ^ 2 + 2 * κ ^ 2 * τ * τs
      = 2 * (κs * (κss - κ * τ ^ 2) + (κ * τ) * (2 * τ * κs + κ * τs)) := by ring
  rw [e, abs_mul, abs_two]
  have : |κs * (κss - κ * τ ^ 2) + (κ * τ) * (2 * τ * κs + κ * τs)|
      ≤ √((κs ^ 2 + κ ^ 2 * τ ^ 2) * ((κss - κ * τ ^ 2) ^ 2 + (2 * τ * κs + κ * τs) ^ 2)) := by
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (κs * (2 * τ * κs + κ * τs) - (κ * τ) * (κss - κ * τ ^ 2))]
  linarith

namespace OmegaFlow

variable (Φ : OmegaFlow)

set_option maxHeartbeats 4000000 in
/-- `prop:arc`. -/
theorem harc (y t' Lm : ℝ) (hL : 0 < Lm) (h1 : 1 / 8 * Lm⁻¹ ^ 2 ≤ t') (h2 : t' < Φ.ω)
    (h3 : ∀ r ∈ Icc (t' - 1 / 8 * Lm⁻¹ ^ 2) t', ∀ x, |Φ.S x r - Φ.S y r| < Lm⁻¹ → Φ.κ x r ≤ Lm) :
    |Φ.κs y t'| ≤ 42 * Lm ^ 2 ∧ Φ.κ y t' * Φ.τ y t' ≤ 42 * Lm ^ 2 := by
  set Λ := Lm
  set ℓ2 : ℝ := Λ⁻¹ ^ 2
  have hℓ2 : 0 < ℓ2 := by positivity
  have hℓΛ : ℓ2 * Λ ^ 2 = 1 := by simp only [ℓ2]; field_simp
  set r₀ := t' - 1 / 8 * ℓ2
  have hr₀ : 0 ≤ r₀ := by simp only [r₀]; linarith
  set tm : ℝ → ℝ := fun σ => r₀ + σ * ℓ2
  have htm : ∀ σ, HasDerivAt tm ℓ2 σ := fun σ =>
    (((hasDerivAt_id' σ).mul_const ℓ2).const_add r₀).congr_deriv (by ring)
  have htmc : Continuous tm := continuous_const.add (continuous_id.mul continuous_const)
  have htm8 : tm (1 / 8) = t' := by simp only [tm, r₀]; ring
  have hW : ∀ σ ∈ Icc (0 : ℝ) (1 / 8), tm σ ∈ Icc r₀ t' := fun σ hσ =>
    ⟨by simp only [tm]; nlinarith [hσ.1], by rw [← htm8]; simp only [tm]; nlinarith [hσ.2]⟩
  have hWO : ∀ σ ∈ Icc (0 : ℝ) (1 / 8), tm σ ∈ Ico 0 Φ.ω := fun σ hσ =>
    ⟨hr₀.trans (hW σ hσ).1, lt_of_le_of_lt (hW σ hσ).2 h2⟩
  have hWI : ∀ σ ∈ Ioc (0 : ℝ) (1 / 8), tm σ ∈ Ioo 0 Φ.ω := fun σ hσ =>
    ⟨lt_of_le_of_lt hr₀ (by simp only [tm]; nlinarith [hσ.1]),
      lt_of_le_of_lt (hW σ (Ioc_subset_Icc_self hσ)).2 h2⟩
  have hWIco : ∀ σ ∈ Ioc (0 : ℝ) (1 / 8), tm σ ∈ Ico 0 Φ.ω := fun σ hσ =>
    Ioo_subset_Ico_self (hWI σ hσ)
  -- composition with the time map
  have hcomp : ∀ {f : ℝ → ℝ} {f' σ : ℝ}, HasDerivAt f f' (tm σ) →
      HasDerivWithinAt (fun σ => f (tm σ)) (f' * ℓ2) (Iic σ) σ := fun {f f' σ} hf =>
    (hf.comp σ (htm σ)).hasDerivWithinAt
  have hcc : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 Φ.ω) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1 (tm q.2)) (univ ×ˢ Icc 0 (1 / 8)) := fun {f} hf =>
    hf.comp (continuous_fst.prodMk (htmc.comp continuous_snd)).continuousOn
      fun q hq => ⟨mem_univ _, hWO q.2 hq.2⟩
  -- abbreviations at `(x, tm σ)`
  set κ : ℝ → ℝ → ℝ := fun x σ => Φ.κ x (tm σ)
  set κs : ℝ → ℝ → ℝ := fun x σ => Φ.κs x (tm σ)
  set κss : ℝ → ℝ → ℝ := fun x σ => Φ.κss x (tm σ)
  set κsss : ℝ → ℝ → ℝ := fun x σ => Φ.κsss x (tm σ)
  set τ : ℝ → ℝ → ℝ := fun x σ => Φ.τ x (tm σ)
  set τs : ℝ → ℝ → ℝ := fun x σ => Φ.τs x (tm σ)
  set τss : ℝ → ℝ → ℝ := fun x σ => Φ.τss x (tm σ)
  set ν : ℝ → ℝ → ℝ := fun x σ => Φ.ν x (tm σ)
  -- the rescaled quantities
  set ρn : ℝ → ℝ → ℝ := fun x σ => κ x σ ^ 2 / Λ ^ 2
  set ρsn : ℝ → ℝ → ℝ := fun x σ => 2 * κ x σ * κs x σ / Λ ^ 3
  set ρssn : ℝ → ℝ → ℝ := fun x σ => (2 * κs x σ ^ 2 + 2 * κ x σ * κss x σ) / Λ ^ 4
  set ρtn : ℝ → ℝ → ℝ := fun x σ =>
    2 * κ x σ * (κss x σ + κ x σ ^ 3 - κ x σ * τ x σ ^ 2) / Λ ^ 4
  set Pn : ℝ → ℝ → ℝ := fun x σ => (κs x σ ^ 2 + κ x σ ^ 2 * τ x σ ^ 2) / Λ ^ 4
  set Psn : ℝ → ℝ → ℝ := fun x σ => (2 * κs x σ * κss x σ + 2 * κ x σ * κs x σ * τ x σ ^ 2
    + 2 * κ x σ ^ 2 * τ x σ * τs x σ) / Λ ^ 5
  set Pssn : ℝ → ℝ → ℝ := fun x σ => (2 * κss x σ ^ 2 + 2 * κs x σ * κsss x σ
    + 2 * κs x σ ^ 2 * τ x σ ^ 2 + 2 * κ x σ * κss x σ * τ x σ ^ 2
    + 8 * κ x σ * κs x σ * τ x σ * τs x σ + 2 * κ x σ ^ 2 * τs x σ ^ 2
    + 2 * κ x σ ^ 2 * τ x σ * τss x σ) / Λ ^ 6
  set Ptn : ℝ → ℝ → ℝ := fun x σ =>
    (2 * κs x σ * (κsss x σ + 4 * κ x σ ^ 2 * κs x σ - κs x σ * τ x σ ^ 2
        - 2 * κ x σ * τ x σ * τs x σ)
      + 2 * κ x σ * (κss x σ + κ x σ ^ 3 - κ x σ * τ x σ ^ 2) * τ x σ ^ 2
      + 2 * κ x σ ^ 2 * τ x σ * (τss x σ + 2 * (κs x σ / κ x σ) * τs x σ
        + (2 * κ x σ ^ 2 + 2 * (κss x σ / κ x σ - (κs x σ / κ x σ) ^ 2)) * τ x σ)) / Λ ^ 6
  set Qn : ℝ → ℝ → ℝ := fun x σ => ((κss x σ - κ x σ * τ x σ ^ 2) ^ 2
    + (2 * τ x σ * κs x σ + κ x σ * τs x σ) ^ 2) / Λ ^ 6
  set Sn : ℝ → ℝ → ℝ := fun x σ => Λ * (Φ.S x (tm σ) - Φ.S y (tm σ))
  set Δn : ℝ → ℝ → ℝ := fun x σ => -(Φ.St x (tm σ) - Φ.St y (tm σ)) / Λ
  set νn : ℝ → ℝ → ℝ := fun x σ => Λ * ν x σ
  have hΛ0 : Λ ≠ 0 := hL.ne'
  have hℓ : ℓ2 = 1 / Λ ^ 2 := by simp only [ℓ2]; field_simp
  have hκpos : ∀ x, ∀ σ ∈ Icc (0 : ℝ) (1 / 8), 0 < κ x σ := fun x σ hσ => Φ.hκ x _ (hWO σ hσ)
  have hνpos : ∀ x, ∀ σ ∈ Icc (0 : ℝ) (1 / 8), 0 < ν x σ := fun x σ hσ => Φ.hν x _ (hWO σ hσ)
  -- the arc condition at the rescaled times
  have harcκ : ∀ x, ∀ σ ∈ Icc (0 : ℝ) (1 / 8), Sn x σ ^ 2 < 1 → κ x σ ≤ Λ := by
    intro x σ hσ hS
    apply h3 (tm σ) (hW σ hσ) x
    have h1 : |Sn x σ| < 1 := by
      rw [← abs_one, ← sq_lt_sq]; simpa using hS
    simp only [Sn, abs_mul, abs_of_pos hL] at h1
    rw [← one_div, lt_div_iff₀ hL]
    linarith
  -- monotonicity of `S` in `x`
  have hSmono : ∀ r ∈ Ico 0 Φ.ω, ∀ a b, a ≤ b → Φ.S a r ≤ Φ.S b r := fun r hr a b hab => by
    have := Φ.S_sub_eq (x := b) (q := a) hr
    have h0 : 0 ≤ ∫ z in a..b, Φ.ν z r :=
      intervalIntegral.integral_nonneg hab fun z _ => (Φ.hν z r hr).le
    linarith
  -- the length of one period is bounded below on the window
  set g : ℝ → ℝ := fun r => Φ.S (y + 1) r - Φ.S y r
  have hgpos : ∀ r ∈ Ico 0 Φ.ω, 0 < g r := fun r hr => by
    have hcν : Continuous fun z => Φ.ν z r :=
      Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun z => ⟨mem_univ _, hr⟩
    have := Φ.S_sub_eq (x := y + 1) (q := y) hr
    simp only [g]; rw [this]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hcν.intervalIntegrable _ _)
      (fun z _ => Φ.hν z r hr) (by linarith)
  have hgc : ContinuousOn g (Icc r₀ t') := by
    have hsub : Icc r₀ t' ⊆ Ico 0 Φ.ω := fun r hr => ⟨hr₀.trans hr.1, lt_of_le_of_lt hr.2 h2⟩
    have h1 : ContinuousOn (fun r => Φ.S (y + 1) r) (Ico 0 Φ.ω) :=
      Φ.hcS.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨mem_univ _, hr⟩
    have h2' : ContinuousOn (fun r => Φ.S y r) (Ico 0 Φ.ω) :=
      Φ.hcS.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨mem_univ _, hr⟩
    exact (h1.sub h2').mono hsub
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨t', ⟨by simp only [r₀]; linarith, le_rfl⟩⟩ hgc
  set Lmin := g tmin
  have hLmin : 0 < Lmin := hgpos tmin ⟨hr₀.trans htmin.1, lt_of_le_of_lt htmin.2 h2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (Λ * Lmin))
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnL : 1 < Λ * n * Lmin := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  have hper : ∀ σ ∈ Icc (0 : ℝ) (1 / 8), ∀ m : ℤ,
      Φ.S (y + m) (tm σ) - Φ.S y (tm σ) = m * g (tm σ) := fun σ hσ m => by
    have h1 := Φ.hSper y (tm σ) (hWO σ hσ) m
    have h2' := Φ.hSper y (tm σ) (hWO σ hσ) 1
    simp only [g]; push_cast at h2'; rw [h1, h2']; ring
  have hgL : ∀ σ ∈ Icc (0 : ℝ) (1 / 8), Lmin ≤ g (tm σ) := fun σ hσ =>
    isMinOn_iff.1 hmin _ (hW σ hσ)
  -- apply the interior estimate
  have hest := interior_estimate_arc (ρ := ρn) (ρs := ρsn) (ρss := ρssn) (ρt := ρtn) (P := Pn)
    (Ps := Psn) (Pss := Pssn) (Pt := Ptn) (Q := Qn) (S := Sn) (Δ := Δn) (ν := νn)
    (c := y + ((-(n : ℤ) : ℤ) : ℝ)) (d := y + ((n : ℤ) : ℝ)) (r₀ := 0) (t₁ := 1 / 8) (p := y)
    (by push_cast; linarith) (by norm_num)
    (fun x σ hσ => mul_pos hL (hνpos x σ (Ioc_subset_Icc_self hσ)))
    (((hcc Φ.hcκ).pow 2).div_const _)
    ((((hcc Φ.hcκs).pow 2).add (((hcc Φ.hcκ).pow 2).mul ((hcc Φ.hcτ).pow 2))).div_const _)
    (continuousOn_const.mul ((hcc Φ.hcS).sub (Φ.hcS.comp
      ((continuous_const.prodMk (htmc.comp continuous_snd)).continuousOn)
      fun q hq => ⟨mem_univ _, hWO q.2 hq.2⟩)))
    (fun x σ hσ => by
      have h := ((Φ.hxκ x (tm σ) (hWIco σ hσ)).pow 2).div_const (Λ ^ 2)
      refine h.congr_deriv ?_
      simp only [νn, ρsn, ν, κ, κs, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; field_simp; try ring)
    (fun x σ hσ => by
      have h := (((Φ.hxκ x (tm σ) (hWIco σ hσ)).const_mul 2).mul
        (Φ.hxκs x (tm σ) (hWIco σ hσ))).div_const (Λ ^ 3)
      refine h.congr_deriv ?_
      simp only [νn, ρssn, ν, κ, κs, κss, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; field_simp; try ring)
    (fun x σ hσ => by
      have hr := hWIco σ hσ
      have h := (((Φ.hxκs x (tm σ) hr).pow 2).add (((Φ.hxκ x (tm σ) hr).pow 2).mul
        ((Φ.hxτ x (tm σ) hr).pow 2))).div_const (Λ ^ 4)
      refine h.congr_deriv ?_
      simp only [νn, Psn, ν, κ, κs, κss, τ, τs, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; field_simp; try ring)
    (fun x σ hσ => by
      have hr := hWIco σ hσ
      have hA := ((Φ.hxκs x (tm σ) hr).const_mul 2).mul (Φ.hxκss x (tm σ) hr)
      have hB := (((Φ.hxκ x (tm σ) hr).const_mul 2).mul (Φ.hxκs x (tm σ) hr)).mul
        ((Φ.hxτ x (tm σ) hr).pow 2)
      have hC := ((((Φ.hxκ x (tm σ) hr).pow 2).const_mul 2).mul (Φ.hxτ x (tm σ) hr)).mul
        (Φ.hxτs x (tm σ) hr)
      have h := ((hA.add hB).add hC).div_const (Λ ^ 5)
      refine h.congr_deriv ?_
      simp only [νn, Pssn, ν, κ, κs, κss, κsss, τ, τs, τss, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; field_simp; try ring)
    (fun x σ hσ => by
      have h := ((Φ.hxS x (tm σ) (hWIco σ hσ)).sub_const (Φ.S y (tm σ))).const_mul Λ
      refine h.congr_deriv ?_
      simp only [νn, ν])
    (fun x σ hσ => by
      have h := hcomp (((Φ.hF2κ x (tm σ) (hWI σ hσ)).pow 2).div_const (Λ ^ 2))
      refine h.congr_deriv ?_
      simp only [ρtn, κ, κss, τ, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; rw [hℓ]; field_simp; try ring)
    (fun x σ hσ => by
      have hI := hWI σ hσ
      have hk0 : Φ.κ x (tm σ) ≠ 0 := (Φ.hκ x _ (Ioo_subset_Ico_self hI)).ne'
      have h := hcomp ((((Φ.hκst x (tm σ) hI).pow 2).add (((Φ.hF2κ x (tm σ) hI).pow 2).mul
        ((Φ.hF2τ x (tm σ) hI).pow 2))).div_const (Λ ^ 4))
      refine h.congr_deriv ?_
      simp only [Ptn, κ, κs, κss, κsss, τ, τs, τss, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; rw [hℓ]; field_simp; try ring)
    (fun x σ hσ => by
      have hI := hWI σ hσ
      have h := hcomp ((((Φ.htS x (tm σ) hI).sub (Φ.htS y (tm σ) hI))).const_mul Λ)
      refine h.congr_deriv ?_
      simp only [Δn]; rw [hℓ]; field_simp; try ring)
    (fun x σ hσ => by simp only [ρn]; positivity)
    (fun x σ hσ => by simp only [Pn]; positivity)
    (fun x σ hσ => by simp only [Qn]; positivity)
    (fun x σ hσ hS => by
      have h1 := harcκ x σ hσ hS
      have h0 := hκpos x σ hσ
      simp only [ρn]
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ h0.le h1 2)
    (fun x σ hσ => by
      simp only [ρtn, ρssn, Pn, ρn]; field_simp; try ring)
    (fun x σ hσ => by
      have h := F7_P (κ x σ) (κs x σ) (κss x σ) (κsss x σ) (τ x σ) (τs x σ) (τss x σ)
        (hκpos x σ (Ioc_subset_Icc_self hσ))
      have hΛ6 : (0 : ℝ) < Λ ^ 6 := by positivity
      have e1 : Ptn x σ - Pssn x σ = ((2 * κs x σ * (κsss x σ + 4 * κ x σ ^ 2 * κs x σ
          - κs x σ * τ x σ ^ 2 - 2 * κ x σ * τ x σ * τs x σ)
          + 2 * κ x σ * (κss x σ + κ x σ ^ 3 - κ x σ * τ x σ ^ 2) * τ x σ ^ 2
          + 2 * κ x σ ^ 2 * τ x σ * (τss x σ + 2 * (κs x σ / κ x σ) * τs x σ
            + (2 * κ x σ ^ 2 + 2 * (κss x σ / κ x σ - (κs x σ / κ x σ) ^ 2)) * τ x σ))
          - (2 * κss x σ ^ 2 + 2 * κs x σ * κsss x σ + 2 * κs x σ ^ 2 * τ x σ ^ 2
            + 2 * κ x σ * κss x σ * τ x σ ^ 2 + 8 * κ x σ * κs x σ * τ x σ * τs x σ
            + 2 * κ x σ ^ 2 * τs x σ ^ 2 + 2 * κ x σ ^ 2 * τ x σ * τss x σ)) / Λ ^ 6 := by
        simp only [Ptn, Pssn]; ring
      have e2 : -2 * Qn x σ + 8 * ρn x σ * Pn x σ = (-2 * ((κss x σ - κ x σ * τ x σ ^ 2) ^ 2
          + (2 * τ x σ * κs x σ + κ x σ * τs x σ) ^ 2)
          + 8 * κ x σ ^ 2 * (κs x σ ^ 2 + κ x σ ^ 2 * τ x σ ^ 2)) / Λ ^ 6 := by
        simp only [Qn, ρn, Pn]; field_simp; try ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h hΛ6.le)
    (fun x σ hσ => by
      have h := cs_rho (κ x σ) (κs x σ) (τ x σ)
      have e : ρn x σ * Pn x σ
          = (κ x σ ^ 2 * (κs x σ ^ 2 + κ x σ ^ 2 * τ x σ ^ 2)) / (Λ ^ 3) ^ 2 := by
        simp only [ρn, Pn]; field_simp; try ring
      rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
      simp only [ρsn]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Λ ^ 3), mul_div_assoc']
      exact div_le_div_of_nonneg_right h (by positivity))
    (fun x σ hσ => by
      have h := cs_P (κ x σ) (κs x σ) (κss x σ) (τ x σ) (τs x σ)
      have e : Pn x σ * Qn x σ = ((κs x σ ^ 2 + κ x σ ^ 2 * τ x σ ^ 2)
          * ((κss x σ - κ x σ * τ x σ ^ 2) ^ 2 + (2 * τ x σ * κs x σ + κ x σ * τs x σ) ^ 2))
          / (Λ ^ 5) ^ 2 := by
        simp only [Pn, Qn]; field_simp; try ring
      rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
      simp only [Psn]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Λ ^ 5), mul_div_assoc']
      exact div_le_div_of_nonneg_right h (by positivity))
    (fun x σ hσ hS => by
      -- the tangential drift
      have hI := hWI σ hσ
      have hr := Ioo_subset_Ico_self hI
      have hσ' := Ioc_subset_Icc_self hσ
      have hsx := Φ.S_sub_eq (x := x) (q := y) hr
      have hst := Φ.St_sub_eq (x := x) (q := y) hI
      have hcν : Continuous fun z => Φ.ν z (tm σ) :=
        Φ.hcν.comp_continuous (continuous_id.prodMk continuous_const) fun z => ⟨mem_univ _, hr⟩
      have hcκ : Continuous fun z => Φ.κ z (tm σ) :=
        Φ.hcκ.comp_continuous (continuous_id.prodMk continuous_const) fun z => ⟨mem_univ _, hr⟩
      -- on the segment between `y` and `x`, `κ ≤ Λ`
      have hseg : ∀ z ∈ uIcc y x, Φ.κ z (tm σ) ≤ Λ := by
        intro z hz
        apply harcκ z σ hσ'
        have hx1 : Sn x σ ^ 2 < 1 := hS
        have : |Sn z σ| ≤ |Sn x σ| := by
          simp only [Sn, abs_mul, abs_of_pos hL]
          apply mul_le_mul_of_nonneg_left _ hL.le
          rcases le_total y x with hyx | hxy
          · rw [uIcc_of_le hyx] at hz
            rw [abs_of_nonneg (by linarith [hSmono _ hr y z hz.1]),
              abs_of_nonneg (by linarith [hSmono _ hr y x hyx])]
            linarith [hSmono _ hr z x hz.2]
          · rw [uIcc_of_ge hxy] at hz
            rw [abs_of_nonpos (by linarith [hSmono _ hr z y hz.2]),
              abs_of_nonpos (by linarith [hSmono _ hr x y hxy])]
            linarith [hSmono _ hr x z hz.1]
        have h2' : |Sn z σ| ^ 2 ≤ |Sn x σ| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs, sq_abs] at h2'
        linarith
      have hint : |∫ z in y..x, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ)|
          ≤ Λ ^ 2 * |∫ z in y..x, Φ.ν z (tm σ)| := by
        have hle : ∀ z ∈ uIcc y x, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ) ≤ Λ ^ 2 * Φ.ν z (tm σ) :=
          fun z hz => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Φ.hκ z _ hr).le (hseg z hz) 2) (Φ.hν z _ hr).le
        rcases le_total y x with hyx | hxy
        · have h0 : 0 ≤ ∫ z in y..x, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ) :=
            intervalIntegral.integral_nonneg hyx fun z _ =>
              mul_nonneg (sq_nonneg _) (Φ.hν z _ hr).le
          have h1 : ∫ z in y..x, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ)
              ≤ ∫ z in y..x, Λ ^ 2 * Φ.ν z (tm σ) :=
            intervalIntegral.integral_mono_on hyx (((hcκ.pow 2).mul hcν).intervalIntegrable _ _)
              ((continuous_const.mul hcν).intervalIntegrable _ _)
              fun z hz => hle z (by rw [uIcc_of_le hyx]; exact hz)
          have h2' : 0 ≤ ∫ z in y..x, Φ.ν z (tm σ) :=
            intervalIntegral.integral_nonneg hyx fun z _ => (Φ.hν z _ hr).le
          rw [intervalIntegral.integral_const_mul] at h1
          rw [abs_of_nonneg h0, abs_of_nonneg h2']; exact h1
        · have e1 : (∫ z in y..x, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ))
              = -∫ z in x..y, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ) := intervalIntegral.integral_symm x y
          have e2 : (∫ z in y..x, Φ.ν z (tm σ)) = -∫ z in x..y, Φ.ν z (tm σ) :=
            intervalIntegral.integral_symm x y
          rw [e1, e2, abs_neg, abs_neg]
          have h0 : 0 ≤ ∫ z in x..y, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ) :=
            intervalIntegral.integral_nonneg hxy fun z _ =>
              mul_nonneg (sq_nonneg _) (Φ.hν z _ hr).le
          have h1 : ∫ z in x..y, Φ.κ z (tm σ) ^ 2 * Φ.ν z (tm σ)
              ≤ ∫ z in x..y, Λ ^ 2 * Φ.ν z (tm σ) :=
            intervalIntegral.integral_mono_on hxy (((hcκ.pow 2).mul hcν).intervalIntegrable _ _)
              ((continuous_const.mul hcν).intervalIntegrable _ _)
              fun z hz => hle z (by rw [uIcc_of_ge hxy]; exact hz)
          have h2' : 0 ≤ ∫ z in x..y, Φ.ν z (tm σ) :=
            intervalIntegral.integral_nonneg hxy fun z _ => (Φ.hν z _ hr).le
          rw [intervalIntegral.integral_const_mul] at h1
          rw [abs_of_nonneg h0, abs_of_nonneg h2']; exact h1
      simp only [Δn, Sn]
      rw [hst, hsx, neg_neg, abs_div, abs_of_pos hL, abs_mul, abs_of_pos hL, div_le_iff₀ hL]
      nlinarith [abs_nonneg (∫ z in y..x, Φ.ν z (tm σ))])
    (fun σ hσ => by
      simp only [Sn]
      rw [hper σ hσ, hper σ hσ]
      have h1 := hgL σ hσ
      push_cast
      constructor <;> nlinarith)
    ⟨by push_cast; linarith, by push_cast; linarith⟩
    (by simp only [Sn, sub_self, mul_zero])
  -- back to the flow
  have hPn : Pn y (1 / 8) = (Φ.κs y t' ^ 2 + Φ.κ y t' ^ 2 * Φ.τ y t' ^ 2) / Λ ^ 4 := by
    simp only [Pn, κs, κ, τ, htm8]
  rw [hPn] at hest
  have hP : √(Φ.κs y t' ^ 2 + Φ.κ y t' ^ 2 * Φ.τ y t' ^ 2) ≤ 42 * Λ ^ 2 := by
    rw [Real.sqrt_div' _ (by positivity), show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), div_le_iff₀ (by positivity)] at hest
    exact hest
  constructor
  · refine le_trans (Real.abs_le_sqrt ?_) hP
    nlinarith [sq_nonneg (Φ.κ y t' * Φ.τ y t')]
  · refine le_trans (le_abs_self _) (le_trans (Real.abs_le_sqrt ?_) hP)
    nlinarith [sq_nonneg (Φ.κs y t')]

end OmegaFlow

end Untwisting
