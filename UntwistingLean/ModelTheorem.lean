import Mathlib
import UntwistingLean.ModelWindow
import UntwistingLean.ModelFlanks
import UntwistingLean.CoreBound

/-!
# The model theorem, part (b) (`thm:model` (b))

In the linear model at time `0`, with twist density `ζ > 0` (twisted), even part
`ζ_e(s) = (ζ(s) + ζ(-s))/2`, curvature `κ ≥ |s|` and torsion `τ = ζ/κ²`: if there is no fast
opening, then the Dirichlet integral over `|s| ≤ e d^{1/4}` is at least `6 log(1/d) - 42`.

Two inputs are hypotheses here:
* the future-gap identity of `lem:futuregap`, `g(h') = d - ∫ W Φ_{h'}` with
  `W = (ζ_e - d)/s²`, at the two times `h' = d^{1/2}` and `e² d^{1/2}`;
* the core bound `τ(±d) ≥ 1/(4d)` of `lem:corebound` (iii).

"No fast opening" is used only as `g(d^{1/2}) ≤ 2d`, and "no inflection" only as
`g(e² d^{1/2}) ≥ 0`.

The chain is: `modelwindow` (with `δ = 0`, `E = 0`) gives `ρ ∈ [d^{1/4}, e d^{1/4}]` with
`ζ_e(ρ) < 20d`; twistedness gives `ζ(±ρ) < 2ζ_e(ρ) < 40d`, so `τ(±ρ) ≤ 40d/ρ²`; and
`model_flanks` gives the bound on the two flanks.
-/

open MeasureTheory intervalIntegral Set Real

namespace Untwisting

theorem model_theorem_b {d : ℝ} {g ζ κ τ τ' : ℝ → ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hζ : ∀ s, 0 < ζ s)
    (hκ : ∀ s, |s| ≤ κ s) (hκc : Continuous κ)
    (hτ : ∀ s, τ s = ζ s / κ s ^ 2) (hτc : Continuous τ) (hτpos : ∀ s, 0 < τ s)
    (hτd : ∀ s, HasDerivAt τ (τ' s) s) (hτ'c : Continuous τ')
    (hcoreR : 1 / (4 * d) ≤ τ d) (hcoreL : 1 / (4 * d) ≤ τ (-d))
    -- the future-gap identity (`lem:futuregap`) at `h = d^{1/2}` and `e² h`
    (hgap₁ : g (d ^ (1 / 2 : ℝ)) = d - ∫ s, ((ζ s + ζ (-s)) / 2 - d) / s ^ 2 * Phi (d ^ (1 / 2 : ℝ)) s)
    (hgap₂ : g (exp 2 * d ^ (1 / 2 : ℝ))
      = d - ∫ s, ((ζ s + ζ (-s)) / 2 - d) / s ^ 2 * Phi (exp 2 * d ^ (1 / 2 : ℝ)) s)
    (hint₁ : Integrable (fun s => ((ζ s + ζ (-s)) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * d ^ (1 / 2 : ℝ))) * s ^ 2)))
    (hint₂ : Integrable (fun s => ((ζ s + ζ (-s)) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * (exp 2 * d ^ (1 / 2 : ℝ)))) * s ^ 2)))
    -- no fast opening, and no inflection
    (hopen : g (d ^ (1 / 2 : ℝ)) ≤ 2 * d) (hclose : 0 ≤ g (exp 2 * d ^ (1 / 2 : ℝ))) :
    6 * log (1 / d) - 42 ≤
      ∫ x in (-(exp 1 * d ^ (1 / 4 : ℝ)))..(exp 1 * d ^ (1 / 4 : ℝ)), κ x * (τ' x / τ x) ^ 2 := by
  set h := d ^ (1 / 2 : ℝ)
  have hh : 0 < h := rpow_pos_of_pos hd _
  have hsqh : √h = d ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul hd.le]; norm_num
  set ζe : ℝ → ℝ := fun s => (ζ s + ζ (-s)) / 2
  set W : ℝ → ℝ := fun s => (ζe s - d) / s ^ 2
  -- apply `modelwindow` with `δ = 0` and `E = 0`
  obtain ⟨s₀, hs₁, hs₂, hW⟩ := modelwindow (W := W) (E := fun _ => 0) (δ := 0) hd hh le_rfl
    (by norm_num) hint₁ hint₂
    (by rw [← hgap₁]; linarith) (by rw [← hgap₂]; linarith)
    (fun _ => le_rfl) (by simpa using integrable_zero ℝ ℝ volume)
    (by simp)
    (fun s hs => by
      simp only [W, ζe, sub_zero, add_zero, one_mul]
      have : 0 < s ^ 2 := by positivity
      rw [div_le_div_iff_of_pos_right this]
      linarith [hζ s, hζ (-s)])
  rw [hsqh] at hs₁ hs₂
  set ρ := |s₀|
  have hρ0 : 0 < ρ := lt_of_lt_of_le (rpow_pos_of_pos hd _) hs₁
  have hs0 : s₀ ≠ 0 := abs_pos.mp hρ0
  -- `ζ_e(ρ) < 20d`, hence `ζ(±ρ) < 40d`
  have hζe : ζe s₀ < 20 * d := by
    have := hW
    simp only [W] at this
    rw [div_lt_div_iff_of_pos_right (by positivity)] at this
    linarith
  have hζe' : ζe ρ = ζe s₀ := by
    rcases abs_choice s₀ with h' | h'
    · rw [show ρ = s₀ from h']
    · rw [show ρ = -s₀ from h']; simp only [ζe, neg_neg]; ring
  have hζρ : ζ ρ < 40 * d ∧ ζ (-ρ) < 40 * d := by
    have := hζ ρ; have := hζ (-ρ)
    have : ζe ρ < 20 * d := hζe' ▸ hζe
    simp only [ζe] at this
    constructor <;> linarith
  -- `τ(±ρ) ≤ 40d/ρ²`
  have hτend : ∀ x, |x| = ρ → ζ x < 40 * d → τ x ≤ 40 * d / ρ ^ 2 := by
    intro x hx hζx
    rw [hτ x]
    have hκx : ρ ^ 2 ≤ κ x ^ 2 := by
      rw [← hx]; exact pow_le_pow_left₀ (abs_nonneg x) (hκ x) 2
    calc ζ x / κ x ^ 2 ≤ ζ x / ρ ^ 2 :=
          div_le_div_of_nonneg_left (hζ x).le (by positivity) hκx
      _ ≤ 40 * d / ρ ^ 2 := div_le_div_of_nonneg_right hζx.le (by positivity)
  have hτR := hτend ρ (abs_of_pos hρ0) hζρ.1
  have hτL := hτend (-ρ) (by rw [abs_neg, abs_of_pos hρ0]) hζρ.2
  -- the flanks
  have hflanks := model_flanks hd hd1 hs₁ hκc.continuousOn (fun x _ => hκ x) hτc.continuousOn
    (fun x _ => hτpos x) (fun x _ => hτd x) hτ'c.continuousOn hcoreR hcoreL hτR hτL
  -- the whole integral dominates the two flanks
  set E := exp 1 * d ^ (1 / 4 : ℝ)
  set F : ℝ → ℝ := fun x => κ x * (τ' x / τ x) ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    simp only [F]; exact mul_nonneg ((abs_nonneg x).trans (hκ x)) (sq_nonneg _)
  have hFc : Continuous F := hκc.mul ((hτ'c.div hτc (fun x => (hτpos x).ne')).pow 2)
  have hi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have hdρ : d ≤ ρ := by
    have : d < d ^ (1 / 4 : ℝ) := by
      have := rpow_lt_rpow_of_exponent_gt hd (by linarith : d < 1) (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using this
    linarith
  have hsplit : ∫ x in (-E)..E, F x = (∫ x in (-E)..(-ρ), F x) + (∫ x in (-ρ)..(-d), F x)
      + (∫ x in (-d)..d, F x) + (∫ x in d..ρ, F x) + ∫ x in ρ..E, F x := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _),
      integral_add_adjacent_intervals (hi _ _) (hi _ _),
      integral_add_adjacent_intervals (hi _ _) (hi _ _),
      integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hρE : ρ ≤ E := hs₂
  have n1 : 0 ≤ ∫ x in (-E)..(-ρ), F x := integral_nonneg (by linarith) (fun x _ => hF0 x)
  have n2 : 0 ≤ ∫ x in (-d)..d, F x := integral_nonneg (by linarith) (fun x _ => hF0 x)
  have n3 : 0 ≤ ∫ x in ρ..E, F x := integral_nonneg hρE (fun x _ => hF0 x)
  show 6 * log (1 / d) - 42 ≤ ∫ x in (-E)..E, F x
  rw [hsplit]
  linarith

/-- `thm:model` (b) in the linear model `ψ = s + iY`, with the core bound supplied by
`core_tau` from the normal form `Y(0) = -d`, `Y_s(0) = 0`, `|Y_ss| ≤ 1` on `|s| ≤ 1/2`. -/
theorem model_theorem_b' {d : ℝ} {g Y Y' Y'' τ τ' : ℝ → ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hY : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y (Y' x) x)
    (hY' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt Y' (Y'' x) x)
    (hY'' : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |Y'' x| ≤ 1)
    (hY0 : Y 0 = -d) (hY'0 : Y' 0 = 0) (hYc : Continuous Y)
    (hζ : ∀ s, 0 < s * Y' s - Y s)
    (hτ : ∀ s, τ s = (s * Y' s - Y s) / (√(s ^ 2 + Y s ^ 2)) ^ 2) (hτc : Continuous τ)
    (hτpos : ∀ s, 0 < τ s) (hτd : ∀ s, HasDerivAt τ (τ' s) s) (hτ'c : Continuous τ')
    (hgap₁ : g (d ^ (1 / 2 : ℝ)) = d - ∫ s, (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2 - d)
      / s ^ 2 * Phi (d ^ (1 / 2 : ℝ)) s)
    (hgap₂ : g (exp 2 * d ^ (1 / 2 : ℝ)) = d - ∫ s, (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2
      - d) / s ^ 2 * Phi (exp 2 * d ^ (1 / 2 : ℝ)) s)
    (hint₁ : Integrable (fun s => (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * d ^ (1 / 2 : ℝ))) * s ^ 2)))
    (hint₂ : Integrable (fun s => (((s * Y' s - Y s) + ((-s) * Y' (-s) - Y (-s))) / 2 - d) / s ^ 2 *
      exp (-(1 / (4 * (exp 2 * d ^ (1 / 2 : ℝ)))) * s ^ 2)))
    (hopen : g (d ^ (1 / 2 : ℝ)) ≤ 2 * d) (hclose : 0 ≤ g (exp 2 * d ^ (1 / 2 : ℝ))) :
    6 * log (1 / d) - 42 ≤ ∫ x in (-(exp 1 * d ^ (1 / 4 : ℝ)))..(exp 1 * d ^ (1 / 4 : ℝ)),
      √(x ^ 2 + Y x ^ 2) * (τ' x / τ x) ^ 2 := by
  have hκ2 : ∀ s, (√(s ^ 2 + Y s ^ 2)) ^ 2 = s ^ 2 + Y s ^ 2 :=
    fun s => Real.sq_sqrt (by positivity)
  have hcore : ∀ s, (s = d ∨ s = -d) → 1 / (4 * d) ≤ τ s := by
    intro s hs
    rw [hτ s, hκ2 s]
    exact core_tau hd hd1 hY hY' hY'' hY0 hY'0 s hs
  exact model_theorem_b (κ := fun s => √(s ^ 2 + Y s ^ 2)) hd hd1 hζ
    (fun s => by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y s)]))
    (by fun_prop) hτ hτc hτpos hτd hτ'c (hcore d (Or.inl rfl)) (hcore (-d) (Or.inr rfl))
    hgap₁ hgap₂ hint₁ hint₂ hopen hclose

end Untwisting
