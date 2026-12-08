import Mathlib
import UntwistingLean.ArcMax

/-!
# The interior estimate on arcs (`prop:arc`)

Normalised to `Λ = 1`, with `r₀ = t₁ - 1/8`. In a material coordinate `x ∈ [c, d]` with arclength
density `ν > 0`:
* `ρ = κ²`, `P = |∇k|²` and `Q = |∇²k|²`, with their arclength and time derivatives;
* the evolution inequalities (F7): `Hρ = -2P + 2ρ²` and `HP ≤ -2Q + 8ρP`;
* the Cauchy–Schwarz bounds `|ρ_s| ≤ 2√(ρP)` and `|P_s| ≤ 2√(PQ)`;
* all hypotheses only at times in the window `[r₀, t₁]` (derivatives on `(r₀, t₁]`);
* signed arclength `S` from `p` (`S_x = ν`), with (F4) `S_t = -Δ` and `|Δ| ≤ |S|` on the arc;
* `ρ ≤ 1` on the arc `|S| < 1` at times in `[r₀, t₁]`, and the arc lies inside `(c, d)`.

Then `|∇k|(p, t₁) = √P(p, t₁) ≤ 42`.
-/

open Set Filter Topology

namespace Untwisting

variable {ρ ρs ρss ρt P Ps Pss Pt Q S St Δ ν : ℝ → ℝ → ℝ} {c d r₀ t₁ p : ℝ}

theorem interior_estimate_arc (hcd : c < d) (hrt : t₁ - r₀ = 1 / 8)
    (hν : ∀ x, ∀ t ∈ Ioc r₀ t₁, 0 < ν x t)
    (hcρ : ContinuousOn (Function.uncurry ρ) (univ ×ˢ Icc r₀ t₁))
    (hcP : ContinuousOn (Function.uncurry P) (univ ×ˢ Icc r₀ t₁))
    (hcS : ContinuousOn (Function.uncurry S) (univ ×ˢ Icc r₀ t₁))
    -- arclength derivatives
    (hxρ : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => ρ x t) (ν x t * ρs x t) x)
    (hxρs : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => ρs x t) (ν x t * ρss x t) x)
    (hxP : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => P x t) (ν x t * Ps x t) x)
    (hxPs : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => Ps x t) (ν x t * Pss x t) x)
    (hxS : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => S x t) (ν x t) x)
    -- left time derivatives
    (htρ : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivWithinAt (fun t => ρ x t) (ρt x t) (Iic t) t)
    (htP : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivWithinAt (fun t => P x t) (Pt x t) (Iic t) t)
    (htS : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivWithinAt (fun t => S x t) (-Δ x t) (Iic t) t)
    -- on the arc `|S| < 1`, at times in `[r₀, t₁]`
    (hρ0 : ∀ x, ∀ t ∈ Icc r₀ t₁, 0 ≤ ρ x t) (hP0 : ∀ x, ∀ t ∈ Icc r₀ t₁, 0 ≤ P x t)
    (hQ0 : ∀ x, ∀ t ∈ Ioc r₀ t₁, 0 ≤ Q x t)
    (hρ1 : ∀ x t, t ∈ Icc r₀ t₁ → S x t ^ 2 < 1 → ρ x t ≤ 1)
    (hHρ : ∀ x, ∀ t ∈ Ioc r₀ t₁, ρt x t - ρss x t = -2 * P x t + 2 * ρ x t ^ 2)
    (hHP : ∀ x, ∀ t ∈ Ioc r₀ t₁, Pt x t - Pss x t ≤ -2 * Q x t + 8 * ρ x t * P x t)
    (hρs : ∀ x, ∀ t ∈ Ioc r₀ t₁, |ρs x t| ≤ 2 * √(ρ x t * P x t))
    (hPs : ∀ x, ∀ t ∈ Ioc r₀ t₁, |Ps x t| ≤ 2 * √(P x t * Q x t))
    (hΔ : ∀ x t, t ∈ Ioc r₀ t₁ → S x t ^ 2 < 1 → |Δ x t| ≤ |S x t|)
    (hends : ∀ t ∈ Icc r₀ t₁, S c t < -1 ∧ 1 < S d t)
    (hp : p ∈ Icc c d) (hSp : S p t₁ = 0) :
    √(P p t₁) ≤ 42 := by
  -- the cutoff and the Bernstein–Shi quantity, with their derivatives
  set φ : ℝ → ℝ → ℝ := fun x t => 1 - S x t ^ 2 - 4 * (t - r₀)
  set F : ℝ → ℝ → ℝ := fun x t => (8 + ρ x t) * P x t
  have hφ1 : ∀ x t, t ∈ Icc r₀ t₁ → 0 < φ x t → S x t ^ 2 < 1 := by
    intro x t ht h; simp only [φ] at h; nlinarith [ht.1]
  have hmax := arc_max (φ := φ) (φs := fun x t => -2 * S x t) (φss := fun _ _ => -2)
    (φt := fun x t => 2 * S x t * Δ x t - 4) (F := F)
    (Fs := fun x t => ρs x t * P x t + (8 + ρ x t) * Ps x t)
    (Fss := fun x t => ρss x t * P x t + 2 * ρs x t * Ps x t + (8 + ρ x t) * Pss x t)
    (Ft := fun x t => ρt x t * P x t + (8 + ρ x t) * Pt x t) (ν := ν) (r₀ := r₀) (t₁ := t₁)
    hcd (by linarith) (by linarith) hν
    ((continuousOn_const.sub (hcS.pow 2)).sub
      (continuousOn_const.mul (continuous_snd.continuousOn.sub continuousOn_const)))
    ((continuousOn_const.add hcρ).mul hcP)
    (fun x t ht => by
      have := ((hxS x t ht).pow 2).const_sub 1
      refine (this.sub_const _).congr_deriv ?_; push_cast; ring)
    (fun x t ht => by
      refine ((hxS x t ht).const_mul (-2)).congr_deriv ?_; ring)
    (fun x t ht => ((hxρ x t ht).const_add 8).mul (hxP x t ht) |>.congr_deriv (by ring))
    (fun x t ht => by
      refine (((hxρs x t ht).mul (hxP x t ht)).add
        (((hxρ x t ht).const_add 8).mul (hxPs x t ht))).congr_deriv ?_
      ring)
    (fun x t ht => by
      have h1 := ((htS x t ht).pow 2).const_sub 1
      have h2 := ((hasDerivWithinAt_id t (Iic t)).sub_const r₀).const_mul 4
      refine (h1.sub h2).congr_deriv ?_
      push_cast; ring)
    (fun x t ht => ((htρ x t ht).const_add 8).mul (htP x t ht) |>.congr_deriv (by ring))
    (fun t ht => by
      simp only [φ]
      constructor
      · nlinarith [(hends t ht).1, ht.1]
      · nlinarith [(hends t ht).2, ht.1])
    (fun x t ht => by simp only [φ]; nlinarith [sq_nonneg (S x t), ht.1])
    (fun x t ht h => by
      have hS2 := hφ1 x t ht h
      rw [abs_mul, abs_neg, abs_two]
      have : |S x t| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      linarith)
    (fun x t ht => mul_nonneg (by linarith [hρ0 x t ht]) (hP0 x t ht))
    (fun x t ht h => by
      have hS2 := hφ1 x t (Ioc_subset_Icc_self ht) h
      have hr1 := hρ1 x t (Ioc_subset_Icc_self ht) hS2
      have hr0 := hρ0 x t (Ioc_subset_Icc_self ht)
      have hp0 := hP0 x t (Ioc_subset_Icc_self ht)
      have hρs' : |ρs x t| ≤ 2 * √(P x t) := (hρs x t ht).trans (by
        gcongr; exact mul_le_of_le_one_left hp0 hr1)
      have := bernstein_shi hr0 hr1 hp0 (hQ0 x t ht)
        (hHρ x t ht) (hHP x t ht) hρs' (hPs x t ht)
      have e : ρt x t * P x t + (8 + ρ x t) * Pt x t
          - (ρss x t * P x t + 2 * ρs x t * Ps x t + (8 + ρ x t) * Pss x t)
          = (8 + ρ x t) * (Pt x t - Pss x t) + P x t * (ρt x t - ρss x t) - 2 * ρs x t * Ps x t := by
        ring
      simp only [F]; rw [e]; exact this)
    (fun x t ht h => by
      have hS2 := hφ1 x t (Ioc_subset_Icc_self ht) h
      have := cutoff_heat (hΔ x t ht hS2) hS2
      linarith)
  -- evaluate at `(p, t₁)`: `ς = 1/8`, `φ = 1/2`
  have hG := hmax p hp t₁ ⟨by linarith, le_rfl⟩
  have hφp : φ p t₁ = 1 / 2 := by simp only [φ, hSp]; rw [hrt]; norm_num
  rw [hφp, max_eq_left (by norm_num), hrt] at hG
  exact arc_conclusion (hρ0 p t₁ ⟨by linarith, le_rfl⟩) (hP0 p t₁ ⟨by linarith, le_rfl⟩) hG

end Untwisting
