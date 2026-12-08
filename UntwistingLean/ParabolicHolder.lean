import Mathlib

/-!
# Parabolic Hölder spaces `E₀(I)`, `E₁(I)`, `X₁` (Appendix A of the paper, before `lem:interp`)

We fix `α = 1/2`, as the paper does. For a time interval `I = [t₀, t₁]` (in the paper
`t₁ = t₀ + δ` with `δ ≤ 1`) and functions on the strip `ℝ × I` with values in a normed space `F`:

* the parabolic Hölder quotient uses the gauge `|y - y'|^α + |t - t'|^{α/2}`, here
  `√|y - y'| + √√|t - t'|` (`pgauge`);
* `‖f‖_{E₀(I)} = sup |f| + [f]_{α/2,α}` (`e0Norm`);
* `‖h‖_{E₁(I)} = sup|h| + sup|h_y| + sup|h_yy| + sup|h_t| + [h_yy]_{α/2,α} + [h_t]_{α/2,α}`
  (`e1Norm`);
* `‖g‖_{X₁} = ‖g‖_{C^{2+α}(ℝ)} = sup|g| + sup|g'| + sup|g''| + [g'']_α` (`x1Norm`).

Functions are modelled on all of `ℝ × ℝ`, and only their values on the strip `ℝ × [t₀, t₁]`
enter. An element of `E₁` is a tuple `(h, h_y, h_yy, h_t)` with the derivative relations on the
strip (`IsE1`): `h_y`, `h_yy` are classical `y`-derivatives at each `t ∈ I`, and `h_t` is the
`t`-derivative within `I` (one-sided at the ends). This is Krylov's class `C^{1+α/2, 2+α}`.

All suprema are `sSup` of images of the strip; the predicates `IsE0`, `IsE1`, `IsX1` record the
boundedness that makes them meaningful. (A quotient `‖f p - f q‖ / gauge` with `p = q` is `0/0 = 0`
in Lean, so no case split is needed.)

This file contains the definitions and the elementary bounds (`le_supN`, `le_holN`, the trace
bound `IsE1.trace`). The Banach-space packaging (completeness, the product bound) is built on top.
-/

open Set Real

namespace Untwisting
namespace Parabolic

variable {F : Type*} [NormedAddCommGroup F]

/-- The strip `ℝ × [t₀, t₁]`. -/
def strip (t₀ t₁ : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Icc t₀ t₁

lemma mem_strip {t₀ t₁ : ℝ} {p : ℝ × ℝ} : p ∈ strip t₀ t₁ ↔ p.2 ∈ Icc t₀ t₁ := by
  simp [strip]

/-- The parabolic gauge for `α = 1/2`: `|y - y'|^{1/2} + |t - t'|^{1/4}`. -/
noncomputable def pgauge (p q : ℝ × ℝ) : ℝ := √|p.1 - q.1| + √√|p.2 - q.2|

lemma pgauge_nonneg (p q : ℝ × ℝ) : 0 ≤ pgauge p q := by unfold pgauge; positivity

lemma pgauge_pos {p q : ℝ × ℝ} (h : p ≠ q) : 0 < pgauge p q := by
  unfold pgauge
  by_contra hle
  push Not at hle
  have h1 : √|p.1 - q.1| = 0 := le_antisymm (by linarith [Real.sqrt_nonneg √|p.2 - q.2|]) (by positivity)
  have h2 : √√|p.2 - q.2| = 0 := le_antisymm (by linarith [Real.sqrt_nonneg |p.1 - q.1|]) (by positivity)
  rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero] at h1
  rw [Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero,
    sub_eq_zero] at h2
  exact h (Prod.ext h1 h2)

/-- At equal times the gauge is the spatial one, `|y - y'|^{1/2}`. -/
lemma pgauge_same_time (y y' t : ℝ) : pgauge (y, t) (y', t) = √|y - y'| := by
  simp [pgauge]

/-- The parabolic Hölder quotient of `f` at `(p, q)`. -/
noncomputable def hquot (f : ℝ × ℝ → F) (p q : ℝ × ℝ) : ℝ := ‖f p - f q‖ / pgauge p q

/-- The values `|f|` on the strip. -/
def supSet (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : Set ℝ := (fun p => ‖f p‖) '' strip t₀ t₁

/-- The Hölder quotients of `f` on the strip. -/
noncomputable def holSet (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : Set ℝ :=
  (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => hquot f pq.1 pq.2) '' (strip t₀ t₁ ×ˢ strip t₀ t₁)

/-- `sup |f|` over the strip. -/
noncomputable def supN (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : ℝ := sSup (supSet t₀ t₁ f)

/-- The parabolic Hölder seminorm `[f]_{α/2,α}` over the strip. -/
noncomputable def holN (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : ℝ := sSup (holSet t₀ t₁ f)

/-- Membership in `E₀(I)`: bounded, with bounded parabolic Hölder quotients. -/
structure IsE0 (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : Prop where
  bdd : BddAbove (supSet t₀ t₁ f)
  hol : BddAbove (holSet t₀ t₁ f)

/-- `‖f‖_{E₀(I)} = sup |f| + [f]_{α/2,α}`. -/
noncomputable def e0Norm (t₀ t₁ : ℝ) (f : ℝ × ℝ → F) : ℝ := supN t₀ t₁ f + holN t₀ t₁ f

section bounds

variable {t₀ t₁ : ℝ} {f : ℝ × ℝ → F}

lemma le_supN (hb : BddAbove (supSet t₀ t₁ f)) {p : ℝ × ℝ} (hp : p ∈ strip t₀ t₁) :
    ‖f p‖ ≤ supN t₀ t₁ f :=
  le_csSup hb ⟨p, hp, rfl⟩

lemma le_holN (hb : BddAbove (holSet t₀ t₁ f)) {p q : ℝ × ℝ} (hp : p ∈ strip t₀ t₁)
    (hq : q ∈ strip t₀ t₁) : hquot f p q ≤ holN t₀ t₁ f :=
  le_csSup hb ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- The Hölder inequality `‖f p - f q‖ ≤ [f] · gauge(p, q)`. -/
lemma norm_sub_le_holN (hb : BddAbove (holSet t₀ t₁ f)) {p q : ℝ × ℝ} (hp : p ∈ strip t₀ t₁)
    (hq : q ∈ strip t₀ t₁) : ‖f p - f q‖ ≤ holN t₀ t₁ f * pgauge p q := by
  rcases eq_or_ne p q with rfl | hpq
  · simp only [sub_self, norm_zero]
    exact mul_nonneg ((div_nonneg (norm_nonneg _) (pgauge_nonneg _ _)).trans
      (le_holN hb hp hp)) (pgauge_nonneg _ _)
  · have := le_holN hb hp hq
    unfold hquot at this
    rwa [div_le_iff₀ (pgauge_pos hpq)] at this

lemma strip_nonempty (h : t₀ ≤ t₁) : (strip t₀ t₁).Nonempty := ⟨(0, t₀), by simp [strip, h]⟩

lemma supN_nonneg (h : t₀ ≤ t₁) (hb : BddAbove (supSet t₀ t₁ f)) : 0 ≤ supN t₀ t₁ f := by
  obtain ⟨p, hp⟩ := strip_nonempty (t₀ := t₀) h
  exact (norm_nonneg _).trans (le_supN hb hp)

lemma holN_nonneg (h : t₀ ≤ t₁) (hb : BddAbove (holSet t₀ t₁ f)) : 0 ≤ holN t₀ t₁ f := by
  obtain ⟨p, hp⟩ := strip_nonempty (t₀ := t₀) h
  exact (div_nonneg (norm_nonneg _) (pgauge_nonneg _ _)).trans (le_holN hb hp hp)

/-- `sup |f| ≤ C` from a pointwise bound. -/
lemma supN_le (h : t₀ ≤ t₁) {C : ℝ} (hC : ∀ p ∈ strip t₀ t₁, ‖f p‖ ≤ C) : supN t₀ t₁ f ≤ C :=
  csSup_le ((strip_nonempty h).image _) (by rintro _ ⟨p, hp, rfl⟩; exact hC p hp)

/-- `[f] ≤ C` from a pointwise Hölder bound. -/
lemma holN_le (h : t₀ ≤ t₁) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ strip t₀ t₁, ∀ q ∈ strip t₀ t₁, ‖f p - f q‖ ≤ C * pgauge p q) :
    holN t₀ t₁ f ≤ C := by
  refine csSup_le (((strip_nonempty h).prod (strip_nonempty h)).image _) ?_
  rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
  show ‖f p - f q‖ / pgauge p q ≤ C
  rcases eq_or_ne p q with rfl | hpq
  · simpa using hC0
  · rw [div_le_iff₀ (pgauge_pos hpq)]; exact hC p hp q hq

end bounds

/-! ### Initial data: `X₁ = C^{2+α}(ℝ)` -/

/-- The values `|g|` on `ℝ`. -/
def supSet1 (g : ℝ → F) : Set ℝ := range fun y => ‖g y‖

/-- The Hölder quotients `|g(y) - g(y')| / |y - y'|^{1/2}` on `ℝ`. -/
noncomputable def holSet1 (g : ℝ → F) : Set ℝ := range fun yy : ℝ × ℝ => ‖g yy.1 - g yy.2‖ / √|yy.1 - yy.2|

noncomputable def supN1 (g : ℝ → F) : ℝ := sSup (supSet1 g)
noncomputable def holN1 (g : ℝ → F) : ℝ := sSup (holSet1 g)

variable [NormedSpace ℝ F]

/-- Membership in `X₁ = C^{2+α}(ℝ)`, for `g` with derivatives `g'`, `g''`. -/
structure IsX1 (g g' g'' : ℝ → F) : Prop where
  d1 : ∀ y, HasDerivAt g (g' y) y
  d2 : ∀ y, HasDerivAt g' (g'' y) y
  b0 : BddAbove (supSet1 g)
  b1 : BddAbove (supSet1 g')
  b2 : BddAbove (supSet1 g'')
  hol : BddAbove (holSet1 g'')

/-- `‖g‖_{X₁} = sup|g| + sup|g'| + sup|g''| + [g'']_α`. -/
noncomputable def x1Norm (g g' g'' : ℝ → F) : ℝ := supN1 g + supN1 g' + supN1 g'' + holN1 g''

/-! ### `E₁(I)` -/

/-- Membership in `E₁(I)` (Krylov's `C^{1+α/2,2+α}`), for `h` with partial derivatives
`h_y`, `h_yy`, `h_t` on the strip `ℝ × [t₀, t₁]`. -/
structure IsE1 (t₀ t₁ : ℝ) (h hy hyy ht : ℝ × ℝ → F) : Prop where
  dy : ∀ y, ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun y => h (y, t)) (hy (y, t)) y
  dyy : ∀ y, ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun y => hy (y, t)) (hyy (y, t)) y
  dt : ∀ y, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (fun t => h (y, t)) (ht (y, t)) (Icc t₀ t₁) t
  bh : BddAbove (supSet t₀ t₁ h)
  bhy : BddAbove (supSet t₀ t₁ hy)
  ehyy : IsE0 t₀ t₁ hyy
  eht : IsE0 t₀ t₁ ht

/-- `‖h‖_{E₁(I)} = sup|h| + sup|h_y| + sup|h_yy| + sup|h_t| + [h_yy]_{α/2,α} + [h_t]_{α/2,α}`. -/
noncomputable def e1Norm (t₀ t₁ : ℝ) (h hy hyy ht : ℝ × ℝ → F) : ℝ :=
  supN t₀ t₁ h + supN t₀ t₁ hy + supN t₀ t₁ hyy + supN t₀ t₁ ht + holN t₀ t₁ hyy + holN t₀ t₁ ht

/-- The slice `y ↦ f(y, t)`. -/
def slice (f : ℝ × ℝ → F) (t : ℝ) : ℝ → F := fun y => f (y, t)

section trace

variable {t₀ t₁ : ℝ} {h hy hyy ht : ℝ × ℝ → F}

omit [NormedSpace ℝ F] in
lemma supN1_slice_le {f : ℝ × ℝ → F} (hb : BddAbove (supSet t₀ t₁ f)) {t : ℝ}
    (ht' : t ∈ Icc t₀ t₁) : BddAbove (supSet1 (slice f t)) ∧ supN1 (slice f t) ≤ supN t₀ t₁ f := by
  have hb1 : BddAbove (supSet1 (slice f t)) := by
    refine ⟨supN t₀ t₁ f, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact le_supN hb (mem_strip.2 ht')
  exact ⟨hb1, csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact le_supN hb (mem_strip.2 ht'))⟩

omit [NormedSpace ℝ F] in
lemma holN1_slice_le {f : ℝ × ℝ → F} (hb : BddAbove (holSet t₀ t₁ f)) {t : ℝ}
    (ht' : t ∈ Icc t₀ t₁) : BddAbove (holSet1 (slice f t)) ∧ holN1 (slice f t) ≤ holN t₀ t₁ f := by
  have key : ∀ y y' : ℝ, ‖slice f t y - slice f t y'‖ / √|y - y'| ≤ holN t₀ t₁ f := by
    intro y y'
    have := le_holN hb (p := (y, t)) (q := (y', t)) (mem_strip.2 ht') (mem_strip.2 ht')
    unfold hquot at this
    rwa [pgauge_same_time] at this
  exact ⟨⟨_, by rintro _ ⟨⟨y, y'⟩, rfl⟩; exact key y y'⟩,
    csSup_le (range_nonempty _) (by rintro _ ⟨⟨y, y'⟩, rfl⟩; exact key y y')⟩

/-- **The trace bound** `‖h(·, t)‖_{X₁} ≤ ‖h‖_{E₁(I)}`. -/
theorem IsE1.trace (hE : IsE1 t₀ t₁ h hy hyy ht) {t : ℝ} (ht' : t ∈ Icc t₀ t₁) :
    IsX1 (slice h t) (slice hy t) (slice hyy t) ∧
      x1Norm (slice h t) (slice hy t) (slice hyy t) ≤ e1Norm t₀ t₁ h hy hyy ht := by
  have h0 := supN1_slice_le hE.bh ht'
  have h1 := supN1_slice_le hE.bhy ht'
  have h2 := supN1_slice_le hE.ehyy.bdd ht'
  have h3 := holN1_slice_le hE.ehyy.hol ht'
  have hle : t₀ ≤ t₁ := ht'.1.trans ht'.2
  refine ⟨⟨fun y => hE.dy y t ht', fun y => hE.dyy y t ht', h0.1, h1.1, h2.1, h3.1⟩, ?_⟩
  unfold x1Norm e1Norm
  have := supN_nonneg hle hE.eht.bdd
  have := holN_nonneg hle hE.eht.hol
  linarith [h0.2, h1.2, h2.2, h3.2]

end trace

end Parabolic
end Untwisting
