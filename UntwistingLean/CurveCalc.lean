import Mathlib

/-!
# Partial derivatives of smooth maps on `ℝ × ℝ`

`Dv v f p = fderiv ℝ f p v` for smooth `f : ℝ × ℝ → V`; `Px = Dv (1,0)`, `Pt = Dv (0,1)`.
Smoothness is preserved, the partials commute, they are derivatives along coordinate lines, and
they obey the Leibniz rules for sums, scalar multiples, inner products and inverses.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace Untwisting
namespace Curve

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth maps on `ℝ × ℝ`. -/
abbrev Sm (f : ℝ × ℝ → V) : Prop := ContDiff ℝ ∞ f

/-- The derivative in the direction `v`. -/
noncomputable def Dv (v : ℝ × ℝ) (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ f p v

lemma Sm.dv {f : ℝ × ℝ → V} (hf : Sm f) (v : ℝ × ℝ) : Sm (Dv v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma Sm.diff {f : ℝ × ℝ → V} (hf : Sm f) (p : ℝ × ℝ) : DifferentiableAt ℝ f p :=
  (hf.differentiable (by simp)) p

/-- Mixed partials commute. -/
lemma dv_comm {f : ℝ × ℝ → V} (hf : Sm f) (v w : ℝ × ℝ) (p : ℝ × ℝ) :
    Dv v (Dv w f) p = Dv w (Dv v f) p := by
  have key : ∀ a b : ℝ × ℝ, Dv a (Dv b f) p = fderiv ℝ (fderiv ℝ f) p a b := fun a b => by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
    have := hd.clm_apply (hasFDerivAt_const b p)
    unfold Dv
    rw [this.fderiv]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma dv_add {f g : ℝ × ℝ → V} (hf : Sm f) (hg : Sm g) (v p : ℝ × ℝ) :
    Dv v (fun q => f q + g q) p = Dv v f p + Dv v g p := by
  unfold Dv; rw [fderiv_fun_add (hf.diff p) (hg.diff p)]; rfl

lemma dv_sub {f g : ℝ × ℝ → V} (hf : Sm f) (hg : Sm g) (v p : ℝ × ℝ) :
    Dv v (fun q => f q - g q) p = Dv v f p - Dv v g p := by
  unfold Dv; rw [fderiv_fun_sub (hf.diff p) (hg.diff p)]; rfl

lemma dv_neg {f : ℝ × ℝ → V} (hf : Sm f) (v p : ℝ × ℝ) : Dv v (fun q => -f q) p = -Dv v f p := by
  unfold Dv; rw [fderiv_fun_neg]; rfl

lemma dv_const (c : V) (v p : ℝ × ℝ) : Dv v (fun _ => c) p = 0 := by
  unfold Dv; simp

lemma dv_smul {c : ℝ × ℝ → ℝ} {f : ℝ × ℝ → V} (hc : Sm c) (hf : Sm f) (v p : ℝ × ℝ) :
    Dv v (fun q => c q • f q) p = Dv v c p • f p + c p • Dv v f p := by
  unfold Dv; rw [fderiv_fun_smul (hc.diff p) (hf.diff p)]
  simp [add_comm]

lemma dv_mul {c d : ℝ × ℝ → ℝ} (hc : Sm c) (hd : Sm d) (v p : ℝ × ℝ) :
    Dv v (fun q => c q * d q) p = Dv v c p * d p + c p * Dv v d p := by
  have := dv_smul hc hd v p
  simpa [smul_eq_mul] using this

lemma dv_inner {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) (v p : ℝ × ℝ) :
    Dv v (fun q => ⟪f q, g q⟫) p = ⟪Dv v f p, g p⟫ + ⟪f p, Dv v g p⟫ := by
  unfold Dv; rw [fderiv_inner_apply ℝ (hf.diff p) (hg.diff p)]; ring

lemma Sm.smul {c : ℝ × ℝ → ℝ} {f : ℝ × ℝ → V} (hc : Sm c) (hf : Sm f) : Sm (fun q => c q • f q) :=
  ContDiff.smul hc hf

lemma Sm.inner' {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) : Sm (fun q => ⟪f q, g q⟫) :=
  ContDiff.inner ℝ hf hg

lemma Sm.inv' {c : ℝ × ℝ → ℝ} (hc : Sm c) (h0 : ∀ q, c q ≠ 0) : Sm (fun q => (c q)⁻¹) :=
  hc.inv h0

lemma dv_inv {c : ℝ × ℝ → ℝ} (hc : Sm c) (h0 : ∀ q, c q ≠ 0) (v p : ℝ × ℝ) :
    Dv v (fun q => (c q)⁻¹) p = -(c p ^ 2)⁻¹ * Dv v c p := by
  have h1 := dv_mul hc (hc.inv' h0) v p
  have e : (fun q => c q * (c q)⁻¹) = fun _ => (1 : ℝ) := funext fun q => mul_inv_cancel₀ (h0 q)
  rw [e, dv_const] at h1
  have hp := h0 p
  generalize Dv v (fun q => (c q)⁻¹) p = X at h1 ⊢
  generalize Dv v c p = Y at h1 ⊢
  have hX : c p * X = -(Y * (c p)⁻¹) := by linarith
  calc X = (c p)⁻¹ * (c p * X) := by field_simp
    _ = (c p)⁻¹ * (-(Y * (c p)⁻¹)) := by rw [hX]
    _ = -(c p ^ 2)⁻¹ * Y := by ring

/-- At `(x, t)`, `Dv (1,0)` is the `x`-derivative. -/
lemma hasDerivAt_x {f : ℝ × ℝ → V} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun y => f (y, t)) (Dv (1, 0) f (x, t)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hf.diff (x, t)).hasFDerivAt.comp_hasDerivAt x h1

/-- At `(x, t)`, `Dv (0,1)` is the `t`-derivative. -/
lemma hasDerivAt_t {f : ℝ × ℝ → V} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun s => f (x, s)) (Dv (0, 1) f (x, t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hf.diff (x, t)).hasFDerivAt.comp_hasDerivAt t h1

/-- Periodicity in `x` passes to derivatives. -/
lemma dv_periodic {f : ℝ × ℝ → V} {P : ℝ} (hper : ∀ q : ℝ × ℝ, f (q.1 + P, q.2) = f q)
    (v p : ℝ × ℝ) : Dv v f (p.1 + P, p.2) = Dv v f p := by
  have e : f = fun q => f (q + (-P, 0)) := by
    funext q
    obtain ⟨a, b⟩ := q
    have := hper (a - P, b)
    simp only [sub_add_cancel] at this
    rw [show ((a, b) : ℝ × ℝ) + (-P, 0) = (a - P, b) by ext <;> simp [sub_eq_add_neg]]
    exact this
  unfold Dv
  conv_lhs => rw [e]
  rw [fderiv_comp_add_right]
  congr 2
  ext <;> simp

end Curve
end Untwisting
