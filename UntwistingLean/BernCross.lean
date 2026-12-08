import Mathlib
import UntwistingLean.Realisation

/-!
# The complex structure `J = T ×` on the normal bundle of a curve in `ℝ³` (stage (b), part 1)

`notes/thm-AN-bernstein.md` §7.1 works with complex functions in a unitary normal gauge. Here we
work with normal vector fields in `ℝ³`. The complex structure is `J W = T × W`, and:

* `cr_cross_tangential`: for `u, v ⊥ T` with `|T| = 1`, `u × v = ⟨u × v, T⟩ T`;
* `A_eq`: for `u, v, w ⊥ T`, `⟨w, u⟩v - ⟨w, v⟩u = ⟨T × u, v⟩ (T × w)`. With `u = k`, `v = ∇k` this says
  `⟨W, k⟩∇k - ⟨W, ∇k⟩k = ζ JW`, where `ζ = ⟨T × k, ∇k⟩ = κ²τ` (`twistDensity`);
* `normal_J`, `norm_J`: `JW` is normal and `|JW| = |W|` for normal `W`;
* `nab_J`, `nabt_J`: `J` is parallel, `∇(JW) = J∇W` and `∇_t(JW) = J∇_tW` (on the window);
* `nabt_nab_J`: the commutator `[∇_t, ∇]W = |k|²∇W + ζ JW` (from `nabt_nab`).
-/

open scoped ContDiff RealInnerProductSpace Matrix
open Set Filter Topology

namespace Untwisting
namespace Curve

/-- The cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cr (u v : E3) : E3 := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

lemma inner_E3 (u v : E3) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

lemma ofLp_cr (u v : E3) : (cr u v).ofLp = crossProduct u.ofLp v.ofLp := rfl

lemma cr_add_left (u u' v : E3) : cr (u + u') v = cr u v + cr u' v := by
  unfold cr; simp [map_add]

lemma cr_add_right (u v v' : E3) : cr u (v + v') = cr u v + cr u v' := by
  unfold cr; simp [map_add]

lemma cr_smul_left (c : ℝ) (u v : E3) : cr (c • u) v = c • cr u v := by
  unfold cr; simp [map_smul]

lemma cr_smul_right (c : ℝ) (u v : E3) : cr u (c • v) = c • cr u v := by
  unfold cr; simp [map_smul]

lemma cr_sub_right (u v v' : E3) : cr u (v - v') = cr u v - cr u v' := by
  unfold cr; simp [map_sub]

lemma cr_self (u : E3) : cr u u = 0 := by
  unfold cr; rw [cross_self]; rfl

lemma cr_zero_right (u : E3) : cr u 0 = 0 := by
  unfold cr; simp

lemma inner_cr_left (u v : E3) : ⟪cr u v, u⟫ = 0 := by
  rw [inner_E3, ofLp_cr, dotProduct_comm]; exact dot_self_cross _ _

lemma inner_cr_right (u v : E3) : ⟪cr u v, v⟫ = 0 := by
  rw [inner_E3, ofLp_cr, dotProduct_comm]; exact dot_cross_self _ _

/-- `u × (v × w) = ⟨u, w⟩v - ⟨u, v⟩w`. -/
lemma cr_cr (u v w : E3) : cr u (cr v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  have h := cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp
  apply (WithLp.ofLp_injective 2)
  rw [ofLp_cr, ofLp_cr, h, inner_E3, inner_E3, dotProduct_comm v.ofLp u.ofLp]
  rfl

lemma cr_anticomm (u v : E3) : cr v u = -cr u v := by
  apply (WithLp.ofLp_injective 2)
  rw [ofLp_cr, ← cross_anticomm]; rfl

/-- The triple product is cyclic: `⟨u × v, w⟩ = ⟨w × u, v⟩`. -/
lemma triple_cyc (u v w : E3) : ⟪cr u v, w⟫ = ⟪cr w u, v⟫ := by
  rw [inner_E3, inner_E3, ofLp_cr, ofLp_cr, dotProduct_comm, dotProduct_comm _ v.ofLp]
  exact (triple_product_permutation _ _ _).symm.trans (triple_product_permutation _ _ _).symm
    |>.symm.trans (by rw [triple_product_permutation])

lemma inner_cr_cr (u v w x : E3) : ⟪cr u v, cr w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  rw [inner_E3, ofLp_cr, ofLp_cr, cross_dot_cross, inner_E3, inner_E3, inner_E3, inner_E3]

/-- For `u, v ⊥ T` with `|T| = 1`: `u × v = ⟨u × v, T⟩ T`. -/
lemma cr_cross_tangential {T u v : E3} (hT : ⟪T, T⟫ = 1) (hu : ⟪u, T⟫ = 0) (hv : ⟪v, T⟫ = 0) :
    cr u v = ⟪cr u v, T⟫ • T := by
  -- `(u × v) × T = 0`, and `T × (X × T) = |T|²X - ⟨T, X⟩T`
  have h1 : cr (cr u v) T = 0 := by
    rw [cr_anticomm, cr_cr, real_inner_comm v T, real_inner_comm u T] at *
    rw [hu, hv, zero_smul, zero_smul, sub_zero, neg_zero]
  have h2 := cr_cr T (cr u v) T
  rw [h1, cr_zero_right, hT, one_smul, real_inner_comm] at h2
  exact (sub_eq_zero.1 h2.symm)

/-- For `u, v, w ⊥ T` with `|T| = 1`: `⟨w, u⟩v - ⟨w, v⟩u = ⟨T × u, v⟩ (T × w)`. -/
lemma A_eq {T u v w : E3} (hT : ⟪T, T⟫ = 1) (hu : ⟪u, T⟫ = 0) (hv : ⟪v, T⟫ = 0) :
    ⟪w, u⟫ • v - ⟪w, v⟫ • u = ⟪cr T u, v⟫ • cr T w := by
  have e1 : ⟪w, u⟫ • v - ⟪w, v⟫ • u = -cr w (cr u v) := by
    rw [cr_cr]; abel
  rw [e1, cr_cross_tangential hT hu hv, cr_smul_right, cr_anticomm w T, smul_neg,
    triple_cyc u v T]

lemma inner_J_self (T w : E3) : ⟪cr T w, w⟫ = 0 := inner_cr_right T w

lemma norm_J_sq {T w : E3} (hT : ⟪T, T⟫ = 1) (hw : ⟪w, T⟫ = 0) :
    ⟪cr T w, cr T w⟫ = ⟪w, w⟫ := by
  rw [inner_cr_cr, hT, real_inner_comm w T] at *
  rw [hw]; ring

/-! ### The bilinear map and the product rule -/

/-- The cross product as a continuous bilinear map. -/
noncomputable def crL : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ cr cr_add_left cr_smul_left cr_add_right cr_smul_right)

lemma crL_apply (u v : E3) : crL u v = cr u v := rfl

lemma Sm.cr' {f g : ℝ × ℝ → E3} (hf : Sm f) (hg : Sm g) : Sm (fun q => cr (f q) (g q)) := by
  have : (fun q => cr (f q) (g q)) = fun q => crL (f q) (g q) := rfl
  rw [this]
  exact (crL.contDiff.comp hf).clm_apply hg

lemma dv_cr {f g : ℝ × ℝ → E3} (hf : Sm f) (hg : Sm g) (v p : ℝ × ℝ) :
    Dv v (fun q => cr (f q) (g q)) p = cr (Dv v f p) (g p) + cr (f p) (Dv v g p) := by
  have h := (crL.isBoundedBilinearMap.hasFDerivAt (f p, g p))
  have hfg : HasFDerivAt (fun q => (f q, g q)) ((fderiv ℝ f p).prod (fderiv ℝ g p)) p :=
    (hf.diff p).hasFDerivAt.prodMk (hg.diff p).hasFDerivAt
  have hc := h.comp p hfg
  unfold Dv
  have e : (fun q => cr (f q) (g q)) = (fun x : E3 × E3 => crL x.1 x.2) ∘ fun q => (f q, g q) := rfl
  rw [e, hc.fderiv]
  simp [IsBoundedBilinearMap.deriv, crL_apply, add_comm]

/-! ### `J` on a curve flow -/

variable {γ : ℝ × ℝ → E3}

/-- `J W = T × W`. -/
noncomputable def Jf (γ : ℝ × ℝ → E3) (W : ℝ × ℝ → E3) (q : ℝ × ℝ) : E3 := cr (Tg γ q) (W q)

section
variable (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma sm_Jf {W : ℝ × ℝ → E3} (hW : Sm W) : Sm (Jf γ W) := (sm_Tg hγ himm).cr' hW

omit hγ himm in
lemma normal_Jf (W : ℝ × ℝ → E3) : Normal γ (Jf γ W) := fun _ => inner_cr_left _ _

lemma norm_Jf_sq {W : ℝ × ℝ → E3} (hn : Normal γ W) (q : ℝ × ℝ) :
    ⟪Jf γ W q, Jf γ W q⟫ = ⟪W q, W q⟫ := norm_J_sq (Tg_inner_self hγ himm q) (hn q)

lemma norm_Jf {W : ℝ × ℝ → E3} (hn : Normal γ W) (q : ℝ × ℝ) : ‖Jf γ W q‖ = ‖W q‖ := by
  have h := norm_Jf_sq hγ himm hn q
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (Jf γ W q)
  have := norm_nonneg (W q)
  nlinarith [sq_nonneg (‖Jf γ W q‖ - ‖W q‖), sq_nonneg (‖Jf γ W q‖ + ‖W q‖)]

/-- The normal projection of `u × W` vanishes for normal `u, W`. -/
lemma nproj_cr_normal {u W : E3} (q : ℝ × ℝ) (hu : ⟪u, Tg γ q⟫ = 0) (hW : ⟪W, Tg γ q⟫ = 0) :
    cr u W - ⟪cr u W, Tg γ q⟫ • Tg γ q = 0 := by
  rw [← cr_cross_tangential (Tg_inner_self hγ himm q) hu hW, sub_self]

/-- `J` is `∇`-parallel: `∇(JW) = J∇W` for normal `W`. -/
lemma nab_Jf {W : ℝ × ℝ → E3} (hW : Sm W) (hn : Normal γ W) (q : ℝ × ℝ) :
    nab γ (Jf γ W) q = Jf γ (nab γ W) q := by
  have hT := sm_Tg hγ himm
  have hnu := nu_ne hγ himm q
  -- `D_s (T × W) = k × W + T × D_s W`
  have hD : Ds γ (Jf γ W) q = cr (kc γ q) (W q) + cr (Tg γ q) (Ds γ W q) := by
    unfold Ds Jf kc
    rw [dv_cr hT hW, smul_add, ← cr_smul_left, ← cr_smul_right]
    rfl
  have hDW := Ds_normal hγ himm hW hn q
  have hTT : cr (Tg γ q) (Tg γ q) = 0 := cr_self _
  show nproj γ (Ds γ (Jf γ W)) q = cr (Tg γ q) (nab γ W q)
  rw [nproj_apply_def, hD, hDW, cr_sub_right, cr_smul_right, hTT, smul_zero, sub_zero,
    inner_add_left, add_smul]
  have h1 := nproj_cr_normal hγ himm q (normal_kc hγ himm q) (hn q)
  have h2 : ⟪cr (Tg γ q) (nab γ W q), Tg γ q⟫ = 0 := inner_cr_left _ _
  rw [h2, zero_smul, add_zero]
  calc cr (kc γ q) (W q) + cr (Tg γ q) (nab γ W q) - ⟪cr (kc γ q) (W q), Tg γ q⟫ • Tg γ q
      = (cr (kc γ q) (W q) - ⟪cr (kc γ q) (W q), Tg γ q⟫ • Tg γ q)
          + cr (Tg γ q) (nab γ W q) := by abel
    _ = cr (Tg γ q) (nab γ W q) := by rw [h1, zero_add]

end

namespace CurveFlow
variable (C : CurveFlow E3)

/-- `J` is `∇_t`-parallel on the window: `∇_t(JW) = J∇_tW` for normal `W`. -/
lemma nabt_Jf {W : ℝ × ℝ → E3} (hW : Sm W) (hn : Normal C.γ W) {x t : ℝ}
    (ht : t ∈ Icc C.a C.b) :
    nabt C.γ (Jf C.γ W) (x, t) = Jf C.γ (nabt C.γ W) (x, t) := by
  have hsm := C.hsm
  have him := C.himm
  have hT := sm_Tg hsm him
  set q : ℝ × ℝ := (x, t)
  have hD : Dv (0, 1) (Jf C.γ W) q = cr (nab C.γ (kc C.γ) q) (W q) + cr (Tg C.γ q) (Dv (0, 1) W q) := by
    unfold Jf
    rw [dv_cr hT hW, Dt_Tg C ht]
  have hDW := Dt_normal hsm him hW hn q
  have hTT : cr (Tg C.γ q) (Tg C.γ q) = 0 := cr_self _
  show nproj C.γ (Dv (0, 1) (Jf C.γ W)) q = cr (Tg C.γ q) (nabt C.γ W q)
  rw [nproj_apply_def, hD, hDW, cr_sub_right, cr_smul_right, hTT, smul_zero, sub_zero,
    inner_add_left, add_smul]
  have h1 := nproj_cr_normal hsm him q (u := nab C.γ (kc C.γ) q) (normal_nproj hsm him _ q) (hn q)
  have h2 : ⟪cr (Tg C.γ q) (nabt C.γ W q), Tg C.γ q⟫ = 0 := inner_cr_left _ _
  rw [h2, zero_smul, add_zero]
  calc cr (nab C.γ (kc C.γ) q) (W q) + cr (Tg C.γ q) (nabt C.γ W q)
        - ⟪cr (nab C.γ (kc C.γ) q) (W q), Tg C.γ q⟫ • Tg C.γ q
      = (cr (nab C.γ (kc C.γ) q) (W q) - ⟪cr (nab C.γ (kc C.γ) q) (W q), Tg C.γ q⟫ • Tg C.γ q)
          + cr (Tg C.γ q) (nabt C.γ W q) := by abel
    _ = cr (Tg C.γ q) (nabt C.γ W q) := by rw [h1, zero_add]

/-- The twist density `ζ = ⟨T × k, ∇k⟩` as a function. -/
noncomputable def zeta (q : ℝ × ℝ) : ℝ := ⟪cr (Tg C.γ q) (kc C.γ q), nab C.γ (kc C.γ) q⟫

lemma zeta_eq_twistDensity (q : ℝ × ℝ) : C.zeta q = twistDensity C.γ q := by
  unfold zeta twistDensity
  rw [inner_E3, ofLp_cr]
  rfl

/-- **The commutator `[∇_t, ∇]W = |k|²∇W + ζ JW`** for normal `W`, on the window. -/
lemma nabt_nab_J {W : ℝ × ℝ → E3} (hW : Sm W) (hn : Normal C.γ W) {x t : ℝ}
    (ht : t ∈ Icc C.a C.b) :
    nabt C.γ (nab C.γ W) (x, t) = nab C.γ (nabt C.γ W) (x, t)
      + ⟪kc C.γ (x, t), kc C.γ (x, t)⟫ • nab C.γ W (x, t) + C.zeta (x, t) • Jf C.γ W (x, t) := by
  rw [C.nabt_nab hW hn ht]
  have hA := A_eq (w := W (x, t)) (v := nab C.γ (kc C.γ) (x, t)) (Tg_inner_self C.hsm C.himm (x, t))
    (normal_kc C.hsm C.himm (x, t)) (normal_nproj C.hsm C.himm _ (x, t))
  unfold zeta Jf
  rw [add_sub_assoc, hA]

end CurveFlow

end Curve
end Untwisting
