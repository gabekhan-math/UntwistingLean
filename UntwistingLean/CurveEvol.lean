import UntwistingLean.CurveFlow
import UntwistingLean.ShiEstimate

/-!
# lem:evol for all orders, and thm:IE

The error terms of `∇_t ∇^n k = ∇^{n+2} k + Q_n` are explicit formal sums
`Q_n = Σ c ⟨∇^a k, ∇^b k⟩ ∇^d k` with `a + b + d = n` (`Qs n`): `Q_0 = |k|²k`, and
`Q_{n+1} = ∇Q_n + |k|²∇^{n+1}k + ⟨∇^n k, k⟩∇k - ⟨∇^n k, ∇k⟩k` (Leibniz for `∇`, plus the commutator).
Hence `|Q_n| ≤ c_n Σ_{a+b+d=n} |∇^a k||∇^b k||∇^d k|`, which is the evolution inequality of
`ShiData`; `shi_estimate` then gives thm:IE.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace Untwisting
namespace Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A formal term `c ⟨∇^a k, ∇^b k⟩ ∇^d k`. -/
structure Tm where
  c : ℤ
  a : ℕ
  b : ℕ
  d : ℕ

/-- The Leibniz rule for `∇` on a formal term. -/
def Tm.deriv (τ : Tm) : List Tm := [⟨τ.c, τ.a + 1, τ.b, τ.d⟩, ⟨τ.c, τ.a, τ.b + 1, τ.d⟩, ⟨τ.c, τ.a, τ.b, τ.d + 1⟩]

/-- The error terms `Q_n`. -/
def Qs : ℕ → List Tm
  | 0 => [⟨1, 0, 0, 0⟩]
  | n + 1 => (Qs n).flatMap Tm.deriv ++ [⟨1, 0, 0, n + 1⟩, ⟨1, n, 0, 1⟩, ⟨-1, n, 1, 0⟩]

lemma Qs_degree : ∀ n, ∀ τ ∈ Qs n, τ.a + τ.b + τ.d = n
  | 0, τ, h => by simp [Qs] at h; subst h; rfl
  | n + 1, τ, h => by
    simp only [Qs, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
      or_false] at h
    rcases h with ⟨σ, hσ, hτ⟩ | h | h | h
    · have := Qs_degree n σ hσ
      simp only [Tm.deriv, List.mem_cons, List.mem_nil_iff, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;> (simp only; omega)
    all_goals (subst h; simp only <;> omega)

/-- The value of a formal term. -/
noncomputable def Tm.eval (γ : ℝ × ℝ → E) (τ : Tm) (q : ℝ × ℝ) : E :=
  (τ.c : ℝ) • (⟪Dk γ τ.a q, Dk γ τ.b q⟫ • Dk γ τ.d q)

/-- The value of a formal sum. -/
noncomputable def evalL (γ : ℝ × ℝ → E) (L : List Tm) (q : ℝ × ℝ) : E :=
  (L.map fun τ => τ.eval γ q).sum

lemma evalL_nil (γ : ℝ × ℝ → E) (q : ℝ × ℝ) : evalL γ [] q = 0 := rfl

lemma evalL_cons (γ : ℝ × ℝ → E) (τ : Tm) (L : List Tm) (q : ℝ × ℝ) :
    evalL γ (τ :: L) q = τ.eval γ q + evalL γ L q := by
  simp [evalL]

lemma evalL_append (γ : ℝ × ℝ → E) (L L' : List Tm) (q : ℝ × ℝ) :
    evalL γ (L ++ L') q = evalL γ L q + evalL γ L' q := by
  simp [evalL]

lemma evalL_flatMap (γ : ℝ × ℝ → E) (L : List Tm) (q : ℝ × ℝ) :
    evalL γ (L.flatMap Tm.deriv) q = (L.map fun τ => evalL γ τ.deriv q).sum := by
  induction L with
  | nil => rfl
  | cons τ L ih =>
    rw [List.flatMap_cons, evalL_append, ih, List.map_cons, List.sum_cons]

variable {γ : ℝ × ℝ → E} (hγ : Sm γ) (himm : ∀ q, gx γ q ≠ 0)
include hγ himm

lemma sm_eval (τ : Tm) : Sm (τ.eval γ) :=
  contDiff_const.smul (((sm_Dk hγ himm τ.a).inner' (sm_Dk hγ himm τ.b)).smul (sm_Dk hγ himm τ.d))

lemma sm_evalL (L : List Tm) : Sm (evalL γ L) := by
  induction L with
  | nil => exact contDiff_const
  | cons τ L ih =>
    have e : evalL γ (τ :: L) = fun q => τ.eval γ q + evalL γ L q :=
      funext fun q => evalL_cons γ τ L q
    rw [e]; exact (sm_eval hγ himm τ).add ih

lemma normal_eval (τ : Tm) : Normal γ (τ.eval γ) := fun q => by
  unfold Tm.eval
  rw [real_inner_smul_left, real_inner_smul_left, normal_Dk hγ himm τ.d q, mul_zero, mul_zero]

lemma normal_evalL (L : List Tm) : Normal γ (evalL γ L) := by
  induction L with
  | nil => intro q; simp [evalL_nil]
  | cons τ L ih =>
    intro q; rw [evalL_cons, inner_add_left, normal_eval hγ himm τ q, ih q, add_zero]

/-- `∇` of a sum is the sum of `∇`s. -/
lemma nab_add {f g : ℝ × ℝ → E} (hf : Sm f) (hg : Sm g) (q : ℝ × ℝ) :
    nab γ (fun p => f p + g p) q = nab γ f q + nab γ g q := by
  unfold nab nproj
  rw [Ds_add hγ himm hf hg, inner_add_left, add_smul]
  abel

/-- **Leibniz for `∇` on a formal term.** -/
lemma nab_eval (τ : Tm) (q : ℝ × ℝ) : nab γ (τ.eval γ) q = evalL γ τ.deriv q := by
  have hA := sm_Dk hγ himm τ.a
  have hB := sm_Dk hγ himm τ.b
  have hD := sm_Dk hγ himm τ.d
  have hAB : Sm (fun p => ⟪Dk γ τ.a p, Dk γ τ.b p⟫) := hA.inner' hB
  have hc : Sm (fun _ : ℝ × ℝ => (τ.c : ℝ)) := contDiff_const
  have hDs : Ds γ (τ.eval γ) q = (τ.c : ℝ) • ((⟪Dk γ (τ.a + 1) q, Dk γ τ.b q⟫
      + ⟪Dk γ τ.a q, Dk γ (τ.b + 1) q⟫) • Dk γ τ.d q + ⟪Dk γ τ.a q, Dk γ τ.b q⟫ • Ds γ (Dk γ τ.d) q) := by
    unfold Tm.eval
    rw [Ds_smul hγ himm hc (hAB.smul hD), Ds_const, zero_smul, zero_add,
      Ds_smul hγ himm hAB hD,
      Ds_inner_normal hγ himm hA hB (normal_Dk hγ himm _) (normal_Dk hγ himm _)]
    rfl
  have hDd := Ds_normal hγ himm hD (normal_Dk hγ himm τ.d) q
  have hdT : ⟪Dk γ τ.d q, Tg γ q⟫ = 0 := normal_Dk hγ himm τ.d q
  have hd1T : ⟪Dk γ (τ.d + 1) q, Tg γ q⟫ = 0 := normal_Dk hγ himm (τ.d + 1) q
  have hTT := Tg_inner_self hγ himm q
  have e : nab γ (Dk γ τ.d) = Dk γ (τ.d + 1) := rfl
  rw [e] at hDd
  unfold nab nproj
  rw [hDs, hDd]
  simp only [Tm.deriv, evalL_cons, evalL_nil, Tm.eval, inner_add_left, inner_sub_left,
    real_inner_smul_left, hdT, hd1T, hTT]
  module

/-- **Leibniz for `∇` on a formal sum.** -/
lemma nab_evalL (L : List Tm) (q : ℝ × ℝ) :
    nab γ (evalL γ L) q = evalL γ (L.flatMap Tm.deriv) q := by
  induction L generalizing q with
  | nil =>
    simp only [List.flatMap_nil, evalL_nil]
    have e : evalL γ ([] : List Tm) = fun _ => (0 : E) := rfl
    unfold nab nproj; rw [e, Ds_const]; simp
  | cons τ L ih =>
    have e : evalL γ (τ :: L) = fun p => τ.eval γ p + evalL γ L p :=
      funext fun p => evalL_cons γ τ L p
    rw [e, nab_add hγ himm (sm_eval hγ himm τ) (sm_evalL hγ himm L), nab_eval hγ himm, ih,
      List.flatMap_cons, evalL_append]

omit hγ himm in
/-- `|c ⟨A, B⟩ D| ≤ |c| |A||B||D|`. -/
lemma norm_eval_le (τ : Tm) (q : ℝ × ℝ) :
    ‖τ.eval γ q‖ ≤ |(τ.c : ℝ)| * (‖Dk γ τ.a q‖ * ‖Dk γ τ.b q‖ * ‖Dk γ τ.d q‖) := by
  unfold Tm.eval
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := abs_real_inner_le_norm (Dk γ τ.a q) (Dk γ τ.b q)
  gcongr

omit hγ himm in
/-- A single product is at most the cubic sum. -/
lemma prod_le_cub {n : ℕ} (τ : Tm) (hτ : τ.a + τ.b + τ.d = n) (x t : ℝ) :
    ‖Dk γ τ.a (x, t)‖ * ‖Dk γ τ.b (x, t)‖ * ‖Dk γ τ.d (x, t)‖
      ≤ cub (fun i x t => ‖Dk γ i (x, t)‖ ^ 2) n x t := by
  unfold cub
  have hs : ∀ i, √(‖Dk γ i (x, t)‖ ^ 2) = ‖Dk γ i (x, t)‖ := fun i => Real.sqrt_sq (norm_nonneg _)
  simp only [hs]
  have hd : n - τ.a - τ.b = τ.d := by omega
  have h1 := Finset.single_le_sum (f := fun b => ‖Dk γ τ.a (x, t)‖ * ‖Dk γ b (x, t)‖
      * ‖Dk γ (n - τ.a - b) (x, t)‖) (fun b _ => by positivity)
    (Finset.mem_range.2 (show τ.b < n + 1 - τ.a by omega))
  have h2 := Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (n + 1 - a),
      ‖Dk γ a (x, t)‖ * ‖Dk γ b (x, t)‖ * ‖Dk γ (n - a - b) (x, t)‖)
    (fun a _ => Finset.sum_nonneg fun b _ => by positivity)
    (Finset.mem_range.2 (show τ.a < n + 1 by omega))
  simp only [hd] at h1
  exact h1.trans h2

omit hγ himm in
/-- `|Σ c ⟨∇^a k, ∇^b k⟩ ∇^d k| ≤ (Σ |c|) Σ_{a+b+d=n} |∇^a k||∇^b k||∇^d k|`. -/
lemma norm_evalL_le {n : ℕ} (L : List Tm) (hL : ∀ τ ∈ L, τ.a + τ.b + τ.d = n) (x t : ℝ) :
    ‖evalL γ L (x, t)‖ ≤ (L.map fun τ => |(τ.c : ℝ)|).sum
      * cub (fun i x t => ‖Dk γ i (x, t)‖ ^ 2) n x t := by
  induction L with
  | nil => simp [evalL_nil]
  | cons τ L ih =>
    rw [evalL_cons, List.map_cons, List.sum_cons, add_mul]
    have h1 := norm_eval_le (γ := γ) τ (x, t)
    have h2 := prod_le_cub (γ := γ) τ (hL τ (List.mem_cons_self ..)) x t
    have h3 := ih fun σ hσ => hL σ (List.mem_cons_of_mem _ hσ)
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (τ.c : ℝ))
    calc ‖τ.eval γ (x, t) + evalL γ L (x, t)‖ ≤ ‖τ.eval γ (x, t)‖ + ‖evalL γ L (x, t)‖ :=
          norm_add_le _ _
      _ ≤ _ := by linarith

end Curve

namespace Curve.CurveFlow
open Curve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : CurveFlow E)

lemma nab_congr_line {W W' : ℝ × ℝ → E} (hW : Sm W) (hW' : Sm W') {t : ℝ}
    (h : ∀ y, W (y, t) = W' (y, t)) (x : ℝ) : nab C.γ W (x, t) = nab C.γ W' (x, t) := by
  unfold nab nproj; rw [C.Ds_congr_line hW hW' h]

/-- **lem:evol for all orders**: `∇_t ∇^n k = ∇^{n+2} k + Q_n` on the window. -/
lemma nabt_Dk : ∀ n : ℕ, ∀ x, ∀ t ∈ Icc C.a C.b,
    nabt C.γ (Dk C.γ n) (x, t) = Dk C.γ (n + 2) (x, t) + evalL C.γ (Qs n) (x, t)
  | 0, x, t, ht => by
    show nabt C.γ (kc C.γ) (x, t) = _
    rw [C.nabt_kc ht]
    simp [Qs, evalL_cons, evalL_nil, Tm.eval, Dk]
  | n + 1, x, t, ht => by
    have hsm := C.hsm
    have him := C.himm
    have hn := sm_Dk hsm him n
    have h1 := C.nabt_nab (W := Dk C.γ n) (x := x) hn (normal_Dk hsm him n) ht
    have hsum : Sm (fun p => Dk C.γ (n + 2) p + evalL C.γ (Qs n) p) :=
      (sm_Dk hsm him _).add (sm_evalL hsm him _)
    have h2 : nab C.γ (nabt C.γ (Dk C.γ n)) (x, t)
        = nab C.γ (fun p => Dk C.γ (n + 2) p + evalL C.γ (Qs n) p) (x, t) :=
      C.nab_congr_line (sm_nabt hsm him hn) hsum (fun y => nabt_Dk n y t ht) x
    rw [nab_add hsm him (sm_Dk hsm him _) (sm_evalL hsm him _), nab_evalL hsm him] at h2
    have e1 : nab C.γ (Dk C.γ n) = Dk C.γ (n + 1) := rfl
    have e2 : nab C.γ (Dk C.γ (n + 2)) = Dk C.γ (n + 3) := rfl
    have e3 : nab C.γ (kc C.γ) = Dk C.γ 1 := rfl
    have e4 : kc C.γ = Dk C.γ 0 := rfl
    show nabt C.γ (nab C.γ (Dk C.γ n)) (x, t) = _
    rw [h1, h2, e1, e2, e3, e4]
    simp only [Qs, evalL_append, evalL_cons, evalL_nil, Tm.eval]
    push_cast
    module

end Curve.CurveFlow

namespace Curve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ × ℝ → E}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Periodicity in `x`. -/
def Per (P : ℝ) (f : ℝ × ℝ → V) : Prop := ∀ q : ℝ × ℝ, f (q.1 + P, q.2) = f q

lemma per_dv {P : ℝ} {f : ℝ × ℝ → V} (hf : Per P f) (v : ℝ × ℝ) : Per P (Dv v f) :=
  fun q => dv_periodic hf v q

lemma per_Ds {P : ℝ} (hγp : Per P γ) {f : ℝ × ℝ → V} (hf : Per P f) : Per P (Ds γ f) := fun q => by
  unfold Ds nu gx; rw [per_dv hγp _ q, per_dv hf _ q]

lemma per_Tg {P : ℝ} (hγp : Per P γ) : Per P (Tg γ) := fun q => by
  unfold Tg nu gx; rw [per_dv hγp _ q]

lemma per_nproj {P : ℝ} (hγp : Per P γ) {W : ℝ × ℝ → E} (hW : Per P W) : Per P (nproj γ W) :=
  fun q => by unfold nproj; rw [hW q, per_Tg hγp q]

lemma per_Dk {P : ℝ} (hγp : Per P γ) : ∀ n, Per P (Dk γ n)
  | 0 => per_Ds hγp (per_Tg hγp)
  | n + 1 => per_nproj hγp (per_Ds hγp (per_Dk hγp n))

end Curve

namespace Curve.CurveFlow
open Curve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : CurveFlow E)

lemma dx_eq (f : ℝ × ℝ → E) (q : ℝ × ℝ) : Dv (1, 0) f q = nu C.γ q • Ds C.γ f q := by
  unfold Ds; rw [smul_smul, mul_inv_cancel₀ (nu_ne C.hsm C.himm q), one_smul]

lemma dx_eq' (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Dv (1, 0) f q = nu C.γ q * Ds C.γ f q := by
  unfold Ds; rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (nu_ne C.hsm C.himm q), one_mul]

/-- The evolution constants `C_i = 2 Σ |c|` over `Q_i`. -/
noncomputable def Cst (i : ℕ) : ℝ := 2 * ((Qs i).map fun τ => |(τ.c : ℝ)|).sum

lemma Cst_nonneg (i : ℕ) : 0 ≤ Cst i := by
  unfold Cst
  have : 0 ≤ ((Qs i).map fun τ => |(τ.c : ℝ)|).sum :=
    List.sum_nonneg fun a ha => by
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  linarith

/-- **The data of the Bernstein–Shi argument from a curve shortening flow** with `|k|² ≤ 1` on the
window: `F_i = |∇^i k|²`. -/
noncomputable def shi (hw : Icc (0 : ℝ) 1 ⊆ Icc C.a C.b)
    (hk1 : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ‖kc C.γ (x, t)‖ ^ 2 ≤ 1) : ShiData Cst where
  P := C.P
  hP := C.hP
  ν := fun x t => nu C.γ (x, t)
  hν := fun x t _ => nu_pos C.hsm C.himm (x, t)
  F := fun i x t => ‖Dk C.γ i (x, t)‖ ^ 2
  F1 := fun i x t => 2 * ⟪Dk C.γ i (x, t), Dk C.γ (i + 1) (x, t)⟫
  F2 := fun i x t => 2 * (‖Dk C.γ (i + 1) (x, t)‖ ^ 2 + ⟪Dk C.γ i (x, t), Dk C.γ (i + 2) (x, t)⟫)
  Ft := fun i x t => 2 * ⟪Dk C.γ i (x, t), Dv (0, 1) (Dk C.γ i) (x, t)⟫
  hF := fun i x t _ => by positivity
  hF0 := fun x t ht => hk1 x t ht
  hper := fun i x t _ => by
    have := per_Dk (P := C.P) (fun q => C.hper q) i (x, t)
    simp only at this
    rw [this]
  hcont := fun i => ((sm_Dk C.hsm C.himm i).continuous.norm.pow 2).continuousOn
  hx := fun i x t _ => by
    have hD := sm_Dk C.hsm C.himm i
    have hf : Sm (fun q => ⟪Dk C.γ i q, Dk C.γ i q⟫) := hD.inner' hD
    have h := hasDerivAt_x hf x t
    have e : (fun y => ‖Dk C.γ i (y, t)‖ ^ 2) = fun y => ⟪Dk C.γ i (y, t), Dk C.γ i (y, t)⟫ :=
      funext fun y => (real_inner_self_eq_norm_sq _).symm
    rw [e]
    convert h using 1
    rw [C.dx_eq', Ds_inner_normal C.hsm C.himm hD hD (normal_Dk C.hsm C.himm i)
      (normal_Dk C.hsm C.himm i), real_inner_comm (Dk C.γ i (x, t))]
    simp only [Dk]; ring
  hxx := fun i x t _ => by
    have hD := sm_Dk C.hsm C.himm i
    have hD1 := sm_Dk C.hsm C.himm (i + 1)
    have hf : Sm (fun q => ⟪Dk C.γ i q, Dk C.γ (i + 1) q⟫) := hD.inner' hD1
    have h := (hasDerivAt_x hf x t).const_mul 2
    convert h using 1
    rw [C.dx_eq', Ds_inner_normal C.hsm C.himm hD hD1 (normal_Dk C.hsm C.himm i)
      (normal_Dk C.hsm C.himm (i + 1))]
    change _ = 2 * (nu C.γ (x, t) * (⟪Dk C.γ (i + 1) (x, t), Dk C.γ (i + 1) (x, t)⟫
      + ⟪Dk C.γ i (x, t), Dk C.γ (i + 2) (x, t)⟫))
    rw [real_inner_self_eq_norm_sq]; ring
  ht := fun i x t _ => by
    have hD := sm_Dk C.hsm C.himm i
    have hf : Sm (fun q => ⟪Dk C.γ i q, Dk C.γ i q⟫) := hD.inner' hD
    have h := (hasDerivAt_t hf x t).hasDerivWithinAt (s := Iic t)
    have e : (fun s => ‖Dk C.γ i (x, s)‖ ^ 2) = fun s => ⟪Dk C.γ i (x, s), Dk C.γ i (x, s)⟫ :=
      funext fun s => (real_inner_self_eq_norm_sq _).symm
    rw [e]
    convert h using 1
    rw [dv_inner hD hD, real_inner_comm (Dk C.γ i (x, t))]
    ring
  hevol := fun i x t ht => by
    have hsm := C.hsm
    have him := C.himm
    have hD := sm_Dk hsm him i
    have ht' : t ∈ Icc C.a C.b := hw ⟨ht.1.le, ht.2⟩
    have hDt := Dt_normal hsm him hD (normal_Dk hsm him i) (x, t)
    have hiT := normal_Dk hsm him i (x, t)
    have h1 : ⟪Dk C.γ i (x, t), Dv (0, 1) (Dk C.γ i) (x, t)⟫
        = ⟪Dk C.γ i (x, t), Dk C.γ (i + 2) (x, t)⟫ + ⟪Dk C.γ i (x, t), evalL C.γ (Qs i) (x, t)⟫ := by
      rw [hDt, C.nabt_Dk i x t ht', inner_sub_right, real_inner_smul_right, hiT, mul_zero,
        sub_zero, inner_add_right]
    have h2 : ⟪Dk C.γ i (x, t), evalL C.γ (Qs i) (x, t)⟫
        ≤ ‖Dk C.γ i (x, t)‖ * (((Qs i).map fun τ => |(τ.c : ℝ)|).sum
          * cub (fun i x t => ‖Dk C.γ i (x, t)‖ ^ 2) i x t) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_evalL_le (Qs i) (Qs_degree i) x t) (norm_nonneg _))
    have hs : √(‖Dk C.γ i (x, t)‖ ^ 2) = ‖Dk C.γ i (x, t)‖ := Real.sqrt_sq (norm_nonneg _)
    simp only [hs, Cst]
    rw [h1]
    nlinarith

/-- **thm:IE, normalised** (`M = 1`, `t₀ = 0`): if `|k|² ≤ 1` on `[0, 1]`, then
`t^n |∇^n k|² ≤ K_n` on `(0, 1]`, with `K_n` universal. -/
theorem interior_estimate_unit (n : ℕ) : ∃ K : ℝ, ∀ C : CurveFlow E, Icc (0 : ℝ) 1 ⊆ Icc C.a C.b →
    (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ‖kc C.γ (x, t)‖ ^ 2 ≤ 1) →
    ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, t ^ n * ‖Dk C.γ n (x, t)‖ ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ := shi_estimate Cst Cst_nonneg n
  exact ⟨K, fun C hw hk1 x t ht => hK (C.shi hw hk1) x t ht⟩

end Curve.CurveFlow

namespace Curve
end Curve
end Untwisting
