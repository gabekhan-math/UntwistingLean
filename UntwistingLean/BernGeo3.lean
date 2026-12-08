import Mathlib
import UntwistingLean.BernGeo2
import UntwistingLean.BernMax

/-!
# Theorem 7.1 (stage (c), part 20)

`Φ_N(x, t) = ∑_{a+2b ≤ N} W_{ab}(t)² |Z_{ab}|²(x, a₀ + t)` with `W_{ab}(t) = p^a r^b t^{(a+2b)/2}/(m_a m_b)`,
`p = 1/16`, `r = 1/4096`. Its evolution (`evol_normsq`, `d/dt W² = (a+2b)/t W²`) is bounded by the
box sum of `evol_bound`, evaluated on `CurveFlow.raw`; the maximum principle `bern_max` then gives
`Φ_N ≤ 4M`.

`CurveFlow.bernstein` (**Theorem 7.1**): if `|k|² ≤ M` at the initial time `a₀ = C.a` and
`8 C_* M T ≤ 1`, `4 K_th M T ≤ 1`, `a₀ + T < C.b`, then for all `a, b` and `0 < t ≤ T`,
`p^a r^b t^{(a+2b)/2} |D^b ∇^a k|(x, a₀ + t) ≤ 2 √M m_a m_b`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Bern

/-- `W_{ab}(t)²` cut off at `a + 2b ≤ N`. -/
noncomputable def cw (N a b : ℕ) (t : ℝ) : ℝ :=
  (if a + 2 * b ≤ N then (1 : ℝ) else 0) * Wt (1 / 16) (1 / 4096) (√t) a b ^ 2

/-- Its time derivative for `t > 0`. -/
noncomputable def cwt (N a b : ℕ) (t : ℝ) : ℝ :=
  (if a + 2 * b ≤ N then (1 : ℝ) else 0)
    * (((a : ℝ) + 2 * b) / t * Wt (1 / 16) (1 / 4096) (√t) a b ^ 2)

lemma Wt_sq_sqrt (p r : ℝ) (a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Wt p r (√t) a b ^ 2 = (p ^ a * r ^ b / (mN a * mN b)) ^ 2 * t ^ (a + 2 * b) := by
  have h : (√t ^ (a + 2 * b)) ^ 2 = t ^ (a + 2 * b) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ht]
  unfold Wt
  calc (p ^ a * r ^ b * √t ^ (a + 2 * b) / (mN a * mN b)) ^ 2
      = (p ^ a * r ^ b / (mN a * mN b)) ^ 2 * (√t ^ (a + 2 * b)) ^ 2 := by ring
    _ = _ := by rw [h]

lemma hasDerivAt_Wt_sq (p r : ℝ) (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Wt p r (√t) a b ^ 2)
      (((a : ℝ) + 2 * b) / t * Wt p r (√t) a b ^ 2) t := by
  set κ := (p ^ a * r ^ b / (mN a * mN b)) ^ 2
  set n := a + 2 * b
  have h1 : HasDerivAt (fun t => κ * t ^ n) (κ * ((n : ℝ) * t ^ (n - 1))) t :=
    (hasDerivAt_pow n t).const_mul κ
  have hev : (fun t => κ * t ^ n) =ᶠ[𝓝 t] fun t => Wt p r (√t) a b ^ 2 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (Wt_sq_sqrt p r a b hs.le).symm
  refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Wt_sq_sqrt p r a b ht.le]
  have hn : ((a : ℝ) + 2 * b) = (n : ℝ) := by simp [n]
  rw [hn]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : t ^ (a + 2 * b) = t ^ m * t := by rw [show a + 2 * b = m + 1 from hm, pow_succ]
    rw [hm, Nat.add_sub_cancel, e]
    simp only [κ]
    field_simp

lemma hasDerivAt_cw (N a b : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (cw N a b) (cwt N a b t) t :=
  (hasDerivAt_Wt_sq _ _ a b ht).const_mul _

lemma continuous_cw (N a b : ℕ) : Continuous (cw N a b) := by
  unfold cw Wt
  exact continuous_const.mul ((((continuous_const.mul
    (Real.continuous_sqrt.pow _)).div_const _)).pow 2)

lemma cw_zero (N a b : ℕ) : cw N a b 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold cw
  rw [Wt_sq_sqrt _ _ a b le_rfl]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [mN]
  · simp only [h, ite_false]
    rw [zero_pow (by omega), mul_zero, mul_zero]

lemma cw_nonneg (N a b : ℕ) (t : ℝ) : 0 ≤ cw N a b t := by
  unfold cw; split_ifs <;> positivity

/-- `C_*` of Theorem 7.1 (Lean value). -/
noncomputable def Cstar : ℝ := 4 + 4 * c2 ^ 4 + KHc / 4096
/-- The smallness threshold of Theorem 7.1 (Lean value). -/
noncomputable def Kth : ℝ := 1 + KHc + KCc + c2 ^ 4

lemma Cstar_pos : 0 < Cstar := by
  unfold Cstar; have := A_nonneg.2.2.2.2.2.2.2; have := c2_pos; positivity

lemma Kth_pos : 0 < Kth := by
  unfold Kth; have := A_nonneg; have := c2_pos; obtain ⟨-, -, -, -, h1, -, -, h2⟩ := A_nonneg
  positivity

end Bern

namespace Curve
namespace CurveFlow
open Bern
variable (C : CurveFlow E3)

lemma per_iter_nabt {W : ℝ × ℝ → E3} (hW : Per C.P W) : ∀ b, Per C.P ((nabt C.γ)^[b] W)
  | 0 => hW
  | b + 1 => by
    rw [Function.iterate_succ']
    exact per_nproj (fun q => C.hper q) (per_dv (per_iter_nabt hW b) _)

lemma per_Zf (a b : ℕ) : Per C.P (C.Zf a b) := C.per_iter_nabt (per_Dk (fun q => C.hper q) a) b

/-- `|Z_{ab}|²` as a smooth scalar function. -/
noncomputable def gZ (a b : ℕ) (q : ℝ × ℝ) : ℝ := ⟪C.Zf a b q, C.Zf a b q⟫

lemma sm_gZ (a b : ℕ) : Sm (C.gZ a b) := (C.good_Zf a b).1.inner' (C.good_Zf a b).1

/-- **`Φ_N`** on `ℝ × [0, T]` (time measured from `C.a`). -/
noncomputable def PhiN (N : ℕ) (x t : ℝ) : ℝ :=
  ∑ a ∈ range (N + 3), ∑ b ∈ range (N + 3), cw N a b t * C.gZ a b (x, C.a + t)
noncomputable def PhiN1 (N : ℕ) (x t : ℝ) : ℝ :=
  ∑ a ∈ range (N + 3), ∑ b ∈ range (N + 3), cw N a b t * Ds C.γ (C.gZ a b) (x, C.a + t)
noncomputable def PhiN2 (N : ℕ) (x t : ℝ) : ℝ :=
  ∑ a ∈ range (N + 3), ∑ b ∈ range (N + 3),
    cw N a b t * Ds C.γ (Ds C.γ (C.gZ a b)) (x, C.a + t)
noncomputable def PhiNt (N : ℕ) (x t : ℝ) : ℝ :=
  ∑ a ∈ range (N + 3), ∑ b ∈ range (N + 3),
    (cwt N a b t * C.gZ a b (x, C.a + t) + cw N a b t * Pt (C.gZ a b) (x, C.a + t))

lemma PhiN_eq_nsq (N : ℕ) (x t : ℝ) :
    C.PhiN N x t = nsq (N + 3) (xt N (1 / 16) (1 / 4096) (√t)
      (fun a b => ‖C.Zf a b (x, C.a + t)‖)) := by
  unfold PhiN nsq bsum
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold cw xt gZ
  rw [real_inner_self_eq_norm_sq]
  by_cases h : a + 2 * b ≤ N
  · simp only [h, ite_true]; ring
  · simp only [h, ite_false]; ring

lemma PhiN_nonneg (N : ℕ) (x t : ℝ) : 0 ≤ C.PhiN N x t := by
  rw [PhiN_eq_nsq]; exact nsq_nonneg _ _

/-- The evolution of `Φ_N` at a point of the window, against the box sum of `evol_bound`. -/
lemma PhiN_evol (N : ℕ) {x t : ℝ} (hq : (x, C.a + t) ∈ C.Win) :
    C.PhiNt N x t - C.PhiN2 N x t
      ≤ bsum (N + 3) (fun a b => if a + 2 * b ≤ N then
        ((a : ℝ) + 2 * b) / t * xt N (1 / 16) (1 / 4096) (√t) (C.raw hq N).z a b ^ 2
        + 2 * (xt N (1 / 16) (1 / 4096) (√t) (C.raw hq N).z a b
          * (C.raw hq N).Rn (1 / 16) (1 / 4096) (√t) a b)
        - 2 * (C.raw hq N).NZ (1 / 16) (1 / 4096) (√t) a b else 0) := by
  unfold PhiNt PhiN2 bsum
  rw [← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun b _ => ?_
  have hev := evol_normsq C.hsm C.himm (C.good_Zf a b) (x, C.a + t)
  have hg : C.gZ a b = fun p => ⟪C.Zf a b p, C.Zf a b p⟫ := rfl
  rw [hg]
  set Z := C.Zf a b (x, C.a + t) with hZdef
  set R := C.Rf a b (x, C.a + t) with hRdef
  set NZv := nab C.γ (C.Zf a b) (x, C.a + t) with hNdef
  have hR : nabt C.γ (C.Zf a b) (x, C.a + t) - nab C.γ (nab C.γ (C.Zf a b)) (x, C.a + t) = R :=
    rfl
  rw [hR] at hev
  have hz : (C.raw hq N).z a b = ‖Z‖ := rfl
  have hr : (C.raw hq N).rr a b = ‖R‖ := rfl
  have hn : (C.raw hq N).nz a b = ‖NZv‖ := rfl
  unfold RawData.Rn RawData.NZ xt cw cwt
  beta_reduce
  rw [hz, hr, hn]
  set W := Wt (1 / 16) (1 / 4096) (√t) a b
  by_cases h : a + 2 * b ≤ N
  · simp only [h, ite_true, one_mul]
    have hZR := real_inner_le_norm Z R
    have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
    have e1 : ⟪Z, Z⟫ = ‖Z‖ ^ 2 := real_inner_self_eq_norm_sq Z
    have e2 : ⟪NZv, NZv⟫ = ‖NZv‖ ^ 2 := real_inner_self_eq_norm_sq NZv
    have h3 : W ^ 2 * (Pt (fun p => ⟪C.Zf a b p, C.Zf a b p⟫) (x, C.a + t)
        - Ds C.γ (Ds C.γ fun p => ⟪C.Zf a b p, C.Zf a b p⟫) (x, C.a + t))
        = W ^ 2 * (2 * ⟪Z, R⟫ - 2 * ⟪NZv, NZv⟫) := by rw [hev]
    have h4 := mul_le_mul_of_nonneg_left hZR hW2
    rw [e1]
    rw [e2] at h3
    nlinarith
  · simp only [h, ite_false, zero_mul]
    simp

/-- **Theorem 7.1** (the mixed Bernstein estimate), with the Lean constants `C_*`, `K_th`. -/
theorem bernstein {M T : ℝ} (hM : 0 < M) (hT : 0 < T) (hTb : C.a + T < C.b)
    (hTC : 8 * Cstar * M * T ≤ 1) (hTK : 4 * Kth * M * T ≤ 1)
    (hk : ∀ x, ‖kc C.γ (x, C.a)‖ ^ 2 ≤ M) (a b : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Wt (1 / 16) (1 / 4096) (√t) a b * ‖C.Zf a b (x, C.a + t)‖ ≤ 2 * √M := by
  have hsm := C.hsm; have him := C.himm
  set N := a + 2 * b
  have hWin : ∀ y, ∀ s ∈ Ioc (0 : ℝ) T, (y, C.a + s) ∈ C.Win := fun y s hs =>
    ⟨mem_univ _, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hgx : ∀ a b y s, HasDerivAt (fun y => C.gZ a b (y, s))
      (nu C.γ (y, s) * Ds C.γ (C.gZ a b) (y, s)) y := fun a b y s => by
    have := hasDerivAt_x (C.sm_gZ a b) y s
    rwa [C.dx_eq'] at this
  have hgxx : ∀ a b y s, HasDerivAt (fun y => Ds C.γ (C.gZ a b) (y, s))
      (nu C.γ (y, s) * Ds C.γ (Ds C.γ (C.gZ a b)) (y, s)) y := fun a b y s => by
    have := hasDerivAt_x (sm_Ds hsm him (C.sm_gZ a b)) y s
    rwa [C.dx_eq'] at this
  have hmax := bern_max (P := C.P) (T := T) (M := M) (Cst := Cstar) (Kth := Kth)
    (ν := fun y s => nu C.γ (y, C.a + s)) (F := C.PhiN N) (F1 := C.PhiN1 N) (F2 := C.PhiN2 N)
    (Ft := C.PhiNt N) C.hP hT.le hM Cstar_pos Kth_pos.le hTC hTK
    (fun y s _ => nu_pos hsm him _)
    (fun y s _ => by
      unfold PhiN
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have := C.per_Zf a b (y, C.a + s)
      simp only at this
      simp only [gZ, this])
    (by
      refine Continuous.continuousOn ?_
      unfold PhiN
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact ((continuous_cw N a b).comp continuous_snd).mul ((C.sm_gZ a b).continuous.comp
        (continuous_fst.prodMk (continuous_const.add continuous_snd))))
    (fun y s _ => by
      have h := HasDerivAt.fun_sum (u := range (N + 3)) fun a _ =>
        HasDerivAt.fun_sum (u := range (N + 3)) fun b _ =>
          (hgx a b y (C.a + s)).const_mul (cw N a b s)
      unfold PhiN PhiN1
      convert h using 1
      rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun b _ => by ring)
    (fun y s _ => by
      have h := HasDerivAt.fun_sum (u := range (N + 3)) fun a _ =>
        HasDerivAt.fun_sum (u := range (N + 3)) fun b _ =>
          (hgxx a b y (C.a + s)).const_mul (cw N a b s)
      unfold PhiN1 PhiN2
      convert h using 1
      rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun b _ => by ring)
    (fun y s hs => by
      have h := HasDerivAt.fun_sum (u := range (N + 3)) fun a _ =>
        HasDerivAt.fun_sum (u := range (N + 3)) fun b _ =>
          (hasDerivAt_cw N a b hs.1).mul
            ((hasDerivAt_t (C.sm_gZ a b) y (C.a + s)).comp s ((hasDerivAt_id' s).const_add C.a))
      unfold PhiN PhiNt
      refine (h.congr_deriv ?_).hasDerivWithinAt
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [mul_one]; rfl)
    (fun y => by
      unfold PhiN
      simp only [cw_zero, add_zero]
      rw [sum_eq_single 0, sum_eq_single 0]
      · simp only [and_self, ite_true, one_mul, gZ]
        rw [real_inner_self_eq_norm_sq]; exact hk y
      · intro b _ hb; simp [hb]
      · intro h; simp at h
      · intro a _ ha; simp [ha]
      · intro h; simp at h)
    (fun y s hs hpos hth => by
      have hq := hWin y s hs
      have hev := C.PhiN_evol N hq
      have hPhi := C.PhiN_eq_nsq N y s
      have hz : (fun a b => ‖C.Zf a b (y, C.a + s)‖) = (C.raw hq N).z := rfl
      rw [hz] at hPhi
      rw [hPhi] at hpos hth
      have hb := (C.raw hq N).evol_bound (K := N + 3) le_rfl hs.1 hpos (by
        unfold Kth at hth; linarith)
      rw [hPhi]
      unfold Cstar
      linarith)
  have hF := hmax x t ⟨ht.1.le, ht.2⟩
  rw [C.PhiN_eq_nsq] at hF
  have hab : a < N + 3 := by omega
  have hbb : b < N + 3 := by omega
  have hsingle : xt N (1 / 16) (1 / 4096) (√t) (fun a b => ‖C.Zf a b (x, C.a + t)‖) a b ^ 2
      ≤ nsq (N + 3) (xt N (1 / 16) (1 / 4096) (√t) (fun a b => ‖C.Zf a b (x, C.a + t)‖)) := by
    unfold nsq bsum
    have h1 := single_le_sum (f := fun b' => xt N (1 / 16) (1 / 4096) (√t)
      (fun a b => ‖C.Zf a b (x, C.a + t)‖) a b' ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hbb)
    have h2 := single_le_sum (f := fun a' => ∑ b' ∈ range (N + 3), xt N (1 / 16) (1 / 4096) (√t)
      (fun a b => ‖C.Zf a b (x, C.a + t)‖) a' b' ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.2 hab)
    exact h1.trans h2
  have hxt : xt N (1 / 16) (1 / 4096) (√t) (fun a b => ‖C.Zf a b (x, C.a + t)‖) a b
      = Wt (1 / 16) (1 / 4096) (√t) a b * ‖C.Zf a b (x, C.a + t)‖ := by
    unfold xt; simp [N]
  rw [hxt] at hsingle
  have hW0 : 0 ≤ Wt (1 / 16) (1 / 4096) (√t) a b * ‖C.Zf a b (x, C.a + t)‖ :=
    mul_nonneg (Wt_nonneg (by norm_num) (by norm_num) (Real.sqrt_nonneg _) _ _) (norm_nonneg _)
  have h4 : (Wt (1 / 16) (1 / 4096) (√t) a b * ‖C.Zf a b (x, C.a + t)‖) ^ 2 ≤ (2 * √M) ^ 2 := by
    rw [mul_pow (2 : ℝ), Real.sq_sqrt hM.le]; linarith
  exact (pow_le_pow_iff_left₀ hW0 (by positivity) two_ne_zero).1 h4

end CurveFlow
end Curve
end Untwisting
