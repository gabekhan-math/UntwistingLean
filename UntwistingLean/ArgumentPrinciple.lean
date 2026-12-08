import Mathlib

/-!
# The argument principle and Rouché's theorem on a disc

Mathlib has neither. Both are needed for `lem:zeros` and `thm:finite` (the zeros of the complex
curvature near a finite-order degenerate point).

* `zeroCount f c R`: the number of zeros of `f` in the closed disc `D̄(c, R)`, with multiplicity
  (Mathlib's divisor, summed).
* `argument_principle`: if `f` is analytic on a neighbourhood of `D̄(c, R)` and has no zeros on
  the circle, then `∮ f'/f = 2πi · zeroCount f c R`. Proof: on a slightly larger disc,
  `f = (∏ (z - u)^{n_u}) g` with `g` analytic and zero-free (`MeromorphicOn.extract_zeros_poles`),
  so `f'/f = ∑ n_u/(z - u) + g'/g` near the circle; `∮ 1/(z - u)` is `2πi` or `0`, and
  `∮ g'/g = 0` by Cauchy.
* `rouche`: if `f, g` are analytic on a neighbourhood of `D̄(c, R)` and `‖f - g‖ < ‖g‖` on the
  circle, then `zeroCount f c R = zeroCount g c R` (homotopy `g + t(f - g)`: the count is
  continuous in `t` and integer-valued).
-/

open Complex Metric Set Filter Topology MeasureTheory Real

namespace Untwisting

/-- The number of zeros of `f` in `D̄(c, R)`, counted with multiplicity. -/
noncomputable def zeroCount (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor f (closedBall c R) u

/-- An analytic function on a preconnected set, nonzero at one point, has finite order
everywhere. -/
lemma order_ne_top_of_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : f z₀ ≠ 0) (u : ℂ) (hu : u ∈ U) :
    meromorphicOrderAt f u ≠ ⊤ := by
  intro htop
  rw [(hf u hu).meromorphicOrderAt_eq] at htop
  have h1 : analyticOrderAt f u = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm] at htop
    simp at htop
  have h2 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hu (analyticOrderAt_eq_top.mp h1)
  exact h0 (h2 hz₀)

/-- The derivative of `∏_{u ∈ S} (w - u)^{n_u}` away from the `u`. -/
lemma hasDerivAt_prod_pow (S : Finset ℂ) (n : ℂ → ℕ) {z : ℂ} (hz : ∀ u ∈ S, z ≠ u) :
    HasDerivAt (fun w => ∏ u ∈ S, (w - u) ^ n u)
      ((∏ u ∈ S, (z - u) ^ n u) * ∑ u ∈ S, (n u : ℂ) / (z - u)) z := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert a S ha ih =>
    have hza : z - a ≠ 0 := sub_ne_zero.2 (hz a (Finset.mem_insert_self a S))
    have ih' := ih (fun u hu => hz u (Finset.mem_insert_of_mem hu))
    have h1 : HasDerivAt (fun w => (w - a) ^ n a) ((n a : ℂ) * (z - a) ^ (n a - 1) * 1) z :=
      ((hasDerivAt_id' z).sub_const a).pow (n a)
    have h2 := h1.mul ih'
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine h2.congr_deriv ?_
    have e : (n a : ℂ) * (z - a) ^ (n a - 1) = (z - a) ^ n a * ((n a : ℂ) / (z - a)) := by
      rcases Nat.eq_zero_or_pos (n a) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ : ∃ m, n a = m + 1 := ⟨n a - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ]
        push_cast
        field_simp
    rw [mul_one, e]
    ring

/-- `∮ (z - u)⁻¹` is `0` for `u` outside the closed disc. -/
lemma integral_sub_inv_of_notMem_closedBall {c u : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hu : u ∉ closedBall c R) : (∮ z in C(c, R), (z - u)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c R, z - u ≠ 0 := fun z hz h => hu (sub_eq_zero.1 h ▸ hz)
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun z hz => ?_
  exact ((differentiableAt_id.sub_const u).inv (hne z (ball_subset_closedBall hz.1)))

/-- The argument principle on a disc. -/
theorem argument_principle {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hne : ∀ z ∈ sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), deriv f z / f z) = 2 * π * I * zeroCount f c R := by
  classical
  -- a slightly larger disc on which `f` is still analytic
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) (fun x hx => hf x hx)
  rw [cthickening_closedBall hδ.le hR.le] at hsub
  set R' := δ + R with hR'
  have hRR' : R < R' := by linarith
  set CB' := closedBall c R'
  have hf' : AnalyticOnNhd ℂ f CB' := fun z hz => hsub hz
  have hsphere : ∀ z ∈ sphere c R, z ∈ CB' := fun z hz =>
    closedBall_subset_closedBall hRR'.le (sphere_subset_closedBall hz)
  have hball : ∀ z ∈ closedBall c R, z ∈ CB' := fun z hz =>
    closedBall_subset_closedBall hRR'.le hz
  set D' := MeromorphicOn.divisor f CB'
  have hz₀ : c + R ∈ sphere c R := by
    simp [abs_of_pos hR]
  have horder := order_ne_top_of_ne_zero hf' (convex_closedBall c R').isPreconnected
    (hsphere _ hz₀) (hne _ hz₀)
  have hfin : D'.support.Finite := D'.finiteSupport (isCompact_closedBall c R')
  obtain ⟨g, hg, hg0, hfg⟩ := hf'.meromorphicOn.extract_zeros_poles
    (fun u => horder u u.2) hfin
  -- the factor `P`
  set S := hfin.toFinset
  set n : ℂ → ℕ := fun u => (D' u).toNat
  have hD'nn : ∀ u, 0 ≤ D' u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u
  have hn : ∀ u, ((n u : ℕ) : ℂ) = (D' u : ℂ) := fun u => by
    simp only [n]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hD'nn u)]
  set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ n u
  have hP : (∏ᶠ u, (· - u) ^ D' u) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · funext z
      simp only [Finset.prod_apply, Pi.pow_apply, P]
      apply Finset.prod_congr rfl
      intro u _
      simp only [n]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hD'nn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Set.Finite.coe_toFinset]
      intro h0
      apply hu
      rw [h0]
      funext z
      simp
  rw [hP] at hfg
  -- the zeros are off the circle
  have hS : ∀ u ∈ S, u ∉ sphere c R := by
    intro u hu hus
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hu
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf' (hsphere u hus),
      analyticOrderAt_eq_zero.2 (Or.inr (hne u hus))] at hu
    simp at hu
  -- `f = P g` near the circle
  have hloc : ∀ z ∈ sphere c R, f =ᶠ[𝓝 z] fun w => P w * g w := by
    intro z hz
    have hzCB := hsphere z hz
    have hint : CB' ∈ 𝓝 z := closedBall_mem_nhds_of_mem (by
      rw [mem_ball, mem_sphere.1 hz]; exact hRR')
    have h1 : f =ᶠ[𝓝[≠] z] fun w => P w * g w := by
      have hc := (mem_codiscreteWithin_iff_forall_mem_nhdsWithin.1 hfg) z hzCB
      have hle : 𝓝[≠] z ≤ 𝓝[CB' \ {z}] z := by
        apply nhdsWithin_le_of_mem
        have := inter_mem_nhdsWithin ({z}ᶜ) hint
        rwa [inter_comm] at this
      filter_upwards [hle hc] with w hw
      simpa using hw
    have hPc : ContinuousAt P z :=
      (continuous_finsetProd S fun u _ => (continuous_id.sub continuous_const).pow _).continuousAt
    exact ((hf z (sphere_subset_closedBall hz)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hPc.mul (hg z hzCB).continuousAt)).1 h1
  -- the logarithmic derivative on the circle
  have hlog : EqOn (fun z => deriv f z / f z)
      (fun z => (∑ u ∈ S, (D' u : ℂ) * (z - u)⁻¹) + deriv g z / g z) (sphere c R) := by
    intro z hz
    have hzCB := hsphere z hz
    have hzS : ∀ u ∈ S, z ≠ u := fun u hu h => hS u hu (h ▸ hz)
    have hd : HasDerivAt (fun w => P w * g w) _ z :=
      (hasDerivAt_prod_pow S n hzS).mul (hg z hzCB).differentiableAt.hasDerivAt
    have e1 : deriv f z = deriv (fun w => P w * g w) z := (hloc z hz).deriv_eq
    have e2 : f z = P z * g z := (hloc z hz).eq_of_nhds
    simp only
    rw [e1, hd.deriv, e2]
    have hP0 : P z ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hzS u hu))
    have hg0' : g z ≠ 0 := hg0 ⟨z, hzCB⟩
    have hsum : ∑ u ∈ S, (n u : ℂ) / (z - u) = ∑ u ∈ S, (D' u : ℂ) * (z - u)⁻¹ :=
      Finset.sum_congr rfl fun u _ => by rw [hn u, div_eq_mul_inv]
    rw [hsum]
    field_simp
    simp only [P]
    ring
  rw [circleIntegral.integral_congr hR.le hlog]
  -- integrate term by term
  have hcu : ∀ u ∈ S, ContinuousOn (fun z => (D' u : ℂ) * (z - u)⁻¹) (sphere c R) :=
    fun u hu => continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz h => hS u hu (sub_eq_zero.1 h ▸ hz))
  have hgd : ContinuousOn (fun z => deriv g z / g z) (closedBall c R) := by
    intro z hz
    exact ((hg z (hball z hz)).deriv.continuousAt.div (hg z (hball z hz)).continuousAt
      (hg0 ⟨z, hball z hz⟩)).continuousWithinAt
  rw [circleIntegral.integral_add
    ((continuousOn_finsetSum S hcu).circleIntegrable hR.le)
    ((hgd.mono sphere_subset_closedBall).circleIntegrable hR.le),
    circleIntegral.integral_fun_sum (fun u hu => (hcu u hu).circleIntegrable hR.le)]
  have hg_int : (∮ z in C(c, R), deriv g z / g z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty hgd
      fun z hz => ((hg z (hball z (ball_subset_closedBall hz.1))).deriv.differentiableAt.div
        (hg z (hball z (ball_subset_closedBall hz.1))).differentiableAt
        (hg0 ⟨z, hball z (ball_subset_closedBall hz.1)⟩))
  rw [hg_int, add_zero]
  have hterm : ∀ u ∈ S, (∮ z in C(c, R), (D' u : ℂ) * (z - u)⁻¹)
      = 2 * π * I * ((if u ∈ ball c R then D' u else 0 : ℤ) : ℂ) := by
    intro u hu
    rw [circleIntegral.integral_const_mul]
    by_cases hb : u ∈ ball c R
    · rw [circleIntegral.integral_sub_inv_of_mem_ball hb, if_pos hb]; ring
    · have hcb : u ∉ closedBall c R := fun h => by
        rcases (mem_closedBall.1 h).lt_or_eq with h' | h'
        · exact hb (mem_ball.2 h')
        · exact hS u hu (mem_sphere.2 h')
      rw [integral_sub_inv_of_notMem_closedBall hR.le hcb, if_neg hb]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  -- the count
  have hcount : zeroCount f c R = ∑ u ∈ S, if u ∈ ball c R then D' u else 0 := by
    unfold zeroCount
    have hval : ∀ u ∈ ball c R,
        MeromorphicOn.divisor f (closedBall c R) u = D' u := fun u hu => by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf (ball_subset_closedBall hu),
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf' (hball u (ball_subset_closedBall hu))]
    have hzero : ∀ u, u ∉ ball c R → MeromorphicOn.divisor f (closedBall c R) u = 0 := by
      intro u hb
      by_cases hcb : u ∈ closedBall c R
      · have hus : u ∈ sphere c R := by
          rcases (mem_closedBall.1 hcb).lt_or_eq with h' | h'
          · exact absurd (mem_ball.2 h') hb
          · exact mem_sphere.2 h'
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hcb, analyticOrderAt_eq_zero.2 (Or.inr (hne u hus))]
        simp
      · by_contra h
        exact hcb ((MeromorphicOn.divisor f (closedBall c R)).supportWithinDomain h)
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · apply Finset.sum_congr rfl
      intro u _
      by_cases hb : u ∈ ball c R
      · rw [if_pos hb, hval u hb]
      · rw [if_neg hb, hzero u hb]
    · intro u hu
      rw [Function.mem_support] at hu
      have hb : u ∈ ball c R := by
        by_contra hb; exact hu (hzero u hb)
      rw [Set.Finite.coe_toFinset, Function.mem_support, ← hval u hb]
      exact hu
  rw [hcount]
  push_cast
  rfl

/-- No integer is `1/2`. -/
lemma int_ne_half (m : ℤ) : (m : ℝ) ≠ 1 / 2 := by
  intro h
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-- Rouché's theorem on a disc: if `‖f - g‖ < ‖g‖` on the circle, then `f` and `g` have the same
number of zeros in the disc. Proof: the zero count of `g + t(f - g)`, `t ∈ [0, 1]`, is
`(2πi)⁻¹ ∮ (g + t(f-g))'/(g + t(f-g))` (`argument_principle`), which is continuous in `t` and
integer-valued, hence constant. -/
theorem rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hfg : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) : zeroCount f c R = zeroCount g c R := by
  set F : ℝ → ℂ → ℂ := fun t z => g z + (t : ℂ) * (f z - g z)
  have hF : ∀ t, AnalyticOnNhd ℂ (F t) (closedBall c R) := fun t z hz =>
    (hg z hz).add (analyticAt_const.mul ((hf z hz).sub (hg z hz)))
  have hFne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere c R, F t z ≠ 0 := by
    intro t ht z hz h
    have hgz : g z = -((t : ℂ) * (f z - g z)) := by
      simp only [F] at h; linear_combination h
    have e : ‖g z‖ = t * ‖f z - g z‖ :=
      calc ‖g z‖ = ‖-((t : ℂ) * (f z - g z))‖ := congrArg norm hgz
        _ = t * ‖f z - g z‖ := by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h1 : ‖g z‖ ≤ ‖f z - g z‖ := by
      nlinarith [norm_nonneg (f z - g z), ht.2]
    linarith [hfg z hz]
  have hdF : ∀ t, ∀ z ∈ closedBall c R,
      deriv (F t) z = deriv g z + (t : ℂ) * (deriv f z - deriv g z) := by
    intro t z hz
    exact ((hg z hz).differentiableAt.hasDerivAt.add
      (((hf z hz).differentiableAt.hasDerivAt.sub
        (hg z hz).differentiableAt.hasDerivAt).const_mul (t : ℂ))).deriv
  -- the clamped parameter and the integral
  set cl : ℝ → ℝ := fun t => max 0 (min t 1)
  have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcl' : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by
    simp only [cl, min_eq_left ht.2, max_eq_right ht.1]
  set H : ℝ → ℂ → ℂ := fun t z =>
    (deriv g z + (cl t : ℂ) * (deriv f z - deriv g z)) / (g z + (cl t : ℂ) * (f z - g z))
  set J : ℝ → ℂ := fun t => ∮ z in C(c, R), H t z
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, J t = 2 * π * I * zeroCount (F t) c R := by
    intro t ht
    rw [← argument_principle hR (hF t) (hFne t ht)]
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    simp only [H, hcl' t ht, hdF t z (sphere_subset_closedBall hz), F]
  -- continuity of `J`
  have hcont : ∀ {φ : ℂ → ℂ}, (∀ z ∈ closedBall c R, AnalyticAt ℂ φ z) →
      Continuous fun θ : ℝ => φ (circleMap c R θ) := fun {φ} hφ =>
    continuous_iff_continuousAt.2 fun θ =>
      (hφ _ (sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))).continuousAt.comp
        (continuous_circleMap c R).continuousAt
  have cg := hcont hg
  have cf := hcont hf
  have cg' := hcont fun z hz => (hg z hz).deriv
  have cf' := hcont fun z hz => (hf z hz).deriv
  have ccl : Continuous fun p : ℝ × ℝ => ((cl p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_fst.min continuous_const))
  have hJc : Continuous J := by
    have hd : Continuous fun p : ℝ × ℝ => deriv (circleMap c R) p.2 := by
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
    have hnum : Continuous fun p : ℝ × ℝ => deriv g (circleMap c R p.2)
        + ((cl p.1 : ℝ) : ℂ) * (deriv f (circleMap c R p.2) - deriv g (circleMap c R p.2)) :=
      (cg'.comp continuous_snd).add (ccl.mul ((cf'.comp continuous_snd).sub
        (cg'.comp continuous_snd)))
    have hden : Continuous fun p : ℝ × ℝ => g (circleMap c R p.2)
        + ((cl p.1 : ℝ) : ℂ) * (f (circleMap c R p.2) - g (circleMap c R p.2)) :=
      (cg.comp continuous_snd).add (ccl.mul ((cf.comp continuous_snd).sub
        (cg.comp continuous_snd)))
    have hden0 : ∀ p : ℝ × ℝ, g (circleMap c R p.2)
        + ((cl p.1 : ℝ) : ℂ) * (f (circleMap c R p.2) - g (circleMap c R p.2)) ≠ 0 :=
      fun p => hFne (cl p.1) (hcl p.1) _ (circleMap_mem_sphere c hR.le p.2)
    have hint : Continuous fun p : ℝ × ℝ =>
        deriv (circleMap c R) p.2 • H p.1 (circleMap c R p.2) := hd.smul (hnum.div hden hden0)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint 0 (2 * π)
  -- the real part of `J/(2πi)` is the zero count
  set r : ℝ → ℝ := fun t => (J t / (2 * π * I)).re
  have hrc : Continuous r := Complex.continuous_re.comp (hJc.div_const _)
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, r t = zeroCount (F t) c R := by
    intro t ht
    simp only [r, hJ t ht]
    rw [mul_div_cancel_left₀ _ h2pi]
    simp
  have hF0 : F 0 = g := by funext z; simp [F]
  have hF1 : F 1 = f := by funext z; simp [F]
  have hr0 : r 0 = zeroCount g c R := by rw [hr 0 ⟨le_rfl, zero_le_one⟩, hF0]
  have hr1 : r 1 = zeroCount f c R := by rw [hr 1 ⟨zero_le_one, le_rfl⟩, hF1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `zeroCount f < zeroCount g`
    have hmem : ((zeroCount f c R : ℝ) + 1 / 2) ∈ Icc (r 1) (r 0) := by
      rw [hr0, hr1]
      have : (zeroCount f c R : ℝ) + 1 ≤ zeroCount g c R := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc' zero_le_one hrc.continuousOn hmem
    rw [hr t ht] at hrt
    apply int_ne_half (zeroCount (F t) c R - zeroCount f c R)
    push_cast
    linarith
  · have hmem : ((zeroCount g c R : ℝ) + 1 / 2) ∈ Icc (r 0) (r 1) := by
      rw [hr0, hr1]
      have : (zeroCount g c R : ℝ) + 1 ≤ zeroCount f c R := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc zero_le_one hrc.continuousOn hmem
    rw [hr t ht] at hrt
    apply int_ne_half (zeroCount (F t) c R - zeroCount g c R)
    push_cast
    linarith

/-- A zero count that is not `0` gives a zero in the closed disc. -/
lemma exists_zero_of_zeroCount_ne_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (h : zeroCount f c R ≠ 0) :
    ∃ u ∈ closedBall c R, f u = 0 := by
  by_contra hno
  push Not at hno
  apply h
  unfold zeroCount
  have : ∀ u, MeromorphicOn.divisor f (closedBall c R) u = 0 := by
    intro u
    by_cases hu : u ∈ closedBall c R
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu,
        analyticOrderAt_eq_zero.2 (Or.inr (hno u hu))]
      simp
    · by_contra h'
      exact hu ((MeromorphicOn.divisor f (closedBall c R)).supportWithinDomain h')
  simp [this]

/-- A function without zeros in the closed disc has zero count `0`. -/
lemma zeroCount_eq_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hno : ∀ u ∈ closedBall c R, f u ≠ 0) : zeroCount f c R = 0 := by
  by_contra h
  obtain ⟨u, hu, hu0⟩ := exists_zero_of_zeroCount_ne_zero hf h
  exact hno u hu hu0

/-- A simple zero: `(z - w) h(z)` with `h` zero-free on the disc and `w` inside has zero count
`1`. -/
lemma zeroCount_simple {h : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) (hh0 : ∀ z ∈ closedBall c R, h z ≠ 0)
    (hw : w ∈ ball c R) : zeroCount (fun z => (z - w) * h z) c R = 1 := by
  have hwz : ∀ z ∈ sphere c R, z - w ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero] at h0
    rw [h0, mem_sphere] at hz
    rw [mem_ball] at hw
    linarith
  have hf : AnalyticOnNhd ℂ (fun z => (z - w) * h z) (closedBall c R) := fun z hz =>
    ((analyticAt_id.sub analyticAt_const).mul (hh z hz))
  have hne : ∀ z ∈ sphere c R, (z - w) * h z ≠ 0 := fun z hz =>
    mul_ne_zero (hwz z hz) (hh0 z (sphere_subset_closedBall hz))
  have hAP := argument_principle hR hf hne
  have heq : EqOn (fun z => deriv (fun z => (z - w) * h z) z / ((z - w) * h z))
      (fun z => (z - w)⁻¹ + deriv h z / h z) (sphere c R) := by
    intro z hz
    have hd : HasDerivAt (fun z => (z - w) * h z) (1 * h z + (z - w) * deriv h z) z :=
      ((hasDerivAt_id' z).sub_const w).mul
        (hh z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt
    simp only
    rw [hd.deriv]
    have h1 := hwz z hz
    have h2 := hh0 z (sphere_subset_closedBall hz)
    field_simp
  rw [circleIntegral.integral_congr hR.le heq] at hAP
  have hc1 : ContinuousOn (fun z => (z - w)⁻¹) (sphere c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hwz
  have hc2 : ContinuousOn (fun z => deriv h z / h z) (closedBall c R) := fun z hz =>
    ((hh z hz).deriv.continuousAt.div (hh z hz).continuousAt (hh0 z hz)).continuousWithinAt
  rw [circleIntegral.integral_add (hc1.circleIntegrable hR.le)
    ((hc2.mono sphere_subset_closedBall).circleIntegrable hR.le),
    circleIntegral.integral_sub_inv_of_mem_ball hw,
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty hc2
      fun z hz => ((hh z (ball_subset_closedBall hz.1)).deriv.differentiableAt.div
        (hh z (ball_subset_closedBall hz.1)).differentiableAt
        (hh0 z (ball_subset_closedBall hz.1))), add_zero] at hAP
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : ((zeroCount (fun z => (z - w) * h z) c R : ℤ) : ℂ) = 1 := by
    have := hAP.symm
    rw [mul_comm] at this
    exact (mul_eq_right₀ h2pi).1 (by rw [mul_comm] at this ⊢; simpa [mul_comm] using this)
  exact_mod_cast this

/-- Factorisation on a disc: if `f` is analytic on a neighbourhood of `D̄(c, R)` with no zeros on
the circle, then near every point of the closed disc `f = ∏_{u ∈ S} (z - u)^{n_u} · g`, where the
`u ∈ S` lie in the open disc, `g` is analytic and zero-free on the closed disc, and
`∑ n_u = zeroCount f c R`. -/
theorem factor_disc {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hne : ∀ z ∈ sphere c R, f z ≠ 0) :
    ∃ (S : Finset ℂ) (n : ℂ → ℕ) (g : ℂ → ℂ), (∀ u ∈ S, u ∈ ball c R ∧ 0 < n u) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      (∀ z ∈ closedBall c R, f =ᶠ[𝓝 z] fun w => (∏ u ∈ S, (w - u) ^ n u) * g w) ∧
      zeroCount f c R = ∑ u ∈ S, (n u : ℤ) := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) (fun x hx => hf x hx)
  rw [cthickening_closedBall hδ.le hR.le] at hsub
  set R' := δ + R with hR'
  have hRR' : R < R' := by linarith
  set CB' := closedBall c R'
  have hf' : AnalyticOnNhd ℂ f CB' := fun z hz => hsub hz
  have hball : ∀ z ∈ closedBall c R, z ∈ CB' := fun z hz =>
    closedBall_subset_closedBall hRR'.le hz
  set D' := MeromorphicOn.divisor f CB'
  have hz₀ : c + R ∈ sphere c R := by simp [abs_of_pos hR]
  have horder := order_ne_top_of_ne_zero hf' (convex_closedBall c R').isPreconnected
    (hball _ (sphere_subset_closedBall hz₀)) (hne _ hz₀)
  have hfin : D'.support.Finite := D'.finiteSupport (isCompact_closedBall c R')
  obtain ⟨g, hg, hg0, hfg⟩ := hf'.meromorphicOn.extract_zeros_poles
    (fun u => horder u u.2) hfin
  set S' := hfin.toFinset
  set n : ℂ → ℕ := fun u => (D' u).toNat
  have hD'nn : ∀ u, 0 ≤ D' u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u
  have hP : (∏ᶠ u, (· - u) ^ D' u) = fun z => ∏ u ∈ S', (z - u) ^ n u := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S')]
    · funext z
      simp only [Finset.prod_apply, Pi.pow_apply]
      apply Finset.prod_congr rfl
      intro u _
      simp only [n]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hD'nn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Set.Finite.coe_toFinset]
      intro h0
      apply hu
      rw [h0]
      funext z
      simp
  rw [hP] at hfg
  -- split the zeros into those inside the disc and those outside
  set S := S'.filter (· ∈ ball c R)
  set So := S'.filter (· ∉ ball c R)
  have hSo : ∀ u ∈ So, u ∉ closedBall c R := by
    intro u hu hcb
    obtain ⟨huS', hub⟩ := Finset.mem_filter.1 hu
    have hus : u ∈ sphere c R := by
      rcases (mem_closedBall.1 hcb).lt_or_eq with h' | h'
      · exact absurd (mem_ball.2 h') hub
      · exact mem_sphere.2 h'
    rw [Set.Finite.mem_toFinset, Function.mem_support,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hf' (hball u hcb),
      analyticOrderAt_eq_zero.2 (Or.inr (hne u hus))] at huS'
    simp at huS'
  set g' : ℂ → ℂ := fun w => (∏ u ∈ So, (w - u) ^ n u) * g w
  have hsplit : ∀ w, (∏ u ∈ S', (w - u) ^ n u) * g w = (∏ u ∈ S, (w - u) ^ n u) * g' w := by
    intro w
    simp only [g', S, So]
    rw [← Finset.prod_filter_mul_prod_filter_not S' (· ∈ ball c R)]
    ring
  refine ⟨S, n, g', fun u hu => ⟨(Finset.mem_filter.1 hu).2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.1 hu).1
    rw [Set.Finite.mem_toFinset, Function.mem_support] at this
    simp only [n]
    have h1 := hD'nn u
    omega
  · intro z hz
    have hpoly : Differentiable ℂ (fun w => ∏ u ∈ So, (w - u) ^ n u) :=
      Differentiable.fun_finsetProd fun u _ => (differentiable_id.sub_const u).pow _
    show AnalyticAt ℂ (fun w => (∏ u ∈ So, (w - u) ^ n u) * g w) z
    exact (hpoly.analyticAt z).mul (hg z (hball z hz))
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, hball z hz⟩)
    exact sub_ne_zero.2 fun h => hSo u hu (h ▸ hz)
  · intro z hz
    have hzCB := hball z hz
    have hint : CB' ∈ 𝓝 z := closedBall_mem_nhds_of_mem (by
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.1 hz) hRR')
    have h1 : f =ᶠ[𝓝[≠] z] fun w => (∏ u ∈ S', (w - u) ^ n u) * g w := by
      have hc := (mem_codiscreteWithin_iff_forall_mem_nhdsWithin.1 hfg) z hzCB
      have hle : 𝓝[≠] z ≤ 𝓝[CB' \ {z}] z := by
        apply nhdsWithin_le_of_mem
        have := inter_mem_nhdsWithin ({z}ᶜ) hint
        rwa [inter_comm] at this
      filter_upwards [hle hc] with w hw
      simpa using hw
    have hPc : ContinuousAt (fun w => ∏ u ∈ S', (w - u) ^ n u) z :=
      (continuous_finsetProd S' fun u _ =>
        (continuous_id.sub continuous_const).pow _).continuousAt
    have h2 := ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hPc.mul (hg z hzCB).continuousAt)).1 h1
    filter_upwards [h2] with w hw
    rw [hw]
    exact hsplit w
  · -- the count
    unfold zeroCount
    have hval : ∀ u ∈ ball c R,
        MeromorphicOn.divisor f (closedBall c R) u = D' u := fun u hu => by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf (ball_subset_closedBall hu),
        MeromorphicOn.AnalyticOnNhd.divisor_apply hf' (hball u (ball_subset_closedBall hu))]
    have hzero : ∀ u, u ∉ ball c R → MeromorphicOn.divisor f (closedBall c R) u = 0 := by
      intro u hb
      by_cases hcb : u ∈ closedBall c R
      · have hus : u ∈ sphere c R := by
          rcases (mem_closedBall.1 hcb).lt_or_eq with h' | h'
          · exact absurd (mem_ball.2 h') hb
          · exact mem_sphere.2 h'
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hcb,
          analyticOrderAt_eq_zero.2 (Or.inr (hne u hus))]
        simp
      · by_contra h
        exact hcb ((MeromorphicOn.divisor f (closedBall c R)).supportWithinDomain h)
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [hval u (Finset.mem_filter.1 hu).2]
      simp only [n]
      rw [Int.toNat_of_nonneg (hD'nn u)]
    · intro u hu
      rw [Function.mem_support] at hu
      have hb : u ∈ ball c R := by
        by_contra hb; exact hu (hzero u hb)
      rw [Finset.coe_filter]
      refine ⟨?_, hb⟩
      rw [Set.Finite.mem_toFinset, Function.mem_support, ← hval u hb]
      exact hu

end Untwisting
