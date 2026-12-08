import Mathlib

/-!
# The minimum principle and `lem:tau`

`lem:tau`: while `κ > 0`, the torsion solves a linear parabolic equation
`τ_t = a τ_xx + b τ_x + c τ` (in a material coordinate `x`, periodic in `x`, with `a ≥ 0`), whose
zeroth-order coefficient `c = 𝒱` is bounded below. So `τ > 0` initially gives `τ > 0` for all
later times: twistedness cannot be lost while `κ > 0`, and the first failure is an inflection.

* `second_deriv_nonneg_of_min`: at a global minimum, `f'' ≥ 0`;
* `first_touch`: if a periodic function, positive at time `0`, satisfies `z_t > 0` at every
  first-touching point (`z = 0`, `z_x = 0`, `z_xx ≥ 0`, positive before), then it stays positive;
* `torsion_positive`: `τ ≥ (m/2) e^{-μt} > 0`, with `m = min τ(·,0)` and `μ > C`, `c ≥ -C`.
-/

open Set Filter Topology

namespace Untwisting

/-- At a global minimum, `f'' ≥ 0`. -/
lemma second_deriv_nonneg_of_min {f f' : ℝ → ℝ} {x f''x : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' f''x x) (hmin : ∀ y, f x ≤ f y) : 0 ≤ f''x := by
  by_contra hneg
  push Not at hneg
  have hdf : deriv f = f' := funext fun y => (hf y).deriv
  have hloc : IsLocalMin f x := Filter.Eventually.of_forall hmin
  have h0 : deriv f x = 0 := hloc.deriv_eq_zero
  have h2 : deriv (deriv f) x = f''x := by rw [hdf]; exact hf'.deriv
  have hmax : IsLocalMax f x :=
    isLocalMax_of_deriv_deriv_neg (by rw [h2]; exact hneg) h0 (hf x).continuousAt
  -- a local max that is a global min: `f` is locally constant, so `f'' = 0`
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax] with y hy using le_antisymm hy (hmin y)
  have : deriv (deriv f) x = 0 := by
    have h1 : deriv f =ᶠ[𝓝 x] deriv (fun _ : ℝ => f x) := hconst.deriv
    rw [h1.deriv_eq]; simp
  linarith

variable {z zx zxx zt : ℝ → ℝ → ℝ} {P T : ℝ}

/-- The first-touching argument. -/
theorem first_touch (hP : 0 < P) (hT : 0 ≤ T)
    (hper : ∀ x t, z (x + P) t = z x t)
    (hcont : ContinuousOn (Function.uncurry z) (univ ×ˢ Icc 0 T))
    (hzx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x => z x t) (zx x t) x)
    (hzxx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x => zx x t) (zxx x t) x)
    (hzt : ∀ x, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun t => z x t) (zt x t) (Iic t) t)
    (hinit : ∀ x, 0 < z x 0)
    (htouch : ∀ x, ∀ t ∈ Ioc 0 T, z x t = 0 → zx x t = 0 → 0 ≤ zxx x t → 0 < zt x t) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 < z x t := by
  have hperiodic : ∀ t, Function.Periodic (fun x => z x t) P := fun t x => hper x t
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, t₁, ht₁, hz₁⟩ := hcon
  -- the set of bad times, with `x` restricted to one period
  set S := {t ∈ Icc 0 T | ∃ x ∈ Icc 0 P, z x t ≤ 0}
  have hS : t₁ ∈ S := by
    obtain ⟨y, hy, hyz⟩ := (hperiodic t₁).exists_mem_Ico₀ hP x₁
    exact ⟨ht₁, y, Ico_subset_Icc_self hy, by rw [show z y t₁ = z x₁ t₁ from hyz.symm]; exact hz₁⟩
  have hSclosed : IsClosed S := by
    set K := (Icc 0 P ×ˢ Icc 0 T) ∩ Function.uncurry z ⁻¹' Iic 0
    have hKc : IsClosed K :=
      (hcont.mono (prod_mono (subset_univ _) le_rfl)).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKc
      inter_subset_left
    have : S = Prod.snd '' K := by
      ext t; constructor
      · rintro ⟨ht, x, hx, hxz⟩; exact ⟨(x, t), ⟨⟨hx, ht⟩, hxz⟩, rfl⟩
      · rintro ⟨⟨x, t'⟩, ⟨⟨hx, ht⟩, hxz⟩, rfl⟩; exact ⟨ht, x, hx, hxz⟩
    rw [this]
    exact (hK.image continuous_snd).isClosed
  set t₀ := sInf S
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have ht₀S : t₀ ∈ S := hSclosed.csInf_mem ⟨t₁, hS⟩ hbdd
  obtain ⟨⟨ht₀0, ht₀T⟩, x₀, -, hx₀⟩ := ht₀S
  -- `t₀ > 0`, and before `t₀` the function is positive
  have hpos_before : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x, 0 < z x t := by
    intro t ht htt x
    by_contra hneg
    push Not at hneg
    obtain ⟨y, hy, hyz⟩ := (hperiodic t).exists_mem_Ico₀ hP x
    have : t ∈ S := ⟨ht, y, Ico_subset_Icc_self hy, by rw [show z y t = z x t from hyz.symm]; exact hneg⟩
    exact absurd (csInf_le hbdd this) (not_le.mpr htt)
  have ht₀pos : 0 < t₀ := by
    rcases ht₀0.eq_or_lt with h | h
    · rw [← h] at hx₀; exact absurd (hinit x₀) (not_lt.mpr hx₀)
    · exact h
  -- at time `t₀` the function is `≥ 0`, by continuity from the left
  have hcont_t : ∀ x, ContinuousWithinAt (fun t => z x t) (Ico 0 t₀) t₀ := by
    intro x
    have : ContinuousWithinAt (Function.uncurry z) (univ ×ˢ Icc 0 T) (x, t₀) :=
      hcont (x, t₀) ⟨mem_univ _, ht₀0, ht₀T⟩
    have h2 := this.comp (f := fun t => (x, t)) (continuousWithinAt_const.prodMk
      continuousWithinAt_id) (fun t (ht : t ∈ Ico 0 t₀) => ⟨mem_univ _, ht.1, (ht.2.le.trans ht₀T)⟩)
    exact h2.mono_of_mem_nhdsWithin self_mem_nhdsWithin
  have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀pos.ne]
    exact right_mem_Icc.mpr ht₀0
  have hge : ∀ x, 0 ≤ z x t₀ := by
    intro x
    exact ge_of_tendsto (hcont_t x) (eventually_nhdsWithin_of_forall fun t ht =>
      (hpos_before t ⟨ht.1, ht.2.le.trans ht₀T⟩ ht.2 x).le)
  have hz0 : z x₀ t₀ = 0 := le_antisymm hx₀ (hge x₀)
  -- spatial minimum at `x₀`
  have hmin : ∀ y, z x₀ t₀ ≤ z y t₀ := fun y => by rw [hz0]; exact hge y
  have ht₀I : t₀ ∈ Icc 0 T := ⟨ht₀0, ht₀T⟩
  have hzx0 : zx x₀ t₀ = 0 := by
    have : IsLocalMin (fun x => z x t₀) x₀ := Eventually.of_forall hmin
    exact this.hasDerivAt_eq_zero (hzx t₀ ht₀I x₀)
  have hzxx0 : 0 ≤ zxx x₀ t₀ :=
    second_deriv_nonneg_of_min (hzx t₀ ht₀I) (hzxx t₀ ht₀I x₀) hmin
  have hpos := htouch x₀ t₀ ⟨ht₀pos, ht₀T⟩ hz0 hzx0 hzxx0
  -- but the left time derivative is `≤ 0`
  have hderiv := hzt x₀ t₀ ⟨ht₀pos, ht₀T⟩
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  rw [Iic_diff_right] at hslope
  have hle : zt x₀ t₀ ≤ 0 := by
    apply le_of_tendsto hslope
    filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
    rw [slope_def_field, hz0, sub_zero]
    have := hpos_before t ⟨ht.1.le, ht.2.le.trans ht₀T⟩ ht.2 x₀
    exact div_nonpos_of_nonneg_of_nonpos this.le (by linarith [ht.2])
  linarith

/-- `lem:tau`: the torsion stays positive while it solves `τ_t = a τ_xx + b τ_x + c τ` with
`a ≥ 0` and `c ≥ -C`. In fact `τ(x,t) ≥ (m/2) e^{-(C+1)t}`, where `m = min τ(·,0)`. -/
theorem torsion_positive {τ τx τxx τt a b c : ℝ → ℝ → ℝ} {C m : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hper : ∀ x t, τ (x + P) t = τ x t)
    (hcont : ContinuousOn (Function.uncurry τ) (univ ×ˢ Icc 0 T))
    (hτx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x => τ x t) (τx x t) x)
    (hτxx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x => τx x t) (τxx x t) x)
    (hτt : ∀ x, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun t => τ x t) (τt x t) (Iic t) t)
    (hpde : ∀ x, ∀ t ∈ Ioc 0 T, τt x t = a x t * τxx x t + b x t * τx x t + c x t * τ x t)
    (ha : ∀ x, ∀ t ∈ Ioc 0 T, 0 ≤ a x t) (hc : ∀ x, ∀ t ∈ Ioc 0 T, -C ≤ c x t)
    (hm : 0 < m) (hinit : ∀ x, m ≤ τ x 0) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 < τ x t := by
  set μ := max C 0 + 1
  have hμ : 0 < μ := by positivity
  set w : ℝ → ℝ → ℝ := fun x t => τ x t - m / 2 * Real.exp (-μ * t)
  have hexp : ∀ t, HasDerivAt (fun t => m / 2 * Real.exp (-μ * t))
      (m / 2 * (Real.exp (-μ * t) * (-μ))) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul (-μ)).exp).const_mul (m / 2)
    simpa using this
  have hw := first_touch (z := w) (zx := τx) (zxx := τxx)
    (zt := fun x t => τt x t - m / 2 * (Real.exp (-μ * t) * (-μ))) hP hT
    (fun x t => by simp only [w, hper])
    (hcont.sub (by
      apply Continuous.continuousOn
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))))
    (fun t ht x => (hτx t ht x).sub_const _)
    hτxx
    (fun x t ht => (hτt x t ht).sub (hexp t).hasDerivWithinAt)
    (fun x => by simp only [w, mul_zero, Real.exp_zero, mul_one]; linarith [hinit x])
    (fun x t ht hw0 hwx hwxx => by
      -- at a touching point, `τ = (m/2) e^{-μt}`, `τ_x = 0`, `τ_xx ≥ 0`
      simp only [w] at hw0
      have hτv : τ x t = m / 2 * Real.exp (-μ * t) := by linarith
      rw [hpde x t ht, hwx, hτv]
      have hE : 0 < Real.exp (-μ * t) := Real.exp_pos _
      have h1 : 0 ≤ a x t * τxx x t := mul_nonneg (ha x t ht) hwxx
      have h2 : -C ≤ c x t := hc x t ht
      have h3 : C < μ := by simp only [μ]; linarith [le_max_left C 0]
      nlinarith [mul_pos (by positivity : 0 < m / 2 * Real.exp (-μ * t)) (by linarith : 0 < c x t + μ)])
  intro x t ht
  have := hw x t ht
  simp only [w] at this
  have : 0 < m / 2 * Real.exp (-μ * t) := by positivity
  linarith

end Untwisting
