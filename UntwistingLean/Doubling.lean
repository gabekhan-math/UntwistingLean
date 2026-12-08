import UntwistingLean.MinPrinciple
import UntwistingLean.OmegaFlowBase

/-!
# The doubling time of the curvature

If `κ² ≤ m` at time `t`, then `κ² ≤ 8m` on `[t, t + 1/(8m)]`, and `t + 1/(8m) < ω` (`doubling`).
Proof: the maximum principle for `κ_t = κ_ss + κ³ - κτ² ≤ κ_ss + κ³`, against the strict
supersolution `Y(s) = a(1 - 2a²cs)^{-1/2}` of `Y' = cY³`, `a² = 5m/4`, `c = 5/4`.

* `first_touch_min`: the first-touching argument with the touching condition "a spatial minimum
  with value `0`" (no second spatial derivative needed);
* `kss_nonpos_of_max`: at a spatial maximum of `κ`, `κ_s = 0` and `κ_ss ≤ 0`.
-/

open Set Filter Topology

namespace Untwisting

variable {z zt : ℝ → ℝ → ℝ} {P T : ℝ}

/-- The first-touching argument, with the touching condition "a spatial minimum with value `0`". -/
theorem first_touch_min (hP : 0 < P) (hT : 0 ≤ T)
    (hper : ∀ x, ∀ t ∈ Icc 0 T, z (x + P) t = z x t)
    (hcont : ContinuousOn (Function.uncurry z) (univ ×ˢ Icc 0 T))
    (hzt : ∀ x, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun t => z x t) (zt x t) (Iic t) t)
    (hinit : ∀ x, 0 < z x 0)
    (htouch : ∀ x, ∀ t ∈ Ioc 0 T, z x t = 0 → (∀ y, 0 ≤ z y t) → 0 < zt x t) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 < z x t := by
  have hperiodic : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => z x t) P :=
    fun t ht x => hper x t ht
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, t₁, ht₁, hz₁⟩ := hcon
  set S := {t ∈ Icc 0 T | ∃ x ∈ Icc 0 P, z x t ≤ 0}
  have hS : t₁ ∈ S := by
    obtain ⟨y, hy, hyz⟩ := (hperiodic t₁ ht₁).exists_mem_Ico₀ hP x₁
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
  have hpos_before : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x, 0 < z x t := by
    intro t ht htt x
    by_contra hneg
    push Not at hneg
    obtain ⟨y, hy, hyz⟩ := (hperiodic t ht).exists_mem_Ico₀ hP x
    have : t ∈ S := ⟨ht, y, Ico_subset_Icc_self hy, by rw [show z y t = z x t from hyz.symm]; exact hneg⟩
    exact absurd (csInf_le hbdd this) (not_le.mpr htt)
  have ht₀pos : 0 < t₀ := by
    rcases ht₀0.eq_or_lt with h | h
    · rw [← h] at hx₀; exact absurd (hinit x₀) (not_lt.mpr hx₀)
    · exact h
  have hcont_t : ∀ x, ContinuousWithinAt (fun t => z x t) (Ico 0 t₀) t₀ := by
    intro x
    have : ContinuousWithinAt (Function.uncurry z) (univ ×ˢ Icc 0 T) (x, t₀) :=
      hcont (x, t₀) ⟨mem_univ _, ht₀0, ht₀T⟩
    have h2 := this.comp (f := fun t => (x, t)) (continuousWithinAt_const.prodMk
      continuousWithinAt_id) (fun t (ht : t ∈ Ico 0 t₀) => ⟨mem_univ _, ht.1, (ht.2.le.trans ht₀T)⟩)
    exact h2.mono_of_mem_nhdsWithin self_mem_nhdsWithin
  have hge : ∀ x, 0 ≤ z x t₀ := by
    intro x
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀pos.ne]
      exact right_mem_Icc.mpr ht₀0
    exact ge_of_tendsto (hcont_t x) (eventually_nhdsWithin_of_forall fun t ht =>
      (hpos_before t ⟨ht.1, ht.2.le.trans ht₀T⟩ ht.2 x).le)
  have hz0 : z x₀ t₀ = 0 := le_antisymm hx₀ (hge x₀)
  have hpos := htouch x₀ t₀ ⟨ht₀pos, ht₀T⟩ hz0 hge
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

/-- At a spatial maximum of `g` with `g' = ν h`, `h' = ν k`, `ν > 0`: `h = 0` and `k ≤ 0`. -/
lemma second_order_max {g h k ν : ℝ → ℝ} {x₀ : ℝ} (hν : ∀ x, 0 < ν x)
    (hg : ∀ x, HasDerivAt g (ν x * h x) x) (hh : ∀ x, HasDerivAt h (ν x * k x) x)
    (hmax : ∀ x, g x ≤ g x₀) : h x₀ = 0 ∧ k x₀ ≤ 0 := by
  have hloc : IsLocalMax g x₀ := Eventually.of_forall hmax
  have h0 : ν x₀ * h x₀ = 0 := hloc.hasDerivAt_eq_zero (hg x₀)
  have hh0 : h x₀ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (hν x₀).ne'
    · exact h
  refine ⟨hh0, ?_⟩
  by_contra hk
  push Not at hk
  -- `h` increases strictly just to the right of `x₀`, so `g` does too
  have hd : 0 < ν x₀ * k x₀ := mul_pos (hν x₀) hk
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hh x₀)
  have hev : ∀ᶠ y in 𝓝[≠] x₀, 0 < slope h x₀ y := hslope.eventually (lt_mem_nhds hd)
  have hev' : ∀ᶠ y in 𝓝[>] x₀, 0 < h y := by
    have := hev.filter_mono (nhdsWithin_mono x₀ (fun y (hy : y ∈ Ioi x₀) =>
      (ne_of_gt hy : y ≠ x₀)))
    filter_upwards [this, self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field, hh0, sub_zero] at hy
    have hyx' : x₀ < y := hyx
    exact (div_pos_iff_of_pos_right (by linarith)).1 hy
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev'
  set b := (x₀ + u) / 2
  have hu' : x₀ < u := hu
  have hb : x₀ < b := by simp only [b]; linarith
  have hbpos : ∀ y ∈ Ioo x₀ b, 0 < h y := fun y hy =>
    hsub ⟨hy.1, by have := hy.2; simp only [b] at this; linarith⟩
  -- `g` strictly increasing on `[x₀, b]`
  have hmono : StrictMonoOn g (Icc x₀ b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ => (hg y).continuousAt.continuousWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hg y).deriv]
    exact mul_pos (hν y) (hbpos y hy)
  have := hmono ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  linarith [hmax b]

namespace OmegaFlow
variable (Φ : OmegaFlow)

/-- The barrier `Y(s) = a/√(1 - βs)` and its derivative `aβ/(2(1 - βs)√(1 - βs))`. -/
lemma barrier_deriv {a β s : ℝ} (hs : 0 < 1 - β * s) :
    HasDerivAt (fun s => a / √(1 - β * s)) (a * β / (2 * (1 - β * s) * √(1 - β * s))) s := by
  have h1 : HasDerivAt (fun s => 1 - β * s) (-β) s := by
    simpa using ((hasDerivAt_id s).const_mul β).const_sub 1
  have h2 := h1.sqrt hs.ne'
  have hq : 0 < √(1 - β * s) := Real.sqrt_pos.2 hs
  have h3 := (hasDerivAt_const s a).div h2 hq.ne'
  refine h3.congr_deriv ?_
  have hsq : √(1 - β * s) ^ 2 = 1 - β * s := Real.sq_sqrt hs.le
  field_simp
  rw [hsq]; ring

/-- **The barrier comparison**: if `κ² ≤ m` at time `t`, then `κ² ≤ 8m` on `[t, t + T']` for every
`T' ≤ 1/(8m)` with `t + T' < ω`. -/
theorem barrier {t m T' : ℝ} (ht : t ∈ Ico 0 Φ.ω) (hm : 0 < m) (hκ : ∀ x, Φ.κ x t ^ 2 ≤ m)
    (hT0 : 0 ≤ T') (hT : T' ≤ 1 / (8 * m)) (hTω : t + T' < Φ.ω) :
    ∀ x, ∀ s ∈ Icc 0 T', Φ.κ x (t + s) ^ 2 ≤ 8 * m := by
  set a := √(5 * m / 4) with ha
  set β := 25 * m / 8 with hβ
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 5 * m / 4 := Real.sq_sqrt (by positivity)
  have hβs : ∀ s ∈ Icc 0 T', 39 / 64 ≤ 1 - β * s := fun s hs => by
    have : β * s ≤ β * (1 / (8 * m)) := mul_le_mul_of_nonneg_left (hs.2.trans hT) (by positivity)
    have e : β * (1 / (8 * m)) = 25 / 64 := by simp only [hβ]; field_simp; ring
    linarith
  set Y : ℝ → ℝ := fun s => a / √(1 - β * s)
  set Y' : ℝ → ℝ := fun s => a * β / (2 * (1 - β * s) * √(1 - β * s))
  have hY0 : ∀ s ∈ Icc 0 T', 0 < Y s := fun s hs => by
    have := hβs s hs; simp only [Y]; exact div_pos ha0 (Real.sqrt_pos.2 (by linarith))
  -- `Y' = (5/4) Y³`
  have hYY : ∀ s ∈ Icc 0 T', Y' s = 5 / 4 * Y s ^ 3 := fun s hs => by
    have h1 := hβs s hs
    have hq : 0 < √(1 - β * s) := Real.sqrt_pos.2 (by linarith)
    have hsq : √(1 - β * s) ^ 2 = 1 - β * s := Real.sq_sqrt (by linarith)
    simp only [Y, Y']
    rw [div_pow, show (√(1 - β * s)) ^ 3 = (1 - β * s) * √(1 - β * s) by rw [pow_succ, hsq]]
    rw [show a ^ 3 = a * a ^ 2 by ring, ha2, hβ]
    field_simp
    ring
  have hY2 : ∀ s ∈ Icc 0 T', Y s ^ 2 ≤ 8 * m := fun s hs => by
    have h1 := hβs s hs
    simp only [Y]
    rw [div_pow, ha2, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - β * s by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  -- the comparison function
  set z : ℝ → ℝ → ℝ := fun x s => Y s - Φ.κ x (t + s)
  set zt : ℝ → ℝ → ℝ := fun x s => Y' s - (Φ.κss x (t + s) + Φ.κ x (t + s) ^ 3
    - Φ.κ x (t + s) * Φ.τ x (t + s) ^ 2)
  have hmemω : ∀ s ∈ Icc 0 T', t + s ∈ Ico 0 Φ.ω := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
  have hpos := first_touch_min (z := z) (zt := zt) (P := 1) (T := T') one_pos hT0
    (fun x s hs => by
      simp only [z]
      have := (Φ.hper x (t + s) (hmemω s hs) 1).1; push_cast at this; rw [this])
    (by
      intro p hp
      have hY : ContinuousWithinAt Y (Icc 0 T') p.2 := by
        have h1 := hβs p.2 hp.2
        exact ((barrier_deriv (a := a) (β := β) (by linarith : 0 < 1 - β * p.2)).continuousAt).continuousWithinAt
      have hk : ContinuousWithinAt (fun q : ℝ × ℝ => Φ.κ q.1 (t + q.2)) (univ ×ˢ Icc 0 T') p := by
        have hcomp := Φ.hcκ.comp (f := fun q : ℝ × ℝ => (q.1, t + q.2))
          (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
          (fun q (hq : q ∈ univ ×ˢ Icc 0 T') => ⟨mem_univ _, hmemω q.2 hq.2⟩)
        exact hcomp p hp
      exact (hY.comp continuousWithinAt_snd (fun q (hq : q ∈ univ ×ˢ Icc 0 T') => hq.2)).sub hk)
    (fun x s hs => by
      have hsI : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2⟩
      have hY := barrier_deriv (a := a) (β := β) (s := s) (by linarith [hβs s hsI])
      have hk := Φ.hF2κ x (t + s) ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
      have hk' : HasDerivAt (fun s => Φ.κ x (t + s)) (Φ.κss x (t + s) + Φ.κ x (t + s) ^ 3
          - Φ.κ x (t + s) * Φ.τ x (t + s) ^ 2) s := by
        have := hk.comp s ((hasDerivAt_id s).const_add t)
        exact this.congr_deriv (mul_one _)
      exact (hY.sub hk').hasDerivWithinAt)
    (fun x => by
      simp only [z, add_zero]
      have h0 : Y 0 = a := by simp only [Y, mul_zero, sub_zero, Real.sqrt_one, div_one]
      rw [h0]
      have hk0 := Φ.hκ x t ht
      have : Φ.κ x t ^ 2 < a ^ 2 := by rw [ha2]; linarith [hκ x]
      nlinarith)
    (fun x s hs hz hmin => by
      have hsI : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2⟩
      have hr := hmemω s hsI
      -- `κ(x, t+s) = Y(s)` is a spatial maximum
      have hmax : ∀ y, Φ.κ y (t + s) ≤ Φ.κ x (t + s) := fun y => by
        have h1 := hmin y; simp only [z] at hz h1; linarith
      obtain ⟨-, hss⟩ := second_order_max (g := fun y => Φ.κ y (t + s)) (h := fun y => Φ.κs y (t + s))
        (k := fun y => Φ.κss y (t + s)) (ν := fun y => Φ.ν y (t + s)) (fun y => Φ.hν y _ hr)
        (fun y => Φ.hxκ y _ hr) (fun y => Φ.hxκs y _ hr) hmax
      have hκY : Φ.κ x (t + s) = Y s := by simp only [z] at hz; linarith
      have hYp := hY0 s hsI
      simp only [zt]
      rw [hYY s hsI, hκY]
      have : 0 ≤ Y s * Φ.τ x (t + s) ^ 2 := by positivity
      nlinarith [pow_pos hYp 3])
  intro x s hs
  have h1 := hpos x s hs
  simp only [z] at h1
  have hk0 := Φ.hκ x (t + s) (hmemω s hs)
  have := hY2 s hs
  nlinarith

/-- **The doubling time**: if `κ² ≤ m` on `[0, t]`, then `t + 1/(8m) < ω` and `κ² ≤ 8m` on
`[0, t + 1/(8m)]`. -/
theorem doubling {t m : ℝ} (ht : t ∈ Ico 0 Φ.ω) (hm : 0 < m)
    (hκ : ∀ x, ∀ r ∈ Icc 0 t, Φ.κ x r ^ 2 ≤ m) :
    t + 1 / (8 * m) < Φ.ω ∧ ∀ x, ∀ r ∈ Icc 0 (t + 1 / (8 * m)), Φ.κ x r ^ 2 ≤ 8 * m := by
  have hκt : ∀ x, Φ.κ x t ^ 2 ≤ m := fun x => hκ x t ⟨ht.1, le_rfl⟩
  -- below `ω`, the bound holds
  have hbound : ∀ x, ∀ r ∈ Ico 0 Φ.ω, r ≤ t + 1 / (8 * m) → Φ.κ x r ^ 2 ≤ 8 * m := by
    intro x r hr hrt
    rcases le_total r t with h | h
    · have := hκ x r ⟨hr.1, h⟩; linarith
    · have := Φ.barrier ht hm hκt (T' := r - t) (by linarith) (by linarith) (by linarith [hr.2]) x
        (r - t) ⟨by linarith, le_rfl⟩
      rwa [show t + (r - t) = r by ring] at this
  have hω : t + 1 / (8 * m) < Φ.ω := by
    by_contra hω
    push Not at hω
    obtain ⟨x, r, hr, hC⟩ := Φ.hsing (√(8 * m) + 1)
    have h1 := hbound x r hr (by linarith [hr.2])
    have h2 : Φ.κ x r ≤ √(8 * m) := Real.le_sqrt_of_sq_le h1
    linarith
  exact ⟨hω, fun x r hr => hbound x r ⟨hr.1, lt_of_le_of_lt hr.2 hω⟩ hr.2⟩

end OmegaFlow

end Untwisting
