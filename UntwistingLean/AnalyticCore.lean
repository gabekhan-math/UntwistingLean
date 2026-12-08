import UntwistingLean.FlowFinal

/-!
# The analytic core of thm:AN, and `LevelZero` from it

`LevelZero` (FlowPatch.lean) bundles thm:AN with lem:intrinsic and the normalisation of lem:level0.
This file isolates the genuinely analytic part, `AnalyticCore`: the gauge-fixed Bishop-frame
curvature `ψ`, the speed ratio `ν` and the gauge term `ϖ`, written in arclength at time `t'`
measured from `x₀`, extend holomorphically to a polydisc of radii `c₀M^{-1/2}`, `c₀/M`, with
`|ψ|, |ψ*| ≤ C₀ M^{1/2}` and `|ν - 1| ≤ 1/4`. Everything else in `LevelZero` is proved here:
the complexified system (lem:intrinsic at real points, then the identity theorem), the real
structure, the normalisations, twistedness, and the choice of constants.

Part 1: the two-variable identity theorem on a polydisc around a real point, and the arclength
chart `chart x₀ t'`.
-/

open Set Metric Filter Topology Real

namespace Untwisting

/-- One variable: an analytic function on a disc around a real point that vanishes at the real
points of the disc vanishes on the disc. -/
lemma disc_eq_zero {g : ℂ → ℂ} {c r : ℝ} (hg : AnalyticOnNhd ℂ g (ball (c : ℂ) r))
    (h0 : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) r → g x = 0) : ∀ z ∈ ball (c : ℂ) r, g z = 0 := by
  intro z hz
  have hr : 0 < r := pos_of_mem_ball hz
  have hc : (c : ℂ) ∈ ball (c : ℂ) r := mem_ball_self hr
  have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (Complex.ofReal_injective h)
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] c, g (x : ℂ) = 0 := by
    have : ball c r ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)
    filter_upwards [this] with x hx
    refine h0 x ?_
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    exact hx
  have hfr : ∃ᶠ z in 𝓝[≠] (c : ℂ), g z = 0 := hT.frequently hev.frequently
  exact hg.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected hc hfr hz

/-- Two variables: an analytic function on a polydisc around a real point that vanishes at the
real points of the polydisc vanishes on the polydisc. -/
lemma polydisc_eq_zero {F : ℂ × ℂ → ℂ} {a b r₁ r₂ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂))
    (h0 : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂ → F (x, t) = 0) :
    ∀ p ∈ ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂, F p = 0 := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  -- real times first
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (b : ℂ) r₂ → F (z, t) = 0 := fun t ht => by
    refine disc_eq_zero (g := fun ξ => F (ξ, t)) (fun ξ hξ => ?_) (fun x hx => h0 x t ⟨hx, ht⟩) z hz
    exact (hF (ξ, t) ⟨hξ, ht⟩).comp (f := fun ξ' : ℂ => (ξ', (t : ℂ))) (analyticAt_id.prod analyticAt_const)
  refine disc_eq_zero (g := fun τ => F (z, τ)) (fun τ hτ => ?_) hreal w hw
  exact (hF (z, τ) ⟨hz, hτ⟩).comp (f := fun τ' : ℂ => (z, τ')) (analyticAt_const.prod analyticAt_id)

/-- Two analytic functions on a polydisc around a real point that agree at the real points agree. -/
lemma polydisc_eq {F G : ℂ × ℂ → ℂ} {a b r₁ r₂ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂))
    (hG : AnalyticOnNhd ℂ G (ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂))
    (h0 : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂ → F (x, t) = G (x, t)) :
    ∀ p ∈ ball (a : ℂ) r₁ ×ˢ ball (b : ℂ) r₂, F p = G p := fun p hp =>
  sub_eq_zero.1 (polydisc_eq_zero (hF.sub hG) (fun x t h => sub_eq_zero.2 (h0 x t h)) p hp)

namespace OmegaFlow
variable (Φ : OmegaFlow)

lemma L_pos {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : 0 < Φ.L r := by
  have h1 := Φ.hSper 0 r hr 1
  simp only [zero_add, Int.cast_one, one_mul] at h1
  have := Φ.strictMono_S hr (zero_lt_one : (0 : ℝ) < 1)
  simp only at this
  linarith

lemma S_continuous {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : Continuous fun x => Φ.S x r :=
  continuous_iff_continuousAt.2 fun x => (Φ.hxS x r hr).continuousAt

lemma S_surj {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) : Function.Surjective fun x => Φ.S x r := by
  have hL := Φ.L_pos hr
  have hn : ∀ n : ℤ, Φ.S n r = Φ.S 0 r + n * Φ.L r := fun n => by
    have := Φ.hSper 0 r hr n; simpa using this
  refine (Φ.S_continuous hr).surjective ?_ ?_
  · refine (Φ.strictMono_S hr).monotone.tendsto_atTop_atTop fun b => ?_
    obtain ⟨n, hn'⟩ := exists_nat_ge ((b - Φ.S 0 r) / Φ.L r)
    refine ⟨(n : ℤ), ?_⟩
    rw [hn, Int.cast_natCast]
    rw [div_le_iff₀ hL] at hn'; linarith
  · refine (Φ.strictMono_S hr).monotone.tendsto_atBot_atBot fun b => ?_
    obtain ⟨n, hn'⟩ := exists_nat_ge ((Φ.S 0 r - b) / Φ.L r)
    refine ⟨-(n : ℤ), ?_⟩
    have h := hn (-(n : ℤ)); push_cast at h ⊢; rw [h]
    rw [div_le_iff₀ hL] at hn'; linarith

/-- The arclength chart at time `t'`, measured from `x₀`: `S(chart ξ, t') = S(x₀, t') + ξ`. -/
noncomputable def chart (x0 t' : ℝ) (ξ : ℝ) : ℝ :=
  if h : t' ∈ Ico 0 Φ.ω then
    (StrictMono.orderIsoOfSurjective _ (Φ.strictMono_S h) (Φ.S_surj h)).symm (Φ.S x0 t' + ξ)
  else x0

variable {Φ}

lemma S_chart {x0 t' : ℝ} (ht : t' ∈ Ico 0 Φ.ω) (ξ : ℝ) :
    Φ.S (Φ.chart x0 t' ξ) t' = Φ.S x0 t' + ξ := by
  unfold chart; rw [dif_pos ht]
  exact (StrictMono.orderIsoOfSurjective _ (Φ.strictMono_S ht) (Φ.S_surj ht)).apply_symm_apply _

lemma chart_zero {x0 t' : ℝ} (ht : t' ∈ Ico 0 Φ.ω) : Φ.chart x0 t' 0 = x0 :=
  (Φ.strictMono_S ht).injective (by show Φ.S _ t' = Φ.S x0 t'; rw [S_chart ht, add_zero])

lemma chart_continuous {x0 t' : ℝ} (ht : t' ∈ Ico 0 Φ.ω) : Continuous (Φ.chart x0 t') := by
  have : Φ.chart x0 t' = fun ξ =>
      (StrictMono.orderIsoOfSurjective _ (Φ.strictMono_S ht) (Φ.S_surj ht)).symm (Φ.S x0 t' + ξ) := by
    funext ξ; unfold chart; rw [dif_pos ht]
  rw [this]
  exact (OrderIso.continuous _).comp (continuous_const.add continuous_id)

/-- The chart has derivative `1/ν(chart ξ, t')`: `ξ` is arclength at time `t'`. -/
lemma hasDerivAt_chart {x0 t' : ℝ} (ht : t' ∈ Ico 0 Φ.ω) (ξ : ℝ) :
    HasDerivAt (Φ.chart x0 t') (1 / Φ.ν (Φ.chart x0 t' ξ) t') ξ := by
  have hf : HasDerivAt (fun x => Φ.S x t' - Φ.S x0 t') (Φ.ν (Φ.chart x0 t' ξ) t') (Φ.chart x0 t' ξ) :=
    (Φ.hxS _ t' ht).sub_const _
  have := hf.of_local_left_inverse (chart_continuous ht).continuousAt
    (Φ.hν _ t' ht).ne' (Eventually.of_forall fun y => by show Φ.S _ t' - Φ.S x0 t' = y; rw [S_chart ht]; ring)
  rwa [inv_eq_one_div] at this

end OmegaFlow

end Untwisting
