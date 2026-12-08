import Mathlib
import UntwistingLean.FutureGap
import UntwistingLean.WindowLemma

/-!
# The Duhamel formula for the heat equation on `ℝ`

For a bounded classical solution of `u_t = u_yy + f` on `ℝ × [0, h]` (with `u_y`, `u_yy`, `f` bounded
and continuous),
`u(0, h) = ∫ G_h(y) u(y, 0) dy + ∫_0^h ∫ G_{h-r}(y) f(y, r) dy dr`.

This is the solution formula used in `lem:lin` (b) and the model's future-gap formula
(`FutureGap.lean`, which took it as the definition of the model's gap).

Proof. Put `Φ(r) = ∫ G_{h-r}(y) u(y, r) dy`. After the substitution `y = √(h-r) w`,
`Φ(r) = ∫ G_1(w) u(√(h-r) w, r) dw`, which is continuous on all of `[0, h]` by dominated
convergence, with `Φ(h) = u(0, h)`. On `(0, h)` we differentiate under the integral sign: the kernel
solves `∂_s G = ∂_y² G`, and two integrations by parts (`∫ G v'' = ∫ G'' v`) cancel the `u_yy` term,
so `Φ'(r) = ∫ G_{h-r} f(·, r)`. The fundamental theorem of calculus finishes the proof.
-/

open MeasureTheory Real Set Filter Topology

namespace Untwisting

/-- `∂_y G_s`. -/
noncomputable def heatKernel1 (s y : ℝ) : ℝ := -(y / (2 * s)) * heatKernel s y

/-- `∂_y² G_s = ∂_s G_s`. -/
noncomputable def heatKernel2 (s y : ℝ) : ℝ := (y ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s y

lemma heatKernel_nonneg (s y : ℝ) : 0 ≤ heatKernel s y := by
  unfold heatKernel; positivity

lemma hasDerivAt_heatKernel_y (s y : ℝ) :
    HasDerivAt (heatKernel s) (heatKernel1 s y) y := by
  unfold heatKernel1 heatKernel
  have h1 : HasDerivAt (fun y : ℝ => -(1 / (4 * s)) * y ^ 2) (-(1 / (4 * s)) * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul (-(1 / (4 * s)))
  have := h1.exp.div_const (√(4 * π * s))
  convert this using 1
  rw [one_div, mul_inv]
  field_simp
  ring

lemma hasDerivAt_heatKernel1_y (s y : ℝ) :
    HasDerivAt (heatKernel1 s) (heatKernel2 s y) y := by
  have h := ((hasDerivAt_id' y).div_const (2 * s)).neg.mul (hasDerivAt_heatKernel_y s y)
  show HasDerivAt (fun y => -(y / (2 * s)) * heatKernel s y) _ y
  exact h.congr_deriv (by simp only [Pi.neg_apply]; unfold heatKernel1 heatKernel2; ring)

/-- The heat equation `∂_s G_s = ∂_y² G_s`. -/
lemma hasDerivAt_heatKernel_s {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun s => heatKernel s y) (heatKernel2 s y) s := by
  have he : (fun s : ℝ => -(1 / (4 * s)) * y ^ 2) = fun s => -(y ^ 2 / 4) * s⁻¹ := by
    funext s; rw [one_div, mul_inv]; ring
  have h1 : HasDerivAt (fun s : ℝ => -(1 / (4 * s)) * y ^ 2) (-(y ^ 2 / 4) * -(s ^ 2)⁻¹) s := by
    rw [he]; exact (hasDerivAt_inv hs.ne').const_mul _
  have hR : HasDerivAt (fun s : ℝ => √(4 * π * s)) (1 / (2 * √(4 * π * s)) * (4 * π)) s := by
    have := (Real.hasDerivAt_sqrt (by positivity : (4 * π * s) ≠ 0)).comp s
      ((hasDerivAt_id' s).const_mul (4 * π))
    exact this.congr_deriv (by ring)
  have hR0 : √(4 * π * s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have := h1.exp.div hR hR0
  unfold heatKernel2 heatKernel
  convert this using 1
  have hR2 : √(4 * π * s) ^ 2 = 4 * π * s := Real.sq_sqrt (by positivity)
  have hπ : 0 < π := pi_pos
  field_simp
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 4 * s * π by positivity)]
  ring

lemma heatKernel_le {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (y : ℝ) :
    heatKernel s y ≤ exp (-(1 / (4 * b)) * y ^ 2) / √(4 * π * a) := by
  unfold heatKernel
  have hs : 0 < s := ha.trans_le has
  apply div_le_div₀ (by positivity)
  · apply exp_le_exp.2
    have : 1 / (4 * b) ≤ 1 / (4 * s) := one_div_le_one_div_of_le (by positivity) (by linarith)
    nlinarith [sq_nonneg y]
  · exact Real.sqrt_pos.2 (by positivity)
  · exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])

lemma abs_heatKernel2_le {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (y : ℝ) :
    |heatKernel2 s y| ≤ (y ^ 2 / (4 * a ^ 2) + 1 / (2 * a)) * heatKernel s y := by
  unfold heatKernel2
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg s y)]
  apply mul_le_mul_of_nonneg_right _ (heatKernel_nonneg s y)
  have hs : 0 < s := ha.trans_le has
  have h1 : y ^ 2 / (4 * s ^ 2) ≤ y ^ 2 / (4 * a ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
  have h2 : 1 / (2 * s) ≤ 1 / (2 * a) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 0 ≤ y ^ 2 / (4 * s ^ 2) := by positivity
  have h4 : 0 ≤ 1 / (2 * s) := by positivity
  rw [abs_le]; constructor <;> linarith

lemma integrable_heatKernel1 {s : ℝ} (hs : 0 < s) : Integrable (heatKernel1 s) := by
  have := ((integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * s))).div_const
    (√(4 * π * s))).const_mul (-(1 / (2 * s)))
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [heatKernel1, heatKernel]; ring

lemma integrable_heatKernel2 {s : ℝ} (hs : 0 < s) : Integrable (heatKernel2 s) := by
  have h1 := ((gauss_sq_integrable (by positivity : 0 < 1 / (4 * s))).div_const
    (√(4 * π * s))).const_mul (1 / (4 * s ^ 2))
  have h2 := (integrable_heatKernel hs).const_mul (1 / (2 * s))
  refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
  simp only [heatKernel2, heatKernel, Pi.sub_apply]; ring

/-- Bounded, a.e.-strongly measurable functions times an integrable kernel. -/
lemma integrable_kernel_mul {k v : ℝ → ℝ} {B : ℝ} (hk : Integrable k)
    (hv : AEStronglyMeasurable v) (hB : ∀ y, |v y| ≤ B) : Integrable (fun y => k y * v y) :=
  hk.mul_bdd hv (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)

/-- Two integrations by parts: `∫ G_s v'' = ∫ (∂_y² G_s) v` for bounded `v, v', v''`. -/
theorem integral_heatKernel_mul_dd {s B : ℝ} (hs : 0 < s) {v v' v'' : ℝ → ℝ}
    (hv : ∀ y, HasDerivAt v (v' y) y) (hv' : ∀ y, HasDerivAt v' (v'' y) y)
    (hB : ∀ y, |v y| ≤ B ∧ |v' y| ≤ B ∧ |v'' y| ≤ B) :
    ∫ y, heatKernel s y * v'' y = ∫ y, heatKernel2 s y * v y := by
  have mv : AEStronglyMeasurable v :=
    (continuous_iff_continuousAt.2 fun y => (hv y).continuousAt).aestronglyMeasurable
  have mv' : AEStronglyMeasurable v' :=
    (continuous_iff_continuousAt.2 fun y => (hv' y).continuousAt).aestronglyMeasurable
  have mv'' : AEStronglyMeasurable v'' := by
    have : v'' = deriv v' := funext fun y => (hv' y).deriv.symm
    rw [this]; exact (measurable_deriv v').aestronglyMeasurable
  have i1 := integrable_kernel_mul (integrable_heatKernel hs) mv'' fun y => (hB y).2.2
  have i2 := integrable_kernel_mul (integrable_heatKernel1 hs) mv' fun y => (hB y).2.1
  have i3 := integrable_kernel_mul (integrable_heatKernel hs) mv' fun y => (hB y).2.1
  have i4 := integrable_kernel_mul (integrable_heatKernel2 hs) mv fun y => (hB y).1
  have i5 := integrable_kernel_mul (integrable_heatKernel1 hs) mv fun y => (hB y).1
  have step1 : ∫ y, heatKernel s y * v'' y = -∫ y, heatKernel1 s y * v' y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hasDerivAt_heatKernel_y s y)
      (fun y _ => hv' y) i1 i2 i3
  have step2 : ∫ y, heatKernel1 s y * v' y = -∫ y, heatKernel2 s y * v y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hasDerivAt_heatKernel1_y s y)
      (fun y _ => hv y) i2 i4 i5
  rw [step1, step2, neg_neg]

lemma continuous_heatKernel (s : ℝ) : Continuous (heatKernel s) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_heatKernel_y s y).continuousAt

lemma continuous_heatKernel2 (s : ℝ) : Continuous (heatKernel2 s) :=
  continuous_iff_continuousAt.2 fun y => by
    unfold heatKernel2
    exact (by fun_prop : Continuous fun y : ℝ => y ^ 2 / (4 * s ^ 2) - 1 / (2 * s)).continuousAt.mul
      (continuous_heatKernel s).continuousAt

lemma heatKernel_scale {s : ℝ} (hs : 0 < s) (w : ℝ) :
    heatKernel s (√s * w) = heatKernel 1 w / √s := by
  unfold heatKernel
  have e1 : -(1 / (4 * s)) * (√s * w) ^ 2 = -(1 / (4 * 1)) * w ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]; field_simp
  rw [e1, Real.sqrt_mul (by positivity) s]
  simp only [mul_one]
  rw [div_div]

/-- The substitution `y = √s w`. -/
lemma integral_heatKernel_scale {s : ℝ} (hs : 0 < s) (v : ℝ → ℝ) :
    ∫ y, heatKernel s y * v y = ∫ w, heatKernel 1 w * v (√s * w) := by
  have key := Measure.integral_comp_mul_left (fun y => heatKernel s y * v y) (√s)
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have e : (fun w => heatKernel 1 w * v (√s * w))
      = fun w => √s * (heatKernel s (√s * w) * v (√s * w)) := by
    funext w; rw [heatKernel_scale hs]; field_simp
  rw [e, integral_const_mul, key, abs_of_pos (inv_pos.2 hs'), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs'.ne', one_mul]

/-- Dominated convergence for the rescaled functional: continuity on all of `[0, h]`. -/
lemma continuousOn_scaled {h B : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |g y r| ≤ B) :
    ContinuousOn (fun r => ∫ w, heatKernel 1 w * g (√(h - r) * w) r) (Icc 0 h) := by
  have hpath : ∀ w, Continuous (fun r : ℝ => (√(h - r) * w, r)) := fun w =>
    ((continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const).prodMk
      continuous_id
  refine continuousOn_of_dominated (bound := fun w => heatKernel 1 w * B) (fun r hr => ?_)
    (fun r hr => Eventually.of_forall fun w => ?_)
    ((integrable_heatKernel one_pos).mul_const B) (Eventually.of_forall fun w => ?_)
  · have : Continuous fun w => g (√(h - r) * w) r :=
      hg.comp_continuous ((continuous_const.mul continuous_id).prodMk continuous_const)
        (fun w => ⟨mem_univ _, hr⟩)
    exact ((continuous_heatKernel 1).mul this).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg 1 w)]
    exact mul_le_mul_of_nonneg_left (hB _ r hr) (heatKernel_nonneg 1 w)
  · exact continuousOn_const.mul (hg.comp (hpath w).continuousOn
      (fun r hr => ⟨mem_univ _, hr⟩))

set_option maxHeartbeats 4000000 in
/-- **Duhamel's formula** at the point `0`: for a bounded classical solution of
`u_t = u_yy + f` on `ℝ × [0, h]`,
`u(0, h) = ∫ G_h u(·, 0) + ∫_0^h ∫ G_{h-r} f(·, r) dr`. -/
theorem duhamel {h B : ℝ} (hh : 0 < h) {u uy uyy f : ℝ → ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => u y r) (uy y r) y)
    (huy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => uy y r) (uyy y r) y)
    (hut : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => u y r) (uyy y r + f y r) r)
    (hcu : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 h))
    (hcf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |u y r| ≤ B ∧ |uy y r| ≤ B ∧ |uyy y r| ≤ B ∧ |f y r| ≤ B) :
    u 0 h = (∫ y, heatKernel h y * u y 0) + ∫ r in (0 : ℝ)..h, ∫ y, heatKernel (h - r) y * f y r := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl, hh.le⟩).1
  have cu : ∀ r ∈ Icc 0 h, Continuous fun y => u y r := fun r hr =>
    continuous_iff_continuousAt.2 fun y => (hu r hr y).continuousAt
  have cf : ∀ r ∈ Icc 0 h, Continuous fun y => f y r := fun r hr =>
    hcf.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨mem_univ _, hr⟩)
  have mUyy : ∀ r ∈ Icc 0 h, AEStronglyMeasurable fun y => uyy y r := fun r hr => by
    have : (fun y => uyy y r) = deriv fun y => uy y r := funext fun y => (huy r hr y).deriv.symm
    rw [this]; exact (measurable_deriv _).aestronglyMeasurable
  -- the rescaled functionals
  set Φ : ℝ → ℝ := fun r => ∫ w, heatKernel 1 w * u (√(h - r) * w) r
  set Ψ : ℝ → ℝ := fun r => ∫ w, heatKernel 1 w * f (√(h - r) * w) r
  have hΦc : ContinuousOn Φ (Icc 0 h) := continuousOn_scaled hcu fun y r hr => (hB y r hr).1
  have hΨc : ContinuousOn Ψ (Icc 0 h) := continuousOn_scaled hcf fun y r hr => (hB y r hr).2.2.2
  have hΦh : Φ h = u 0 h := by
    simp only [Φ, sub_self, Real.sqrt_zero, zero_mul]
    rw [integral_mul_const, integral_heatKernel one_pos, one_mul]
  have hΦeq : ∀ r < h, Φ r = ∫ y, heatKernel (h - r) y * u y r := fun r hr =>
    (integral_heatKernel_scale (sub_pos.2 hr) fun y => u y r).symm
  have hΨeq : ∀ r < h, Ψ r = ∫ y, heatKernel (h - r) y * f y r := fun r hr =>
    (integral_heatKernel_scale (sub_pos.2 hr) fun y => f y r).symm
  -- the derivative on `(0, h)`
  have hderiv : ∀ r ∈ Ioo 0 h, HasDerivAt Φ (∫ y, heatKernel (h - r) y * f y r) r := by
    intro r₀ hr₀
    set a := (h - r₀) / 2
    have ha : 0 < a := by simp only [a]; linarith [hr₀.2]
    set S := Icc (r₀ / 2) ((r₀ + h) / 2)
    have hS : S ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith [hr₀.1]) (by linarith [hr₀.2])
    have hSI : ∀ r ∈ S, r ∈ Ioo 0 h := fun r hr =>
      ⟨by linarith [hr.1, hr₀.1], by linarith [hr.2, hr₀.2]⟩
    have hSa : ∀ r ∈ S, a ≤ h - r ∧ h - r ≤ h := fun r hr =>
      ⟨by simp only [a]; linarith [hr.2], by linarith [hr.1, hr₀.1]⟩
    set F : ℝ → ℝ → ℝ := fun r y => heatKernel (h - r) y * u y r
    set F' : ℝ → ℝ → ℝ := fun r y =>
      -heatKernel2 (h - r) y * u y r + heatKernel (h - r) y * (uyy y r + f y r)
    have hdiff : ∀ y, ∀ r ∈ S, HasDerivAt (fun r => F r y) (F' r y) r := by
      intro y r hr
      have hs : 0 < h - r := by linarith [(hSI r hr).2]
      have k := (hasDerivAt_heatKernel_s hs y).comp r ((hasDerivAt_id' r).const_sub h)
      exact (k.mul (hut r (hSI r hr) y)).congr_deriv (by simp only [F', Function.comp_apply]; ring)
    set Gb : ℝ → ℝ := fun y => exp (-(1 / (4 * h)) * y ^ 2) / √(4 * π * a)
    set bound : ℝ → ℝ := fun y => (y ^ 2 / (4 * a ^ 2) + 1 / (2 * a) + 2) * B * Gb y
    have hbound : ∀ y, ∀ r ∈ S, ‖F' r y‖ ≤ bound y := by
      intro y r hr
      obtain ⟨har, hrh⟩ := hSa r hr
      have hIcc : r ∈ Icc 0 h := Ioo_subset_Icc_self (hSI r hr)
      obtain ⟨b1, -, b3, b4⟩ := hB y r hIcc
      have hK0 := heatKernel_nonneg (h - r) y
      have hKb := heatKernel_le ha har hrh y
      have hK2 := abs_heatKernel2_le ha har y
      have hc0 : 0 ≤ y ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by positivity
      rw [Real.norm_eq_abs]
      calc |F' r y| ≤ |heatKernel2 (h - r) y| * |u y r|
            + heatKernel (h - r) y * (|uyy y r| + |f y r|) := by
            simp only [F']
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hK0]
            gcongr
            exact abs_add_le _ _
        _ ≤ (y ^ 2 / (4 * a ^ 2) + 1 / (2 * a)) * heatKernel (h - r) y * B
            + heatKernel (h - r) y * (B + B) := by gcongr
        _ = (y ^ 2 / (4 * a ^ 2) + 1 / (2 * a) + 2) * B * heatKernel (h - r) y := by ring
        _ ≤ bound y := by simp only [bound]; gcongr
    have hbint : Integrable bound := by
      have c : 0 < 1 / (4 * h) := by positivity
      have h1 := ((gauss_sq_integrable c).div_const (√(4 * π * a))).const_mul (B / (4 * a ^ 2))
      have h2 := ((integrable_exp_neg_mul_sq c).div_const (√(4 * π * a))).const_mul
        ((1 / (2 * a) + 2) * B)
      refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
      simp only [bound, Gb, Pi.add_apply]; ring
    have hr₀I : r₀ ∈ Icc 0 h := Ioo_subset_Icc_self hr₀
    have hs₀ : 0 < h - r₀ := by linarith [hr₀.2]
    have hFmeas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) := by
      filter_upwards [hS] with r hr
      exact ((continuous_heatKernel _).mul
        (cu r (Ioo_subset_Icc_self (hSI r hr)))).aestronglyMeasurable
    have hFint : Integrable (F r₀) :=
      integrable_kernel_mul (integrable_heatKernel hs₀) (cu r₀ hr₀I).aestronglyMeasurable
        fun y => (hB y r₀ hr₀I).1
    have hF'meas : AEStronglyMeasurable (F' r₀) :=
      (((continuous_heatKernel2 _).aestronglyMeasurable.neg).mul
        (cu r₀ hr₀I).aestronglyMeasurable).add
        ((continuous_heatKernel _).aestronglyMeasurable.mul
          ((mUyy r₀ hr₀I).add (cf r₀ hr₀I).aestronglyMeasurable))
    obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hFmeas hFint hF'meas
      (Eventually.of_forall fun y r hr => hbound y r hr) hbint
      (Eventually.of_forall fun y r hr => hdiff y r hr)
    -- `∫ F' = ∫ G f`
    have i1 := integrable_kernel_mul (integrable_heatKernel2 hs₀)
      (cu r₀ hr₀I).aestronglyMeasurable fun y => (hB y r₀ hr₀I).1
    have i2 := integrable_kernel_mul (integrable_heatKernel hs₀) (mUyy r₀ hr₀I)
      fun y => (hB y r₀ hr₀I).2.2.1
    have i3 := integrable_kernel_mul (integrable_heatKernel hs₀)
      (cf r₀ hr₀I).aestronglyMeasurable fun y => (hB y r₀ hr₀I).2.2.2
    have hIBP := integral_heatKernel_mul_dd hs₀ (hu r₀ hr₀I) (huy r₀ hr₀I)
      fun y => ⟨(hB y r₀ hr₀I).1, (hB y r₀ hr₀I).2.1, (hB y r₀ hr₀I).2.2.1⟩
    have hF'eq : ∫ y, F' r₀ y = ∫ y, heatKernel (h - r₀) y * f y r₀ := by
      have e : F' r₀ = fun y => (-(heatKernel2 (h - r₀) y * u y r₀)
          + heatKernel (h - r₀) y * uyy y r₀) + heatKernel (h - r₀) y * f y r₀ := by
        funext y; simp only [F']; ring
      have hA : ∫ y, (-(heatKernel2 (h - r₀) y * u y r₀) + heatKernel (h - r₀) y * uyy y r₀) = 0 := by
        rw [integral_add (f := fun y => -(heatKernel2 (h - r₀) y * u y r₀))
          (g := fun y => heatKernel (h - r₀) y * uyy y r₀) i1.neg i2, integral_neg, hIBP]
        ring
      rw [e, integral_add (f := fun y => -(heatKernel2 (h - r₀) y * u y r₀)
          + heatKernel (h - r₀) y * uyy y r₀) (g := fun y => heatKernel (h - r₀) y * f y r₀)
          (i1.neg.add i2) i3, hA, zero_add]
    rw [← hF'eq]
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr₀.2] with r hr
    exact hΦeq r hr
  -- the fundamental theorem of calculus
  have hint : IntervalIntegrable (fun r => ∫ y, heatKernel (h - r) y * f y r) volume 0 h :=
    (hΨc.intervalIntegrable_of_Icc hh.le).congr_uIoo fun r hr => by
      rw [uIoo_of_le hh.le] at hr
      exact hΨeq r hr.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hΦc hderiv hint
  rw [hΦh, hΦeq 0 hh, sub_zero] at hftc
  linarith

/-- The heat equation with no forcing: `u(0, h) = ∫ G_h u(·, 0)`. -/
theorem heat_representation {h B : ℝ} (hh : 0 < h) {u uy uyy : ℝ → ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => u y r) (uy y r) y)
    (huy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => uy y r) (uyy y r) y)
    (hut : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => u y r) (uyy y r) r)
    (hcu : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |u y r| ≤ B ∧ |uy y r| ≤ B ∧ |uyy y r| ≤ B) :
    u 0 h = ∫ y, heatKernel h y * u y 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl, hh.le⟩).1
  have := duhamel (f := fun _ _ => 0) hh hu huy (fun r hr y => by simpa using hut r hr y) hcu
    continuousOn_const (fun y r hr => ⟨(hB y r hr).1, (hB y r hr).2.1, (hB y r hr).2.2, by simpa⟩)
  simpa using this

/-- `lem:futuregap` for an actual bounded solution of the heat equation (the model's gap is
`-Y(0, h)`): `-Y(0, h) = d - ∫ W Φ_h`. -/
theorem futuregap_heat {d h B : ℝ} (hh : 0 < h) {Y Yy Yyy : ℝ → ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Y y r) (Yy y r) y)
    (hYy : ∀ r ∈ Icc 0 h, ∀ y, HasDerivAt (fun y => Yy y r) (Yyy y r) y)
    (hYt : ∀ r ∈ Ioo 0 h, ∀ y, HasDerivAt (fun r => Y y r) (Yyy y r) r)
    (hcY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 h))
    (hB : ∀ y, ∀ r ∈ Icc 0 h, |Y y r| ≤ B ∧ |Yy y r| ≤ B ∧ |Yyy y r| ≤ B)
    (hY0 : Y 0 0 = -d) (hY'0 : Yy 0 0 = 0)
    (hWΦ : Integrable (fun s => ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s))
    (hinf : Tendsto (fun s => Phi h s * (((Y s 0 + Y (-s) 0) / 2 + d) / s)) atTop (𝓝 0)) :
    -Y 0 h = d - ∫ s, ((s * Yy s 0 - Y s 0 + ((-s) * Yy (-s) 0 - Y (-s) 0)) / 2 - d) / s ^ 2
      * Phi h s := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hGY : Integrable (fun s => heatKernel h s * Y s 0) :=
    integrable_kernel_mul (integrable_heatKernel hh)
      (continuous_iff_continuousAt.2 fun y => (hY 0 h0 y).continuousAt).aestronglyMeasurable
      fun y => (hB y 0 h0).1
  rw [heat_representation hh hY hYy hYt hcY hB]
  exact futuregap hh (hY 0 h0) hY0 hY'0 hGY hWΦ hinf

end Untwisting
