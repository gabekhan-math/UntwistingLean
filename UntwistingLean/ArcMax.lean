import Mathlib
import UntwistingLean.ArcAlgebra

/-!
# The interior estimate on arcs (`prop:arc`): the maximum principle

In a material coordinate `x ∈ [c, d]`, with arclength density `ν > 0` (`∂ₓ = ν ∂ₛ`), let `φ` be the
cutoff and `F` the Bernstein–Shi quantity. Their arclength and time derivatives are given as data.
Suppose `φ < 0` at `x = c, d` (the arc lies inside `[c, d]`), `φ ≤ 1`, `|φ_s| ≤ 2` where `φ > 0`,
`F ≥ 0`, and, where `φ > 0` and `r₀ < t ≤ t₁`, `HF ≤ -F²/81 + 10F` and `Hφ ≤ 0`.
Then `G = (t - r₀) φ₊² F ≤ 81 (1 + 3 + 5/4)` on `[c, d] × [r₀, t₁]`, if `t₁ - r₀ ≤ 1/8`.

At a positive maximum, `G` is smooth (since `φ > 0` there), `G_s = 0`, `G_ss ≤ 0` and `G_t ≥ 0`,
so `HG ≥ 0`. The product rule and `max_point_bound` then bound `G`.
-/

open Set Filter Topology

namespace Untwisting

/-- A weighted second-derivative test: if `f' = w g` near `x₀` with `w > 0`, `g(x₀) = 0`,
`g'(x₀) = w(x₀) h`, and `x₀` is a local maximum of `f`, then `h ≤ 0`. -/
lemma second_deriv_nonpos_weighted {f g w : ℝ → ℝ} {x₀ h : ℝ}
    (hf : ∀ y, HasDerivAt f (w y * g y) y) (hw : ∀ y, 0 < w y)
    (hg : HasDerivAt g (w x₀ * h) x₀) (hg0 : g x₀ = 0) (hmax : IsLocalMax f x₀) : h ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 (w x₀ * h)) := hg.tendsto_slope
  have hpos' : 0 < w x₀ * h := mul_pos (hw x₀) hpos
  -- `g > 0` just to the right of `x₀`
  have hev : ∀ᶠ y in 𝓝[>] x₀, 0 < g y := by
    have h1 : ∀ᶠ y in 𝓝[≠] x₀, 0 < slope g x₀ y := hslope.eventually (lt_mem_nhds hpos')
    have h2 : ∀ᶠ y in 𝓝[>] x₀, 0 < slope g x₀ y :=
      h1.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hy'
    rw [slope_def_field, hg0, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy')).mp hy
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨ε, hε, hεmax⟩ := Metric.eventually_nhds_iff.mp hmax
  -- pick `y` in both neighbourhoods and apply the mean value theorem on `[x₀, y]`
  set y := x₀ + min (δ - x₀) ε / 2
  have hδx : x₀ < δ := hδ
  have hm : 0 < min (δ - x₀) ε := lt_min (by linarith) hε
  have hy1 : x₀ < y := by simp only [y]; linarith
  have hy2 : y < δ := by simp only [y]; linarith [min_le_left (δ - x₀) ε]
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope f (fun y => w y * g y) hy1
    (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt).continuousOn
    (fun z _ => hf z)
  have hgξ : 0 < g ξ := hδsub ⟨hξ.1, hξ.2.trans hy2⟩
  have hfy : f x₀ < f y := by
    have := mul_pos (hw ξ) hgξ
    rw [hξd] at this
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hy1)).mp this)
  have hfy' : f y ≤ f x₀ := hεmax (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    simp only [y]; linarith [min_le_right (δ - x₀) ε])
  linarith

variable {φ φs φss φt F Fs Fss Ft ν : ℝ → ℝ → ℝ} {c d r₀ t₁ : ℝ}

theorem arc_max (hcd : c < d) (hrt : r₀ < t₁) (hlen : t₁ - r₀ ≤ 1 / 8)
    (hν : ∀ x, ∀ t ∈ Ioc r₀ t₁, 0 < ν x t)
    (hcφ : ContinuousOn (Function.uncurry φ) (univ ×ˢ Icc r₀ t₁))
    (hcF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc r₀ t₁))
    (hxφ : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => φ x t) (ν x t * φs x t) x)
    (hxφs : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => φs x t) (ν x t * φss x t) x)
    (hxF : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => F x t) (ν x t * Fs x t) x)
    (hxFs : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivAt (fun x => Fs x t) (ν x t * Fss x t) x)
    (htφ : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivWithinAt (fun t => φ x t) (φt x t) (Iic t) t)
    (htF : ∀ x, ∀ t ∈ Ioc r₀ t₁, HasDerivWithinAt (fun t => F x t) (Ft x t) (Iic t) t)
    (hends : ∀ t ∈ Icc r₀ t₁, φ c t < 0 ∧ φ d t < 0)
    (hφ1 : ∀ x t, t ∈ Icc r₀ t₁ → φ x t ≤ 1)
    (hφs : ∀ x t, t ∈ Icc r₀ t₁ → 0 < φ x t → |φs x t| ≤ 2)
    (hF0 : ∀ x, ∀ t ∈ Icc r₀ t₁, 0 ≤ F x t)
    (hHF : ∀ x t, t ∈ Ioc r₀ t₁ → 0 < φ x t → Ft x t - Fss x t ≤ -F x t ^ 2 / 81 + 10 * F x t)
    (hHφ : ∀ x t, t ∈ Ioc r₀ t₁ → 0 < φ x t → φt x t - φss x t ≤ 0) :
    ∀ x ∈ Icc c d, ∀ t ∈ Icc r₀ t₁,
      (t - r₀) * max (φ x t) 0 ^ 2 * F x t ≤ 81 * (1 + 6 * (1 / 8) * 4 + 10 * (1 / 8)) := by
  set B : ℝ := 81 * (1 + 6 * (1 / 8) * 4 + 10 * (1 / 8))
  set G : ℝ × ℝ → ℝ := fun p => (p.2 - r₀) * max (φ p.1 p.2) 0 ^ 2 * F p.1 p.2
  set K := Icc c d ×ˢ Icc r₀ t₁
  have hmx : ContinuousOn (fun q : ℝ × ℝ => max (φ q.1 q.2) 0) (univ ×ˢ Icc r₀ t₁) :=
    ContinuousOn.sup hcφ continuousOn_const
  have hGc : ContinuousOn G K :=
    ((((continuous_snd.sub continuous_const).continuousOn.mul (hmx.pow 2)).mul hcF).mono
      (prod_mono (subset_univ _) subset_rfl))
  obtain ⟨m, hmK, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(c, r₀), ⟨left_mem_Icc.mpr hcd.le, left_mem_Icc.mpr hrt.le⟩⟩ hGc
  intro x hx t ht
  have hle : G (x, t) ≤ G m := hmax ⟨hx, ht⟩
  suffices hGm : G m ≤ B from hle.trans hGm
  by_contra hGm
  push Not at hGm
  obtain ⟨x₀, t₀⟩ := m
  obtain ⟨hx₀, ht₀⟩ := hmK
  have hBpos : 0 < B := by norm_num [B]
  have hGpos : 0 < G (x₀, t₀) := hBpos.trans hGm
  simp only [G] at hGpos
  -- at the maximum: `t₀ > r₀`, `φ > 0`, `F > 0`, and `x₀` is interior
  have hς : 0 < t₀ - r₀ := by
    by_contra h; push Not at h
    have : (t₀ - r₀) * max (φ x₀ t₀) 0 ^ 2 * F x₀ t₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
        (hF0 x₀ t₀ ht₀)
    linarith
  have hφ0 : 0 < φ x₀ t₀ := by
    by_contra h; push Not at h
    rw [max_eq_right h] at hGpos; simp at hGpos
  have hFpos : 0 < F x₀ t₀ := by
    rcases (hF0 x₀ t₀ ht₀).eq_or_lt with h | h
    · rw [← h] at hGpos; simp at hGpos
    · exact h
  have hxc : x₀ ≠ c := fun h => by rw [h] at hφ0; linarith [(hends t₀ ht₀).1]
  have hxd : x₀ ≠ d := fun h => by rw [h] at hφ0; linarith [(hends t₀ ht₀).2]
  have hx₀' : x₀ ∈ Ioo c d := ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hxc), lt_of_le_of_ne hx₀.2 hxd⟩
  have ht₀' : t₀ ∈ Ioc r₀ t₁ := ⟨by linarith, ht₀.2⟩
  -- the smooth version `G̃ = ς φ² F` and its derivatives
  set ς := t₀ - r₀
  set Gs : ℝ → ℝ := fun x => ς * (2 * φ x t₀ * φs x t₀ * F x t₀ + φ x t₀ ^ 2 * Fs x t₀)
  set Gss : ℝ := ς * (2 * φs x₀ t₀ ^ 2 * F x₀ t₀ + 2 * φ x₀ t₀ * φss x₀ t₀ * F x₀ t₀
    + 4 * φ x₀ t₀ * φs x₀ t₀ * Fs x₀ t₀ + φ x₀ t₀ ^ 2 * Fss x₀ t₀)
  have hGx : ∀ y, HasDerivAt (fun x => ς * φ x t₀ ^ 2 * F x t₀) (ν y t₀ * Gs y) y := by
    intro y
    have := ((((hxφ y t₀ ht₀').pow 2).const_mul ς).mul (hxF y t₀ ht₀'))
    refine this.congr_deriv ?_
    simp only [Gs, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; push_cast; ring
  have hGsx : HasDerivAt Gs (ν x₀ t₀ * Gss) x₀ := by
    have h1 := (((((hxφ x₀ t₀ ht₀').const_mul 2).mul (hxφs x₀ t₀ ht₀')).mul (hxF x₀ t₀ ht₀')).add
      (((hxφ x₀ t₀ ht₀').pow 2).mul (hxFs x₀ t₀ ht₀'))).const_mul ς
    refine h1.congr_deriv ?_
    simp only [Gss, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; push_cast; ring
  -- `G = G̃` near `(x₀, t₀)`, in space
  have hφcx : ContinuousAt (fun x => φ x t₀) x₀ := (hxφ x₀ t₀ ht₀').continuousAt
  have hlocx : IsLocalMax (fun x => ς * φ x t₀ ^ 2 * F x t₀) x₀ := by
    filter_upwards [hφcx.eventually (lt_mem_nhds hφ0), Ioo_mem_nhds hx₀'.1 hx₀'.2] with y hy hyI
    have h1 := hmax (show (y, t₀) ∈ K from ⟨Ioo_subset_Icc_self hyI, ht₀⟩)
    simp only [G, mem_setOf_eq, max_eq_left hy.le, max_eq_left hφ0.le] at h1
    exact h1
  -- `G_s = 0` and `G_ss ≤ 0`
  have hGs0 : Gs x₀ = 0 := by
    have := hlocx.hasDerivAt_eq_zero (hGx x₀)
    exact (mul_eq_zero.mp this).resolve_left (hν x₀ t₀ ht₀').ne'
  have hGss : Gss ≤ 0 :=
    second_deriv_nonpos_weighted (w := fun y => ν y t₀) hGx (fun y => hν y t₀ ht₀') hGsx hGs0 hlocx
  -- `G_t ≥ 0`, from the left time derivative at the maximum
  set Gt : ℝ := φ x₀ t₀ ^ 2 * F x₀ t₀
    + ς * (2 * φ x₀ t₀ * φt x₀ t₀ * F x₀ t₀ + φ x₀ t₀ ^ 2 * Ft x₀ t₀)
  have hGtd : HasDerivWithinAt (fun t => (t - r₀) * φ x₀ t ^ 2 * F x₀ t) Gt (Iic t₀) t₀ := by
    have h1 := (((hasDerivWithinAt_id t₀ (Iic t₀)).sub_const r₀).mul
      ((htφ x₀ t₀ ht₀').pow 2)).mul (htF x₀ t₀ ht₀')
    refine h1.congr_deriv ?_
    simp only [Gt, ς, id, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; push_cast; ring
  have hGt : 0 ≤ Gt := by
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hGtd
    rw [Iic_diff_right] at hslope
    have hφct : ContinuousWithinAt (fun t => φ x₀ t) (Iic t₀) t₀ := (htφ x₀ t₀ ht₀').continuousWithinAt
    apply ge_of_tendsto hslope
    have h1 : ∀ᶠ t in 𝓝[<] t₀, 0 < φ x₀ t :=
      (hφct.mono Iio_subset_Iic_self).eventually (lt_mem_nhds hφ0)
    filter_upwards [h1, Ioo_mem_nhdsLT (show r₀ < t₀ by linarith)] with t hφt htI
    have h2 := hmax (show (x₀, t) ∈ K from ⟨hx₀, ⟨htI.1.le, htI.2.le.trans ht₀.2⟩⟩)
    simp only [G, mem_setOf_eq, max_eq_left hφt.le, max_eq_left hφ0.le] at h2
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by linarith) (by linarith [htI.2])
  -- `HG = G_t - G_ss ≥ 0`, written via the product rule
  have hHG : 0 ≤ φ x₀ t₀ ^ 2 * F x₀ t₀ + ς * (φ x₀ t₀ ^ 2 * (Ft x₀ t₀ - Fss x₀ t₀)
      + F x₀ t₀ * (2 * φ x₀ t₀ * (φt x₀ t₀ - φss x₀ t₀) - 2 * φs x₀ t₀ ^ 2)
      - 2 * (2 * φ x₀ t₀ * φs x₀ t₀) * Fs x₀ t₀) := by
    have : Gt - Gss = φ x₀ t₀ ^ 2 * F x₀ t₀ + ς * (φ x₀ t₀ ^ 2 * (Ft x₀ t₀ - Fss x₀ t₀)
        + F x₀ t₀ * (2 * φ x₀ t₀ * (φt x₀ t₀ - φss x₀ t₀) - 2 * φs x₀ t₀ ^ 2)
        - 2 * (2 * φ x₀ t₀ * φs x₀ t₀) * Fs x₀ t₀) := by
      simp only [Gt, Gss]; ring
    linarith
  -- apply `max_point_bound`
  have hHχ : 2 * φ x₀ t₀ * (φt x₀ t₀ - φss x₀ t₀) - 2 * φs x₀ t₀ ^ 2 ≤ -2 * φs x₀ t₀ ^ 2 := by
    have := hHφ x₀ t₀ ht₀' hφ0
    nlinarith
  have hFs : Fs x₀ t₀ * φ x₀ t₀ ^ 2 = -F x₀ t₀ * (2 * φ x₀ t₀ * φs x₀ t₀) := by
    have h0 : 2 * φ x₀ t₀ * φs x₀ t₀ * F x₀ t₀ + φ x₀ t₀ ^ 2 * Fs x₀ t₀ = 0 := by
      have := hGs0; simp only [Gs] at this
      exact (mul_eq_zero.mp this).resolve_left hς.ne'
    linarith
  have hbound := max_point_bound (ς := ς) (G := ς * φ x₀ t₀ ^ 2 * F x₀ t₀) hς
    (by simp only [ς]; linarith [ht₀.2]) hφ0 (hφ1 x₀ t₀ ht₀) (hφs x₀ t₀ ht₀ hφ0) (hF0 x₀ t₀ ht₀)
    (hHF x₀ t₀ ht₀' hφ0) hHχ hFs rfl hHG
  have : G (x₀, t₀) = ς * φ x₀ t₀ ^ 2 * F x₀ t₀ := by
    simp only [G, max_eq_left hφ0.le, ς]
  have hB : B = 81 * (1 + 6 * (1 / 8) * 4 + 10 * (1 / 8)) := rfl
  have h1 : G (x₀, t₀) ≤ B := by rw [this, hB]; exact hbound
  exact absurd hGm (not_lt.mpr h1)

end Untwisting
