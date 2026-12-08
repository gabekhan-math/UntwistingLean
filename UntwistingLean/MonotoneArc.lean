import Mathlib

/-!
# Monotone arcs (`lem:arc`, Window Theorem (a))

A real-variable statement about a `C²` function `ψ : ℝ → ℂ` (the complex curvature in arclength
at one time) with `|ψ''| ≤ A`. Write `κ = |ψ|` and `f = Re(ψ̄ ψ') = ½ (κ²)'`.

* `deriv_lip`, `taylor2`: `|ψ'(s) - ψ'(c)| ≤ A|s - c|` and `|ψ(s) - ψ(c) - (s - c)ψ'(c)| ≤ A(s-c)²/2`.
* `monotone_arc`: if `β = |ψ'(x)| > 0` and `κ(x) < β²/(32A)`, then within `2κ(x)/β` of `x` there is
  a unique critical point `q` of `κ` on `|s - x| ≤ β/(8A)`; it is a Morse minimum, `f'(q) ≥ β²/2`,
  `b_q = |ψ'(q)| ≥ β/2`; on the monotone arc `|s - q| ≤ b_q/(4A)`, `κ` is strictly increasing in
  `|s - q|` and `κ ≥ (7/8) b_q |s - q|`; and `κ ≤ κ(x)` between `x` and `q`.
* `arcs_meet_endpoint` (d): the monotone arcs of two minima `q < q'` meet at most in an endpoint,
  `q + ℓ_q ≤ q' - ℓ_{q'}`; `card_le_of_sep`: so minima with `b ≥ b₀` in an interval of length `1`
  number at most `1 + 2A/b₀` (the paper writes `4A/b₀`, which needs `b₀ ≤ 2A`; it is only used
  for `b₀ = Γ^{-P}` small, where both hold).
-/

open Set Filter Topology

namespace Untwisting

variable {ψ ψ' ψ'' : ℝ → ℂ} {A a b : ℝ}

/-- `|ψ'(s) - ψ'(c)| ≤ A |s - c|`. -/
lemma deriv_lip (h2 : ∀ s ∈ Icc a b, HasDerivAt ψ' (ψ'' s) s)
    (hA : ∀ s ∈ Icc a b, ‖ψ'' s‖ ≤ A) {c s : ℝ} (hc : c ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖ψ' s - ψ' c‖ ≤ A * |s - c| := by
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ') (f' := ψ'')
    (fun t ht => (h2 t ht).hasDerivWithinAt) hA hc hs
  simpa [Real.norm_eq_abs] using this

/-- Taylor to the right: `|ψ(s) - ψ(c) - (s - c)ψ'(c)| ≤ A(s-c)²/2` for `c ≤ s`. -/
lemma taylor2_right (h1 : ∀ s ∈ Icc a b, HasDerivAt ψ (ψ' s) s)
    (h2 : ∀ s ∈ Icc a b, HasDerivAt ψ' (ψ'' s) s) (hA : ∀ s ∈ Icc a b, ‖ψ'' s‖ ≤ A)
    {c s : ℝ} (hc : c ∈ Icc a b) (hs : s ∈ Icc a b) (hcs : c ≤ s) :
    ‖ψ s - ψ c - ((s - c : ℝ) : ℂ) * ψ' c‖ ≤ A * (s - c) ^ 2 / 2 := by
  have hsub : Icc c s ⊆ Icc a b := Icc_subset_Icc hc.1 hs.2
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => ψ t - ψ c - ((t - c : ℝ) : ℂ) * ψ' c) (f' := fun t => ψ' t - ψ' c)
    (B := fun t => A * (t - c) ^ 2 / 2) (B' := fun t => A * (t - c)) (a := c) (b := s)
    (fun t ht => by
      have h := (h1 t (hsub ht)).continuousAt
      exact (((h.sub continuousAt_const).sub ((Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const))).continuousWithinAt)
    (fun t ht => by
      have h := (h1 t (hsub (Ico_subset_Icc_self ht)))
      have h' : HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ) * ψ' c) (ψ' c) t := by
        have := ((hasDerivAt_id t).sub_const c).ofReal_comp.mul_const (ψ' c)
        simpa using this
      exact ((h.sub_const (ψ c)).sub h').hasDerivWithinAt)
    (by simp)
    (fun t => by
      have := ((((hasDerivAt_id' t).sub_const c).pow 2).const_mul A).div_const 2
      refine this.congr_deriv ?_
      simp; ring)
    (fun t ht => by
      have := deriv_lip h2 hA hc (hsub (Ico_subset_Icc_self ht))
      rwa [abs_of_nonneg (by linarith [ht.1])] at this)
  exact key ⟨hcs, le_rfl⟩

/-- Taylor on both sides: `|ψ(s) - ψ(c) - (s - c)ψ'(c)| ≤ A(s-c)²/2`. -/
lemma taylor2 (h1 : ∀ s ∈ Icc a b, HasDerivAt ψ (ψ' s) s)
    (h2 : ∀ s ∈ Icc a b, HasDerivAt ψ' (ψ'' s) s) (hA : ∀ s ∈ Icc a b, ‖ψ'' s‖ ≤ A)
    {c s : ℝ} (hc : c ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖ψ s - ψ c - ((s - c : ℝ) : ℂ) * ψ' c‖ ≤ A * (s - c) ^ 2 / 2 := by
  rcases le_total c s with hcs | hsc
  · exact taylor2_right h1 h2 hA hc hs hcs
  · -- reflect `t ↦ -t`
    have hmem : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have k1 : ∀ t ∈ Icc (-b) (-a), HasDerivAt (fun t => ψ (-t)) (-ψ' (-t)) t := fun t ht => by
      exact ((h1 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).congr_deriv (by simp)
    have k2 : ∀ t ∈ Icc (-b) (-a), HasDerivAt (fun t => -ψ' (-t)) (ψ'' (-t)) t := fun t ht => by
      exact (((h2 (-t) (hmem t ht)).scomp t (hasDerivAt_neg' t)).neg).congr_deriv (by simp)
    have k3 : ∀ t ∈ Icc (-b) (-a), ‖ψ'' (-t)‖ ≤ A := fun t ht => hA (-t) (hmem t ht)
    have := taylor2_right (ψ := fun t => ψ (-t)) (ψ' := fun t => -ψ' (-t)) (ψ'' := fun t => ψ'' (-t))
      k1 k2 k3 (c := -c) (s := -s) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
    simp only [neg_neg] at this
    have e : ψ s - ψ c - ((-s - -c : ℝ) : ℂ) * -ψ' c = ψ s - ψ c - ((s - c : ℝ) : ℂ) * ψ' c := by
      push_cast; ring
    rw [e] at this
    calc _ ≤ A * (-s - -c) ^ 2 / 2 := this
      _ = A * (s - c) ^ 2 / 2 := by ring

/-- `|Re(ā c)| ≤ |a| |c|`. -/
lemma abs_re_star_mul_le (z w : ℂ) : |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
  calc |(star z * w).re| ≤ ‖star z * w‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_star]

/-- `f = Re(ψ̄ ψ')` has derivative `|ψ'|² + Re(ψ̄ ψ'')`. -/
lemma hasDerivAt_F {s : ℝ} (h1 : HasDerivAt ψ (ψ' s) s) (h2 : HasDerivAt ψ' (ψ'' s) s) :
    HasDerivAt (fun t => (star (ψ t) * ψ' t).re) (‖ψ' s‖ ^ 2 + (star (ψ s) * ψ'' s).re) s := by
  have hm := h1.star.mul h2
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hm
  refine (this.congr_deriv ?_)
  simp only [Complex.reCLM_apply, Complex.add_re]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- `κ² = |ψ|²` has derivative `2 Re(ψ̄ ψ')`. -/
lemma hasDerivAt_normSq {s : ℝ} (h1 : HasDerivAt ψ (ψ' s) s) :
    HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2 * (star (ψ s) * ψ' s).re) s := by
  have hm := h1.star.mul h1
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hm
  have e : ∀ t, ‖ψ t‖ ^ 2 = (star (ψ t) * ψ t).re := fun t => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]
  simp only [e]
  refine this.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 2000000 in
/-- `lem:arc` (a)–(c). -/
theorem monotone_arc (hA : 0 < A) {x R : ℝ}
    (hd1 : ∀ s ∈ Icc (x - R) (x + R), HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Icc (x - R) (x + R), HasDerivAt ψ' (ψ'' s) s)
    (hb : ∀ s ∈ Icc (x - R) (x + R), ‖ψ'' s‖ ≤ A)
    (hβ : 0 < ‖ψ' x‖) (hR : ‖ψ' x‖ ≤ 2 * A * R) (hk : ‖ψ x‖ < ‖ψ' x‖ ^ 2 / (32 * A)) :
    ∃ q, |q - x| ≤ 2 * ‖ψ x‖ / ‖ψ' x‖ ∧ (star (ψ q) * ψ' q).re = 0 ∧
      ‖ψ' x‖ ^ 2 / 2 ≤ ‖ψ' q‖ ^ 2 + (star (ψ q) * ψ'' q).re ∧ ‖ψ' x‖ / 2 ≤ ‖ψ' q‖ ∧
      (∀ s, |s - x| ≤ ‖ψ' x‖ / (8 * A) → (star (ψ s) * ψ' s).re = 0 → s = q) ∧
      StrictMonoOn (fun s => ‖ψ s‖) (Icc q (q + ‖ψ' q‖ / (4 * A))) ∧
      StrictAntiOn (fun s => ‖ψ s‖) (Icc (q - ‖ψ' q‖ / (4 * A)) q) ∧
      (∀ s, |s - q| ≤ ‖ψ' q‖ / (4 * A) → 7 / 8 * ‖ψ' q‖ * |s - q| ≤ ‖ψ s‖) ∧
      (∀ s ∈ uIcc x q, ‖ψ s‖ ≤ ‖ψ x‖) := by
  set β := ‖ψ' x‖
  set k := ‖ψ x‖
  set J := Icc (x - R) (x + R)
  have hk0 : 0 ≤ k := norm_nonneg _
  have hkA : k * A < β ^ 2 / 32 := by
    rw [lt_div_iff₀ (by positivity)] at hk; nlinarith
  have hinJ : ∀ s, |s - x| ≤ β / (2 * A) → s ∈ J := fun s hs => by
    have : β / (2 * A) ≤ R := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
  have hxJ : x ∈ J := hinJ x (by simp; positivity)
  set F : ℝ → ℝ := fun s => (star (ψ s) * ψ' s).re
  set F' : ℝ → ℝ := fun s => ‖ψ' s‖ ^ 2 + (star (ψ s) * ψ'' s).re
  have hF : ∀ s ∈ J, HasDerivAt F (F' s) s := fun s hs => hasDerivAt_F (hd1 s hs) (hd2 s hs)
  have hN : ∀ s ∈ J, HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2 * F s) s :=
    fun s hs => hasDerivAt_normSq (hd1 s hs)
  -- Taylor bounds about `x`
  have hψ'lo : ∀ s ∈ J, β - A * |s - x| ≤ ‖ψ' s‖ := fun s hs => by
    have h := deriv_lip hd2 hb hxJ hs
    have := norm_sub_norm_le (ψ' x) (ψ' s)
    rw [norm_sub_rev] at h; linarith
  have hψhi : ∀ s ∈ J, ‖ψ s‖ ≤ k + β * |s - x| + A * (s - x) ^ 2 / 2 := fun s hs => by
    have h := taylor2 hd1 hd2 hb hxJ hs
    have e : ψ s = ψ x + ((s - x : ℝ) : ℂ) * ψ' x + (ψ s - ψ x - ((s - x : ℝ) : ℂ) * ψ' x) := by ring
    calc ‖ψ s‖ ≤ ‖ψ x‖ + ‖((s - x : ℝ) : ℂ) * ψ' x‖ + ‖ψ s - ψ x - ((s - x : ℝ) : ℂ) * ψ' x‖ := by
          conv_lhs => rw [e]
          have := norm_add_le (ψ x) (((s - x : ℝ) : ℂ) * ψ' x)
          exact (norm_add_le _ _).trans (by linarith)
      _ ≤ _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          linarith [mul_comm |s - x| β]
  set r := β / (8 * A)
  have hAr : A * r = β / 8 := by simp only [r]; field_simp
  have hrJ : ∀ s, |s - x| ≤ r → s ∈ J := fun s hs => hinJ s (hs.trans (by
    simp only [r]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))
  -- (a): `F' ≥ β²/2` on `|s - x| ≤ r`
  have hF'pos : ∀ s, |s - x| ≤ r → β ^ 2 / 2 ≤ F' s := by
    intro s hs
    have hsJ := hrJ s hs
    have h1 := hψ'lo s hsJ
    have h2 := hψhi s hsJ
    have h3 := abs_re_star_mul_le (ψ s) (ψ'' s)
    have h4 := hb s hsJ
    have hy : A * |s - x| ≤ β / 8 := by rw [← hAr]; exact mul_le_mul_of_nonneg_left hs hA.le
    have hy0 : 0 ≤ |s - x| := abs_nonneg _
    have h5 : 7 / 8 * β ≤ ‖ψ' s‖ := by linarith
    have h6 : ‖ψ s‖ * A ≤ β ^ 2 / 32 + β ^ 2 / 8 + β ^ 2 / 128 := by
      have : (s - x) ^ 2 = |s - x| ^ 2 := (sq_abs _).symm
      have h7 : ‖ψ s‖ * A ≤ (k + β * |s - x| + A * |s - x| ^ 2 / 2) * A := by
        rw [← this]; exact mul_le_mul_of_nonneg_right h2 hA.le
      have t1 : β * |s - x| * A ≤ β ^ 2 / 8 := by nlinarith
      have t2 : A * |s - x| ^ 2 / 2 * A ≤ β ^ 2 / 128 := by
        have := pow_le_pow_left₀ (by positivity) hy 2
        nlinarith
      have e7 : (k + β * |s - x| + A * |s - x| ^ 2 / 2) * A
          = k * A + β * |s - x| * A + A * |s - x| ^ 2 / 2 * A := by ring
      linarith
    have h8 : -(‖ψ s‖ * A) ≤ (star (ψ s) * ψ'' s).re := by
      have := neg_abs_le (star (ψ s) * ψ'' s).re
      nlinarith [norm_nonneg (ψ s)]
    have h9 : (7 / 8 * β) ^ 2 ≤ ‖ψ' s‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    simp only [F']
    nlinarith
  -- `F` is strictly increasing on `[x - r, x + r]`
  set I := Icc (x - r) (x + r)
  have hIJ : ∀ s ∈ I, |s - x| ≤ r := fun s hs => abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hFc : ContinuousOn F I := fun s hs => (hF s (hrJ s (hIJ s hs))).continuousAt.continuousWithinAt
  have hFmono : StrictMonoOn F I := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hFc
    (fun s hs => (hF s (hrJ s (hIJ s (interior_subset hs)))).hasDerivWithinAt)
    (fun s hs => by have := hF'pos s (hIJ s (interior_subset hs)); nlinarith)
  -- the zero `q`
  set δ := 2 * k / β
  have hδ0 : 0 ≤ δ := by positivity
  have hδr : δ ≤ r / 2 := by
    simp only [δ, r]; rw [div_le_iff₀ hβ]
    have : 2 * k ≤ β ^ 2 / (16 * A) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    calc 2 * k ≤ β ^ 2 / (16 * A) := this
      _ = β / (8 * A) / 2 * β := by field_simp; ring
  have hδI : ∀ s, |s - x| ≤ δ → s ∈ I := fun s hs => by
    rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
  have hFx : |F x| ≤ k * β := abs_re_star_mul_le _ _
  have hlow := (convex_Icc (x - r) (x + r)).mul_sub_le_image_sub_of_le_deriv hFc
    (fun s hs => (hF s (hrJ s (hIJ s (interior_subset hs)))).differentiableAt.differentiableWithinAt)
    (C := β ^ 2 / 2) (fun s hs => by
      rw [(hF s (hrJ s (hIJ s (interior_subset hs)))).deriv]
      exact hF'pos s (hIJ s (interior_subset hs)))
  have hFp : 0 ≤ F (x + δ) := by
    have := hlow x (hδI x (by simp; positivity)) (x + δ) (hδI _ (by simp [abs_of_nonneg hδ0]))
      (by linarith)
    have e : β ^ 2 / 2 * (x + δ - x) = k * β := by simp only [δ]; field_simp; ring
    rw [e] at this
    linarith [neg_abs_le (F x)]
  have hFm : F (x - δ) ≤ 0 := by
    have := hlow (x - δ) (hδI _ (by simp [abs_of_nonneg hδ0])) x (hδI x (by simp; positivity))
      (by linarith)
    have e : β ^ 2 / 2 * (x - (x - δ)) = k * β := by simp only [δ]; field_simp; ring
    rw [e] at this
    linarith [le_abs_self (F x)]
  obtain ⟨q, hqI, hq0⟩ := intermediate_value_Icc (by linarith : x - δ ≤ x + δ)
    (hFc.mono fun s hs => hδI s (abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩))
    (⟨hFm, hFp⟩ : (0 : ℝ) ∈ Icc (F (x - δ)) (F (x + δ)))
  have hqx : |q - x| ≤ δ := abs_le.2 ⟨by linarith [hqI.1], by linarith [hqI.2]⟩
  have hqI' : q ∈ I := hδI q hqx
  have hqJ : q ∈ J := hrJ q (hIJ q hqI')
  -- the slope at `q`
  have hAδ : A * δ ≤ β / 16 := by
    have := mul_le_mul_of_nonneg_left hδr hA.le
    have e : A * (r / 2) = β / 16 := by simp only [r]; field_simp; ring
    linarith
  have hAqx : A * |q - x| ≤ β / 16 := (mul_le_mul_of_nonneg_left hqx hA.le).trans hAδ
  have hbq : β / 2 ≤ ‖ψ' q‖ := by linarith [hψ'lo q hqJ]
  have hbq' : ‖ψ' q‖ ≤ 17 / 16 * β := by
    have h := deriv_lip hd2 hb hxJ hqJ
    have := norm_le_insert' (ψ' q) (ψ' x)
    linarith [norm_sub_norm_le (ψ' q) (ψ' x)]
  -- (c): `κ ≤ κ(x)` between `x` and `q`
  have hc : ∀ s ∈ uIcc x q, ‖ψ s‖ ≤ k := by
    intro s hs
    have hsq : ‖ψ s‖ ^ 2 ≤ k ^ 2 := by
      rcases le_total x q with hxq | hqx'
      · rw [uIcc_of_le hxq] at hs
        have hsub : Icc x q ⊆ I := fun t ht => hδI t (abs_le.2 ⟨by linarith [ht.1, hqI.1],
          by linarith [ht.2, hqI.2]⟩)
        have hanti : AntitoneOn (fun t => ‖ψ t‖ ^ 2) (Icc x q) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            (fun t ht => (hN t (hrJ t (hIJ t (hsub ht)))).continuousAt.continuousWithinAt)
            (fun t ht => (hN t (hrJ t (hIJ t (hsub (interior_subset ht))))).hasDerivWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              have := hFmono (hsub (Ioo_subset_Icc_self ht)) hqI' ht.2
              rw [hq0] at this; linarith)
        exact hanti ⟨le_rfl, hxq⟩ hs hs.1
      · rw [uIcc_of_ge hqx'] at hs
        have hsub : Icc q x ⊆ I := fun t ht => hδI t (abs_le.2 ⟨by linarith [ht.1, hqI.1],
          by linarith [ht.2, hqI.2]⟩)
        have hmono : MonotoneOn (fun t => ‖ψ t‖ ^ 2) (Icc q x) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun t ht => (hN t (hrJ t (hIJ t (hsub ht)))).continuousAt.continuousWithinAt)
            (fun t ht => (hN t (hrJ t (hIJ t (hsub (interior_subset ht))))).hasDerivWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              have := hFmono hqI' (hsub (Ioo_subset_Icc_self ht)) ht.1
              rw [hq0] at this; linarith)
        exact hmono hs ⟨hqx', le_rfl⟩ hs.2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hk0 two_ne_zero).1 hsq
  -- (b): the monotone arc
  set bq := ‖ψ' q‖
  set ℓ := bq / (4 * A)
  have hd : ‖ψ q‖ ≤ k := hc q right_mem_uIcc
  have hdA : ‖ψ q‖ * A < bq ^ 2 / 8 := by
    have : β ^ 2 ≤ (2 * bq) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right hd hA.le]
  have hℓJ : ∀ s, |s - q| ≤ ℓ → s ∈ J := fun s hs => by
    apply hinJ
    have h1 : |s - x| ≤ |s - q| + |q - x| := by
      have := abs_sub_le s q x; linarith
    have h2 : ℓ ≤ 17 / 64 * β / A := by
      simp only [ℓ]; rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
    have h3 : |q - x| ≤ β / (16 * A) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : 17 / 64 * β / A + β / (16 * A) ≤ β / (2 * A) := by
      rw [div_add_div _ _ hA.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (mul_pos hA hA) hβ]
    linarith
  have hAℓ : A * ℓ = bq / 4 := by simp only [ℓ]; field_simp
  have hℓ0 : 0 ≤ ℓ := by positivity
  -- `F(s) = y b² + E` with `|E| < b²|y|`
  have hsign : ∀ s, |s - q| ≤ ℓ → s ≠ q → 0 < (s - q) * F s := by
    intro s hs hsq
    have hsJ := hℓJ s hs
    set y := s - q
    have hy0 : 0 < |y| := abs_pos.2 (sub_ne_zero.2 hsq)
    have hAy : A * |y| ≤ bq / 4 := by rw [← hAℓ]; exact mul_le_mul_of_nonneg_left hs hA.le
    set Rm := ψ s - ψ q - ((y : ℝ) : ℂ) * ψ' q
    set Rd := ψ' s - ψ' q
    have hRm : ‖Rm‖ ≤ A * y ^ 2 / 2 := taylor2 hd1 hd2 hb hqJ hsJ
    have hRd : ‖Rd‖ ≤ A * |y| := deriv_lip hd2 hb hqJ hsJ
    have e : F s = F q + (star (ψ q) * Rd).re + y * bq ^ 2 + y * (star (ψ' q) * Rd).re
        + (star Rm * ψ' q).re + (star Rm * Rd).re := by
      have h1 : ψ s = ψ q + ((y : ℝ) : ℂ) * ψ' q + Rm := by simp only [Rm]; ring
      have h2 : ψ' s = ψ' q + Rd := by simp only [Rd]; ring
      have hbb : bq ^ 2 = (ψ' q).re * (ψ' q).re + (ψ' q).im * (ψ' q).im := by
        simp only [bq]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [F]
      rw [h1, h2, hbb]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.add_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.mul_im]
      ring
    have e1 := abs_re_star_mul_le (ψ q) Rd
    have e2 := abs_re_star_mul_le (ψ' q) Rd
    have e3 := abs_re_star_mul_le Rm (ψ' q)
    have e4 := abs_re_star_mul_le Rm Rd
    have hE : |F s - y * bq ^ 2| < bq ^ 2 * |y| := by
      rw [e, hq0]
      have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      have k1 : |(star (ψ q) * Rd).re| ≤ ‖ψ q‖ * (A * |y|) :=
        e1.trans (mul_le_mul_of_nonneg_left hRd (norm_nonneg _))
      have k2 : |y * (star (ψ' q) * Rd).re| ≤ |y| * (bq * (A * |y|)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (e2.trans (mul_le_mul_of_nonneg_left hRd (norm_nonneg _))) (abs_nonneg _)
      have k3 : |(star Rm * ψ' q).re| ≤ A * |y| ^ 2 / 2 * bq := by
        rw [← hy2]; exact e3.trans (mul_le_mul_of_nonneg_right hRm (norm_nonneg _))
      have k4 : |(star Rm * Rd).re| ≤ A * |y| ^ 2 / 2 * (A * |y|) := by
        rw [← hy2]; exact e4.trans (mul_le_mul hRm hRd (norm_nonneg _) (by positivity))
      have hsum : |0 + (star (ψ q) * Rd).re + y * bq ^ 2 + y * (star (ψ' q) * Rd).re
          + (star Rm * ψ' q).re + (star Rm * Rd).re - y * bq ^ 2|
          ≤ ‖ψ q‖ * (A * |y|) + |y| * (bq * (A * |y|)) + A * |y| ^ 2 / 2 * bq
            + A * |y| ^ 2 / 2 * (A * |y|) := by
        have : 0 + (star (ψ q) * Rd).re + y * bq ^ 2 + y * (star (ψ' q) * Rd).re
            + (star Rm * ψ' q).re + (star Rm * Rd).re - y * bq ^ 2
            = (star (ψ q) * Rd).re + y * (star (ψ' q) * Rd).re + (star Rm * ψ' q).re
              + (star Rm * Rd).re := by ring
        rw [this]
        calc _ ≤ |(star (ψ q) * Rd).re| + |y * (star (ψ' q) * Rd).re| + |(star Rm * ψ' q).re|
              + |(star Rm * Rd).re| := by
              have := abs_add_le ((star (ψ q) * Rd).re + y * (star (ψ' q) * Rd).re
                + (star Rm * ψ' q).re) (star Rm * Rd).re
              have := abs_add_le ((star (ψ q) * Rd).re + y * (star (ψ' q) * Rd).re)
                (star Rm * ψ' q).re
              have := abs_add_le (star (ψ q) * Rd).re (y * (star (ψ' q) * Rd).re)
              linarith
          _ ≤ _ := by linarith
      refine lt_of_le_of_lt hsum ?_
      have hbq0 : 0 < bq := by linarith
      have q1 : ‖ψ q‖ * (A * |y|) < bq ^ 2 / 8 * |y| := by
        have := mul_lt_mul_of_pos_right hdA hy0
        linarith [show ‖ψ q‖ * (A * |y|) = ‖ψ q‖ * A * |y| by ring]
      have q2 : |y| * (bq * (A * |y|)) ≤ bq ^ 2 / 4 * |y| := by
        have := mul_le_mul_of_nonneg_left hAy (by positivity : (0 : ℝ) ≤ |y| * bq)
        linarith [show |y| * (bq * (A * |y|)) = |y| * bq * (A * |y|) by ring,
          show |y| * bq * (bq / 4) = bq ^ 2 / 4 * |y| by ring]
      have q3 : A * |y| ^ 2 / 2 * bq ≤ bq ^ 2 / 8 * |y| := by
        have := mul_le_mul_of_nonneg_left hAy (by positivity : (0 : ℝ) ≤ |y| * bq / 2)
        linarith [show A * |y| ^ 2 / 2 * bq = |y| * bq / 2 * (A * |y|) by ring,
          show |y| * bq / 2 * (bq / 4) = bq ^ 2 / 8 * |y| by ring]
      have q4 : A * |y| ^ 2 / 2 * (A * |y|) ≤ bq ^ 2 / 32 * |y| := by
        have : (A * |y|) ^ 2 ≤ (bq / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hAy 2
        nlinarith
      nlinarith
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hsq) with hneg | hpos
    · rw [abs_of_neg hneg] at hE
      have := (abs_lt.1 hE).2
      nlinarith
    · rw [abs_of_pos hpos] at hE
      have := (abs_lt.1 hE).1
      nlinarith
  have hNc : ∀ s, |s - q| ≤ ℓ → ContinuousAt (fun t => ‖ψ t‖ ^ 2) s := fun s hs =>
    (hN s (hℓJ s hs)).continuousAt
  have hmonoN : StrictMonoOn (fun t => ‖ψ t‖ ^ 2) (Icc q (q + ℓ)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun s hs => (hNc s (abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.2, hs.1]⟩)).continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hN s (hℓJ s (abs_le.2 ⟨by linarith [hs.1, hs.2, hℓ0], by linarith [hs.1, hs.2, hℓ0]⟩))).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have := hsign s (abs_le.2 ⟨by linarith [hs.1, hs.2, hℓ0], by linarith [hs.1, hs.2, hℓ0]⟩) (ne_of_gt hs.1)
        have hp : 0 < s - q := by linarith [hs.1]
        nlinarith)
  have hantiN : StrictAntiOn (fun t => ‖ψ t‖ ^ 2) (Icc (q - ℓ) q) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun s hs => (hNc s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.1, hs.2, hℓ0]⟩)).continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hN s (hℓJ s (abs_le.2 ⟨by linarith [hs.1, hs.2, hℓ0], by linarith [hs.1, hs.2, hℓ0]⟩))).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have := hsign s (abs_le.2 ⟨by linarith [hs.1, hs.2, hℓ0], by linarith [hs.1, hs.2, hℓ0]⟩) (ne_of_lt hs.2)
        have hp : s - q < 0 := by linarith [hs.2]
        nlinarith)
  refine ⟨q, hqx.trans (le_of_eq rfl), hq0, hF'pos q (hIJ q hqI'), hbq, ?_, ?_, ?_, ?_, hc⟩
  · intro s hs hs0
    have hsI : s ∈ I := ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
    exact hFmono.injOn hsI hqI' (by
      show F s = F q
      rw [hq0]; exact hs0)
  · intro s hs t ht hst
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hmonoN hs ht hst)
  · intro s hs t ht hst
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hantiN hs ht hst)
  · intro s hs
    have hsJ := hℓJ s hs
    set y := s - q
    have hRm : ‖ψ s - ψ q - ((y : ℝ) : ℂ) * ψ' q‖ ≤ A * y ^ 2 / 2 := taylor2 hd1 hd2 hb hqJ hsJ
    -- `|ψ(q) + y ψ'(q)| ≥ |y| b`, since `ψ(q) ⊥ ψ'(q)`
    have horth : |y| * bq ≤ ‖ψ q + ((y : ℝ) : ℂ) * ψ' q‖ := by
      have h1 : ‖ψ q + ((y : ℝ) : ℂ) * ψ' q‖ ^ 2 = ‖ψ q‖ ^ 2 + (|y| * bq) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : (ψ q * (starRingEnd ℂ) (((y : ℝ) : ℂ) * ψ' q)).re = y * F q := by
          simp only [F, map_mul, Complex.conj_ofReal, Complex.star_def]
          rw [show ψ q * ((y : ℂ) * (starRingEnd ℂ) (ψ' q)) = (y : ℂ) * (ψ q * (starRingEnd ℂ) (ψ' q))
            by ring, Complex.re_ofReal_mul]
          congr 1
          simp [Complex.mul_re]
        rw [this, hq0]; ring
      have h2 : (|y| * bq) ^ 2 ≤ ‖ψ q + ((y : ℝ) : ℂ) * ψ' q‖ ^ 2 := by
        rw [h1]; nlinarith [sq_nonneg ‖ψ q‖]
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2
    have hAy : A * |y| ≤ bq / 4 := by rw [← hAℓ]; exact mul_le_mul_of_nonneg_left hs hA.le
    have e : ψ s = (ψ q + ((y : ℝ) : ℂ) * ψ' q) + (ψ s - ψ q - ((y : ℝ) : ℂ) * ψ' q) := by ring
    have h3 : ‖ψ q + ((y : ℝ) : ℂ) * ψ' q‖ - ‖ψ s - ψ q - ((y : ℝ) : ℂ) * ψ' q‖ ≤ ‖ψ s‖ := by
      have := norm_sub_norm_le (ψ q + ((y : ℝ) : ℂ) * ψ' q) (-(ψ s - ψ q - ((y : ℝ) : ℂ) * ψ' q))
      rw [sub_neg_eq_add, ← e, norm_neg] at this; exact this
    have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have h4 : A * y ^ 2 / 2 ≤ bq * |y| / 8 := by rw [hy2]; nlinarith [abs_nonneg y]
    nlinarith

/-- `lem:arc` (d): the monotone arcs of `q < q'` meet at most in an endpoint. -/
lemma arcs_meet_endpoint {κ : ℝ → ℝ} {q q' ℓ ℓ' : ℝ} (hqq : q < q') (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hmono : StrictMonoOn κ (Icc q (q + ℓ))) (hanti : StrictAntiOn κ (Icc (q' - ℓ') q')) :
    q + ℓ ≤ q' - ℓ' := by
  by_contra h
  push Not at h
  set a := max q (q' - ℓ')
  set c := min (q + ℓ) q'
  have hac : a < c := max_lt (lt_min (by linarith) hqq) (lt_min h (by linarith))
  have ha1 : a ∈ Icc q (q + ℓ) := ⟨le_max_left _ _, (le_of_lt hac).trans (min_le_left _ _)⟩
  have hc1 : c ∈ Icc q (q + ℓ) := ⟨(le_max_left _ _).trans hac.le, min_le_left _ _⟩
  have ha2 : a ∈ Icc (q' - ℓ') q' := ⟨le_max_right _ _, hac.le.trans (min_le_right _ _)⟩
  have hc2 : c ∈ Icc (q' - ℓ') q' := ⟨(le_max_right _ _).trans hac.le, min_le_right _ _⟩
  have := hmono ha1 hc1 hac
  have := hanti ha2 hc2 hac
  linarith

/-- Counting: points of `[c, c + 1]` that are pairwise at distance `≥ δ > 0` number at most
`1 + 1/δ`. -/
lemma card_le_of_sep {S : Finset ℝ} {c δ : ℝ} (hδ : 0 < δ) (hS : ∀ q ∈ S, q ∈ Icc c (c + 1))
    (hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → δ ≤ |q - q'|) : (S.card : ℝ) ≤ 1 + 1 / δ := by
  set n := ⌊1 / δ⌋₊
  have hmap : ∀ q ∈ S, ⌊(q - c) / δ⌋₊ ∈ Finset.range (n + 1) := by
    intro q hq
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := hS q hq
    exact div_le_div_of_nonneg_right (by linarith [this.2]) hδ.le
  have hinj : Set.InjOn (fun q => ⌊(q - c) / δ⌋₊) S := by
    intro q hq q' hq' heq
    by_contra hne
    have h1 := hsep q hq q' hq' hne
    have hq0 : 0 ≤ (q - c) / δ := div_nonneg (by linarith [(hS q hq).1]) hδ.le
    have hq0' : 0 ≤ (q' - c) / δ := div_nonneg (by linarith [(hS q' hq').1]) hδ.le
    have a1 := Nat.floor_le hq0
    have a2 := Nat.lt_floor_add_one ((q - c) / δ)
    have b1 := Nat.floor_le hq0'
    have b2 := Nat.lt_floor_add_one ((q' - c) / δ)
    simp only at heq
    rw [heq] at a1 a2
    have : |(q - c) / δ - (q' - c) / δ| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    have e : q - c - (q' - c) = q - q' := by ring
    rw [e] at this
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_range] at hcard
  have hn : (n : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have : (S.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
  linarith

end Untwisting
