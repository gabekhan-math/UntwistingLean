import Mathlib

/-!
# An explicit `C²` cutoff

`sstep`: the quintic smoothstep `P(x) = 6x⁵ - 15x⁴ + 10x³` composed with the clamp to `[0, 1]`;
it is `C²` because `P'` and `P''` vanish at `0` and `1`. The cutoff
`cutχ ℓ y = S(2 - 2y/ℓ) S(2 + 2y/ℓ)` equals `1` on `|y| ≤ ℓ/2`, vanishes for `|y| > ℓ`, takes values
in `[0, 1]`, has `χ' = χ'' = 0` on `|y| < ℓ/2`, `|χ'| ≤ 120/ℓ` and `|χ''| ≤ 7680/ℓ²`.
These are the cutoff hypotheses of `noopen` (`NOStatic`).
-/

open Set Filter Topology

namespace Untwisting

/-- The clamp to `[0, 1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Composition with the clamp is differentiable when `f'` vanishes at `0` and `1`. -/
lemma hasDerivAt_comp_clamp {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f' 0 = 0)
    (h1 : f' 1 = 0) (x : ℝ) : HasDerivAt (fun y => f (clamp01 y)) (f' (clamp01 x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun y => f (clamp01 y)) =ᶠ[𝓝 x] fun _ => f 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [clamp01]; rw [min_eq_right (by linarith [mem_Iio.1 hy]), max_eq_left (le_of_lt hy)]
    have hc : clamp01 x = 0 := by
      simp only [clamp01]; rw [min_eq_right (by linarith), max_eq_left hx.le]
    rw [hc, h0]
    exact (hasDerivAt_const x (f 0)).congr_of_eventuallyEq heq
  · have hc : clamp01 0 = 0 := by simp [clamp01]
    rw [hc, h0]
    have hL : HasDerivWithinAt (fun y => f (clamp01 y)) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (f 0)).congr (fun y hy => ?_) (by simp [hc])
      simp only [clamp01]; rw [min_eq_right (by linarith [mem_Iic.1 hy]), max_eq_left (mem_Iic.1 hy)]
    have hR : HasDerivWithinAt (fun y => f (clamp01 y)) 0 (Ici 0) 0 := by
      have := (hf 0).hasDerivWithinAt (s := Ici 0)
      rw [h0] at this
      refine this.congr_of_eventuallyEq ?_ (by simp [hc])
      filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with y hy hy'
      simp only [clamp01]
      rw [min_eq_right (le_of_lt hy.2), max_eq_right (mem_Ici.1 hy')]
    have := hL.union hR
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have heq : (fun y => f (clamp01 y)) =ᶠ[𝓝 x] f := by
        filter_upwards [Ioo_mem_nhds hx hx1] with y hy
        simp only [clamp01]; rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
      have hc : clamp01 x = x := by simp only [clamp01]; rw [min_eq_right hx1.le, max_eq_right hx.le]
      rw [hc]
      exact (hf x).congr_of_eventuallyEq heq
    · have hc : clamp01 1 = 1 := by simp [clamp01]
      rw [hc, h1]
      have hL : HasDerivWithinAt (fun y => f (clamp01 y)) 0 (Iic 1) 1 := by
        have := (hf 1).hasDerivWithinAt (s := Iic 1)
        rw [h1] at this
        refine this.congr_of_eventuallyEq ?_ (by simp [hc])
        filter_upwards [inter_mem_nhdsWithin (Iic 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with y hy hy'
        simp only [clamp01]
        rw [min_eq_right (mem_Iic.1 hy'), max_eq_right (le_of_lt hy.2)]
      have hR : HasDerivWithinAt (fun y => f (clamp01 y)) 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (f 1)).congr (fun y hy => ?_) (by simp [hc])
        simp only [clamp01]; rw [min_eq_left (mem_Ici.1 hy), max_eq_right (by norm_num)]
      have := hL.union hR
      rw [Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · have heq : (fun y => f (clamp01 y)) =ᶠ[𝓝 x] fun _ => f 1 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        simp only [clamp01]; rw [min_eq_left (le_of_lt hy), max_eq_right (by norm_num)]
      have hc : clamp01 x = 1 := by
        simp only [clamp01]; rw [min_eq_left hx1.le, max_eq_right (by norm_num)]
      rw [hc, h1]
      exact (hasDerivAt_const x (f 1)).congr_of_eventuallyEq heq

/-- The quintic smoothstep and its derivatives. -/
def qP (x : ℝ) : ℝ := 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3
def qP' (x : ℝ) : ℝ := 30 * x ^ 4 - 60 * x ^ 3 + 30 * x ^ 2
def qP'' (x : ℝ) : ℝ := 120 * x ^ 3 - 180 * x ^ 2 + 60 * x

lemma hasDerivAt_qP (x : ℝ) : HasDerivAt qP (qP' x) x := by
  unfold qP qP'
  have := (((hasDerivAt_pow 5 x).const_mul 6).sub ((hasDerivAt_pow 4 x).const_mul 15)).add
    ((hasDerivAt_pow 3 x).const_mul 10)
  convert this using 1; push_cast; ring

lemma hasDerivAt_qP' (x : ℝ) : HasDerivAt qP' (qP'' x) x := by
  unfold qP' qP''
  have := (((hasDerivAt_pow 4 x).const_mul 30).sub ((hasDerivAt_pow 3 x).const_mul 60)).add
    ((hasDerivAt_pow 2 x).const_mul 30)
  convert this using 1; push_cast; ring

/-- The smoothstep `S = P ∘ clamp` and its derivatives. -/
noncomputable def sstep (x : ℝ) : ℝ := qP (clamp01 x)
noncomputable def sstep' (x : ℝ) : ℝ := qP' (clamp01 x)
noncomputable def sstep'' (x : ℝ) : ℝ := qP'' (clamp01 x)

lemma hasDerivAt_sstep (x : ℝ) : HasDerivAt sstep (sstep' x) x :=
  hasDerivAt_comp_clamp hasDerivAt_qP (by simp [qP']) (by norm_num [qP']) x

lemma hasDerivAt_sstep' (x : ℝ) : HasDerivAt sstep' (sstep'' x) x :=
  hasDerivAt_comp_clamp hasDerivAt_qP' (by simp [qP'']) (by norm_num [qP'']) x

lemma continuous_sstep'' : Continuous sstep'' := by
  unfold sstep'' qP''; exact (by fun_prop : Continuous fun x : ℝ => 120 * x ^ 3 - 180 * x ^ 2 + 60 * x).comp
    continuous_clamp01

lemma sstep_bounds (x : ℝ) : 0 ≤ sstep x ∧ sstep x ≤ 1 := by
  obtain ⟨h0, h1⟩ := clamp01_mem x
  set c := clamp01 x
  simp only [sstep, qP]
  constructor
  · have : 0 ≤ 6 * c ^ 2 - 15 * c + 10 := by nlinarith [sq_nonneg (c - 5 / 4)]
    have hc3 : 0 ≤ c ^ 3 := by positivity
    nlinarith
  · have : 1 - (6 * c ^ 5 - 15 * c ^ 4 + 10 * c ^ 3) = (1 - c) ^ 3 * (6 * c ^ 2 + 3 * c + 1) := by ring
    have h3 : 0 ≤ (1 - c) ^ 3 := pow_nonneg (by linarith) 3
    have : 0 ≤ (1 - c) ^ 3 * (6 * c ^ 2 + 3 * c + 1) := mul_nonneg h3 (by positivity)
    linarith

lemma sstep'_le (x : ℝ) : |sstep' x| ≤ 30 := by
  obtain ⟨h0, h1⟩ := clamp01_mem x
  set c := clamp01 x
  simp only [sstep', qP']
  have e : 30 * c ^ 4 - 60 * c ^ 3 + 30 * c ^ 2 = 30 * (c * (1 - c)) ^ 2 := by ring
  rw [e, abs_of_nonneg (by positivity)]
  have : c * (1 - c) ≤ 1 := by nlinarith
  have : 0 ≤ c * (1 - c) := mul_nonneg h0 (by linarith)
  nlinarith

lemma sstep''_le (x : ℝ) : |sstep'' x| ≤ 60 := by
  obtain ⟨h0, h1⟩ := clamp01_mem x
  set c := clamp01 x
  simp only [sstep'', qP'']
  have e : 120 * c ^ 3 - 180 * c ^ 2 + 60 * c = 60 * (c * ((2 * c - 1) * (c - 1))) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
  have : |c * ((2 * c - 1) * (c - 1))| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have a1 : |c| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
    have a2 : |2 * c - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have a3 : |c - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |c| * (|2 * c - 1| * |c - 1|) ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  linarith

lemma sstep_of_le_zero {x : ℝ} (hx : x ≤ 0) : sstep x = 0 := by
  have : clamp01 x = 0 := by simp only [clamp01]; rw [min_eq_right (by linarith), max_eq_left hx]
  simp [sstep, this, qP]

lemma clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  simp only [clamp01]; rw [min_eq_left hx, max_eq_right (by norm_num)]

/-- The cutoff `χ(y) = S(2 - 2y/ℓ) S(2 + 2y/ℓ)` and its derivatives. -/
noncomputable def cutχ (ℓ y : ℝ) : ℝ := sstep (2 - 2 * y / ℓ) * sstep (2 + 2 * y / ℓ)
noncomputable def cutχ' (ℓ y : ℝ) : ℝ :=
  -(2 / ℓ) * sstep' (2 - 2 * y / ℓ) * sstep (2 + 2 * y / ℓ)
    + 2 / ℓ * sstep (2 - 2 * y / ℓ) * sstep' (2 + 2 * y / ℓ)
noncomputable def cutχ'' (ℓ y : ℝ) : ℝ :=
  4 / ℓ ^ 2 * sstep'' (2 - 2 * y / ℓ) * sstep (2 + 2 * y / ℓ)
    - 8 / ℓ ^ 2 * sstep' (2 - 2 * y / ℓ) * sstep' (2 + 2 * y / ℓ)
    + 4 / ℓ ^ 2 * sstep (2 - 2 * y / ℓ) * sstep'' (2 + 2 * y / ℓ)

section
variable {ℓ : ℝ}

lemma hasDerivAt_aff_m (y : ℝ) : HasDerivAt (fun y : ℝ => 2 - 2 * y / ℓ) (-(2 / ℓ)) y := by
  have := ((hasDerivAt_id y).const_mul (2 / ℓ)).const_sub 2
  convert this using 1
  · funext y; simp; ring
  · simp

lemma hasDerivAt_aff_p (y : ℝ) : HasDerivAt (fun y : ℝ => 2 + 2 * y / ℓ) (2 / ℓ) y := by
  have := ((hasDerivAt_id y).const_mul (2 / ℓ)).const_add 2
  convert this using 1
  · funext y; simp; ring
  · simp

lemma hasDerivAt_cutχ (y : ℝ) : HasDerivAt (cutχ ℓ) (cutχ' ℓ y) y := by
  have h1 := HasDerivAt.comp (h := fun y : ℝ => 2 - 2 * y / ℓ) y (hasDerivAt_sstep (2 - 2 * y / ℓ)) (hasDerivAt_aff_m (ℓ := ℓ) y)
  have h2 := HasDerivAt.comp (h := fun y : ℝ => 2 + 2 * y / ℓ) y (hasDerivAt_sstep (2 + 2 * y / ℓ)) (hasDerivAt_aff_p (ℓ := ℓ) y)
  refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · simp only [cutχ', Function.comp_apply]; ring
  · simp only [cutχ, Pi.mul_apply, Function.comp_apply]

lemma hasDerivAt_cutχ' (y : ℝ) : HasDerivAt (cutχ' ℓ) (cutχ'' ℓ y) y := by
  have m1 := HasDerivAt.comp (h := fun y : ℝ => 2 - 2 * y / ℓ) y (hasDerivAt_sstep (2 - 2 * y / ℓ)) (hasDerivAt_aff_m (ℓ := ℓ) y)
  have p1 := HasDerivAt.comp (h := fun y : ℝ => 2 + 2 * y / ℓ) y (hasDerivAt_sstep (2 + 2 * y / ℓ)) (hasDerivAt_aff_p (ℓ := ℓ) y)
  have m2 := HasDerivAt.comp (h := fun y : ℝ => 2 - 2 * y / ℓ) y (hasDerivAt_sstep' (2 - 2 * y / ℓ)) (hasDerivAt_aff_m (ℓ := ℓ) y)
  have p2 := HasDerivAt.comp (h := fun y : ℝ => 2 + 2 * y / ℓ) y (hasDerivAt_sstep' (2 + 2 * y / ℓ)) (hasDerivAt_aff_p (ℓ := ℓ) y)
  refine ((((m2.mul p1).const_mul (-(2 / ℓ))).add ((m1.mul p2).const_mul (2 / ℓ))).congr_deriv ?_
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · simp only [cutχ'', Function.comp_apply]; ring
  · simp only [cutχ', Pi.mul_apply, Pi.add_apply, Function.comp_apply]; ring

lemma continuous_cutχ'' : Continuous (cutχ'' ℓ) := by
  have ha : Continuous fun y : ℝ => 2 - 2 * y / ℓ := by fun_prop
  have hb : Continuous fun y : ℝ => 2 + 2 * y / ℓ := by fun_prop
  have hs : Continuous sstep := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_sstep x).continuousAt
  have hs' : Continuous sstep' := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_sstep' x).continuousAt
  unfold cutχ''
  exact ((continuous_const.mul (continuous_sstep''.comp ha)).mul (hs.comp hb)).sub
    ((continuous_const.mul (hs'.comp ha)).mul (hs'.comp hb)) |>.add
    ((continuous_const.mul (hs.comp ha)).mul (continuous_sstep''.comp hb))

lemma cutχ_bounds (y : ℝ) : 0 ≤ cutχ ℓ y ∧ cutχ ℓ y ≤ 1 := by
  obtain ⟨a0, a1⟩ := sstep_bounds (2 - 2 * y / ℓ)
  obtain ⟨b0, b1⟩ := sstep_bounds (2 + 2 * y / ℓ)
  exact ⟨mul_nonneg a0 b0, by simp only [cutχ]; nlinarith⟩

variable (hℓ : 0 < ℓ)
include hℓ

lemma cutχ'_le (y : ℝ) : |cutχ' ℓ y| ≤ 120 / ℓ := by
  obtain ⟨a0, a1⟩ := sstep_bounds (2 - 2 * y / ℓ)
  obtain ⟨b0, b1⟩ := sstep_bounds (2 + 2 * y / ℓ)
  have da := sstep'_le (2 - 2 * y / ℓ)
  have db := sstep'_le (2 + 2 * y / ℓ)
  have h2 : 0 < 2 / ℓ := by positivity
  unfold cutχ'
  calc |-(2 / ℓ) * sstep' (2 - 2 * y / ℓ) * sstep (2 + 2 * y / ℓ)
        + 2 / ℓ * sstep (2 - 2 * y / ℓ) * sstep' (2 + 2 * y / ℓ)|
      ≤ 2 / ℓ * |sstep' (2 - 2 * y / ℓ)| * |sstep (2 + 2 * y / ℓ)|
        + 2 / ℓ * |sstep (2 - 2 * y / ℓ)| * |sstep' (2 + 2 * y / ℓ)| := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_neg, abs_of_pos h2]; rfl
    _ ≤ 2 / ℓ * 30 * 1 + 2 / ℓ * 1 * 30 := by
        rw [abs_of_nonneg b0, abs_of_nonneg a0]; gcongr
    _ = 120 / ℓ := by ring

lemma cutχ''_le (y : ℝ) : |cutχ'' ℓ y| ≤ 7680 / ℓ ^ 2 := by
  obtain ⟨a0, a1⟩ := sstep_bounds (2 - 2 * y / ℓ)
  obtain ⟨b0, b1⟩ := sstep_bounds (2 + 2 * y / ℓ)
  have da := sstep'_le (2 - 2 * y / ℓ)
  have db := sstep'_le (2 + 2 * y / ℓ)
  have dda := sstep''_le (2 - 2 * y / ℓ)
  have ddb := sstep''_le (2 + 2 * y / ℓ)
  have h4 : 0 < 4 / ℓ ^ 2 := by positivity
  have h8 : 0 < 8 / ℓ ^ 2 := by positivity
  unfold cutχ''
  calc |4 / ℓ ^ 2 * sstep'' (2 - 2 * y / ℓ) * sstep (2 + 2 * y / ℓ)
        - 8 / ℓ ^ 2 * sstep' (2 - 2 * y / ℓ) * sstep' (2 + 2 * y / ℓ)
        + 4 / ℓ ^ 2 * sstep (2 - 2 * y / ℓ) * sstep'' (2 + 2 * y / ℓ)|
      ≤ 4 / ℓ ^ 2 * |sstep'' (2 - 2 * y / ℓ)| * |sstep (2 + 2 * y / ℓ)|
        + 8 / ℓ ^ 2 * |sstep' (2 - 2 * y / ℓ)| * |sstep' (2 + 2 * y / ℓ)|
        + 4 / ℓ ^ 2 * |sstep (2 - 2 * y / ℓ)| * |sstep'' (2 + 2 * y / ℓ)| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans ?_) ?_
        · simp only [abs_mul, abs_of_pos h4, abs_of_pos h8]; rfl
        · simp only [abs_mul, abs_of_pos h4]; rfl
    _ ≤ 4 / ℓ ^ 2 * 60 * 1 + 8 / ℓ ^ 2 * 30 * 30 + 4 / ℓ ^ 2 * 1 * 60 := by
        rw [abs_of_nonneg b0, abs_of_nonneg a0]; gcongr
    _ = 7680 / ℓ ^ 2 := by ring

lemma cutχ_one {y : ℝ} (hy : |y| ≤ ℓ / 2) : cutχ ℓ y = 1 := by
  rw [abs_le] at hy
  have ha : 1 ≤ 2 - 2 * y / ℓ := by rw [le_sub_comm, div_le_iff₀ hℓ]; linarith
  have hb : 1 ≤ 2 + 2 * y / ℓ := by
    have : -1 ≤ 2 * y / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    linarith
  norm_num [cutχ, sstep, clamp01_of_one_le ha, clamp01_of_one_le hb, qP]

lemma cutχ_zero {y : ℝ} (hy : ℓ < |y|) : cutχ ℓ y = 0 := by
  rcases lt_abs.1 hy with h | h
  · have : 2 - 2 * y / ℓ ≤ 0 := by
      have : 2 ≤ 2 * y / ℓ := by rw [le_div_iff₀ hℓ]; linarith
      linarith
    simp [cutχ, sstep_of_le_zero this]
  · have : 2 + 2 * y / ℓ ≤ 0 := by
      have : 2 * y / ℓ ≤ -2 := by rw [div_le_iff₀ hℓ]; linarith
      linarith
    simp [cutχ, sstep_of_le_zero this]

lemma cutχ_flat {y : ℝ} (hy : |y| < ℓ / 2) : cutχ' ℓ y = 0 ∧ cutχ'' ℓ y = 0 := by
  rw [abs_lt] at hy
  have ha : 1 ≤ 2 - 2 * y / ℓ := by rw [le_sub_comm, div_le_iff₀ hℓ]; linarith
  have hb : 1 ≤ 2 + 2 * y / ℓ := by
    have : -1 ≤ 2 * y / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    linarith
  have s1 : sstep' (2 - 2 * y / ℓ) = 0 := by norm_num [sstep', clamp01_of_one_le ha, qP']
  have s2 : sstep' (2 + 2 * y / ℓ) = 0 := by norm_num [sstep', clamp01_of_one_le hb, qP']
  have t1 : sstep'' (2 - 2 * y / ℓ) = 0 := by norm_num [sstep'', clamp01_of_one_le ha, qP'']
  have t2 : sstep'' (2 + 2 * y / ℓ) = 0 := by norm_num [sstep'', clamp01_of_one_le hb, qP'']
  simp [cutχ', cutχ'', s1, s2, t1, t2]

end

end Untwisting
