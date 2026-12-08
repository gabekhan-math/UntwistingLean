import Mathlib
import UntwistingLean.Doubling

/-!
# The maximum principle for `Φ_N` (stage (c), part 19)

`bern_max`: a periodic `F ≥ 0` on `ℝ × [0, T]` with `F(·, 0) ≤ M`, arclength derivatives
`∂_x F = ν F₁`, `∂_x F₁ = ν F₂`, and the reaction–diffusion inequality
`∂_t F ≤ F₂ + C F²` wherever `F > 0` and `t F K ≤ 1`, satisfies `F ≤ 4M` on `[0, T]` as soon as
`8 C M T ≤ 1` and `4 K M T ≤ 1`. The barrier is `2M/(1 - 4CMt)`, which solves `B' = 2C B²`.
-/

open Set Filter Topology

namespace Untwisting

theorem bern_max {P T M Cst Kth : ℝ} (hP : 0 < P) (hT : 0 ≤ T) (hM : 0 < M) (hC : 0 < Cst)
    (hK : 0 ≤ Kth) (hTC : 8 * Cst * M * T ≤ 1) (hTK : 4 * Kth * M * T ≤ 1)
    {ν F F1 F2 Ft : ℝ → ℝ → ℝ}
    (hν : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, 0 < ν x t)
    (hper : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, F (x + P) t = F x t)
    (hcont : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 T))
    (hx : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, HasDerivAt (fun x => F x t) (ν x t * F1 x t) x)
    (hxx : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, HasDerivAt (fun x => F1 x t) (ν x t * F2 x t) x)
    (htd : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, HasDerivWithinAt (fun t => F x t) (Ft x t) (Iic t) t)
    (hinit : ∀ x, F x 0 ≤ M)
    (hevol : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, 0 < F x t → t * F x t * Kth ≤ 1 →
      Ft x t ≤ F2 x t + Cst * F x t ^ 2) :
    ∀ x, ∀ t ∈ Icc (0 : ℝ) T, F x t ≤ 4 * M := by
  set u : ℝ → ℝ := fun t => 1 - 4 * Cst * M * t with hu
  have hu_ge : ∀ t ∈ Icc (0 : ℝ) T, 1 / 2 ≤ u t := fun t ht => by
    simp only [hu]
    have : Cst * M * t ≤ Cst * M * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    nlinarith
  have hu_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < u t := fun t ht => by linarith [hu_ge t ht]
  set B : ℝ → ℝ := fun t => 2 * M * (u t)⁻¹ with hB
  set Bt : ℝ → ℝ := fun t => 8 * Cst * M ^ 2 / u t ^ 2 with hBt
  have hB_le : ∀ t ∈ Icc (0 : ℝ) T, B t ≤ 4 * M := fun t ht => by
    simp only [hB]
    have h1 := hu_ge t ht
    have h2 := hu_pos t ht
    rw [← div_eq_mul_inv, div_le_iff₀ h2]
    nlinarith
  have hB_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < B t := fun t ht => by
    have := hu_pos t ht; simp only [hB]; positivity
  have hBt_eq : ∀ t ∈ Icc (0 : ℝ) T, Bt t = 2 * Cst * B t ^ 2 := fun t ht => by
    have := (hu_pos t ht).ne'
    simp only [hB, hBt]; field_simp; ring
  have hBd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt B (Bt t) t := fun t ht => by
    have hne := (hu_pos t ht).ne'
    have h1 : HasDerivAt u (-(4 * Cst * M)) t := by
      have := ((hasDerivAt_id t).const_mul (4 * Cst * M)).const_sub 1
      simpa [hu] using this
    have h2 := (h1.inv hne).const_mul (2 * M)
    refine h2.congr_deriv ?_
    simp only [hBt]; field_simp; ring
  set z : ℝ → ℝ → ℝ := fun x t => B t - F x t with hz
  set zt : ℝ → ℝ → ℝ := fun x t => Bt t - Ft x t with hzt
  have hper' : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, z (x + P) t = z x t := fun x t ht => by
    simp only [z, hper x t ht]
  have hcont' : ContinuousOn (Function.uncurry z) (univ ×ˢ Icc 0 T) := by
    have hBc : ContinuousOn (fun p : ℝ × ℝ => B p.2) (univ ×ˢ Icc 0 T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.inv₀ ?_ fun p hp => (hu_pos p.2 hp.2).ne'
      exact (continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn))
    exact hBc.sub hcont
  have hzd : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, HasDerivWithinAt (fun t => z x t) (zt x t) (Iic t) t :=
    fun x t ht => ((hBd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt).sub (htd x t ht)
  have hinit' : ∀ x, 0 < z x 0 := fun x => by
    have h0 : B 0 = 2 * M := by simp [hB, hu]
    simp only [z, h0]
    linarith [hinit x]
  have htouch : ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, z x t = 0 → (∀ y, 0 ≤ z y t) → 0 < zt x t := by
    intro x t ht hz0 hzpos
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hFB : F x t = B t := by simp only [z] at hz0; linarith
    have hmax : ∀ y, F y t ≤ F x t := fun y => by
      have := hzpos y; simp only [z] at this; linarith
    have h2 := (second_order_max (g := fun y => F y t) (h := fun y => F1 y t)
      (k := fun y => F2 y t) (ν := fun y => ν y t) (fun y => hν y t ht)
      (fun y => hx y t ht) (fun y => hxx y t ht) hmax).2
    have hBp := hB_pos t ht'
    have hBl := hB_le t ht'
    have hFpos : 0 < F x t := hFB ▸ hBp
    have hth : t * F x t * Kth ≤ 1 := by
      rw [hFB]
      have h1 : t * B t ≤ T * (4 * M) := mul_le_mul ht.2 hBl hBp.le hT
      have h2 : t * B t * Kth ≤ T * (4 * M) * Kth := mul_le_mul_of_nonneg_right h1 hK
      nlinarith
    have hev := hevol x t ht hFpos hth
    simp only [zt, hBt_eq t ht']
    rw [hFB] at hev
    have : 0 < Cst * B t ^ 2 := by positivity
    linarith
  intro x t ht
  have hpos := first_touch_min hP hT hper' hcont' hzd hinit' htouch x t ht
  simp only [z] at hpos
  linarith [hB_le t ht]

end Untwisting
