import UntwistingLean.MonotoneArc
import UntwistingLean.WindowArc
import UntwistingLean.WindowCore
import UntwistingLean.WindowBounds
import UntwistingLean.WindowForcing

/-!
# The monotone arc and the core at the centre of a window in normal form

Let `v` be a normalised window whose centre is a near-miss in normal form,
`ψ(0,0) = -i d`, `ψ_ξ(0,0) = b > 0`, with `d < b²/(32·48)`. On the real slice at `σ = 0`:
* `|ψ|` is strictly increasing on `[0, b/192]` and strictly decreasing on `[-b/192, 0]`
  (`lem:arc`, from `monotone_arc` with `A = 48`, the bound on `ψ_ξξ`; the critical point it finds is
  the centre, by uniqueness);
* the dissipation `∫ Im(ψ̄ψ')²/|ψ|³` over `[-b/192, b/192]` is at most `40 b` (`arc_dissipation`);
* if moreover `d ≤ 3` and `d ≤ b⁴/(10⁵·48²)`, the doubled core `[-2d/b, 2d/b]` dissipates at least
  `1.5 b` (`core_dissipation_window`).
-/

open Set Metric Real

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (v : NormWindow Γ)

/-- The real slices at `σ = 0`. -/
noncomputable abbrev f0 (y : ℝ) : ℂ := v.ψ ((y : ℂ), ((0 : ℝ) : ℂ))
noncomputable abbrev f1 (y : ℝ) : ℂ := pξ v.ψ ((y : ℂ), ((0 : ℝ) : ℂ))
noncomputable abbrev f2 (y : ℝ) : ℂ := pξ (pξ v.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))

lemma memC {y : ℝ} (hy : |y| < 1) : ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly v.T := by
  refine ⟨?_, ?_⟩
  · rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  · rw [Complex.ofReal_zero]; exact mem_ball_self v.T_pos

lemma quarter {y : ℝ} (hy : y ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : |y| < 1 / 2 := by
  rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]

lemma d0 {y : ℝ} (hy : y ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : HasDerivAt v.f0 (v.f1 y) y :=
  hasDerivAt_real_ξ v.aψ (v.memC (by linarith [quarter hy]))

lemma d1 {y : ℝ} (hy : y ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : HasDerivAt v.f1 (v.f2 y) y :=
  hasDerivAt_real_ξ (analyticOnNhd_pξ v.aψ) (v.memC (by linarith [quarter hy]))

lemma b2 {y : ℝ} (hy : y ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : ‖v.f2 y‖ ≤ 48 := by
  refine v.ddpsi_le ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact quarter hy
  · rw [Complex.ofReal_zero]; exact mem_ball_self v.T_pos

lemma f1_zero_le : ‖v.f1 0‖ ≤ 6 := by
  refine v.dpsi_le ?_ ?_
  · simp
  · rw [Complex.ofReal_zero]; exact mem_ball_self v.T_pos

lemma sub_quarter {ℓ : ℝ} (hℓ : ℓ ≤ 1 / 4) : Icc (-ℓ) ℓ ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
  fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

variable {v}
variable {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (h0 : v.ψ (0, 0) = -((d : ℂ) * Complex.I)) (h1 : pξ v.ψ (0, 0) = (b : ℂ))
include hd hb h0 h1

lemma f0_zero : v.f0 0 = -((d : ℂ) * Complex.I) := by
  simp only [f0, Complex.ofReal_zero]; exact h0

lemma f1_zero : v.f1 0 = (b : ℂ) := by
  simp only [f1, Complex.ofReal_zero]; exact h1

lemma b_le : b ≤ 6 := by
  have := v.f1_zero_le
  rwa [f1_zero hd hb h0 h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at this

/-- **`lem:arc` at the centre**: the centre is the unique critical point nearby, and `|ψ|` is
strictly monotone on either side, out to `b/192`. -/
theorem centre_monotone (hsmall : d < b ^ 2 / (32 * 48)) :
    StrictMonoOn (fun y => ‖v.f0 y‖) (Icc 0 (b / (4 * 48))) ∧
      StrictAntiOn (fun y => ‖v.f0 y‖) (Icc (-(b / (4 * 48))) 0) ∧
      ∀ y, |y| ≤ b / (4 * 48) → 7 / 8 * b * |y| ≤ ‖v.f0 y‖ := by
  have hb6 := b_le hd hb h0 h1
  have hq : Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4) = Icc (-(1 / 4 : ℝ)) (1 / 4) := by norm_num
  have hn0 : ‖v.f0 0‖ = d := by
    rw [f0_zero hd hb h0 h1, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
  have hn1 : ‖v.f1 0‖ = b := by
    rw [f1_zero hd hb h0 h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  obtain ⟨q, -, -, -, -, huniq, hmono, hanti, hlow, -⟩ :=
    monotone_arc (ψ := v.f0) (ψ' := v.f1) (ψ'' := v.f2) (A := 48) (by norm_num) (x := 0) (R := 1 / 4)
      (fun s hs => v.d0 (hq ▸ hs)) (fun s hs => v.d1 (hq ▸ hs)) (fun s hs => v.b2 (hq ▸ hs))
      (by rw [hn1]; exact hb) (by rw [hn1]; linarith) (by rw [hn0, hn1]; exact hsmall)
  -- the centre is critical, so it is `q`
  have hc0 : (star (v.f0 0) * v.f1 0).re = 0 := by
    rw [f0_zero hd hb h0 h1, f1_zero hd hb h0 h1]; simp
  have hq0 : q = 0 := (huniq 0 (by rw [sub_zero, abs_zero, hn1]; positivity) hc0).symm
  subst hq0
  rw [hn1] at hmono hanti hlow
  simp only [zero_add, zero_sub] at hmono hanti hlow
  exact ⟨hmono, hanti, fun y hy => by simpa using hlow y (by simpa using hy)⟩

/-- **`lem:static` on the monotone arc**: the dissipation over `[-b/192, b/192]` is at most `40 b`. -/
theorem centre_arc_dissipation (hsmall : d ≤ b ^ 2 / (32 * 48)) :
    ∫ y in (-(b / (4 * 48)))..(b / (4 * 48)), (star (v.f0 y) * v.f1 y).im ^ 2 / ‖v.f0 y‖ ^ 3
      ≤ 40 * b := by
  have hb6 := b_le hd hb h0 h1
  have hsub := sub_quarter (ℓ := b / (4 * 48)) (by rw [div_le_iff₀ (by norm_num)]; linarith)
  exact arc_dissipation (ψ := v.f0) (ψ' := v.f1) (ψ'' := v.f2) (by norm_num) hb hd hsmall
    (fun y hy => v.d0 (hsub hy)) (fun y hy => v.d1 (hsub hy)) (fun y hy => v.b2 (hsub hy))
    (f0_zero hd hb h0 h1) (f1_zero hd hb h0 h1)

/-- **The doubled core dissipates**: at least `1.5 b` over `[-2d/b, 2d/b]`. -/
theorem centre_core (hd3 : d ≤ 3) (hsmall : d ≤ b ^ 4 / (10 ^ 5 * 48 ^ 2)) :
    1.5 * b ≤ ∫ y in (-(2 * d / b))..(2 * d / b), (star (v.f0 y) * v.f1 y).im ^ 2 / ‖v.f0 y‖ ^ 3 := by
  have hb6 := b_le hd hb h0 h1
  have h2 : 2 * d / b ≤ 1 / 4 := by
    have hb3 : b ^ 3 ≤ 216 := by nlinarith [pow_le_pow_left₀ hb.le hb6 3]
    rw [div_le_iff₀ hb]
    have : d ≤ b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) := by
      calc d ≤ b ^ 4 / (10 ^ 5 * 48 ^ 2) := hsmall
        _ = b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) := by ring
    have : b * (b ^ 3 / (10 ^ 5 * 48 ^ 2)) ≤ b * (216 / (10 ^ 5 * 48 ^ 2)) :=
      mul_le_mul_of_nonneg_left (by gcongr) hb.le
    nlinarith
  have hsub := sub_quarter h2
  exact core_dissipation_window (ψ := v.f0) (ψ' := v.f1) (ψ'' := v.f2) (A := 48) (by norm_num) hb hd
    hd3 hsmall (fun y hy => v.d0 (hsub hy)) (fun y hy => v.d1 (hsub hy))
    (fun y hy => v.b2 (hsub hy)) (f0_zero hd hb h0 h1) (f1_zero hd hb h0 h1)

end NormWindow

end Untwisting
