import UntwistingLean.DeficitUnits
import UntwistingLean.WindowIIOuter
import UntwistingLean.WindowHeat

/-!
# The deficit in the paper's units, with `II` over the whole super-flat component

`not_NOConcl₂`: as `not_NOConcl`, but the weighted dissipation in the deficit is taken over
`|s| ≤ λR₂` (in the recentred window `|y| ≤ R₂`, with `R₂ ≥ R = d log(1/d)/b`), which contains the
component `I^θ` once `R₂ ≥ 2θ/b`. The outer tails are controlled by `II_outer` and cost `3b/4`,
added to the allowed loss.
-/

open Set Metric Filter Topology Real

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

set_option maxHeartbeats 16000000 in
theorem not_NOConcl₂ (S : NormWindow.NOStatic D.window) {X R₂ : ℝ}
    (hSR : S.R = log (1 / S.d) * S.d / S.b) (hR₂ : S.R ≤ R₂) (hR₂ℓ : R₂ ≤ S.b / (4 * 48))
    (hsmall : 48 ^ 2 * R₂ ^ 2 / S.b * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / S.b)) 0)
      ≤ S.b / 100)
    (hIIint : IntervalIntegrable (iiInt D.ψa D.ψa1) MeasureTheory.volume
      (-(NormWindow.lamR * R₂)) (NormWindow.lamR * R₂))
    (hDint : IntervalIntegrable D.dirA MeasureTheory.volume
      (-(NormWindow.lamR * (exp 1 * √S.h))) (NormWindow.lamR * (exp 1 * √S.h)))
    (hX : -(8 * S.b * log (√S.h / (S.d / S.b)) - 8 * S.b * log 83 - S.b / 4
          - (6 * S.b * log (1 / S.d) + 2 * S.b * max (log S.b) 0 + 2 * S.b)) + 3 / 4 * S.b
        ≤ NormWindow.lamR ^ 2 * X)
    (hdef : X < (∫ s in (-(NormWindow.lamR * R₂))..(NormWindow.lamR * R₂), iiInt D.ψa D.ψa1 s)
      - ∫ s in (-(NormWindow.lamR * (exp 1 * √S.h)))..(NormWindow.lamR * (exp 1 * √S.h)), D.dirA s) :
    ¬ D.window.NOConcl S.d S.b S.h S.R := by
  rintro ⟨y'', h1, h2, hineq⟩
  set L := NormWindow.lamR with hL
  have hL0 : 0 < L := by rw [hL, NormWindow.lamR]; norm_num
  have hL1 : L ≤ 1 := by rw [hL, NormWindow.lamR]; norm_num
  have hc := D.hc0
  have hT := w.T_pos
  -- sizes
  have hb := S.hb
  have hd := S.hd
  have hsh : 0 < √S.h := Real.sqrt_pos.2 S.hh
  have he1 : 1 ≤ exp 1 := one_le_exp zero_le_one
  have hdb : 0 < S.d / S.b := div_pos hd hb
  have hgap := S.hgap
  have hwin := S.hwin
  have hℓ2 := S.hℓ2
  have hb6 : S.b ≤ 6 := by
    have := D.window.dpsi_le (ξ := 0) (σ := 0) (by simp) (mem_ball_self hT)
    rwa [S.hψ'0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at this
  have hRb := S.hRℓ
  have hR0 : 0 ≤ S.R :=
    le_trans (div_nonneg (mul_nonneg (by linarith [S.hL96]) hd.le) hb.le) S.haR
  have hRsmall : S.R < 1 := by linarith
  have hy''1 : exp 1 * √S.h < 1 := by linarith
  -- the Dirichlet side: `D' = λ² D_arc` on the flanks
  have hDflank : ∀ a b' : ℝ, |a| < 1 → |b'| < 1 → a ≤ b' →
      (∫ x in a..b', ‖D.window.ψ ((x : ℂ), ((0 : ℝ) : ℂ))‖
        * (tauW' (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
            (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
            (fun y : ℝ => pξ (pξ D.window.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))) x
          / tauW (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
            (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) x) ^ 2)
      = L ^ 2 * ∫ s in (L * a)..(L * b'), D.dirA s := by
    intro a b' ha hb' hab
    rw [← integral_scale hL0]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have hx1 : ∀ z : ℝ, |z| < 1 → |z| < 1 := fun z h => h
    have habs : ∀ z ∈ Icc a b', |z| < 1 := fun z hz => by
      rw [abs_lt]; constructor <;> linarith [hz.1, hz.2, (abs_lt.1 ha).1, (abs_lt.1 hb').2]
    -- pointwise: rewrite the three slice functions at `x`
    have hs := D.slice_eq (habs x hx)
    unfold tauW' tauW
    beta_reduce
    rw [hs.1, hs.2.1, hs.2.2]
    have := dir_scale (lam := L) (c := D.c0) (ψ := D.ψa) (ψ1 := D.ψa1) (ψ2 := D.ψa2) hc hL0 x
    unfold tauW' tauW at this
    simpa [dirA, tauW', tauW] using this
  -- the weighted-dissipation side: `II' ≥ λ² II_arc`
  have hmemW : ∀ y : ℝ, |y| < 1 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly w.T := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
    · rw [Complex.ofReal_zero]; exact mem_ball_self hT
  have hR₂1 : R₂ < 1 := by linarith
  have hRI : ∀ y ∈ Icc (-R₂) R₂, |y| < 1 := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hIIW : L ^ 2 * (∫ s in (-(L * R₂))..(L * R₂), iiInt D.ψa D.ψa1 s)
      ≤ ∫ y in (-R₂)..R₂, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y := by
    have e := integral_scale (a := -R₂) (b := R₂) hL0 (iiInt D.ψa D.ψa1)
    rw [mul_neg] at e
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun y hy => ?_
    · have := (hIIint.comp_mul_left (c := L)).const_mul (L ^ 3)
      rwa [neg_div, mul_div_cancel_left₀ _ hL0.ne'] at this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      have hc0 : ContinuousOn (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-R₂) R₂) :=
        fun y hy => (hasDerivAt_real_ξ D.window.aψ (hmemW y (hRI y hy))).continuousAt.continuousWithinAt
      have hc1 : ContinuousOn (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-R₂) R₂) :=
        fun y hy => (hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ)
          (hmemW y (hRI y hy))).continuousAt.continuousWithinAt
      exact iiInt_continuousOn hc0 hc1 (fun y hy => (D.window.W4 y 0 (hmemW y (hRI y hy))).1)
        (fun y hy => (D.window.W4 y 0 (hmemW y (hRI y hy))).2)
    · have hy1 := hRI y hy
      obtain ⟨hW0, hWζ⟩ := D.window.W4 y 0 (hmemW y hy1)
      obtain ⟨hs1, hs2, -⟩ := D.slice_eq hy1
      rw [hs1] at hW0
      rw [hs1, hs2, star_scl hc, Complex.im_ofReal_mul] at hWζ
      have hζa : 0 < (star (D.ψa (L * y)) * D.ψa1 (L * y)).im := by
        have : 0 < L ^ (1 + 2) := by positivity
        exact (pos_iff_pos_of_mul_pos hWζ).1 this
      have hκa : 0 < ‖D.ψa (L * y)‖ := by
        refine norm_pos_iff.2 fun h => hW0 ?_
        rw [← hL]; simp [scl, h]
      have key := ii_scale (c := D.c0) hc hL0 hL1 hζa hκa
      unfold iiInt at key ⊢
      beta_reduce
      rw [hs1, hs2]
      exact key
  -- the Dirichlet side, restricted to the flanks
  have hpts : -(exp 1 * √S.h) ≤ -y'' ∧ -y'' ≤ -(S.d / S.b) ∧ -(S.d / S.b) ≤ S.d / S.b ∧
      S.d / S.b ≤ y'' ∧ y'' ≤ exp 1 * √S.h := ⟨by linarith, by linarith, by linarith, by linarith, h2⟩
  have hy''a : |y''| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hdba : |S.d / S.b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hD1 := hDflank (S.d / S.b) y'' hdba hy''a (by linarith)
  have hD2 := hDflank (-y'') (-(S.d / S.b)) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  have hsub : (∫ s in (L * (S.d / S.b))..(L * y''), D.dirA s)
      + (∫ s in (L * -y'')..(L * -(S.d / S.b)), D.dirA s)
      ≤ ∫ s in (-(L * (exp 1 * √S.h)))..(L * (exp 1 * √S.h)), D.dirA s := by
    set p0 := -(L * (exp 1 * √S.h))
    set p1 := L * -y''
    set p2 := L * -(S.d / S.b)
    set p3 := L * (S.d / S.b)
    set p4 := L * y''
    set p5 := L * (exp 1 * √S.h)
    have o1 : p0 ≤ p1 := by simp only [p0, p1]; nlinarith
    have o2 : p1 ≤ p2 := by simp only [p1, p2]; nlinarith
    have o3 : p2 ≤ p3 := by simp only [p2, p3]; nlinarith
    have o4 : p3 ≤ p4 := by simp only [p3, p4]; nlinarith
    have o5 : p4 ≤ p5 := by simp only [p4, p5]; nlinarith
    have hI : ∀ a b, p0 ≤ a → a ≤ b → b ≤ p5 → IntervalIntegrable D.dirA MeasureTheory.volume a b :=
      fun a b ha hab hb => hDint.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha hb)
    have n1 : 0 ≤ ∫ s in p0..p1, D.dirA s := intervalIntegral.integral_nonneg o1 fun s _ => D.dirA_nonneg s
    have n3 : 0 ≤ ∫ s in p2..p3, D.dirA s := intervalIntegral.integral_nonneg o3 fun s _ => D.dirA_nonneg s
    have n5 : 0 ≤ ∫ s in p4..p5, D.dirA s := intervalIntegral.integral_nonneg o5 fun s _ => D.dirA_nonneg s
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hI p0 p1 le_rfl o1 (by linarith))
      (hI p1 p2 o1 o2 (by linarith))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hI p0 p2 le_rfl (by linarith) (by linarith))
      (hI p2 p3 (by linarith) o3 (by linarith))
    have a3 := intervalIntegral.integral_add_adjacent_intervals (hI p0 p3 le_rfl (by linarith) (by linarith))
      (hI p3 p4 (by linarith) o4 (by linarith))
    have a4 := intervalIntegral.integral_add_adjacent_intervals (hI p0 p4 le_rfl (by linarith) (by linarith))
      (hI p4 p5 (by linarith) o5 le_rfl)
    linarith
  -- the contradiction
  have hII' : (∫ y in (-S.R)..S.R, (star (D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
        * pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im ^ 2 / ‖D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 3
        * max (log ((star (D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          * pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im / ‖D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 4) - 2) 0)
      = ∫ y in (-S.R)..S.R, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y := rfl
  -- the outer tail: from `|y| ≤ R₂` back to `|y| ≤ R`
  have hIy : ∀ y ∈ Icc (-(S.b / (4 * 48))) (S.b / (4 * 48)), |y| < 1 / 2 := fun y hy =>
    (abs_le.2 hy).trans_lt (by linarith)
  have hmem0 : ∀ y : ℝ, |y| < 1 / 2 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly D.window.T := fun y hy =>
    D.window.mem_real hy le_rfl (by have := D.window.T_pos; linarith)
  have hξy : ∀ y : ℝ, |y| < 1 / 2 → ‖(y : ℂ)‖ < 1 / 2 := fun y hy => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hOuter := II_outer (ψ := fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ' := fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ'' := fun y : ℝ => pξ (pξ D.window.ψ) ((y : ℂ), ((0 : ℝ) : ℂ)))
    (by norm_num : (0 : ℝ) < 48) hb hd S.hd1 S.hL96 S.hε S.hWb (by rw [← hSR]; exact hR₂) hR₂ℓ
    (by linarith)
    (fun y hy => hasDerivAt_real_ξ D.window.aψ (hmem0 y (hIy y hy)))
    (fun y hy => hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ) (hmem0 y (hIy y hy)))
    (fun y hy => D.window.ddpsi_le (hξy y (hIy y hy)) (hmem0 y (hIy y hy)).2)
    (by simp only [Complex.ofReal_zero]; exact S.hψ0)
    (by simp only [Complex.ofReal_zero]; exact S.hψ'0)
    (fun y hy => D.window.zeta_pos (hmem0 y ((abs_le.2 hy).trans_lt (by linarith))))
    hsmall
  rw [← hSR] at hOuter
  have hW2 : (∫ y in (-R₂)..R₂, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y)
      ≤ (∫ y in (-S.R)..S.R, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y) + 3 / 4 * S.b := hOuter
  rw [hII', hD1, hD2] at hineq
  have : -(L * (S.d / S.b)) = L * -(S.d / S.b) := by ring
  have : -(L * y'') = L * -y'' := by ring
  have m1 := mul_le_mul_of_nonneg_left hsub (sq_nonneg L)
  have m2 := mul_lt_mul_of_pos_left hdef (by positivity : (0 : ℝ) < L ^ 2)
  linarith

set_option maxHeartbeats 16000000 in
/-- **The arclength weighted dissipation out to `λR₂` is bounded by the static bound** (plus the
outer tails), divided by `λ²`. -/
theorem II_arc_le₂ (S : NormWindow.NOStatic D.window) {R₂ : ℝ}
    (hSR : S.R = log (1 / S.d) * S.d / S.b) (hR₂ : S.R ≤ R₂) (hR₂ℓ : R₂ ≤ S.b / (4 * 48))
    (hsmall : 48 ^ 2 * R₂ ^ 2 / S.b * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / S.b)) 0)
      ≤ S.b / 100)
    (hIIint : IntervalIntegrable (iiInt D.ψa D.ψa1) MeasureTheory.volume
      (-(NormWindow.lamR * R₂)) (NormWindow.lamR * R₂)) :
    NormWindow.lamR ^ 2 * (∫ s in (-(NormWindow.lamR * R₂))..(NormWindow.lamR * R₂), iiInt D.ψa D.ψa1 s)
      ≤ 6 * S.b * log (1 / S.d) + 2 * S.b * max (log S.b) 0 + 2 * S.b + 3 / 4 * S.b := by
  set L := NormWindow.lamR with hL
  have hL0 : 0 < L := by rw [hL, NormWindow.lamR]; norm_num
  have hL1 : L ≤ 1 := by rw [hL, NormWindow.lamR]; norm_num
  have hc := D.hc0
  have hT := w.T_pos
  have hb := S.hb
  have hd := S.hd
  have hb6 : S.b ≤ 6 := by
    have := D.window.dpsi_le (ξ := 0) (σ := 0) (by simp) (mem_ball_self hT)
    rwa [S.hψ'0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at this
  have hR₂1 : R₂ < 1 := by linarith
  have hR0 : 0 ≤ S.R :=
    le_trans (div_nonneg (mul_nonneg (by linarith [S.hL96]) hd.le) hb.le) S.haR
  have hmemW : ∀ y : ℝ, |y| < 1 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly w.T := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
    · rw [Complex.ofReal_zero]; exact mem_ball_self hT
  have hRI : ∀ y ∈ Icc (-R₂) R₂, |y| < 1 := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hIIW : L ^ 2 * (∫ s in (-(L * R₂))..(L * R₂), iiInt D.ψa D.ψa1 s)
      ≤ ∫ y in (-R₂)..R₂, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y := by
    have e := integral_scale (a := -R₂) (b := R₂) hL0 (iiInt D.ψa D.ψa1)
    rw [mul_neg] at e
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun y hy => ?_
    · have := (hIIint.comp_mul_left (c := L)).const_mul (L ^ 3)
      rwa [neg_div, mul_div_cancel_left₀ _ hL0.ne'] at this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      have hc0 : ContinuousOn (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-R₂) R₂) :=
        fun y hy => (hasDerivAt_real_ξ D.window.aψ (hmemW y (hRI y hy))).continuousAt.continuousWithinAt
      have hc1 : ContinuousOn (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-R₂) R₂) :=
        fun y hy => (hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ)
          (hmemW y (hRI y hy))).continuousAt.continuousWithinAt
      exact iiInt_continuousOn hc0 hc1 (fun y hy => (D.window.W4 y 0 (hmemW y (hRI y hy))).1)
        (fun y hy => (D.window.W4 y 0 (hmemW y (hRI y hy))).2)
    · have hy1 := hRI y hy
      obtain ⟨hW0, hWζ⟩ := D.window.W4 y 0 (hmemW y hy1)
      obtain ⟨hs1, hs2, -⟩ := D.slice_eq hy1
      rw [hs1] at hW0
      rw [hs1, hs2, star_scl hc, Complex.im_ofReal_mul] at hWζ
      have hζa : 0 < (star (D.ψa (L * y)) * D.ψa1 (L * y)).im := by
        have : 0 < L ^ (1 + 2) := by positivity
        exact (pos_iff_pos_of_mul_pos hWζ).1 this
      have hκa : 0 < ‖D.ψa (L * y)‖ := by
        refine norm_pos_iff.2 fun h => hW0 ?_
        rw [← hL]; simp [scl, h]
      have key := ii_scale (c := D.c0) hc hL0 hL1 hζa hκa
      unfold iiInt at key ⊢
      beta_reduce
      rw [hs1, hs2]
      exact key
  have hIy : ∀ y ∈ Icc (-(S.b / (4 * 48))) (S.b / (4 * 48)), |y| < 1 / 2 := fun y hy =>
    (abs_le.2 hy).trans_lt (by linarith)
  have hmem0 : ∀ y : ℝ, |y| < 1 / 2 → ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly D.window.T := fun y hy =>
    D.window.mem_real hy le_rfl (by have := D.window.T_pos; linarith)
  have hξy : ∀ y : ℝ, |y| < 1 / 2 → ‖(y : ℂ)‖ < 1 / 2 := fun y hy => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hOuter := II_outer (ψ := fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ' := fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ'' := fun y : ℝ => pξ (pξ D.window.ψ) ((y : ℂ), ((0 : ℝ) : ℂ)))
    (by norm_num : (0 : ℝ) < 48) hb hd S.hd1 S.hL96 S.hε S.hWb (by rw [← hSR]; exact hR₂) hR₂ℓ
    (by linarith)
    (fun y hy => hasDerivAt_real_ξ D.window.aψ (hmem0 y (hIy y hy)))
    (fun y hy => hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ) (hmem0 y (hIy y hy)))
    (fun y hy => D.window.ddpsi_le (hξy y (hIy y hy)) (hmem0 y (hIy y hy)).2)
    (by simp only [Complex.ofReal_zero]; exact S.hψ0)
    (by simp only [Complex.ofReal_zero]; exact S.hψ'0)
    (fun y hy => D.window.zeta_pos (hmem0 y ((abs_le.2 hy).trans_lt (by linarith))))
    hsmall
  rw [← hSR] at hOuter
  have hStatic := II_window_static (ψ := fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ' := fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
    (ψ'' := fun y : ℝ => pξ (pξ D.window.ψ) ((y : ℂ), ((0 : ℝ) : ℂ)))
    (by norm_num : (0 : ℝ) < 48) hb hd S.hd1 S.hL96 S.hε S.hlb S.hWb S.haR S.hRℓ S.hR
    (fun y hy => hasDerivAt_real_ξ D.window.aψ (hmem0 y (hIy y hy)))
    (fun y hy => hasDerivAt_real_ξ (analyticOnNhd_pξ D.window.aψ) (hmem0 y (hIy y hy)))
    (fun y hy => D.window.ddpsi_le (hξy y (hIy y hy)) (hmem0 y (hIy y hy)).2)
    (by simp only [Complex.ofReal_zero]; exact S.hψ0)
    (by simp only [Complex.ofReal_zero]; exact S.hψ'0)
    (fun y hy => D.window.zeta_pos (hmem0 y ((abs_le.2 hy).trans_lt (by linarith [S.hRℓ]))))
  have e1 : (∫ y in (-R₂)..R₂, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y)
      ≤ (∫ y in (-S.R)..S.R, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y) + 3 / 4 * S.b := hOuter
  have e2 : (∫ y in (-S.R)..S.R, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y)
      ≤ 6 * S.b * log (1 / S.d) + 2 * S.b * max (log S.b) 0 + 2 * S.b := hStatic
  linarith

end RecData

end Untwisting
