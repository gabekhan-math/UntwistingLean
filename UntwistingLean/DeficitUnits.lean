import Mathlib
import UntwistingLean.DeficitFast
import UntwistingLean.ArcScaling

/-!
# The deficit in the paper's units

At the near-miss time `σ₀`, the original window in arclength `s` from `q` is
`ψ_arc(s) = ψ(φ(s), σ₀)`, with arclength derivatives `ψ_arc' = ψ_ξ g`, `ψ_arc'' = ψ_ξξ g² + ψ_ξ g'`
(`g = φ' = 1/ν(φ, σ₀)`). The recentred window's slice at time `0` is the rescaling
`(λc₀ψ_arc(λ·), λ²c₀ψ_arc'(λ·), λ³c₀ψ_arc''(λ·))` (`slice_eq`). So its Dirichlet integral is
`λ²` times the original one and its weighted dissipation is at least `λ²` times the original one
(`ArcScaling`).
-/

open Set Metric Filter Topology Real

namespace Untwisting

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

/-- The curvature in arclength at the near-miss time. -/
noncomputable def ψa (s : ℝ) : ℂ := w.ψ (D.φ s, D.σ0)
noncomputable def ψa1 (s : ℝ) : ℂ := pξ w.ψ (D.φ s, D.σ0) * D.g s
noncomputable def ψa2 (s : ℝ) : ℂ :=
  pξ (pξ w.ψ) (D.φ s, D.σ0) * D.g s ^ 2
    + pξ w.ψ (D.φ s, D.σ0) * (-(pξ w.ν (D.φ s, D.σ0) * D.g s) / w.ν (D.φ s, D.σ0) ^ 2)

lemma lc_mul (y : ℝ) : lc * (y : ℂ) = ((NormWindow.lamR * y : ℝ) : ℂ) := by
  rw [lc_eq]; push_cast; ring

lemma Φ_y0 (y : ℝ) : D.Φ ((y : ℂ), ((0 : ℝ) : ℂ)) = (D.φ ((NormWindow.lamR * y : ℝ) : ℂ), (D.σ0 : ℂ)) := by
  simp only [Φ, lc_mul, Complex.ofReal_zero, mul_zero, add_zero]

lemma E00 : D.E ((0 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_zero]; exact D.E0

/-- The slice of the recentred window at time `0` is the rescaled arclength curvature. -/
lemma slice_eq {y : ℝ} (hy : |y| < 1) :
    D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)) = scl NormWindow.lamR 1 D.c0 D.ψa y ∧
    pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)) = scl NormWindow.lamR 2 D.c0 D.ψa1 y ∧
    pξ (pξ D.window.ψ) ((y : ℂ), ((0 : ℝ) : ℂ)) = scl NormWindow.lamR 3 D.c0 D.ψa2 y := by
  have hp : ((y : ℂ), ((0 : ℝ) : ℂ)) ∈ Upoly w.T := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
    · rw [Complex.ofReal_zero]; exact mem_ball_self w.T_pos
  have hl : (lc : ℂ) = ((NormWindow.lamR : ℝ) : ℂ) := lc_eq
  refine ⟨?_, ?_, ?_⟩
  · change D.ψ' _ = _
    simp only [ψ', scl, ψa, D.E00, D.Φ_y0]
    rw [hl]; push_cast; ring
  · change pξ D.ψ' _ = _
    rw [D.pξψ' hp]
    simp only [scl, ψa1, D.E00, D.Φ_y0, lc_mul]
    rw [hl]; push_cast; ring
  · change pξ (pξ D.ψ') _ = _
    rw [D.pξpξψ' hp]
    simp only [scl, ψa2, D.E00, D.Φ_y0, lc_mul]
    rw [hl]; push_cast; ring

/-- The Dirichlet integrand in arclength. -/
noncomputable def dirA (s : ℝ) : ℝ :=
  ‖D.ψa s‖ * (tauW' D.ψa D.ψa1 D.ψa2 s / tauW D.ψa D.ψa1 s) ^ 2

lemma dirA_nonneg (s : ℝ) : 0 ≤ D.dirA s := by unfold dirA; positivity

lemma iiInt_continuousOn {ψ ψ1 : ℝ → ℂ} {s : Set ℝ} (h0 : ContinuousOn ψ s)
    (h1 : ContinuousOn ψ1 s) (hκ : ∀ y ∈ s, ψ y ≠ 0) (hζ : ∀ y ∈ s, 0 < (star (ψ y) * ψ1 y).im) :
    ContinuousOn (iiInt ψ ψ1) s := by
  have hz : ContinuousOn (fun y => (star (ψ y) * ψ1 y).im) s :=
    Complex.continuous_im.comp_continuousOn ((continuous_star.comp_continuousOn h0).mul h1)
  have hk : ContinuousOn (fun y => ‖ψ y‖) s := continuous_norm.comp_continuousOn h0
  have hkne : ∀ y ∈ s, ‖ψ y‖ ≠ 0 := fun y hy => norm_ne_zero_iff.2 (hκ y hy)
  unfold iiInt
  refine ((hz.pow 2).div (hk.pow 3) (fun y hy => pow_ne_zero _ (hkne y hy))).mul
    (ContinuousOn.sup (((hz.div (hk.pow 4) (fun y hy => pow_ne_zero _ (hkne y hy))).log
      (fun y hy => (div_pos (hζ y hy) (pow_pos (norm_pos_iff.2 (hκ y hy)) 4)).ne')).sub
      continuousOn_const) continuousOn_const)

set_option maxHeartbeats 16000000 in
/-- **The paper's deficit is a deficit of the recentred window.** If, in arclength at the
near-miss time, `II_arc(|s| ≤ λR) - D_arc(|s| ≤ λe√h) > X` with `λ²X` at least the allowed loss of
`noopen` (`-LHS`), then the eight-against-six conclusion fails in the recentred window. -/
theorem not_NOConcl (S : NormWindow.NOStatic D.window) {X : ℝ}
    (hIIint : IntervalIntegrable (iiInt D.ψa D.ψa1) MeasureTheory.volume
      (-(NormWindow.lamR * S.R)) (NormWindow.lamR * S.R))
    (hDint : IntervalIntegrable D.dirA MeasureTheory.volume
      (-(NormWindow.lamR * (exp 1 * √S.h))) (NormWindow.lamR * (exp 1 * √S.h)))
    (hX : -(8 * S.b * log (√S.h / (S.d / S.b)) - 8 * S.b * log 83 - S.b / 4
          - (6 * S.b * log (1 / S.d) + 2 * S.b * max (log S.b) 0 + 2 * S.b))
        ≤ NormWindow.lamR ^ 2 * X)
    (hdef : X < (∫ s in (-(NormWindow.lamR * S.R))..(NormWindow.lamR * S.R), iiInt D.ψa D.ψa1 s)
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
  have hRI : ∀ y ∈ Icc (-S.R) S.R, |y| < 1 := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hIIW : L ^ 2 * (∫ s in (-(L * S.R))..(L * S.R), iiInt D.ψa D.ψa1 s)
      ≤ ∫ y in (-S.R)..S.R, iiInt (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
          (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) y := by
    have e := integral_scale (a := -S.R) (b := S.R) hL0 (iiInt D.ψa D.ψa1)
    rw [mul_neg] at e
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun y hy => ?_
    · have := (hIIint.comp_mul_left (c := L)).const_mul (L ^ 3)
      rwa [neg_div, mul_div_cancel_left₀ _ hL0.ne'] at this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      have hc0 : ContinuousOn (fun y : ℝ => D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-S.R) S.R) :=
        fun y hy => (hasDerivAt_real_ξ D.window.aψ (hmemW y (hRI y hy))).continuousAt.continuousWithinAt
      have hc1 : ContinuousOn (fun y : ℝ => pξ D.window.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) (Icc (-S.R) S.R) :=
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
  rw [hII', hD1, hD2] at hineq
  have : -(L * (S.d / S.b)) = L * -(S.d / S.b) := by ring
  have : -(L * y'') = L * -y'' := by ring
  have m1 := mul_le_mul_of_nonneg_left hsub (sq_nonneg L)
  have m2 := mul_lt_mul_of_pos_left hdef (by positivity : (0 : ℝ) < L ^ 2)
  linarith

end RecData

end Untwisting
