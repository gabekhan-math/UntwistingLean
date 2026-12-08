import UntwistingLean.DeficitInt
import UntwistingLean.StaticNM

/-!
# `prop:deficit` on a window from the setting (NM), with no static hypotheses

At a Morse near-miss `(q, σ₀)` of a normalised window with slope `|ψ_ξ| ≥ Γ^{-P}` and gap
`d ≤ θ ≤ Γ^{-N}`, a deficit in the paper's units (the weighted dissipation over the whole
super-flat component exceeds the Dirichlet term on the horizon by more than
`(8P + 4C + 9) b log Γ`, `b` the arclength slope) forces a fast opening (`FastNM`). The static
hypotheses of `prop:noopen` are supplied by `mkStatic`/`staticHyp_of_NM` in the recentred window
(slope `λ²b`, gap `λd`, `λ = 1/32`, horizon `√(λd) Γ^{-C}`), the outer tails by `II_outer`, the
integrability by `DeficitInt`.
-/

open Set Metric Filter Topology Real

namespace Untwisting

section Arith

lemma log_G_ge {G : ℝ} (hG : 1e27 ≤ G) : 47 ≤ log G := by
  have h3 : exp 47 < 3 ^ 47 := by
    have := Real.exp_one_lt_d9
    calc exp 47 = exp 1 ^ 47 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 47 := by gcongr; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have : (3 : ℝ) ^ 47 ≤ 1e27 := by norm_num
  linarith

/-- The allowed loss of `noopen` (with the outer tails) at the horizon `√(√d Γ^{-C})`. -/
lemma loss_bound {P C G b d h : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hG : 1e27 ≤ G)
    (hb : G ^ (-(P + 1)) ≤ b) (hb6 : b ≤ 6) (hd : 0 < d) (hh : h = √d * G ^ (-C)) :
    -(8 * b * log (√h / (d / b)) - 8 * b * log 83 - b / 4
        - (6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b)) + 3 / 4 * b
      ≤ (8 * P + 4 * C + 9) * b * log G := by
  have hG0 : 0 < G := by linarith
  have hbp : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hG0 _) hb
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hgC : 0 < G ^ (-C) := Real.rpow_pos_of_pos hG0 _
  have hh0 : 0 < h := by rw [hh]; positivity
  have hlh : log h = 1 / 2 * log d - C * log G := by
    rw [hh, Real.log_mul hsd.ne' hgC.ne', Real.log_sqrt hd.le, Real.log_rpow hG0]; ring
  have hlog1 : log (√h / (d / b)) = 1 / 2 * log h - log d + log b := by
    rw [Real.log_div (Real.sqrt_pos.2 hh0).ne' (div_pos hd hbp).ne', Real.log_sqrt hh0.le,
      Real.log_div hd.ne' hbp.ne']; ring
  have hlog2 : log (1 / d) = -log d := by rw [one_div, Real.log_inv]
  have hlb : -(P + 1) * log G ≤ log b := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hG0 _) hb
    rw [Real.log_rpow hG0] at this; linarith
  have hlb6 : max (log b) 0 ≤ 2 := by
    refine max_le ?_ (by norm_num)
    have : log b ≤ log 6 := Real.log_le_log hbp hb6
    have : log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 := Real.exp_one_gt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    linarith
  have h83 : log 83 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := pow_le_pow_left₀ (by norm_num) h1.le 5
    linarith [show (2.7182818283 : ℝ) ^ 5 ≥ 83 by norm_num]
  have hL := log_G_ge hG
  rw [hlog1, hlh, hlog2]
  have e : -(8 * b * (1 / 2 * (1 / 2 * log d - C * log G) - log d + log b) - 8 * b * log 83 - b / 4
        - (6 * b * -log d + 2 * b * max (log b) 0 + 2 * b)) + 3 / 4 * b
      = 4 * C * b * log G - 8 * b * log b + 2 * b * max (log b) 0 + 8 * b * log 83 + 3 * b := by
    ring
  rw [e]
  have t1 : -8 * b * log b ≤ 8 * (P + 1) * b * log G := by nlinarith
  have t2 : 2 * b * max (log b) 0 + 8 * b * log 83 + 3 * b ≤ 47 * b := by nlinarith
  have t3 : 47 * b ≤ b * log G := by nlinarith
  nlinarith

/-- The outer-tail radius `R₂ = max(L d/b, 2θ/b)` is small. -/
lemma R2_bounds {b d θ e f R₂ : ℝ} (hb : e ≤ b) (he : 0 < e) (he1 : e ≤ 1) (hb6 : b ≤ 6)
    (hd : 0 < d) (hd1 : d < 1) (hsd : √d ≤ f) (hθ0 : 0 ≤ θ) (hθ : θ ≤ f) (hf : f ≤ 1e-27 * e ^ 3)
    (hR₂ : R₂ = max (log (1 / d) * d / b) (2 * θ / b)) :
    R₂ ≤ b / (4 * 48) ∧
      48 ^ 2 * R₂ ^ 2 / b * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / b)) 0) ≤ b / 100 := by
  have hbp : 0 < b := lt_of_lt_of_le he hb
  have hL0 : 0 < log (1 / d) := Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
  have hR0 : 0 < R₂ := by rw [hR₂]; exact lt_max_of_lt_left (by positivity)
  -- `L d ≤ 2√d`
  have hLd : log (1 / d) * d ≤ 2 * √d := by
    have := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' 1 hd.le, Real.sqrt_one] at this
    have hs : 0 < √d := Real.sqrt_pos.2 hd
    have e1 : 1 / √d / (1 / 2) * d = 2 * √d := by
      field_simp; nlinarith [Real.mul_self_sqrt hd.le, Real.sq_sqrt hd.le]
    calc log (1 / d) * d ≤ 1 / √d / (1 / 2) * d := mul_le_mul_of_nonneg_right this hd.le
      _ = 2 * √d := e1
  have he3 : e ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ he.le hb 3
  have hRb : R₂ ≤ 2e-27 * b ^ 2 := by
    rw [hR₂]
    have hb3 : 2 * f / b ≤ 2e-27 * b ^ 2 := by
      rw [div_le_iff₀ hbp]; nlinarith
    refine max_le ?_ ?_
    · calc log (1 / d) * d / b ≤ 2 * f / b := div_le_div_of_nonneg_right (by linarith) hbp.le
        _ ≤ _ := hb3
    · calc 2 * θ / b ≤ 2 * f / b := by gcongr
        _ ≤ _ := hb3
  have hb2 : b ^ 2 ≤ 36 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hR1 : R₂ ≤ 1 := by nlinarith
  have hRbb : R₂ ≤ b := by nlinarith
  -- `R² log(1/R) ≤ R`, `R² ≤ R`, `log⁺(1/b) ≤ 1/b`
  have hl1 : R₂ ^ 2 * log (1 / R₂) ≤ R₂ := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hR0)
    have : R₂ ^ 2 * log (1 / R₂) ≤ R₂ ^ 2 * (1 / R₂) := by
      have : log (1 / R₂) ≤ 1 / R₂ := by linarith
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have e : R₂ ^ 2 * (1 / R₂) = R₂ := by field_simp
    linarith
  have hlb : max (log (1 / b)) 0 ≤ 1 / b := by
    refine max_le ?_ (by positivity)
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hbp); linarith
  have hin : R₂ ^ 2 * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / b)) 0) ≤ 13 / 4 * R₂ := by
    have t1 : R₂ ^ 2 * max (log (1 / b)) 0 ≤ R₂ ^ 2 * (1 / b) := mul_le_mul_of_nonneg_left hlb (sq_nonneg _)
    have t2 : R₂ ^ 2 * (1 / b) ≤ R₂ := by
      rw [show R₂ ^ 2 * (1 / b) = R₂ * (R₂ / b) by ring]
      have : R₂ / b ≤ 1 := by rw [div_le_one hbp]; exact hRbb
      nlinarith
    have t3 : R₂ ^ 2 ≤ R₂ := by nlinarith
    nlinarith
  calc 48 ^ 2 * R₂ ^ 2 / b * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / b)) 0)
      = 48 ^ 2 / b * (R₂ ^ 2 * (3 / 2 * log (1 / R₂) + 3 / 4 + max (log (1 / b)) 0)) := by ring
    _ ≤ 48 ^ 2 / b * (13 / 4 * (2e-27 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left (hin.trans (by linarith)) (by positivity)
    _ = 48 ^ 2 * (13 / 4) * 2e-27 * b := by field_simp
    _ ≤ b / 100 := by nlinarith

end Arith

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

/-- The normal form at the centre of a recentring with `c₀ = -i d/ψ(q, σ₀)`, with the slope. -/
lemma center_normal (hc : D.c0 = -Complex.I * (‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ)
      / w.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    (hcrit : (star (w.ψ ((D.q : ℂ), (D.σ0 : ℂ))) * pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))).re = 0) :
    D.window.ψ (0, 0)
        = -(((NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℝ) : ℂ) * Complex.I) ∧
      pξ D.window.ψ (0, 0) = ((NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
        / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re : ℝ) : ℂ) := by
  have hT := w.T_pos
  have hp : ((D.q : ℂ), (D.σ0 : ℂ)) ∈ Upoly w.T := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hq]
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hσ0]
  obtain ⟨hψ0, hζ⟩ := w.W4 D.q D.σ0 hp
  set ψ0 := w.ψ ((D.q : ℂ), (D.σ0 : ℂ))
  set dd := ‖ψ0‖
  have hd : 0 < dd := norm_pos_iff.2 hψ0
  obtain ⟨hc1, hc2⟩ := D.window_center
  refine ⟨?_, ?_⟩
  · rw [hc1, RecData.lc_eq, hc]
    field_simp
    push_cast; ring
  · set a1 := pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))
    set ν0 := w.ν ((D.q : ℂ), (D.σ0 : ℂ))
    have hνim : ν0.im = 0 := w.W1ν D.q D.σ0 hp
    have hνre : 3 / 4 < ν0.re := by
      have h1 := w.nu_sub_one_lt (ξ := (D.q : ℂ)) (σ := (D.σ0 : ℂ)) hp
      have h2 := Complex.abs_re_le_norm (ν0 - 1)
      rw [Complex.sub_re, Complex.one_re] at h2
      rw [abs_le] at h2; linarith [h2.1]
    have hνr : ν0 = ((ν0.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hνim])
    set ζ := (star ψ0 * a1).im
    have hz : star ψ0 * a1 = ((ζ : ℝ) : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · rw [hcrit]; simp
      · simp [ζ]
    -- `ζ/d = |a₁|`
    have hζa : ζ / dd = ‖a1‖ := by
      have hn : ‖star ψ0 * a1‖ = ζ := by
        rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hζ]
      rw [norm_mul, norm_star] at hn
      rw [← hn]; field_simp; ring
    have hψψ : star ψ0 * ψ0 = ((dd ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; simp [dd]
    have key : D.c0 * a1 = ((ζ / dd : ℝ) : ℂ) := by
      rw [hc]
      have hψne : ψ0 ≠ 0 := hψ0
      have hsne : star ψ0 ≠ 0 := by simpa using hψne
      have e1 : a1 = star ψ0 * a1 / star ψ0 := (mul_div_cancel_left₀ a1 hsne).symm
      have e2 : star ψ0 * ψ0 = (dd : ℂ) ^ 2 := by rw [hψψ]; push_cast; ring
      calc -Complex.I * (dd : ℂ) / ψ0 * a1
          = (-Complex.I * (dd : ℂ) / ψ0) * ((ζ : ℂ) * Complex.I / star ψ0) := by rw [e1, hz]
        _ = -(Complex.I * Complex.I) * (dd : ℂ) * (ζ : ℂ) / (star ψ0 * ψ0) := by field_simp
        _ = ((ζ / dd : ℝ) : ℂ) := by rw [e2, Complex.I_mul_I]; push_cast; field_simp
    rw [hc2, RecData.lc_eq]
    have : (NormWindow.lamR : ℂ) ^ 2 * D.c0 * a1 * ν0⁻¹
        = (NormWindow.lamR : ℂ) ^ 2 * (D.c0 * a1) * ν0⁻¹ := by ring
    rw [this, key, hζa]
    conv_lhs => rw [hνr]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
/-- **`prop:deficit` on a window, from (NM), with no static hypotheses.** At a near-miss
`(q, σ₀)` (critical point of `κ²`, Morse constant `‖holoA‖ ≥ 4A₀ ≥ 4Γ^{-C}`, slope
`|ψ_ξ| ≥ Γ^{-P}`, gap `d ≤ θ ≤ Γ^{-N}`), recentred with `c₀ = -i d/ψ(q, σ₀)`: if the weighted
dissipation over `|s| ≤ λR₂` (which contains `|s| ≤ 2θr/b_arc`, hence the super-flat component for the threshold `θr`)
exceeds the Dirichlet term over `|s| ≤ λe√h` (`h = √(λd) Γ^{-C}`) by more than
`(8P + 4C + 9) b_arc log Γ`, then the near-miss opens fast (`FastNM` with `κ = Γ^{-C}`). -/
theorem deficit_NM {P C N A0 θ θr : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hq : |D.q| ≤ 1 / 5)
    (hcrit : pξ w.Fk ((D.q : ℂ), (D.σ0 : ℂ)) = 0)
    (hA0 : Γ ^ (-C) ≤ A0) (hA : 4 * A0 ≤ ‖w.holoA D.q D.σ0‖)
    (hb : Γ ^ (-P) ≤ ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
    (hθ : ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ ≤ θ) (hθN : θ ≤ Γ ^ (-N))
    (hθr0 : 0 ≤ θr) (hθrN : θr ≤ Γ ^ (-N))
    (hc : D.c0 = -Complex.I * (‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ) / w.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    (hdef : (8 * P + 4 * C + 9)
        * (‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re) * log Γ
      < (∫ s in (-(NormWindow.lamR * max (log (1 / (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖))
              * (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
              / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))
            (2 * (NormWindow.lamR * θr) / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
              / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))))..(NormWindow.lamR * max
            (log (1 / (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖))
              * (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
              / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))
            (2 * (NormWindow.lamR * θr) / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
              / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))), iiInt D.ψa D.ψa1 s)
        - ∫ s in (-(NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
              * Γ ^ (-C)))))..(NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR
              * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖) * Γ ^ (-C)))), D.dirA s) :
    w.FastNM A0 θ (Γ ^ (-C)) D.σ0 := by
  have hT := w.T_pos
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hl := lamR_pos
  have hl1 : NormWindow.lamR ≤ 1 := by rw [NormWindow.lamR]; norm_num
  have hp : ((D.q : ℂ), (D.σ0 : ℂ)) ∈ Upoly w.T := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hq]
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hσ0]
  have hcrit' := (w.crit_iff hp).1 hcrit
  obtain ⟨hψ0', hψ'0'⟩ := D.center_normal hc hcrit'
  set d := ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ with hd_def
  set a1 := ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ with ha1
  set ν0 := (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re with hν0
  set d' := NormWindow.lamR * d with hd'
  set b' := NormWindow.lamR ^ 2 * a1 / ν0 with hb'
  have hd0 : 0 < d := norm_pos_iff.2 (w.W4 D.q D.σ0 hp).1
  have hν34 : 3 / 4 < ν0 := by
    have h1 := w.nu_sub_one_lt (ξ := (D.q : ℂ)) (σ := (D.σ0 : ℂ)) hp
    have h2 := Complex.abs_re_le_norm (w.ν ((D.q : ℂ), (D.σ0 : ℂ)) - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    rw [abs_le] at h2; linarith [h2.1]
  have hν54 : ν0 ≤ 5 / 4 := (Complex.re_le_norm _).trans (w.nu_bounds hp).2
  have hgP : 0 < Γ ^ (-P) := Real.rpow_pos_of_pos hΓ0 _
  have ha1p : 0 < a1 := lt_of_lt_of_le hgP hb
  -- the recentred slope and gap
  have hb'low : Γ ^ (-(P + 1)) ≤ b' := by
    have e1 : Γ ^ (-(P + 1)) = Γ ^ (-P) * (1 / Γ) := by
      rw [← rp_one hΓ0, rp_mul hΓ0]
    have : NormWindow.lamR ^ 2 * a1 / ν0 ≥ NormWindow.lamR ^ 2 * a1 / (5 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hν54
    have hlam2 : NormWindow.lamR ^ 2 = 1 / 1024 := by rw [NormWindow.lamR]; norm_num
    rw [e1]
    have h1Γ : 1 / Γ ≤ 1 / 1280 := by
      rw [div_le_div_iff₀ hΓ0 (by norm_num)]; linarith
    have h2 : Γ ^ (-P) * (1 / Γ) ≤ a1 * (1 / 1280) := mul_le_mul hb h1Γ (by positivity) ha1p.le
    have h3 : a1 * (1 / 1280) = NormWindow.lamR ^ 2 * a1 / (5 / 4) := by rw [hlam2]; ring
    linarith
  have hb'pos : 0 < b' := lt_of_lt_of_le (Real.rpow_pos_of_pos hΓ0 _) hb'low
  have hb'6 : b' ≤ 6 := by
    have := D.window.dpsi_le (ξ := 0) (σ := 0) (by simp) (mem_ball_self D.window.T_pos)
    rwa [hψ'0', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb'pos] at this
  have hd'0 : 0 < d' := by positivity
  have hdN : d ≤ Γ ^ (-N) := hθ.trans hθN
  have hd'N : d' ≤ Γ ^ (-N) := le_trans (by nlinarith) hdN
  -- the static hypotheses
  set h' := √d' * Γ ^ (-C) with hh'
  have hh0 : √d' * Γ ^ (-(C + 1)) ≤ h' :=
    mul_le_mul_of_nonneg_left (rp_anti hΓ1 (by linarith)) (Real.sqrt_nonneg _)
  have H := staticHyp_of_NM (P := P + 1) (C := C) (N := N) (G := Γ) (d := d') (b := b') (h := h')
    (T := D.window.T) (by linarith) (by linarith) hN hΓ hb'low hb'6 hd'0 hd'N D.window.hT0
    D.window.hT1 hh0 le_rfl
  have hψ0'' : D.window.ψ (0, 0) = -((d' : ℂ) * Complex.I) := by rw [hψ0']
  have hψ'0'' : pξ D.window.ψ (0, 0) = (b' : ℂ) := by rw [hψ'0']
  set S := D.window.mkStatic H hψ0'' hψ'0'' with hS
  -- sizes for the outer tail
  set e := Γ ^ (-(P + 1)) with he
  set f := Γ ^ (-(N / 2)) with hf
  have he0 : 0 < e := Real.rpow_pos_of_pos hΓ0 _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith)
  have hstep : ∀ x : ℝ, Γ ^ (-(x + 1)) ≤ 1e-27 * Γ ^ (-x) := fun x => by
    rw [← rp_mul hΓ0, rp_one hΓ0]
    have := Real.rpow_pos_of_pos hΓ0 (-x)
    have : 1 / Γ ≤ 1e-27 := by rw [div_le_iff₀ hΓ0]; linarith
    nlinarith
  have hf3 : f ≤ 1e-27 * e ^ 3 := by
    have : f ≤ Γ ^ (-(3 * (P + 1) + 1)) := rp_anti hΓ1 (by linarith)
    refine this.trans ((hstep _).trans (le_of_eq ?_))
    rw [he, rp_pow hΓ0]; push_cast; ring_nf
  have hsd' : √d' ≤ f := by
    rw [hf, ← rp_sqrt hΓ0]; exact Real.sqrt_le_sqrt hd'N
  have hθ' : NormWindow.lamR * θr ≤ f := by
    have : Γ ^ (-N) ≤ f := rp_anti hΓ1 (by linarith)
    nlinarith
  have hd'1 : d' < 1 := by
    have : f ≤ 1e-27 := by nlinarith [pow_le_one₀ he0.le he1 (n := 3)]
    have : d' ≤ f := le_trans hd'N (rp_anti hΓ1 (by linarith))
    linarith
  set R₂ := max (log (1 / d') * d' / b') (2 * (NormWindow.lamR * θr) / b') with hR₂
  obtain ⟨hR₂ℓ, hsmall⟩ := R2_bounds hb'low he0 he1 hb'6 hd'0 hd'1 hsd'
    (by positivity) hθ' hf3 hR₂
  -- the paper deficit is a deficit of the recentred window
  have hX : -(8 * S.b * log (√S.h / (S.d / S.b)) - 8 * S.b * log 83 - S.b / 4
        - (6 * S.b * log (1 / S.d) + 2 * S.b * max (log S.b) 0 + 2 * S.b)) + 3 / 4 * S.b
      ≤ NormWindow.lamR ^ 2 * ((8 * P + 4 * C + 9) * (a1 / ν0) * log Γ) := by
    have := loss_bound (P := P) (C := C) (G := Γ) (b := b') (d := d') (h := h') hP
      (by linarith) hΓ hb'low hb'6 hd'0 rfl
    have e2 : NormWindow.lamR ^ 2 * ((8 * P + 4 * C + 9) * (a1 / ν0) * log Γ)
        = (8 * P + 4 * C + 9) * b' * log Γ := by simp only [hb']; ring
    rw [e2]; exact this
  have hR₂0 : 0 ≤ R₂ := le_max_of_le_left (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 / d' by rw [le_div_iff₀ hd'0]; linarith)
    positivity)
  have hR₂1 : R₂ < 1 := by
    have : b' / (4 * 48) < 1 := by linarith
    linarith
  have hlR : NormWindow.lamR * R₂ < NormWindow.lamR := by nlinarith
  have hsh : exp 1 * √S.h < 1 := by
    have := H.sqrt_h_le
    have hb2 : b' ^ 2 ≤ 36 := by nlinarith
    have hT2 : D.window.T ^ 2 ≤ 1 := pow_le_one₀ D.window.T_pos.le D.window.hT1
    have : √h' ≤ 1e-6 * 36 := by
      have : b' ^ 2 * D.window.T ^ 2 ≤ 36 := by nlinarith [sq_nonneg b']
      nlinarith
    have := Real.exp_one_lt_d9
    show exp 1 * √h' < 1
    nlinarith [Real.sqrt_nonneg h']
  have hIIint := D.iiInt_integrable (a := NormWindow.lamR * R₂) (by positivity) hlR
  have hDint := D.dirA_integrable (a := NormWindow.lamR * (exp 1 * √S.h))
    (by positivity) (by nlinarith [Real.sqrt_nonneg S.h])
  have hnot := D.not_NOConcl₂ S (X := (8 * P + 4 * C + 9) * (a1 / ν0) * log Γ) (R₂ := R₂) rfl
    (le_max_left _ _) hR₂ℓ hsmall hIIint hDint hX hdef
  -- the horizon and the holomorphic radius
  have hhor : NormWindow.lamR ^ 2 * (exp 2 * S.h) ≤ Γ ^ (-C) * √‖w.ψ (D.q, D.σ0)‖ := by
    show NormWindow.lamR ^ 2 * (exp 2 * h') ≤ Γ ^ (-C) * √d
    have hsq : √d' = √NormWindow.lamR * √d := Real.sqrt_mul hl.le d
    have hsl : √NormWindow.lamR ≤ 1 := Real.sqrt_le_one.mpr hl1
    have he2 : exp 2 < 7.4 := by
      have := Real.exp_one_lt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [exp_pos 1]
    have hlam2 : NormWindow.lamR ^ 2 = 1 / 1024 := by rw [NormWindow.lamR]; norm_num
    have hc0 : 0 ≤ Γ ^ (-C) := (Real.rpow_pos_of_pos hΓ0 _).le
    have hsd0 : 0 ≤ √d := Real.sqrt_nonneg d
    rw [hh', hsq, hlam2]
    have : 0 ≤ √d * Γ ^ (-C) := by positivity
    have : √NormWindow.lamR * √d * Γ ^ (-C) ≤ √d * Γ ^ (-C) := by nlinarith [Real.sqrt_nonneg NormWindow.lamR]
    nlinarith [exp_pos 2]
  have hclose : 4 / 3 * (1 / 32) * S.ρ ≤ w.Ru A0 := by
    show 4 / 3 * (1 / 32) * (72 * (d' + exp 2 * h') / (b' * D.window.T)) ≤ A0 / (4 * (2304 / w.T))
    have hTw : D.window.T = w.T := rfl
    have hρ := H.rho_le
    rw [hTw] at hρ ⊢
    have hlogΓ : log Γ ≤ Γ := by have := Real.log_le_sub_one_of_pos hΓ0; linarith
    have hT0' : 1 / (300 * Γ) ≤ w.T :=
      le_trans (one_div_le_one_div_of_le (by
        have := Real.log_pos (show (1 : ℝ) < Γ by linarith); positivity) (by linarith)) w.hT0
    have hf4 : f ≤ e * (1 / Γ ^ 4) := by
      have : f ≤ Γ ^ (-((P + 1) + 4)) := rp_anti hΓ1 (by linarith)
      refine this.trans (le_of_eq ?_)
      have h4 : Γ ^ (4 : ℝ) = Γ ^ 4 := by exact_mod_cast Real.rpow_natCast Γ 4
      rw [show -(P + 1 + 4) = -(P + 1) + -(4 : ℝ) by ring, Real.rpow_add hΓ0,
        Real.rpow_neg hΓ0.le (4 : ℝ), h4, one_div]
    have hh'b : h' ≤ e * (1 / Γ ^ 4) * Γ ^ (-C) :=
      mul_le_mul_of_nonneg_right (hsd'.trans hf4) (Real.rpow_pos_of_pos hΓ0 _).le
    have hbT : 0 < b' * w.T := mul_pos hb'pos hT
    have q1 : h' / (b' * w.T) ≤ Γ ^ (-C) / (Γ ^ 4 * w.T) := by
      rw [div_le_div_iff₀ hbT (by positivity)]
      have : e * (1 / Γ ^ 4) * Γ ^ (-C) * (Γ ^ 4 * w.T) = Γ ^ (-C) * (e * w.T) := by
        field_simp
      have h1 : h' * (Γ ^ 4 * w.T) ≤ e * (1 / Γ ^ 4) * Γ ^ (-C) * (Γ ^ 4 * w.T) :=
        mul_le_mul_of_nonneg_right hh'b (by positivity)
      have h2 : Γ ^ (-C) * (e * w.T) ≤ Γ ^ (-C) * (b' * w.T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb'low hT.le)
          (Real.rpow_pos_of_pos hΓ0 _).le
      linarith
    -- `Γ⁴ T² ≥ Γ²/90000`
    have hT2 : 1 / (90000 * Γ ^ 2) ≤ w.T ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hT0' 2
      rw [div_pow, one_pow, mul_pow] at this; norm_num at this ⊢; linarith
    have hG4 : 232320 ≤ Γ ^ 4 * w.T ^ 2 := by
      have h1 : Γ ^ 4 * (1 / (90000 * Γ ^ 2)) = Γ ^ 2 / 90000 := by field_simp
      have h2 : Γ ^ 4 * (1 / (90000 * Γ ^ 2)) ≤ Γ ^ 4 * w.T ^ 2 :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have h3 : (1e27 : ℝ) ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ (by norm_num) hΓ 2
      nlinarith
    have hgc : 0 < Γ ^ (-C) := Real.rpow_pos_of_pos hΓ0 _
    calc 4 / 3 * (1 / 32) * (72 * (d' + exp 2 * h') / (b' * w.T))
        ≤ 4 / 3 * (1 / 32) * (605 * (Γ ^ (-C) / (Γ ^ 4 * w.T))) := by
          gcongr; exact hρ.trans (by gcongr)
      _ ≤ Γ ^ (-C) / (4 * (2304 / w.T)) := by
          rw [show Γ ^ (-C) / (4 * (2304 / w.T)) = Γ ^ (-C) * w.T / 9216 by field_simp; ring]
          rw [show 4 / 3 * (1 / 32) * (605 * (Γ ^ (-C) / (Γ ^ 4 * w.T)))
            = Γ ^ (-C) * (605 / 24) / (Γ ^ 4 * w.T) by ring]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : Γ ^ (-C) * (605 / 24) * 9216 ≤ Γ ^ (-C) * w.T * (Γ ^ 4 * w.T) := by
            have e : Γ ^ (-C) * w.T * (Γ ^ 4 * w.T) = Γ ^ (-C) * (Γ ^ 4 * w.T ^ 2) := by ring
            rw [e]
            nlinarith
          linarith
      _ ≤ A0 / (4 * (2304 / w.T)) := by gcongr
  have hF := D.deficit_fast S hnot hq hcrit hA hθ hhor hclose
  exact hF

set_option maxHeartbeats 16000000 in
/-- The arclength weighted dissipation over the deficit range is at most
`(|ψ_ξ|/ν)(6 log(1/(λd)) + 6.75)` (static bound plus outer tails, in the paper's units). -/
theorem II_NM_le {P C N θ θr : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hq : |D.q| ≤ 1 / 5)
    (hcrit : pξ w.Fk ((D.q : ℂ), (D.σ0 : ℂ)) = 0)
    (hb : Γ ^ (-P) ≤ ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
    (hθ : ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ ≤ θ) (hθN : θ ≤ Γ ^ (-N))
    (hθr0 : 0 ≤ θr) (hθrN : θr ≤ Γ ^ (-N))
    (hc : D.c0 = -Complex.I * (‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ : ℂ) / w.ψ ((D.q : ℂ), (D.σ0 : ℂ)))
    :
    (∫ s in (-(NormWindow.lamR * max (log (1 / (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖))
              * (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
              / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))
            (2 * (NormWindow.lamR * θr) / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
              / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))))..(NormWindow.lamR * max
            (log (1 / (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖))
              * (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)
              / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))
            (2 * (NormWindow.lamR * θr) / (NormWindow.lamR ^ 2 * ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖
              / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re))), iiInt D.ψa D.ψa1 s)
      ≤ ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ / (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re
        * (6 * log (1 / (NormWindow.lamR * ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖)) + 6.75) := by
  have hT := w.T_pos
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hl := lamR_pos
  have hl1 : NormWindow.lamR ≤ 1 := by rw [NormWindow.lamR]; norm_num
  have hp : ((D.q : ℂ), (D.σ0 : ℂ)) ∈ Upoly w.T := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hq]
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [D.hσ0]
  have hcrit' := (w.crit_iff hp).1 hcrit
  obtain ⟨hψ0', hψ'0'⟩ := D.center_normal hc hcrit'
  set d := ‖w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ with hd_def
  set a1 := ‖pξ w.ψ ((D.q : ℂ), (D.σ0 : ℂ))‖ with ha1
  set ν0 := (w.ν ((D.q : ℂ), (D.σ0 : ℂ))).re with hν0
  set d' := NormWindow.lamR * d with hd'
  set b' := NormWindow.lamR ^ 2 * a1 / ν0 with hb'
  have hd0 : 0 < d := norm_pos_iff.2 (w.W4 D.q D.σ0 hp).1
  have hν34 : 3 / 4 < ν0 := by
    have h1 := w.nu_sub_one_lt (ξ := (D.q : ℂ)) (σ := (D.σ0 : ℂ)) hp
    have h2 := Complex.abs_re_le_norm (w.ν ((D.q : ℂ), (D.σ0 : ℂ)) - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    rw [abs_le] at h2; linarith [h2.1]
  have hν54 : ν0 ≤ 5 / 4 := (Complex.re_le_norm _).trans (w.nu_bounds hp).2
  have hgP : 0 < Γ ^ (-P) := Real.rpow_pos_of_pos hΓ0 _
  have ha1p : 0 < a1 := lt_of_lt_of_le hgP hb
  -- the recentred slope and gap
  have hb'low : Γ ^ (-(P + 1)) ≤ b' := by
    have e1 : Γ ^ (-(P + 1)) = Γ ^ (-P) * (1 / Γ) := by
      rw [← rp_one hΓ0, rp_mul hΓ0]
    have : NormWindow.lamR ^ 2 * a1 / ν0 ≥ NormWindow.lamR ^ 2 * a1 / (5 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hν54
    have hlam2 : NormWindow.lamR ^ 2 = 1 / 1024 := by rw [NormWindow.lamR]; norm_num
    rw [e1]
    have h1Γ : 1 / Γ ≤ 1 / 1280 := by
      rw [div_le_div_iff₀ hΓ0 (by norm_num)]; linarith
    have h2 : Γ ^ (-P) * (1 / Γ) ≤ a1 * (1 / 1280) := mul_le_mul hb h1Γ (by positivity) ha1p.le
    have h3 : a1 * (1 / 1280) = NormWindow.lamR ^ 2 * a1 / (5 / 4) := by rw [hlam2]; ring
    linarith
  have hb'pos : 0 < b' := lt_of_lt_of_le (Real.rpow_pos_of_pos hΓ0 _) hb'low
  have hb'6 : b' ≤ 6 := by
    have := D.window.dpsi_le (ξ := 0) (σ := 0) (by simp) (mem_ball_self D.window.T_pos)
    rwa [hψ'0', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb'pos] at this
  have hd'0 : 0 < d' := by positivity
  have hdN : d ≤ Γ ^ (-N) := hθ.trans hθN
  have hd'N : d' ≤ Γ ^ (-N) := le_trans (by nlinarith) hdN
  -- the static hypotheses
  set h' := √d' * Γ ^ (-C) with hh'
  have hh0 : √d' * Γ ^ (-(C + 1)) ≤ h' :=
    mul_le_mul_of_nonneg_left (rp_anti hΓ1 (by linarith)) (Real.sqrt_nonneg _)
  have H := staticHyp_of_NM (P := P + 1) (C := C) (N := N) (G := Γ) (d := d') (b := b') (h := h')
    (T := D.window.T) (by linarith) (by linarith) hN hΓ hb'low hb'6 hd'0 hd'N D.window.hT0
    D.window.hT1 hh0 le_rfl
  have hψ0'' : D.window.ψ (0, 0) = -((d' : ℂ) * Complex.I) := by rw [hψ0']
  have hψ'0'' : pξ D.window.ψ (0, 0) = (b' : ℂ) := by rw [hψ'0']
  set S := D.window.mkStatic H hψ0'' hψ'0'' with hS
  -- sizes for the outer tail
  set e := Γ ^ (-(P + 1)) with he
  set f := Γ ^ (-(N / 2)) with hf
  have he0 : 0 < e := Real.rpow_pos_of_pos hΓ0 _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith)
  have hstep : ∀ x : ℝ, Γ ^ (-(x + 1)) ≤ 1e-27 * Γ ^ (-x) := fun x => by
    rw [← rp_mul hΓ0, rp_one hΓ0]
    have := Real.rpow_pos_of_pos hΓ0 (-x)
    have : 1 / Γ ≤ 1e-27 := by rw [div_le_iff₀ hΓ0]; linarith
    nlinarith
  have hf3 : f ≤ 1e-27 * e ^ 3 := by
    have : f ≤ Γ ^ (-(3 * (P + 1) + 1)) := rp_anti hΓ1 (by linarith)
    refine this.trans ((hstep _).trans (le_of_eq ?_))
    rw [he, rp_pow hΓ0]; push_cast; ring_nf
  have hsd' : √d' ≤ f := by
    rw [hf, ← rp_sqrt hΓ0]; exact Real.sqrt_le_sqrt hd'N
  have hθ' : NormWindow.lamR * θr ≤ f := by
    have : Γ ^ (-N) ≤ f := rp_anti hΓ1 (by linarith)
    nlinarith
  have hd'1 : d' < 1 := by
    have : f ≤ 1e-27 := by nlinarith [pow_le_one₀ he0.le he1 (n := 3)]
    have : d' ≤ f := le_trans hd'N (rp_anti hΓ1 (by linarith))
    linarith
  set R₂ := max (log (1 / d') * d' / b') (2 * (NormWindow.lamR * θr) / b') with hR₂
  obtain ⟨hR₂ℓ, hsmall⟩ := R2_bounds hb'low he0 he1 hb'6 hd'0 hd'1 hsd'
    (by positivity) hθ' hf3 hR₂
  have hR₂0 : 0 ≤ R₂ := le_max_of_le_left (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 / d' by rw [le_div_iff₀ hd'0]; linarith)
    positivity)
  have hR₂1 : R₂ < 1 := by
    have : b' / (4 * 48) < 1 := by linarith
    linarith
  have hlR : NormWindow.lamR * R₂ < NormWindow.lamR := by nlinarith
  have hIIint := D.iiInt_integrable (a := NormWindow.lamR * R₂) (by positivity) hlR
  have hII := D.II_arc_le₂ S (R₂ := R₂) rfl (le_max_left _ _) hR₂ℓ hsmall hIIint
  have hlog6 : max (log S.b) 0 ≤ 2 := by
    refine max_le ?_ (by norm_num)
    have : log S.b ≤ log 6 := Real.log_le_log hb'pos hb'6
    have : log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 := Real.exp_one_gt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    linarith
  have hbS : S.b = NormWindow.lamR ^ 2 * (a1 / ν0) := by
    show b' = _; simp only [hb']; ring
  have hdS : S.d = NormWindow.lamR * d := rfl
  rw [hbS, hdS] at hII
  have hl2 : 0 < NormWindow.lamR ^ 2 := by positivity
  have hab : 0 ≤ a1 / ν0 := by positivity
  have hL0 : 0 ≤ log (1 / (NormWindow.lamR * d)) := by
    have : (1 : ℝ) ≤ 1 / d' := by rw [le_div_iff₀ hd'0]; linarith
    exact Real.log_nonneg this
  have key : NormWindow.lamR ^ 2 * (∫ s in (-(NormWindow.lamR * R₂))..(NormWindow.lamR * R₂),
        iiInt D.ψa D.ψa1 s)
      ≤ NormWindow.lamR ^ 2 * ((a1 / ν0) * (6 * log (1 / (NormWindow.lamR * d)) + 6.75)) := by
    rw [hbS] at hlog6
    have : 2 * (NormWindow.lamR ^ 2 * (a1 / ν0)) * max (log (NormWindow.lamR ^ 2 * (a1 / ν0))) 0
        ≤ 2 * (NormWindow.lamR ^ 2 * (a1 / ν0)) * 2 :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    nlinarith
  exact le_of_mul_le_mul_left key hl2

end RecData

end Untwisting
