import UntwistingLean.FlowSystem
import UntwistingLean.FiniteWindow

/-!
# Leftover points are deep (`lem:hyst`), first part: the nearby minimum

If the centre `x` of a flow patch is *regular* at the patch's level, `lem:arc` in the patch's
window gives a strict local minimum `q'` of `κ(·, t_c)` at normalised distance `≤ 2κ̂/b̂`, with
`κ(q') ≤ κ(x)` and normalised slope `≥ b̂/2` (`near_min`). All of these are intrinsic, so they can
be compared with the own-level patches of `q'` (second part).
-/

open Set Metric Real

namespace Untwisting

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

/-- The chart is arclength at the centre time. -/
lemma chart_S (ξ : ℝ) : Φ.S (P.y ξ) P.tc = Φ.S (P.y P.xc) P.tc + (ξ - P.xc) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ => Φ.S (P.y ξ) P.tc)
    (f' := fun _ => (1 : ℝ)) (a := P.xc) (b := ξ) (fun z _ => P.arclength_chart z)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
  linarith

/-- Its inverse. -/
lemma chart_inv (x : ℝ) : P.y (P.xc + (Φ.S x P.tc - Φ.S (P.y P.xc) P.tc)) = x := by
  refine (Φ.strictMono_S P.tc_mem).injective ?_
  show Φ.S (P.y _) P.tc = Φ.S x P.tc
  rw [P.chart_S]; ring

/-- `κ` on the centre slice of the window. -/
lemma kappa_slice {ξ : ℝ} (hξ : |ξ| < 1) :
    Φ.κ (P.y (P.xc + P.w * ξ)) P.tc = P.ε * ‖P.window.f0 ξ‖ := by
  have := P.kappa_eq hξ
  simpa [NormWindow.f0] using this

/-- The normalised slope at a point of the centre slice is intrinsic. -/
lemma slope_slice {ξ : ℝ} (hξ : |ξ| ≤ 1 / 4) :
    ‖P.window.f1 ξ‖ = P.w / P.ε * Φ.slope (P.y (P.xc + P.w * ξ)) P.tc := by
  have h : |(0 : ℝ)| ≤ P.window.T / 4 ∧ |ξ| ≤ 1 / 4 := by
    have := P.window.T_pos; rw [abs_zero]; exact ⟨by positivity, hξ⟩
  obtain ⟨h1, h2, -⟩ := P.window.recAt_spec h
  set D := P.window.recAt h
  have e := P.pxi_at D
  have hx : P.xr D 0 = P.y (P.xc + P.w * ξ) := by rw [P.xr_zero, h2]
  have ht : P.tr D = P.tc := by show P.tc + P.w ^ 2 * D.σ0 = P.tc; rw [h1, mul_zero, add_zero]
  rw [hx, ht, div_self (Φ.hν _ _ P.tc_mem).ne', mul_one, h1, h2] at e
  simpa [NormWindow.f1] using e

/-- The real arclength between the centre and `y(x_c + wξ)` is `w|ξ|`. -/
lemma dist_slice (ξ : ℝ) :
    |Φ.S (P.y (P.xc + P.w * ξ)) P.tc - Φ.S (P.y P.xc) P.tc| = P.w * |ξ| := by
  rw [P.chart_S, show P.xc + P.w * ξ - P.xc = P.w * ξ by ring, add_sub_cancel_left, abs_mul,
    abs_of_pos P.hw]

/-- **The nearby minimum** (`lem:arc` at a regular centre): a strict local minimum `q'` of
`κ(·, t_c)` at normalised distance `≤ 2κ̂/b̂`, with `κ(q') ≤ κ(x)` and normalised slope `≥ b̂/2`. -/
theorem near_min (E : Expo) (hΓ : 1e27 ≤ Γ) (hreg : IsRegular E P) :
    ∃ ξ : ℝ, |ξ| ≤ 2 * P.kk / P.bh ∧
      IsLocalMin (fun x => Φ.κ x P.tc) (P.y (P.xc + P.w * ξ)) ∧
      Φ.κ (P.y (P.xc + P.w * ξ)) P.tc ≤ Φ.κ (P.y P.xc) P.tc ∧
      P.bh / 2 ≤ P.w / P.ε * Φ.slope (P.y (P.xc + P.w * ξ)) P.tc := by
  have hε := P.hε
  have hw := P.hw
  have hk0 : 0 < P.kk := by have := Φ.hκ (P.y P.xc) P.tc P.tc_mem; unfold kk; positivity
  have hk : P.kk < Γ ^ (-E.N0) := by rw [kk, ← P.k_eq]; exact hreg.1
  have hb : Γ ^ (-E.P1) ≤ P.bh := by rw [bh, ← P.ac1_eq]; exact hreg.2
  have hbh0 : 0 < P.bh := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hb
  obtain ⟨hsm, hdist⟩ := cn_hyst hΓ hk0 hk hb (P1_ge E) E.hN1
  have hdist' : 2 * P.kk / P.bh ≤ 1 / 8 := by
    have : NormWindow.lamR * (NormWindow.lamR ^ 2 * Γ ^ (-E.P1) / (4 * 48)) / (4 * Γ) ≤ 1 / 8 := by
      have hG : (1 : ℝ) ≤ Γ := by linarith
      have hP : Γ ^ (-E.P1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hG (by linarith [P1_ge E])
      have hl : NormWindow.lamR = 1 / 32 := rfl
      rw [hl, div_le_iff₀ (by positivity)]
      have : 0 ≤ Γ ^ (-E.P1) := by positivity
      nlinarith
    linarith
  have h0 : |(0 : ℝ)| ≤ 1 / 4 := by rw [abs_zero]; norm_num
  have hn0 : ‖P.window.f0 0‖ = P.kk := by
    have := P.kappa_slice (ξ := 0) (by rw [abs_zero]; norm_num)
    rw [mul_zero, add_zero] at this
    unfold kk; rw [this]; field_simp
  have hn1 : ‖P.window.f1 0‖ = P.bh := by
    have := P.slope_slice (ξ := 0) h0
    rw [mul_zero, add_zero] at this; rw [this]; rfl
  have hq : Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4) = Icc (-(1 / 4 : ℝ)) (1 / 4) := by norm_num
  obtain ⟨q, hqd, -, -, hqs, -, hmono, hanti, -, hle⟩ :=
    monotone_arc (ψ := P.window.f0) (ψ' := P.window.f1) (ψ'' := P.window.f2) (A := 48)
      (by norm_num) (x := 0) (R := 1 / 4)
      (fun s hs => P.window.d0 (hq ▸ hs)) (fun s hs => P.window.d1 (hq ▸ hs))
      (fun s hs => P.window.b2 (hq ▸ hs)) (by rw [hn1]; exact hbh0)
      (by rw [hn1]; have := P.window.f1_zero_le; rw [hn1] at this; linarith)
      (by rw [hn0, hn1]; exact hsm)
  rw [sub_zero, hn0, hn1] at hqd
  rw [hn1] at hqs
  have hq8 : |q| ≤ 1 / 8 := le_trans hqd hdist'
  have hq1 : ∀ ξ, |ξ - q| < 1 / 8 → |ξ| < 1 := fun ξ h => by
    have := abs_sub_abs_le_abs_sub ξ q; linarith
  -- the local minimum in the window coordinate
  set ℓ := ‖P.window.f1 q‖ / (4 * 48)
  have hℓ : 0 < ℓ := by simp only [ℓ]; linarith
  have hℓ8 : ℓ < 1 / 8 := by
    have := P.window.dpsi_le (ξ := (q : ℂ)) (σ := ((0 : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
      (by rw [Complex.ofReal_zero]; exact mem_ball_self P.window.T_pos)
    simp only [ℓ, NormWindow.f1]; linarith
  have hmin0 : IsLocalMin (fun ξ => ‖P.window.f0 ξ‖) q :=
    isLocalMin_of_arcs (by linarith) (by linarith) hmono hanti
  set g : ℝ → ℝ := fun ξ => Φ.κ (P.y (P.xc + P.w * ξ)) P.tc
  have hg : IsLocalMin g q := by
    have hev : ∀ᶠ ξ in nhds q, g ξ = P.ε * ‖P.window.f0 ξ‖ := by
      filter_upwards [Ioo_mem_nhds (show q - 1 / 8 < q by linarith) (show q < q + 1 / 8 by linarith)]
        with ξ hξ
      exact P.kappa_slice (hq1 ξ (abs_lt.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩))
    have hgq : g q = P.ε * ‖P.window.f0 q‖ := P.kappa_slice (hq1 q (by simp))
    filter_upwards [hev, hmin0] with ξ h1 h2
    rw [h1, hgq]; exact mul_le_mul_of_nonneg_left h2 hε.le
  -- transport to the material coordinate
  set φinv : ℝ → ℝ := fun x => (Φ.S x P.tc - Φ.S (P.y P.xc) P.tc) / P.w
  have hφc : Continuous φinv := by
    have hS : Continuous fun x => Φ.S x P.tc :=
      continuous_iff_continuousAt.2 fun x => (Φ.hxS x P.tc P.tc_mem).continuousAt
    exact (hS.sub continuous_const).div_const _
  have hgφ : ∀ x, g (φinv x) = Φ.κ x P.tc := fun x => by
    simp only [g, φinv]
    rw [mul_div_cancel₀ _ hw.ne', P.chart_inv]
  have hφq : φinv (P.y (P.xc + P.w * q)) = q := by
    simp only [φinv]; rw [P.chart_S]; field_simp; ring
  refine ⟨q, hqd, ?_, ?_, ?_⟩
  · have hg' : IsLocalMin g (φinv (P.y (P.xc + P.w * q))) := by rw [hφq]; exact hg
    have := hg'.comp_continuous hφc.continuousAt
    have e : (g ∘ φinv) = fun x => Φ.κ x P.tc := funext fun x => hgφ x
    rwa [e] at this
  · have h := hle q (by simp)
    rw [hn0] at h
    have e1 := P.kappa_slice (hq1 q (by simp))
    rw [e1]
    unfold kk at h
    calc P.ε * ‖P.window.f0 q‖ ≤ P.ε * (Φ.κ (P.y P.xc) P.tc / P.ε) := mul_le_mul_of_nonneg_left h hε.le
      _ = _ := by field_simp
  · rw [← P.slope_slice (by linarith)]; linarith

end FlowPatch

namespace PatchChoice
variable {Φ : OmegaFlow} {Γ r : ℝ} (pc : PatchChoice Φ Γ r) (E : Expo) (hM : 6 ≤ Γ)
  (hL : 15 ≤ Real.log Γ)

/-- The level-`k` amplitude. -/
noncomputable def epsL (k : ℕ) : ℝ := (3 * (1 / Γ) ^ 3) ^ k * pc.eps0
/-- The level-`k` length. -/
noncomputable def wL (k : ℕ) : ℝ := pc.w0 / (4 * Γ) ^ k

lemma chain_centre (x : ℝ) (k : ℕ) :
    (FlowPatch.chain E hM hL (pc.pat x) k).y (FlowPatch.chain E hM hL (pc.pat x) k).xc = x ∧
      (FlowPatch.chain E hM hL (pc.pat x) k).tc = r := by
  obtain ⟨h1, h2, h3⟩ := FlowPatch.chain_const E (pc.pat x) hM hL k
  rw [h1, h2, h3]; exact pc.centre x

lemma chain_eps {x : ℝ} {k : ℕ} (hflat : ∀ j < k, FlowPatch.IsFlat E (FlowPatch.chain E hM hL (pc.pat x) j)) :
    (FlowPatch.chain E hM hL (pc.pat x) k).ε = pc.epsL k ∧
      (FlowPatch.chain E hM hL (pc.pat x) k).w = pc.wL k := by
  have h := FlowPatch.chain_scales E (pc.pat x) hM hL hflat
  rw [pc.heps x, pc.hw x] at h
  exact h

/-- The normalised curvature of the centre of a chain patch. -/
lemma chain_kappa {x : ℝ} {k : ℕ}
    (hflat : ∀ j < k, FlowPatch.IsFlat E (FlowPatch.chain E hM hL (pc.pat x) j)) :
    ‖(FlowPatch.chain E hM hL (pc.pat x) k).window.ψ (0, 0)‖ = Φ.κ x r / pc.epsL k := by
  rw [FlowPatch.window_center_norm, (pc.chain_centre E hM hL x k).1, (pc.chain_centre E hM hL x k).2,
    (pc.chain_eps E hM hL hflat).1]

variable (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L)

/-- A point within the charging-arc radius of a charged minimum lies in its charging arc. -/
lemma mem_arc {q : ℝ} (hq : q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q) {x : ℝ}
    (h : |Φ.S x r - Φ.S q r| ≤ (pc.own E hM hL q).w * (pc.own E hM hL q).ρA) :
    x ∈ Icc ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).a q)
      ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).b q) := by
  set P := pc.own E hM hL q
  obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
  have hmin : IsLocalMin (fun x => Φ.κ x P.tc) (P.y P.xc) := by rw [hc1, hc2]; exact hq.1
  obtain ⟨hρ0, hρl⟩ := P.ρA_bounds E hq.2.2 hmin
  have hb := P.ball_eq P.cD hρ0.le hρl
  rw [P.xr_cD, P.tr_cD, hc1, hc2] at hb
  show x ∈ Icc (P.xr P.cD (-P.ρA)) (P.xr P.cD P.ρA)
  rw [← hb]; exact h

/-- The charging arc of a charged minimum of own level `n` has real radius at least
`w_n · λ · λ² Γ^{-P₁}/192`. -/
lemma arc_radius_ge {q : ℝ} (hq : q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q) :
    pc.wL (FlowPatch.ownLevel E (pc.pat q) hM hL)
        * (NormWindow.lamR * (NormWindow.lamR ^ 2 * Γ ^ (-E.P1) / (4 * 48)))
      ≤ (pc.own E hM hL q).w * (pc.own E hM hL q).ρA := by
  set P := pc.own E hM hL q
  have hw : P.w = pc.wL (FlowPatch.ownLevel E (pc.pat q) hM hL) := (pc.own_scales E hM hL q).2
  rw [hw]
  have hb : Γ ^ (-E.P1) ≤ P.bh := by rw [FlowPatch.bh, ← P.ac1_eq]; exact hq.2.2.2
  have hwp : 0 ≤ pc.wL (FlowPatch.ownLevel E (pc.pat q) hM hL) := by rw [← hw]; exact P.hw.le
  refine mul_le_mul_of_nonneg_left ?_ hwp
  unfold FlowPatch.ρA
  have := RecData.lamR_pos
  gcongr

lemma wL_anti {j k : ℕ} (hjk : j ≤ k) (hw0 : 0 < pc.w0) (hΓ1 : 1 ≤ Γ) : pc.wL k ≤ pc.wL j := by
  unfold wL
  have h4 : 1 ≤ 4 * Γ := by linarith
  exact div_le_div_of_nonneg_left hw0.le (by positivity) (pow_le_pow_right₀ h4 hjk)

set_option maxHeartbeats 2000000 in
/-- **`lem:hyst`: leftover points are deep.** A super-flat point in no charging arc, of own level
`m`, has `κ ≥ ε_{m+1} Γ^{-N₀}`. -/
theorem hyst (htri : ∀ P : FlowPatch Φ Γ, FlowPatch.IsModerate E P ∨ FlowPatch.IsRegular E P ∨
      FlowPatch.IsFlat E P)
    {x : ℝ} (hθ : Φ.κ x r < θ)
    (hleft : x ∉ ⋃ q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q,
      Icc ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).a q)
        ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).b q)) :
    pc.epsL (FlowPatch.ownLevel E (pc.pat x) hM hL + 1) * Γ ^ (-E.N0) ≤ Φ.κ x r := by
  set S := pc.system E hM hL hΓ (θ := θ) hN hC hL0
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hr := r_mem pc
  set m := FlowPatch.ownLevel E (pc.pat x) hM hL with hm
  have hflx := (FlowPatch.ownLevel_spec E (pc.pat x) hM hL).2
  have hnfx := (FlowPatch.ownLevel_spec E (pc.pat x) hM hL).1
  set Px := pc.own E hM hL x
  have hepsx : Px.ε = pc.epsL m ∧ Px.w = pc.wL m := pc.chain_eps E hM hL hflx
  have hkx : ‖Px.window.ψ (0, 0)‖ = Φ.κ x r / pc.epsL m := pc.chain_kappa E hM hL hflx
  have heps0 : 0 < pc.eps0 := by rw [← pc.heps 0]; exact (pc.pat 0).hε
  have hw0 : 0 < pc.w0 := by rw [← pc.hw 0]; exact (pc.pat 0).hw
  have hepsL : ∀ k, 0 < pc.epsL k := fun k => by unfold epsL; positivity
  have hstep : pc.epsL (m + 1) ≤ pc.epsL m := by
    unfold epsL
    rw [pow_succ]
    have : 3 * (1 / Γ) ^ 3 ≤ 1 := by
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ Γ by linarith) 3]
    have h0 : 0 ≤ (3 * (1 / Γ) ^ 3) ^ m * pc.eps0 := by positivity
    nlinarith
  have hGN : 0 < Γ ^ (-E.N0) := Real.rpow_pos_of_pos hΓ0 _
  -- the normalised curvature of `x` stays below `Γ^{-N₀}` up to its own level, unless moderate
  rcases htri Px with hmod | hreg | hfl
  · -- `x` moderate at its own level
    have h := hmod
    unfold FlowPatch.IsModerate at h
    rw [hkx, le_div_iff₀ (hepsL m)] at h
    nlinarith
  swap
  · exact absurd hfl hnfx
  -- `x` regular at its own level
  have hxk : ∀ k ≤ m, Φ.κ x r / pc.epsL k < Γ ^ (-E.N0) := by
    intro k hk
    rcases hk.lt_or_eq with hk | hk
    · have h := (hflx k hk).1
      rwa [pc.chain_kappa E hM hL (fun j hj => hflx j (by omega))] at h
    · subst hk
      have h := hreg.1
      rwa [hkx] at h
  obtain ⟨hcx1, hcx2⟩ := pc.own_centre E hM hL x
  obtain ⟨ξ, hξ, hmin', hκ', hsl'⟩ := Px.near_min E hΓ hreg
  set q' := Px.y (Px.xc + Px.w * ξ) with hq'
  rw [hcx2] at hmin' hκ' hsl'
  rw [hcx1] at hκ'
  have hκq : Φ.κ q' r < θ := lt_of_le_of_lt hκ' hθ
  -- the distance from `x` to `q'`
  have hdist : |Φ.S x r - Φ.S q' r| = Px.w * |ξ| := by
    have h := Px.dist_slice ξ
    rw [hcx1, hcx2] at h
    rw [abs_sub_comm]; exact h
  have hk0 : 0 < Px.kk := by have := Φ.hκ (Px.y Px.xc) Px.tc Px.tc_mem; have := Px.hε; unfold FlowPatch.kk; positivity
  have hkk : Px.kk < Γ ^ (-E.N0) := by rw [FlowPatch.kk, ← Px.k_eq]; exact hreg.1
  have hbb : Γ ^ (-E.P1) ≤ Px.bh := by rw [FlowPatch.bh, ← Px.ac1_eq]; exact hreg.2
  obtain ⟨-, hsmall⟩ := cn_hyst hΓ hk0 hkk hbb (FlowPatch.P1_ge E) E.hN1
  set X := NormWindow.lamR * (NormWindow.lamR ^ 2 * Γ ^ (-E.P1) / (4 * 48)) with hX
  have hX0 : 0 < X := by have := RecData.lamR_pos; positivity
  have hwx : Px.w = pc.wL m := hepsx.2
  have hdx : |Φ.S x r - Φ.S q' r| < pc.wL m * (X / (4 * Γ)) := by
    rw [hdist, ← hwx]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hξ hsmall) Px.hw
  have hX4 : X / (4 * Γ) ≤ X := div_le_self hX0.le (by linarith)
  -- the own level of `q'`
  set n' := FlowPatch.ownLevel E (pc.pat q') hM hL with hn'
  have hflq := (FlowPatch.ownLevel_spec E (pc.pat q') hM hL).2
  have hnfq := (FlowPatch.ownLevel_spec E (pc.pat q') hM hL).1
  -- a charged `q'` would cover `x`
  have hcover : ∀ hq : q' ∈ S.Q, pc.wL m * (X / (4 * Γ)) ≤ pc.wL n' * X → False := by
    intro hq hle
    apply hleft
    refine mem_iUnion₂.2 ⟨q', hq, pc.mem_arc E hM hL hΓ hN hC hL0 hq ?_⟩
    have h2 := pc.arc_radius_ge E hM hL hΓ hN hC hL0 hq
    rw [← hn', ← hX] at h2
    linarith
  by_cases hnm : n' ≤ m
  · -- `q'` is regular at its own level `n' ≤ m`, hence charged
    exfalso
    have hregq : FlowPatch.IsRegular E (pc.own E hM hL q') := by
      rcases htri (pc.own E hM hL q') with h | h | h
      · exfalso
        have h' := h
        unfold FlowPatch.IsModerate at h'
        rw [show pc.own E hM hL q' = FlowPatch.chain E hM hL (pc.pat q') n' from rfl,
          pc.chain_kappa E hM hL hflq] at h'
        have := hxk n' hnm
        have : Φ.κ q' r / pc.epsL n' ≤ Φ.κ x r / pc.epsL n' :=
          div_le_div_of_nonneg_right hκ' (hepsL n').le
        linarith
      · exact h
      · exact absurd h hnfq
    have hq : q' ∈ S.Q := ⟨hmin', hκq, hregq⟩
    refine hcover hq ?_
    have := pc.wL_anti hnm hw0 hΓ1
    have hwm : 0 ≤ pc.wL m := by unfold wL; positivity
    calc pc.wL m * (X / (4 * Γ)) ≤ pc.wL m * X := mul_le_mul_of_nonneg_left hX4 hwm
      _ ≤ pc.wL n' * X := mul_le_mul_of_nonneg_right this hX0.le
  · -- `q'` is flat at every level `≤ m`; at level `m + 1` it has a large slope
    push Not at hnm
    have hflq' : ∀ j < m + 1, FlowPatch.IsFlat E (FlowPatch.chain E hM hL (pc.pat q') j) :=
      fun j hj => hflq j (by omega)
    set Pq := FlowPatch.chain E hM hL (pc.pat q') (m + 1)
    obtain ⟨hcq1, hcq2⟩ := pc.chain_centre E hM hL q' (m + 1)
    obtain ⟨hεq, hwq⟩ := pc.chain_eps E hM hL hflq'
    have hslope : Γ ^ (-E.P1) ≤ ‖Pq.window.ac 0 1‖ := by
      rw [Pq.ac1_eq, hcq1, hcq2, hεq, hwq]
      -- `(w_{m+1}/ε_{m+1}) = (Γ²/12)(w_m/ε_m)`
      have hratio : pc.wL (m + 1) / pc.epsL (m + 1) = Γ ^ 2 / 12 * (pc.wL m / pc.epsL m) := by
        unfold wL epsL; rw [pow_succ, pow_succ]; field_simp; ring
      rw [hratio]
      have hxm : Px.w / Px.ε = pc.wL m / pc.epsL m := by rw [hepsx.1, hepsx.2]
      have h1 : Px.bh / 2 ≤ pc.wL m / pc.epsL m * Φ.slope q' r := by rw [← hxm]; exact hsl'
      have hGP : 0 ≤ Γ ^ (-E.P1) := hGN.le.trans' (by positivity) |>.trans' le_rfl |> fun _ => (Real.rpow_pos_of_pos hΓ0 _).le
      have hG24 : 24 ≤ Γ ^ 2 := by nlinarith
      have hsl0 : 0 ≤ Φ.slope q' r := (Φ.slope_pos (x := q') hr).le
      have : Γ ^ (-E.P1) / 2 ≤ pc.wL m / pc.epsL m * Φ.slope q' r := by linarith
      have hpos : 0 ≤ pc.wL m / pc.epsL m * Φ.slope q' r := by linarith
      nlinarith
    have hnotflat : ¬ FlowPatch.IsFlat E Pq := fun h => by
      have := h.2.1; linarith
    have hn'le : n' ≤ m + 1 := by
      classical
      exact Nat.find_min' (FlowPatch.exists_not_flat E (pc.pat q') hM hL) hnotflat
    have hn'eq : n' = m + 1 := by omega
    have hown : pc.own E hM hL q' = Pq := by
      show FlowPatch.chain E hM hL (pc.pat q') n' = Pq; rw [hn'eq]
    rcases htri Pq with h | h | h
    · -- moderate at `m + 1`
      have h' := h
      unfold FlowPatch.IsModerate at h'
      rw [pc.chain_kappa E hM hL hflq', le_div_iff₀ (hepsL _)] at h'
      linarith
    · exfalso
      have hq : q' ∈ S.Q := ⟨hmin', hκq, by rw [hown]; exact h⟩
      refine hcover hq ?_
      rw [hn'eq]
      have : pc.wL (m + 1) = pc.wL m / (4 * Γ) := by unfold wL; rw [pow_succ]; field_simp
      rw [this]; apply le_of_eq; field_simp
    · exact absurd h hnotflat

end PatchChoice

/-- **The density bound at a point with `κ ≥ κ_min` and `|ψ_s| ≤ B`**:
`κτ²(log u - 2)⁺ ≤ (B²/κ_min)(log(B/κ_min³) - 2)⁺`, since `κτ ≤ |ψ_s|`. -/
lemma OmegaFlow.IIden_le_of {Φ : OmegaFlow} {x r κmin B : ℝ} (hr : r ∈ Ico 0 Φ.ω) (hk0 : 0 < κmin)
    (hk : κmin ≤ Φ.κ x r) (hB : Φ.slope x r ≤ B) :
    Φ.IIden x r ≤ B ^ 2 / κmin * max (log (B / κmin ^ 3) - 2) 0 := by
  have hκ := Φ.hκ x r hr
  have hτ := Φ.hτ x r hr
  set κ := Φ.κ x r
  set τ := Φ.τ x r
  have hsl : κ * τ ≤ Φ.slope x r := by
    unfold OmegaFlow.slope
    rw [show κ * τ = √((κ * τ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Φ.κs x r)])
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) (hsl.trans hB)
  have hτB : τ ≤ B / κ := by rw [le_div_iff₀ hκ]; linarith
  unfold OmegaFlow.IIden
  have h1 : κ * τ ^ 2 ≤ B ^ 2 / κmin := by
    calc κ * τ ^ 2 = (κ * τ) ^ 2 / κ := by field_simp
      _ ≤ B ^ 2 / κ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hsl.trans hB) 2)
          hκ.le
      _ ≤ B ^ 2 / κmin := div_le_div_of_nonneg_left (by positivity) hk0 hk
  have h2 : log (τ / κ ^ 2) ≤ log (B / κmin ^ 3) := by
    refine Real.log_le_log (by positivity) ?_
    calc τ / κ ^ 2 ≤ (B / κ) / κ ^ 2 := div_le_div_of_nonneg_right hτB (by positivity)
      _ = B / κ ^ 3 := by field_simp
      _ ≤ B / κmin ^ 3 := div_le_div_of_nonneg_left hB0.le (by positivity)
          (pow_le_pow_left₀ hk0.le hk 3)
  have h3 : max (log (τ / κ ^ 2) - 2) 0 ≤ max (log (B / κmin ^ 3) - 2) 0 :=
    max_le_max (by linarith) le_rfl
  exact mul_le_mul h1 h3 (le_max_right _ _) (by positivity)

namespace PatchChoice
variable {Φ : OmegaFlow} {Γ r : ℝ} (pc : PatchChoice Φ Γ r) (E : Expo) (hM : 6 ≤ Γ)
  (hL : 15 ≤ Real.log Γ)

/-- The slope bound at level `m`. -/
noncomputable def Bm (m : ℕ) : ℝ := 6 * pc.epsL m / pc.wL m
/-- The curvature floor of a leftover point of own level `m` (`lem:hyst`). -/
noncomputable def κmin (m : ℕ) : ℝ := pc.epsL (m + 1) * Γ ^ (-E.N0)
/-- The density bound at a leftover point of own level `m`. -/
noncomputable def cL (m : ℕ) : ℝ :=
  pc.Bm m ^ 2 / pc.κmin E m * max (log (pc.Bm m / pc.κmin E m ^ 3) - 2) 0

lemma slope_le_Bm (x : ℝ) :
    Φ.slope x r ≤ pc.Bm (FlowPatch.ownLevel E (pc.pat x) hM hL) := by
  set P := pc.own E hM hL x
  obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL x
  have he : P.ε = pc.epsL (FlowPatch.ownLevel E (pc.pat x) hM hL) := (pc.own_scales E hM hL x).1
  have hw : P.w = pc.wL (FlowPatch.ownLevel E (pc.pat x) hM hL) := (pc.own_scales E hM hL x).2
  have h := P.slope_slice (ξ := 0) (by rw [abs_zero]; norm_num)
  rw [mul_zero, add_zero, hc1, hc2] at h
  have h6 : P.w / P.ε * Φ.slope x r ≤ 6 := by rw [← h]; exact P.window.f1_zero_le
  have hε := P.hε; have hwp := P.hw
  have : Φ.slope x r ≤ 6 * P.ε / P.w := by
    rw [le_div_iff₀ hwp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h6; linarith
  unfold Bm; rw [← he, ← hw]; exact this

set_option maxHeartbeats 1000000 in
/-- **`lem:leftover` at one time**: the weighted dissipation at the leftover points of one period
is at most `(Σ_{m : κ_min(m) < θ} c_m) · L(r)`. -/
theorem leftover_time (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L)
    (htri : ∀ P : FlowPatch Φ Γ, FlowPatch.IsModerate E P ∨ FlowPatch.IsRegular E P ∨
      FlowPatch.IsFlat E P) :
    ∫⁻ x in Ioc 0 1, (⋃ q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q,
        Icc ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).a q)
          ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).b q))ᶜ.indicator (Φ.Fsf θ r) x
      ≤ (∑' m : ℕ, if pc.κmin E m < θ then ENNReal.ofReal (pc.cL E m) else 0)
        * ENNReal.ofReal (Φ.L r) := by
  have hr := r_mem pc
  have hΓ0 : 0 < Γ := by linarith
  set K := ∑' m : ℕ, if pc.κmin E m < θ then ENNReal.ofReal (pc.cL E m) else 0
  have hpt : ∀ x, (⋃ q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q,
        Icc ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).a q)
          ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).b q))ᶜ.indicator (Φ.Fsf θ r) x
      ≤ K * ENNReal.ofReal (Φ.ν x r) := by
    intro x
    by_cases hx : x ∈ (⋃ q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q,
        Icc ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).a q)
          ((pc.system E hM hL hΓ (θ := θ) hN hC hL0).b q))ᶜ
    swap; · rw [indicator_of_notMem hx]; exact zero_le
    rw [indicator_of_mem hx]
    unfold OmegaFlow.Fsf
    split_ifs with hθ
    swap; · rw [zero_mul, ENNReal.ofReal_zero]; exact zero_le
    set m := FlowPatch.ownLevel E (pc.pat x) hM hL
    have hfloor := pc.hyst E hM hL hΓ hN hC hL0 htri hθ hx
    have heps0 : 0 < pc.eps0 := by rw [← pc.heps 0]; exact (pc.pat 0).hε
    have hk0 : 0 < pc.κmin E m := by
      unfold κmin epsL; have := Real.rpow_pos_of_pos hΓ0 (-E.N0); positivity
    have hden := Φ.IIden_le_of hr hk0 hfloor (pc.slope_le_Bm E hM hL x)
    have hind : pc.κmin E m < θ := lt_of_le_of_lt hfloor hθ
    have hν := Φ.hν x r hr
    have hc0 : 0 ≤ pc.cL E m := by
      unfold cL
      have := le_max_right (log (pc.Bm m / pc.κmin E m ^ 3) - 2) 0
      positivity
    calc ENNReal.ofReal (Φ.IIden x r * Φ.ν x r)
        ≤ ENNReal.ofReal (pc.cL E m) * ENNReal.ofReal (Φ.ν x r) := by
          rw [← ENNReal.ofReal_mul hc0]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hden hν.le)
      _ ≤ K * ENNReal.ofReal (Φ.ν x r) := by
          refine mul_le_mul' ?_ le_rfl
          calc ENNReal.ofReal (pc.cL E m)
              = (if pc.κmin E m < θ then ENNReal.ofReal (pc.cL E m) else 0) := by rw [if_pos hind]
            _ ≤ K := ENNReal.le_tsum (f := fun m : ℕ => if pc.κmin E m < θ
                then ENNReal.ofReal (pc.cL E m) else 0) m
  calc _ ≤ ∫⁻ x in Ioc 0 1, K * ENNReal.ofReal (Φ.ν x r) := MeasureTheory.lintegral_mono hpt
    _ = K * ∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.ν x r) :=
        MeasureTheory.lintegral_const_mul _ (Φ.slice_cont Φ.hcν hr).measurable.ennreal_ofReal
    _ = _ := by rw [length_period pc]

end PatchChoice

end Untwisting
