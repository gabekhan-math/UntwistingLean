import UntwistingLean.FlowHyst

/-!
# Cells for the rarity of deficits (`prop:charged`, second half), first part

* `nu_anti`: the metric `ν(x, ·)` is nonincreasing in time (`ν_t = -κ²ν`);
* `S_diff_anti`: hence the arclength between two material points is nonincreasing in time.

So two points within arclength `δ` of each other at a time `τ` stay within `δ` at all later times;
this is what lets a single window, centred at one deficit of a cell, contain all the cell's deficits.
-/

open Set Metric Real MeasureTheory

namespace Untwisting

namespace OmegaFlow
variable (Φ : OmegaFlow)

lemma nu_anti {x t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < Φ.ω) : Φ.ν x t₂ ≤ Φ.ν x t₁ := by
  have hc : ContinuousOn (fun r => Φ.ν x r) (Icc t₁ t₂) :=
    Φ.hcν.comp (continuousOn_const.prodMk continuousOn_id) fun r hr =>
      ⟨mem_univ _, ⟨h1.trans hr.1, lt_of_le_of_lt hr.2 h2⟩⟩
  have hd : ∀ r ∈ interior (Icc t₁ t₂), HasDerivAt (fun r => Φ.ν x r) (-Φ.κ x r ^ 2 * Φ.ν x r) r :=
    fun r hr => by
      rw [interior_Icc] at hr
      exact Φ.hF1 x r ⟨lt_of_le_of_lt h1 hr.1, lt_trans hr.2 (lt_of_le_of_lt le_rfl h2)⟩
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => by
      rw [(hd r hr).deriv]
      rw [interior_Icc] at hr
      have := Φ.hν x r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have := sq_nonneg (Φ.κ x r)
      nlinarith)
  exact hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

lemma S_sub_integral {x y r : ℝ} (hr : r ∈ Ico 0 Φ.ω) :
    Φ.S y r - Φ.S x r = ∫ z in x..y, Φ.ν z r :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => Φ.hxS z r hr)
    ((Φ.slice_cont Φ.hcν hr).intervalIntegrable x y)).symm

/-- **Arclength between two material points is nonincreasing in time.** -/
lemma S_diff_anti {x y t₁ t₂ : ℝ} (hxy : x ≤ y) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < Φ.ω) :
    Φ.S y t₂ - Φ.S x t₂ ≤ Φ.S y t₁ - Φ.S x t₁ := by
  have hr1 : t₁ ∈ Ico 0 Φ.ω := ⟨h1, lt_of_le_of_lt h12 h2⟩
  have hr2 : t₂ ∈ Ico 0 Φ.ω := ⟨h1.trans h12, h2⟩
  rw [Φ.S_sub_integral hr1, Φ.S_sub_integral hr2]
  exact intervalIntegral.integral_mono_on hxy ((Φ.slice_cont Φ.hcν hr2).intervalIntegrable x y)
    ((Φ.slice_cont Φ.hcν hr1).intervalIntegrable x y) fun z _ => Φ.nu_anti h1 h12 h2

/-- The same with absolute values. -/
lemma abs_S_diff_anti {x y t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < Φ.ω) :
    |Φ.S y t₂ - Φ.S x t₂| ≤ |Φ.S y t₁ - Φ.S x t₁| := by
  have hr1 : t₁ ∈ Ico 0 Φ.ω := ⟨h1, lt_of_le_of_lt h12 h2⟩
  have hr2 : t₂ ∈ Ico 0 Φ.ω := ⟨h1.trans h12, h2⟩
  rcases le_total x y with h | h
  · have a := Φ.S_diff_anti h h1 h12 h2
    have b2 : Φ.S x t₂ ≤ Φ.S y t₂ := (Φ.strictMono_S hr2).monotone h
    have b1 : Φ.S x t₁ ≤ Φ.S y t₁ := (Φ.strictMono_S hr1).monotone h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact a
  · have a := Φ.S_diff_anti h h1 h12 h2
    have b2 : Φ.S y t₂ ≤ Φ.S x t₂ := (Φ.strictMono_S hr2).monotone h
    have b1 : Φ.S y t₁ ≤ Φ.S x t₁ := (Φ.strictMono_S hr1).monotone h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

end OmegaFlow

lemma isLocalMin_crit {Φ : OmegaFlow} {q r : ℝ} (hr : r ∈ Ico 0 Φ.ω)
    (h : IsLocalMin (fun x => Φ.κ x r) q) : Φ.κs q r = 0 := by
  have h0 := h.hasDerivAt_eq_zero (Φ.hxκ q r hr)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (Φ.hν q r hr).ne'
  · exact h

set_option maxHeartbeats 4000000 in
/-- **A deficit seen in a cell window.** Let `P₀` be the own-level patch (level `n`) of `y₀` at time
`r₀`, and let `q` be a charged minimum of own level `n` at time `r` that is a deficit (with
`L = (8(P₁+1) + 4C + 9) log Γ`). If `|r - r₀| ≤ w²T/8` and the arclength from `y₀` to `q` at time
`r₀` is at most `w/8`, then `q` is a `deficitAt` of `P₀`'s window (exponent `P₁ + 1`, threshold
`Γ^{-N}`), at the window point `(σ, q̂)` of `(q, r)`, and the window's `IIval` there is `(w/ε)` times
the real local weighted dissipation of `q`. -/
theorem deficit_transfer {Φ : OmegaFlow} {Γ r r₀ : ℝ} (E : Expo) (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hΓ : 1e27 ≤ Γ) (pc₀ : PatchChoice Φ Γ r₀) (pc : PatchChoice Φ Γ r)
    (heps : pc.eps0 = pc₀.eps0) (hw : pc.w0 = pc₀.w0) {θ N C : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C)
    (y₀ q : ℝ)
    (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)
    (hq : q ∈ (pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q)
    (hn : FlowPatch.ownLevel E (pc.pat q) hM hL = FlowPatch.ownLevel E (pc₀.pat y₀) hM hL)
    (hdef : (pc.own E hM hL q).IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ))
    (hσ : |r - r₀| ≤ (pc₀.own E hM hL y₀).w ^ 2 * (pc₀.own E hM hL y₀).T / 8)
    (hξ : |Φ.S q r₀ - Φ.S y₀ r₀| ≤ (pc₀.own E hM hL y₀).w / 8) :
    (pc₀.own E hM hL y₀).window.deficitAt (E.P1 + 1) C (Γ ^ (-N))
        ((r - r₀) / (pc₀.own E hM hL y₀).w ^ 2)
        ((Φ.S q r₀ - Φ.S y₀ r₀) / (pc₀.own E hM hL y₀).w) ∧
      (pc₀.own E hM hL y₀).window.IIval (Γ ^ (-N)) ((r - r₀) / (pc₀.own E hM hL y₀).w ^ 2)
        ((Φ.S q r₀ - Φ.S y₀ r₀) / (pc₀.own E hM hL y₀).w)
        = (pc₀.own E hM hL y₀).w / (pc₀.own E hM hL y₀).ε * (pc.own E hM hL q).Iloc N := by
  set P₀ := pc₀.own E hM hL y₀
  set Pq := pc.own E hM hL q
  set W := P₀.window
  set σ := (r - r₀) / P₀.w ^ 2
  set qh := (Φ.S q r₀ - Φ.S y₀ r₀) / P₀.w
  have hΓ0 : 0 < Γ := by linarith
  have hε0 := P₀.hε
  have hw0 := P₀.hw
  have hT0 := P₀.T_pos
  have hr := PatchChoice.r_mem pc
  obtain ⟨hc01, hc02⟩ := pc₀.own_centre E hM hL y₀
  obtain ⟨hcq1, hcq2⟩ := pc.own_centre E hM hL q
  -- equal scales
  have hscale : Pq.ε = P₀.ε ∧ Pq.w = P₀.w := by
    obtain ⟨a1, a2⟩ := pc.own_scales E hM hL q
    obtain ⟨b1, b2⟩ := pc₀.own_scales E hM hL y₀
    rw [a1, a2, b1, b2, hn, heps, hw]; exact ⟨rfl, rfl⟩
  -- the window point
  have hσ8 : |σ| ≤ W.T / 8 := by
    show |(r - r₀) / P₀.w ^ 2| ≤ P₀.T / 8
    rw [abs_div, abs_of_pos (pow_pos hw0 2), div_le_iff₀ (pow_pos hw0 2)]; linarith
  have hq8 : |qh| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]; linarith
  have h : |σ| ≤ W.T / 4 ∧ |qh| ≤ 1 / 4 :=
    ⟨by linarith [abs_nonneg σ], by linarith [abs_nonneg qh]⟩
  obtain ⟨h1, h2, h3⟩ := W.recAt_spec h
  have hx : P₀.xr (W.recAt h) 0 = q := by
    rw [P₀.xr_zero, h2]
    have := P₀.chart_inv q
    rw [hc01, hc02] at this
    rw [show P₀.xc + P₀.w * qh = P₀.xc + (Φ.S q r₀ - Φ.S y₀ r₀) by
      simp only [qh]; field_simp]
    exact this
  have ht : P₀.tr (W.recAt h) = r := by
    show P₀.tc + P₀.w ^ 2 * (W.recAt h).σ0 = r
    rw [h1, hc02]; simp only [σ]; field_simp; ring
  -- the numbers of `q` at its own level
  have hk0 : 0 < Pq.kk := by
    have := Φ.hκ (Pq.y Pq.xc) Pq.tc Pq.tc_mem; have := Pq.hε; unfold FlowPatch.kk; positivity
  have hkk : Pq.kk < Γ ^ (-E.N0) := by rw [FlowPatch.kk, ← Pq.k_eq]; exact hq.2.2.1
  have hbb : Γ ^ (-E.P1) ≤ Pq.bh := by rw [FlowPatch.bh, ← Pq.ac1_eq]; exact hq.2.2.2
  have hbh6 : Pq.bh ≤ 6 := by
    have h6 := Pq.window.f1_zero_le
    have e := Pq.slope_slice (ξ := 0) (by rw [abs_zero]; norm_num)
    rw [mul_zero, add_zero] at e
    rw [e] at h6; exact h6
  have hP1 := FlowPatch.P1_ge E
  have range := cn_range (N := N) hΓ hk0 hkk hbb hP1 E.hN1 hN
  have dir := cn_dir hΓ hk0 hkk hbb hP1 E.hN1 hC
  have hl := RecData.lamR_pos
  have hRD : Pq.RD C < NormWindow.lamR := by
    refine lt_of_lt_of_le dir ?_
    have : NormWindow.lamR ^ 2 * Pq.bh / (4 * 48) ≤ 1 := by
      rw [div_le_one (by norm_num), show NormWindow.lamR = 1 / 32 from rfl]; nlinarith
    calc NormWindow.lamR * (NormWindow.lamR ^ 2 * Pq.bh / (4 * 48)) ≤ NormWindow.lamR * 1 :=
          mul_le_mul_of_nonneg_left this hl.le
      _ = _ := mul_one _
  have hb0 : 0 < Pq.bh := lt_of_lt_of_le (Real.rpow_pos_of_pos hΓ0 _) hbb
  have hRI0 : 0 ≤ Pq.RI N := by
    have := Real.rpow_pos_of_pos hΓ0 (-N)
    exact le_trans (by positivity) (le_max_right _ _)
  -- the window's `IIval` and `Dval`
  have hII := P₀.IIval_eq (θ := Γ ^ (-N)) h (R := Pq.RI N) (by
    rw [hx, ht]; unfold FlowPatch.RI FlowPatch.kk FlowPatch.bh
    rw [hcq1, hcq2, hscale.1, hscale.2]) hRI0 range
  have hD := P₀.Dval_eq (C := C) h (R := Pq.RD C) (by
    rw [hx, ht]; unfold FlowPatch.RD FlowPatch.kk
    rw [hcq1, hcq2, hscale.1]) hRD
  rw [hx, ht] at hII hD
  have eI : P₀.window.IIval (Γ ^ (-N)) σ qh = P₀.w / P₀.ε * Pq.Iloc N := by
    rw [hII, FlowPatch.Iloc, hcq1, hcq2, hscale.1, hscale.2]
  have eD : P₀.window.Dval C σ qh = P₀.w / P₀.ε * Pq.Dloc C := by
    rw [hD, FlowPatch.Dloc, hcq1, hcq2, hscale.2]
  -- the metric factor at the window point is the real ratio `ν(q, r)/ν(q, r₀) ≥ 3/4`
  have hνc := P₀.nu_rec (W.recAt h) (s := 0) (by rw [abs_zero]; exact hl)
  simp only [Complex.ofReal_zero, (W.recAt h).hφ0] at hνc
  rw [h1, h2, hx, ht] at hνc
  have hratio0 : 0 < Φ.ν q r / Φ.ν q P₀.tc := by
    have := Φ.hν q r hr; have := Φ.hν q P₀.tc P₀.tc_mem; positivity
  have hre : 3 / 4 ≤ Φ.ν q r / Φ.ν q P₀.tc := by
    have hν := (P₀.window.nu_bounds (P₀.window.memQT h)).1
    rw [hνc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratio0] at hν
    exact hν
  have epx := P₀.pxi_at (W.recAt h)
  rw [h1, h2, hx, ht] at epx
  have enu := P₀.nu_at (W.recAt h)
  rw [h1, h2, hx, ht] at enu
  have hquot : ‖pξ P₀.window.ψ ((qh : ℂ), (σ : ℂ))‖ / (P₀.window.ν ((qh : ℂ), (σ : ℂ))).re
      = P₀.w / P₀.ε * Φ.slope q r := by
    have := Φ.hν q r hr; have := Φ.hν q P₀.tc P₀.tc_mem
    rw [epx, enu]; field_simp
  have hbq : Γ ^ (-E.P1) ≤ P₀.w / P₀.ε * Φ.slope q r := by
    have := hbb; unfold FlowPatch.bh at this
    rwa [hcq1, hcq2, hscale.1, hscale.2] at this
  refine ⟨⟨hσ8, hq8, ?_, ?_, ?_, ?_⟩, eI⟩
  · -- critical
    have hcrit : Φ.κs (P₀.xr (W.recAt h) 0) (P₀.tr (W.recAt h)) = 0 := by
      rw [hx, ht]; exact isLocalMin_crit hr hq.1
    have := P₀.crit_window (W.recAt h) hcrit
    rwa [h1, h2] at this
  · -- slope
    rw [epx]
    have hstep : Γ ^ (-(E.P1 + 1)) ≤ 3 / 4 * Γ ^ (-E.P1) := by
      rw [show -(E.P1 + 1) = -E.P1 + -1 by ring, Real.rpow_add hΓ0, Real.rpow_neg_one]
      have : Γ⁻¹ ≤ 3 / 4 := by rw [inv_le_comm₀ hΓ0 (by norm_num)]; linarith
      have := Real.rpow_pos_of_pos hΓ0 (-E.P1)
      nlinarith
    have : 0 ≤ P₀.w / P₀.ε * Φ.slope q r := le_trans (Real.rpow_pos_of_pos hΓ0 _).le hbq
    nlinarith
  · -- gap
    have e := P₀.kappa_at (W.recAt h)
    rw [h1, h2, hx, ht] at e
    rw [e, ← hscale.1]
    have := hdef.1
    rwa [FlowPatch.kk, hcq1, hcq2] at this
  · -- the deficit inequality
    rw [hquot, eI, eD]
    have h2' := hdef.2
    rw [hcq1, hcq2] at h2'
    have hwe : 0 < P₀.w / P₀.ε := by positivity
    have := mul_lt_mul_of_pos_left h2' hwe
    nlinarith

end Untwisting
