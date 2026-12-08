import UntwistingLean.FlowCharged

/-!
# The charging system of the flow at one time

Given, at a time `r`, a *periodic choice of level-0 patches* `pat x` centred at `(x, r)` (with
`pat (x + n) = (pat x).shift n`), every point gets its own-level patch `own x` (the descent chain
of `pat x` stopped at its own level). The *charged minima* are the local minima `q` of `κ(·, r)`
with `κ(q) < θ` that are regular at their own level. With the arcs and charges of
`charged_entry`, they form a `ChargingSystem` (`system`), so `part2_time` applies.
-/

open Set Metric Real MeasureTheory

namespace Untwisting

lemma OmegaFlow.κs_per (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x : ℝ) (n : ℤ) :
    Φ.κs (x + n) r = Φ.κs x r := by
  have hp : Function.Periodic (fun x => Φ.κs x r) 1 := fun x => Φ.hpκs x r hr
  simpa using (hp.int_mul n) x

lemma OmegaFlow.slope_per (Φ : OmegaFlow) {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x : ℝ) (n : ℤ) :
    Φ.slope (x + n) r = Φ.slope x r := by
  obtain ⟨h1, -, h3⟩ := Φ.hper x r hr n
  simp only [OmegaFlow.slope, h1, h3, Φ.κs_per hr]

lemma isLocalMin_per {f : ℝ → ℝ} (hf : ∀ x : ℝ, ∀ n : ℤ, f (x + n) = f x) {q : ℝ} (h : IsLocalMin f q)
    (n : ℤ) : IsLocalMin f (q + n) := by
  have ht : Filter.Tendsto (fun y : ℝ => y - n) (nhds (q + n)) (nhds q) := by
    have := (continuous_sub_right (n : ℝ)).tendsto (q + n)
    simpa using this
  filter_upwards [ht.eventually h] with y hy
  have e1 := hf q n
  have e2 := hf (y - n) n
  rw [sub_add_cancel] at e2
  rw [e1, e2]; exact hy

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

lemma shift_shift (m n : ℤ) : (P.shift m).shift n = P.shift (m + n) := by
  cases P
  simp only [shift]
  congr 1
  funext ξ; push_cast; ring

lemma cD_shift (n : ℤ) : (P.shift n).cD = P.cD := rfl

lemma bh_shift (n : ℤ) : (P.shift n).bh = P.bh := by
  show P.w / P.ε * Φ.slope (P.y P.xc + n) P.tc = P.w / P.ε * Φ.slope (P.y P.xc) P.tc
  rw [Φ.slope_per P.tc_mem]

lemma kk_shift (n : ℤ) : (P.shift n).kk = P.kk := by
  show Φ.κ (P.y P.xc + n) P.tc / P.ε = Φ.κ (P.y P.xc) P.tc / P.ε
  rw [(Φ.hper _ _ P.tc_mem n).1]

lemma ρA_shift (n : ℤ) : (P.shift n).ρA = P.ρA := by
  simp only [ρA, P.bh_shift n]

lemma RD_shift (n : ℤ) (C : ℝ) : (P.shift n).RD C = P.RD C := by
  simp only [RD, P.kk_shift n]

lemma isRegular_shift (E : Expo) (n : ℤ) : IsRegular E (P.shift n) ↔ IsRegular E P := Iff.rfl

lemma Rc_shift (n : ℤ) : (P.shift n).Rc = P.Rc := by
  simp only [Rc, P.kk_shift n, P.bh_shift n]

end FlowPatch

/-- A periodic choice of patches centred at `(x, r)`. -/
structure PatchChoice (Φ : OmegaFlow) (Γ r : ℝ) where
  pat : ℝ → FlowPatch Φ Γ
  centre : ∀ x, (pat x).y (pat x).xc = x ∧ (pat x).tc = r
  per : ∀ x : ℝ, ∀ n : ℤ, pat (x + n) = (pat x).shift n
  /-- the level-0 scales are uniform -/
  (eps0 w0 T0 : ℝ)
  heps : ∀ x, (pat x).ε = eps0
  hw : ∀ x, (pat x).w = w0
  hT : ∀ x, (pat x).T = T0

namespace PatchChoice
variable {Φ : OmegaFlow} {Γ r : ℝ} (pc : PatchChoice Φ Γ r) (E : Expo) (hM : 6 ≤ Γ)
  (hL : 15 ≤ Real.log Γ)

include pc in
lemma r_mem : r ∈ Ico 0 Φ.ω := by
  have := (pc.pat 0).tc_mem
  rwa [(pc.centre 0).2] at this

/-- The own-level patch of `x`. -/
noncomputable def own (x : ℝ) : FlowPatch Φ Γ :=
  FlowPatch.chain E hM hL (pc.pat x) (FlowPatch.ownLevel E (pc.pat x) hM hL)

lemma own_centre (x : ℝ) : (pc.own E hM hL x).y (pc.own E hM hL x).xc = x ∧
    (pc.own E hM hL x).tc = r := by
  obtain ⟨h1, h2, h3⟩ := FlowPatch.chain_const E (pc.pat x) hM hL (FlowPatch.ownLevel E (pc.pat x) hM hL)
  simp only [own]
  rw [h1, h2, h3]
  exact pc.centre x

lemma own_per (x : ℝ) (n : ℤ) : pc.own E hM hL (x + n) = (pc.own E hM hL x).shift n := by
  simp only [own, pc.per x n, FlowPatch.ownLevel_shift, FlowPatch.chain_shift]

/-- The charged minima at time `r` (threshold `θ`). -/
def Q (θ : ℝ) : Set ℝ :=
  {q | IsLocalMin (fun x => Φ.κ x r) q ∧ Φ.κ q r < θ ∧ FlowPatch.IsRegular E (pc.own E hM hL q)}

/-- **The charging system of the flow at time `r`.** -/
noncomputable def system (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L) :
    ChargingSystem Φ r θ where
  Q := pc.Q E hM hL θ
  a q := (pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).ρA)
  b q := (pc.own E hM hL q).xr (pc.own E hM hL q).cD (pc.own E hM hL q).ρA
  aD q := (pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).RD C)
  bD q := (pc.own E hM hL q).xr (pc.own E hM hL q).cD ((pc.own E hM hL q).RD C)
  c q := (pc.own E hM hL q).charge N C L
  hab q hq := by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_entry E hΓ hq.2.2 hmin (θ := θ) hN hC hL0
    rw [hc1] at h
    exact ⟨h.1, h.2.1⟩
  hD q hq := by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_entry E hΓ hq.2.2 hmin (θ := θ) hN hC hL0
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  mono q hq := by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_entry E hΓ hq.2.2 hmin (θ := θ) hN hC hL0
    rw [hc1, hc2] at h
    exact h.2.2.2.2.1
  anti q hq := by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_entry E hΓ hq.2.2 hmin (θ := θ) hN hC hL0
    rw [hc1, hc2] at h
    exact h.2.2.2.2.2.1
  per q hq n := by
    have hr := r_mem pc
    rw [pc.own_per E hM hL q n]
    refine ⟨⟨isLocalMin_per (fun x n => (Φ.hper x r hr n).1) hq.1 n, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [(Φ.hper q r hr n).1]; exact hq.2.1
    · show FlowPatch.IsRegular E (pc.own E hM hL (q + n))
      rw [pc.own_per E hM hL q n]; exact hq.2.2
    · rw [FlowPatch.ρA_shift]; rfl
    · rw [FlowPatch.ρA_shift]; rfl
    · rw [FlowPatch.RD_shift]; rfl
    · rw [FlowPatch.RD_shift]; rfl
  charge q hq := by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_entry E hΓ hq.2.2 hmin (θ := θ) hN hC hL0
    rw [hc2] at h
    exact h.2.2.2.2.2.2

lemma dissG_per {r : ℝ} (hr : r ∈ Ico 0 Φ.ω) (x : ℝ) (n : ℤ) :
    ENNReal.ofReal (Φ.dissN (x + n) r * Φ.ν (x + n) r) = ENNReal.ofReal (Φ.dissN x r * Φ.ν x r) := by
  obtain ⟨h1, h2, h3⟩ := Φ.hper x r hr n
  simp only [OmegaFlow.dissN, h1, h2, h3]

/-- **`lem:slopes` (i) at one time**: the slopes of the charged minima in one period, times `1.5`,
add up to at most the dissipation over one period (their doubled cores are disjoint). -/
theorem slopes_time (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L) :
    ∑' q : ↥((pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q ∩ Ioc 0 1),
        ENNReal.ofReal (1.5 * Φ.slope q r)
      ≤ ∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.dissN x r * Φ.ν x r) := by
  set S := pc.system E hM hL hΓ (θ := θ) hN hC hL0
  have hr := r_mem pc
  have hcore : ∀ q ∈ S.Q, (pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).ρA)
        < (pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).Rc) ∧
      (pc.own E hM hL q).xr (pc.own E hM hL q).cD (pc.own E hM hL q).Rc
        < (pc.own E hM hL q).xr (pc.own E hM hL q).cD (pc.own E hM hL q).ρA ∧
      ENNReal.ofReal (1.5 * Φ.slope q r)
        ≤ ∫⁻ x in Icc ((pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).Rc))
            ((pc.own E hM hL q).xr (pc.own E hM hL q).cD (pc.own E hM hL q).Rc),
          ENNReal.ofReal (Φ.dissN x r * Φ.ν x r) := fun q hq => by
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    have h := (pc.own E hM hL q).charged_core E hΓ hq.2.2 hmin
    rw [hc1, hc2] at h
    exact h
  calc ∑' q : ↥(S.Q ∩ Ioc 0 1), ENNReal.ofReal (1.5 * Φ.slope q r)
      ≤ ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc
          ((pc.own E hM hL q).xr (pc.own E hM hL q).cD (-(pc.own E hM hL q).Rc))
          ((pc.own E hM hL q).xr (pc.own E hM hL q).cD (pc.own E hM hL q).Rc),
          ENNReal.ofReal (Φ.dissN x r * Φ.ν x r) :=
        ENNReal.tsum_le_tsum fun q => (hcore q q.2.1).2.2
    _ ≤ _ := S.sum_inner_le hr (u := fun q => (pc.own E hM hL q).xr (pc.own E hM hL q).cD
          (-(pc.own E hM hL q).Rc)) (v := fun q => (pc.own E hM hL q).xr (pc.own E hM hL q).cD
          (pc.own E hM hL q).Rc)
        (fun q hq => ⟨(hcore q hq).1, (hcore q hq).2.1⟩)
        (fun q hq n => by
          rw [pc.own_per E hM hL q n, FlowPatch.Rc_shift]
          exact ⟨rfl, rfl⟩)
        ((Φ.continuous_dissN hr).mul (Φ.slice_cont Φ.hcν hr)).measurable.ennreal_ofReal
        (dissG_per hr)

include pc in
lemma length_period : ∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.ν x r) = ENNReal.ofReal (Φ.L r) := by
  have hr := r_mem pc
  have hc := Φ.slice_cont Φ.hcν hr
  have hint : IntegrableOn (fun x => Φ.ν x r) (Ioc 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (Φ.hν x r hr).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Φ.hxS x r hr) (hc.intervalIntegrable 0 1)]
  have := Φ.hSper 0 r hr 1
  simp only [zero_add, Int.cast_one, one_mul] at this
  linarith

/-- The scales of the own-level patch. -/
lemma own_scales (x : ℝ) :
    (pc.own E hM hL x).ε = (3 * (1 / Γ) ^ 3) ^ (FlowPatch.ownLevel E (pc.pat x) hM hL) * pc.eps0 ∧
    (pc.own E hM hL x).w = pc.w0 / (4 * Γ) ^ (FlowPatch.ownLevel E (pc.pat x) hM hL) := by
  have h := FlowPatch.chain_scales E (pc.pat x) hM hL (FlowPatch.ownLevel_spec E (pc.pat x) hM hL).2
  rw [pc.heps x, pc.hw x] at h
  exact h

/-- The slopes of the charged minima of own level `n` in one period. -/
noncomputable def Bsum (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L)
    (n : ℕ) : ENNReal :=
  ∑' q : ↥((pc.system E hM hL hΓ (θ := θ) hN hC hL0).Q ∩ Ioc 0 1),
    if FlowPatch.ownLevel E (pc.pat q) hM hL = n then ENNReal.ofReal (Φ.slope q r) else 0

/-- **`lem:slopes` (ii) at one time**: the slopes of the charged minima of own level `n` in one
period add up to at most `(192/λ³) (ε_n/w_n²) L(r)`, because half of each charging arc has length
proportional to the normalised slope and the arcs are disjoint. -/
theorem slopes_level (hΓ : 1e27 ≤ Γ) {θ N C L : ℝ} (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ L)
    (n : ℕ) :
    pc.Bsum E hM hL hΓ (θ := θ) hN hC hL0 n
      ≤ ENNReal.ofReal (192 * ((3 * (1 / Γ) ^ 3) ^ n * pc.eps0)
          / (NormWindow.lamR ^ 3 * (pc.w0 / (4 * Γ) ^ n) ^ 2)) * ENNReal.ofReal (Φ.L r) := by
  set S := pc.system E hM hL hΓ (θ := θ) hN hC hL0
  have hr := r_mem pc
  set K := 192 * ((3 * (1 / Γ) ^ 3) ^ n * pc.eps0) / (NormWindow.lamR ^ 3 * (pc.w0 / (4 * Γ) ^ n) ^ 2)
  -- facts about each charged minimum
  have hfacts : ∀ q ∈ S.Q, 0 < (pc.own E hM hL q).ρA ∧ (pc.own E hM hL q).ρA < NormWindow.lamR := by
    intro q hq
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    have hmin : IsLocalMin (fun x => Φ.κ x (pc.own E hM hL q).tc)
        ((pc.own E hM hL q).y (pc.own E hM hL q).xc) := by rw [hc1, hc2]; exact hq.1
    exact (pc.own E hM hL q).ρA_bounds E hq.2.2 hmin
  set u : ℝ → ℝ := fun q => (pc.own E hM hL q).xr (pc.own E hM hL q).cD (-((pc.own E hM hL q).ρA / 2))
  set v : ℝ → ℝ := fun q => (pc.own E hM hL q).xr (pc.own E hM hL q).cD ((pc.own E hM hL q).ρA / 2)
  have habs : ∀ s, 0 ≤ s → s < NormWindow.lamR → |s| < NormWindow.lamR ∧ |-s| < NormWindow.lamR :=
    fun s h0 h1 => ⟨by rwa [abs_of_nonneg h0], by rwa [abs_neg, abs_of_nonneg h0]⟩
  have hterm : ∀ q : ↥(S.Q ∩ Ioc 0 1),
      (if FlowPatch.ownLevel E (pc.pat q) hM hL = n then ENNReal.ofReal (Φ.slope q r) else 0)
        ≤ ENNReal.ofReal K * ∫⁻ x in Icc (u q) (v q), ENNReal.ofReal (Φ.ν x r) := by
    intro q
    split_ifs with hn
    swap; · exact zero_le
    obtain ⟨hρ0, hρl⟩ := hfacts q q.2.1
    set P := pc.own E hM hL q
    obtain ⟨hc1, hc2⟩ := pc.own_centre E hM hL q
    obtain ⟨he, hw⟩ := pc.own_scales E hM hL q
    rw [hn] at he hw
    have hlen := P.arc_length P.cD (c := P.ρA / 2) (by positivity) (by linarith)
    rw [P.tr_cD, hc2] at hlen
    show ENNReal.ofReal (Φ.slope q r) ≤ _
    rw [hlen, ← ENNReal.ofReal_mul (by
      have := P.hε; have := P.hw; have := RecData.lamR_pos
      simp only [K]; rw [← he, ← hw]; positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hs := P.slope_eq_ρA
    rw [hc1, hc2] at hs
    rw [hs]
    simp only [K]; rw [← he, ← hw]; ring
  calc pc.Bsum E hM hL hΓ (θ := θ) hN hC hL0 n
      ≤ ∑' q : ↥(S.Q ∩ Ioc 0 1), ENNReal.ofReal K * ∫⁻ x in Icc (u q) (v q), ENNReal.ofReal (Φ.ν x r) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal K * ∑' q : ↥(S.Q ∩ Ioc 0 1), ∫⁻ x in Icc (u q) (v q), ENNReal.ofReal (Φ.ν x r) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K * ∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.ν x r) := by
        refine mul_le_mul' le_rfl (S.sum_inner_le hr (u := u) (v := v) (fun q hq => ?_) (fun q hq m => ?_)
          (Φ.slice_cont Φ.hcν hr).measurable.ennreal_ofReal fun x m => by
            rw [(Φ.hper x r hr m).2.1])
        · obtain ⟨hρ0, hρl⟩ := hfacts q hq
          set P := pc.own E hM hL q
          exact ⟨P.xr_lt P.cD (habs _ hρ0.le hρl).2 (habs _ (by positivity) (by linarith)).2 (by linarith),
            P.xr_lt P.cD (habs _ (by positivity) (by linarith)).1 (habs _ hρ0.le hρl).1 (by linarith)⟩
        · simp only [u, v]
          rw [pc.own_per E hM hL q m, FlowPatch.ρA_shift]
          exact ⟨rfl, rfl⟩
    _ = _ := by rw [length_period pc]

end PatchChoice

end Untwisting
