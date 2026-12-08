import UntwistingLean.FlowNumerics
import UntwistingLean.Doubling

/-!
# The untwisting theorem on the flow

`false_of_LevelZero`: a twisted flow up to its singular time (`OmegaFlow`) satisfying the analytic
hypothesis `LevelZero` (thm:AN + lem:intrinsic at level 0) cannot exist.

Along record times `t_j` with records `m_j → ∞`:
* the entropy drop gives `II − D ≥ log m_j / 336 − C`;
* `II_D_little_o` gives `II − D ≤ ε log m_j + ∫ g_j`, where `g_j` bounds the super-flat weighted
  dissipation at threshold `Γ_j^{-2000}`, `Γ_j = 8 m_j`;
* `record_g`, on a patch family over `[T, t_j]` (from `LevelZero` and the doubling time), with the
  three numeric bounds (deep levels, leftover points, deficits), gives
  `∫ g_j ≤ K̄ (2/3)(K(T) − K(t_j)) + 8 ω L(T) + 4`, and `K̄ ≤ 250000 log Γ_j`;
* `T` is chosen so close to `ω` that `K(T) − K(t) ≤ δ` for all later `t`. Before `T` the curvature
  has a positive minimum, so for `j` large there are no super-flat points before `T`.
-/

open Set Filter Topology Real MeasureTheory

namespace Untwisting

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ T t : ℝ} {F : PatchFamily Φ Γ T t}

/-- The absorbed constant at level `6` is `O(log Γ)`. -/
lemma Big.Kbar_log (hB : F.Big) : F.Kbar E0 2000 179 6 ≤ 250000 * log Γ := by
  have hΓ0 : 0 < Γ := by linarith [hB.hΓ]
  have hlog0 : 0 ≤ log Γ := Real.log_nonneg (by linarith [hB.hΓ])
  have h8 : log (8 : ℝ) ≤ log Γ := Real.log_le_log (by norm_num) (by linarith [hB.hΓ])
  have hθ : log (1 / Γ ^ (-(2000 : ℝ))) = 2000 * log Γ := by
    have := rpow_neg_nat hΓ0 2000; push_cast at this
    rw [this, one_div, inv_inv, Real.log_pow]; push_cast; ring
  have hSig : max (log (1 / (F.eps0 ^ 2 * F.w0))) 0 = 0 := by
    refine max_eq_right ?_
    rw [one_div, Real.log_inv]
    have := Real.log_nonneg hB.hSig
    linarith
  unfold Kbar
  rw [show (E0.P1 : ℝ) = 42 from rfl, hθ, hSig]
  push_cast
  linarith

end PatchFamily

namespace OmegaFlow
variable (Φ : OmegaFlow)

/-- The curvature has a positive minimum over `ℝ × [0, T]`, `T < ω`. -/
lemma exists_min_pos {T : ℝ} (hT0 : 0 ≤ T) (hT : T < Φ.ω) :
    ∃ c, 0 < c ∧ ∀ x, ∀ r ∈ Icc 0 T, c ≤ Φ.κ x r := by
  have hI : Icc 0 T ⊆ Ico 0 Φ.ω := Icc_subset_Ico_right hT
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc 0 T).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT0⟩⟩
  have hc : ContinuousOn (Function.uncurry Φ.κ) (Icc 0 1 ×ˢ Icc 0 T) :=
    Φ.hcκ.mono (prod_mono (subset_univ _) hI)
  obtain ⟨⟨p, t⟩, hpt, hmin⟩ := hK.exists_isMinOn hne hc
  refine ⟨Φ.κ p t, Φ.hκ p t (hI hpt.2), fun x r hr => ?_⟩
  have hfx : Φ.κ x r = Φ.κ (Int.fract x) r := by
    have := (Φ.hper (Int.fract x) r (hI hr) ⌊x⌋).1
    rw [Int.fract_add_floor] at this
    exact this
  rw [hfx]
  exact isMinOn_iff.mp hmin (Int.fract x, r)
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hr⟩

/-- A time `T ∈ (0, ω)` after which the total curvature falls by at most `δ`. -/
lemma exists_late_time {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ∈ Ioo 0 Φ.ω, ∀ r ∈ Ico T Φ.ω, Φ.Kt T - Φ.Kt r ≤ δ := by
  have hω := Φ.hω
  set s := Φ.Kt '' Ioo 0 Φ.ω
  have hbdd : BddBelow s := ⟨1, by
    rintro _ ⟨r, hr, rfl⟩; exact Φ.Kt_ge_one ⟨hr.1.le, hr.2⟩⟩
  have hne : s.Nonempty := ⟨_, Φ.ω / 2, ⟨by positivity, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf s) hδ)
  refine ⟨T, hT, fun r hr => ?_⟩
  have : sInf s ≤ Φ.Kt r := csInf_le hbdd ⟨r, ⟨lt_of_lt_of_le hT.1 hr.1, hr.2⟩, rfl⟩
  linarith

open Classical in
set_option maxHeartbeats 8000000 in
/-- **The untwisting theorem on the flow.** Under `LevelZero`, no closed curve stays twisted up
to its singular time. -/
theorem false_of_LevelZero (hLZ : LevelZero Φ) : False := by
  have hω := Φ.hω
  obtain ⟨t, m, p, ht, hp, hmax, hmj⟩ := Φ.exists_records
  have hω4 : 0 < 1 / (4 * Φ.ω) := by positivity
  have hjm : ∀ j : ℕ, (j : ℝ) ≤ m j := fun j => by linarith [hmj j]
  have hm1 : ∀ j, 1 ≤ m j := fun j => by
    have := hmj j; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have hm0 : ∀ j, 0 < m j := fun j => by linarith [hm1 j]
  have hmT : Tendsto m atTop atTop := tendsto_atTop_mono hjm tendsto_natCast_atTop_atTop
  have htI : ∀ j, t j ∈ Ioo 0 Φ.ω := fun j => ⟨by linarith [(ht j).1], (ht j).2⟩
  -- Step 1: the entropy drop
  obtain ⟨C, hC⟩ := Φ.entropy_drop (τ₀ := Φ.ω / 2) (by positivity) ht hp hmax hm1
    (fun j => by
      rw [show 8 * (Φ.ω / 2) = 4 * Φ.ω by ring]
      have := hmj j; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith) hmT
  -- the late time `T`
  set δ : ℝ := 1 / (250000 * 1344) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  clear_value δ
  obtain ⟨T, hT, hKT⟩ := Φ.exists_late_time hδ0
  have hTω : T ∈ Ico 0 Φ.ω := ⟨hT.1.le, hT.2⟩
  have hLT0 : 0 ≤ Φ.L T := by
    have h1 := Φ.hSper 0 T hTω 1
    simp only [zero_add, Int.cast_one, one_mul] at h1
    have := (Φ.strictMono_S hTω).monotone (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  obtain ⟨cmin, hcmin, hκmin⟩ := Φ.exists_min_pos hT.1.le hT.2
  obtain ⟨pmax, tmax, -, hκmax⟩ := Φ.exists_max hT.1.le hT.2
  set Kmax := Φ.κ pmax tmax
  obtain ⟨c0, C0, M0, hc0, hM0, hfam⟩ := exists_family hLZ
  obtain ⟨Γ0, htri⟩ := trichotomy_all E0
  set a := max 1 (C0 / 3) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  -- eventually the record time is after `T`
  have hlate : ∀ᶠ j in atTop, T ≤ t j := by
    filter_upwards [hmT.eventually_gt_atTop (Kmax ^ 2)] with j hj
    by_contra h
    push Not at h
    have h1 : √(m j) ≤ Kmax := by
      rw [← hp j]; exact hκmax _ _ ⟨(htI j).1.le, h.le⟩
    have h2 : m j ≤ Kmax ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (hm0 j).le] at this
    linarith
  -- the scale `Γ_j = 8 m_j` is eventually large
  have hΓT : Tendsto (fun j => 8 * m j) atTop atTop := hmT.const_mul_atTop (by norm_num)
  set X : ℝ := max (max (max 1e27 Γ0) (max M0 ((8 * Φ.ω + 1) * (8 * Φ.L T + 1))))
    (max (max ((a / c0 ^ 2) ^ 2) (c0 ^ 2)) (max ((1 / c0) ^ 2) (max (2 / T)
      (max (1 / cmin) (Real.exp 15))))) with hX
  have hev : ∀ᶠ j in atTop, ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (t j)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc 0 (t j))),
        (∫ x in (0 : ℝ)..1, if Φ.κ x r < (8 * m j) ^ (-(2000 : ℝ)) then Φ.IIden x r * Φ.ν x r
            else 0)
          ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g r) ∧
      ∫ r in Ioc 0 (t j), g r ≤ log (8 * m j) / 1344 + Φ.ω * (8 * Φ.L T) + 4 := by
    filter_upwards [hlate, hΓT.eventually_ge_atTop X] with j hTt hXj
    set Γ := 8 * m j with hΓdef
    have hle : ∀ {y}, y ≤ X → y ≤ Γ := fun h => h.trans hXj
    have h27 : (1e27 : ℝ) ≤ Γ := hle (le_max_of_le_left (le_max_of_le_left
      (le_max_left _ _)))
    have hΓ0' : Γ0 ≤ Γ := hle (le_max_of_le_left (le_max_of_le_left
      (le_max_right _ _)))
    have hM0' : M0 ≤ Γ := hle (le_max_of_le_left (le_max_of_le_right
      (le_max_left _ _)))
    have hflow : (8 * Φ.ω + 1) * (8 * Φ.L T + 1) ≤ Γ := hle (
      le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
    have hXS : (a / c0 ^ 2) ^ 2 ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_left (le_max_left _ _)))
    have hXc : c0 ^ 2 ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_left (le_max_right _ _)))
    have hXi : (1 / c0) ^ 2 ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))
    have hXT : 2 / T ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    have hXm : 1 / cmin ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
    have hXe : Real.exp 15 ≤ Γ := hle (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))
    have hΓ0 : 0 < Γ := by linarith
    have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
    have hs0 : 0 < √Γ := Real.sqrt_pos.2 hΓ0
    have hss : √Γ * √Γ = Γ := Real.mul_self_sqrt hΓ0.le
    have hsq : ∀ {y : ℝ}, 0 ≤ y → y ^ 2 ≤ Γ → y ≤ √Γ := fun hy h => by
      have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq hy] at this
    -- the doubling time and the patch family on `[T, t_j]`
    have hdbl := Φ.doubling (t := t j) ⟨(htI j).1.le, (ht j).2⟩ (hm0 j) (fun x r hr => by
      have h1 := hmax j x r hr
      have h0 := (Φ.hκ x r ⟨hr.1, lt_of_le_of_lt hr.2 (ht j).2⟩).le
      have := pow_le_pow_left₀ h0 h1 2
      rwa [Real.sq_sqrt (hm0 j).le] at this)
    have hT2 : 0 ≤ T - 2 / Γ := by
      have : 2 / T ≤ Γ := hXT
      rw [div_le_iff₀ hT.1] at this
      rw [sub_nonneg, div_le_iff₀ hΓ0]; linarith
    obtain ⟨F, hFe, hFw, hFT⟩ := hfam Γ hM0' T (t j) hTt hT2 hdbl.1
      (fun x r hr => hdbl.2 x r ⟨by linarith [hr.1], hr.2⟩)
    have hca : a ≤ √Γ * c0 ^ 2 := by
      have h := hsq (by positivity) hXS
      rwa [div_le_iff₀ (by positivity)] at h
    have hcs : c0 ≤ √Γ := hsq hc0.le hXc
    have hcs' : 1 ≤ c0 * √Γ := by
      have h := hsq (by positivity) hXi
      rw [div_le_iff₀ hc0] at h; linarith
    have hB : F.Big :=
      { hΓ := h27
        hS := by
          rw [hFe, hFw, div_pow, Real.sq_sqrt hΓ0.le,
            show a * √Γ / (c0 ^ 2 / Γ) = a * √Γ * Γ / c0 ^ 2 by field_simp,
            div_le_iff₀ (by positivity)]
          calc a * √Γ * Γ ≤ (√Γ * c0 ^ 2) * √Γ * Γ := by gcongr
            _ = Γ ^ 2 * c0 ^ 2 := by linear_combination (c0 ^ 2 * Γ) * hss
        he1 := by rw [hFe]; exact one_le_mul_of_one_le_of_one_le ha1 (by
          have := hsq zero_le_one (by linarith : (1 : ℝ) ^ 2 ≤ Γ); exact this)
        hw0 := by rw [hFw]; positivity
        hw1 := by rw [hFw, div_le_one hs0]; exact hcs
        hSig := by
          rw [hFe, hFw, mul_pow, Real.sq_sqrt hΓ0.le,
            show a ^ 2 * Γ * (c0 / √Γ) = a ^ 2 * c0 * (Γ / √Γ) by ring, Real.div_sqrt]
          have : 1 ≤ a ^ 2 := one_le_pow₀ ha1
          nlinarith
        hT0 := hFT }
    -- no super-flat points before `T`
    have hθ : Γ ^ (-(2000 : ℝ)) ≤ cmin := by
      have := rpow_neg_nat hΓ0 2000; push_cast at this
      rw [this]
      have h1 : (Γ ^ 2000)⁻¹ ≤ Γ⁻¹ := inv_anti₀ hΓ0 (le_self_pow₀ hΓ1 (by norm_num))
      have h2 : Γ⁻¹ ≤ cmin := by
        rw [inv_le_comm₀ hΓ0 hcmin, ← one_div]; exact hXm
      linarith
    have hnosf : ∀ x, ∀ r ∈ Ioc 0 T, Γ ^ (-(2000 : ℝ)) ≤ Φ.κ x r := fun x r hr =>
      hθ.trans (hκmin x r ⟨hr.1.le, hr.2⟩)
    have hM6 : (6 : ℝ) ≤ Γ := by linarith
    have hL15 : (15 : ℝ) ≤ Real.log Γ := by
      rw [← Real.log_exp 15]; exact Real.log_le_log (Real.exp_pos 15) hXe
    have hN : E0.N0 ≤ (2000 : ℝ) := by show (198 : ℝ) ≤ 2000; norm_num
    have hlog0 : 0 ≤ Real.log Γ := Real.log_nonneg hΓ1
    have hL0 : 0 ≤ (8 * (E0.P1 + 1) + 4 * 179 + 9) * log Γ :=
      mul_nonneg (by show (0 : ℝ) ≤ 8 * (42 + 1) + 4 * 179 + 9; norm_num) hlog0
    obtain ⟨g, hgi, hga, hgint⟩ := F.record_g E0 hM6 hL15 h27 hN (by norm_num) hL0 hT.1 hTt
      (ht j).2 (fun P => htri hΓ0' P) (by show 4 * ((42 : ℝ) + 1) + 7 ≤ 179; norm_num)
      (by norm_num) 6 hnosf (Dc := 4 * 1) (Lc := 4 * 1) (Rc := 4 * 1) (by norm_num) (by norm_num) (by norm_num)
      hB.deep_le hB.left_le
      (hB.rare_le hTt hT.1.le (ht j).2.le hflow hLT0 hM6 hL15 hN hL0)
    refine ⟨g, hgi, hga, hgint.trans ?_⟩
    -- the bound on `∫ g`
    have hKb := hB.Kbar_log
    have hKb0 := F.Kbar_nonneg E0 (N := 2000) (C := 179) hΓ1 (by norm_num) hL0 6
    have hd := hKT (t j) ⟨hTt, (ht j).2⟩
    have h23 : 2 / 3 * (Φ.Kt T - Φ.Kt (t j)) ≤ δ := by
      rcases le_total 0 (Φ.Kt T - Φ.Kt (t j)) with h | h
      · linarith only [hd, h]
      · linarith only [h, hδ0]
    have e1 : F.Kbar E0 2000 179 6 * (2 / 3) * (Φ.Kt T - Φ.Kt (t j))
        ≤ log Γ / 1344 := by
      calc F.Kbar E0 2000 179 6 * (2 / 3) * (Φ.Kt T - Φ.Kt (t j))
          = F.Kbar E0 2000 179 6 * (2 / 3 * (Φ.Kt T - Φ.Kt (t j))) := by ring
        _ ≤ F.Kbar E0 2000 179 6 * δ := mul_le_mul_of_nonneg_left h23 hKb0
        _ ≤ (250000 * log Γ) * δ := mul_le_mul_of_nonneg_right hKb hδ0.le
        _ = log Γ / 1344 := by rw [hδ]; ring
    have e2 : t j * ((4 * 1 + 4 * 1) * Φ.L T) ≤ Φ.ω * (8 * Φ.L T) := by
      rw [show (4 * 1 + 4 * 1 : ℝ) = 8 by norm_num]
      exact mul_le_mul_of_nonneg_right (ht j).2.le (by positivity)
    linarith
  -- the error functions
  set gs : ℕ → ℝ → ℝ := fun j => if h : ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (t j)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc 0 (t j))),
        (∫ x in (0 : ℝ)..1, if Φ.κ x r < (8 * m j) ^ (-(2000 : ℝ)) then Φ.IIden x r * Φ.ν x r
            else 0)
          ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g r) ∧
      ∫ r in Ioc 0 (t j), g r ≤ log (8 * m j) / 1344 + Φ.ω * (8 * Φ.L T) + 4
    then h.choose else 0 with hgs
  have hgs_spec : ∀ᶠ j in atTop, IntegrableOn (gs j) (Ioc 0 (t j)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc 0 (t j))),
        (∫ x in (0 : ℝ)..1, if Φ.κ x r < (8 * m j) ^ (-(2000 : ℝ)) then Φ.IIden x r * Φ.ν x r
            else 0)
          ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + gs j r) ∧
      ∫ r in Ioc 0 (t j), gs j r ≤ log (8 * m j) / 1344 + Φ.ω * (8 * Φ.L T) + 4 := by
    filter_upwards [hev] with j hj
    simp only [hgs, dite_eq_left_iff, dif_pos hj]
    exact hj.choose_spec
  -- Steps 2 and 3: II − D is at most `ε log m + ∫ g`
  have hsmall := Φ.II_D_little_o (N := 2000) (by norm_num) htI hp hmax hmT gs
    (hgs_spec.mono fun j hj => ⟨hj.1, hj.2.1⟩) (1 / 1344) (by norm_num)
  set K' := Φ.ω * (8 * Φ.L T) + 4
  obtain ⟨j, h1, h2, h3, h4⟩ := (hC.and (hsmall.and (hgs_spec.and
    (hmT.eventually_ge_atTop (Real.exp (672 * (C + log 8 / 1344 + K') + 1)))))).exists
  have hl : 672 * (C + log 8 / 1344 + K') + 1 ≤ log (m j) := by
    rw [← Real.log_exp (672 * (C + log 8 / 1344 + K') + 1)]
    exact Real.log_le_log (Real.exp_pos _) h4
  have h8 : log (8 * m j) = log 8 + log (m j) := Real.log_mul (by norm_num) (hm0 j).ne'
  have h3' := h3.2.2
  rw [h8] at h3'
  linarith

end OmegaFlow

end Untwisting
