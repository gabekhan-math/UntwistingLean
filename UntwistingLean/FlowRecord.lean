import UntwistingLean.FlowTime

/-!
# Assembling Step 3 on the flow, third part: the error function at one record time

From `time_bound` at every time of a patch family on `[T, t]` (and no super-flat points before
`T`), `record_g` builds the real error function `g` of `II_D_little_o`: integrable, dominating the
super-flat weighted dissipation minus the Dirichlet energy at almost every time, with
`∫ g ≤ K̄_{n₁} (2/3)(K(T) - K(t)) + t (D_c + L_c) L(T) + R_c`, where `D_c`, `L_c`, `R_c` bound the
deep, leftover and deficit constants.
-/

open Set Filter Topology Real MeasureTheory

namespace Untwisting

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ T t : ℝ} (F : PatchFamily Φ Γ T t)

lemma κmin_eq (E : Expo) {r : ℝ} (hr : r ∈ Icc T t) (m : ℕ) :
    (F.pc r hr).κmin E m = F.epsL (m + 1) * Γ ^ (-E.N0) := by
  unfold PatchChoice.κmin PatchChoice.epsL epsL; rw [F.heps]

lemma cL_eq (E : Expo) {r : ℝ} (hr : r ∈ Icc T t) (m : ℕ) :
    (F.pc r hr).cL E m = (6 * F.epsL m / F.wL m) ^ 2 / (F.epsL (m + 1) * Γ ^ (-E.N0))
      * max (log ((6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * Γ ^ (-E.N0)) ^ 3) - 2) 0 := by
  unfold PatchChoice.cL PatchChoice.Bm
  rw [F.κmin_eq E hr]
  unfold PatchChoice.epsL PatchChoice.wL epsL wL; rw [F.heps, F.hw]

variable (E : Expo) (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) (hΓ : 1e27 ≤ Γ) {N C : ℝ}
  (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)

open Classical in
set_option maxHeartbeats 8000000 in
/-- **The error function at one record time.** -/
theorem record_g (hT0 : 0 < T) (hTt : T ≤ t) (htω : t < Φ.ω)
    (htri : ∀ P : FlowPatch Φ Γ, FlowPatch.IsModerate E P ∨ FlowPatch.IsRegular E P ∨
      FlowPatch.IsFlat E P)
    (hPC : 4 * (E.P1 + 1) + 7 ≤ C) (hNC : 2 * C + 2 ≤ N) (n₁ : ℕ)
    (hnosf : ∀ x, ∀ r ∈ Ioc 0 T, Γ ^ (-N) ≤ Φ.κ x r)
    {Dc Lc Rc : ℝ} (hDc : 0 ≤ Dc) (hLc : 0 ≤ Lc) (hRc : 0 ≤ Rc)
    (hDeep : (∑' n : ℕ, if n₁ ≤ n then ENNReal.ofReal (F.Kbar E N C n)
        * ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2)) else 0)
      ≤ ENNReal.ofReal Dc)
    (hLeft : (∑' m : ℕ, if F.epsL (m + 1) * Γ ^ (-E.N0) < Γ ^ (-N) then
        ENNReal.ofReal ((6 * F.epsL m / F.wL m) ^ 2 / (F.epsL (m + 1) * Γ ^ (-E.N0))
          * max (log ((6 * F.epsL m / F.wL m) / (F.epsL (m + 1) * Γ ^ (-E.N0)) ^ 3) - 2) 0)
        else 0) ≤ ENNReal.ofReal Lc)
    (hRare : (∑' n : ℕ, ∫⁻ r, F.Maj E hM hL hΓ hN hC hL0 n r) ≤ ENNReal.ofReal Rc) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 t) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc 0 t)),
        (∫ x in (0 : ℝ)..1, if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0)
          ≤ (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g r) ∧
      ∫ r in Ioc 0 t, g r ≤ F.Kbar E N C n₁ * (2 / 3) * (Φ.Kt T - Φ.Kt t) + t * ((Dc + Lc) * Φ.L T)
        + Rc := by
  have htI : t ∈ Ico 0 Φ.ω := ⟨hT0.le.trans hTt, htω⟩
  set G := Φ.restrict t htI.1 htI.2
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  have hKb0 := F.Kbar_nonneg E (N := N) (C := C) hΓ1 (by linarith [E.hN1, FlowPatch.P1_ge E, hN]) hL0 n₁
  set Ka := F.Kbar E N C n₁ * (2 / 3)
  have hKa0 : 0 ≤ Ka := mul_nonneg hKb0 (by norm_num)
  set Mt : ℝ → ENNReal := fun r => ∑' n : ℕ, F.Maj E hM hL hΓ hN hC hL0 n r
  have hMtm : Measurable Mt := Measurable.tsum fun n => F.measurable_Maj E hM hL hΓ hN hC hL0 n
  have hMtint : ∫⁻ r, Mt r ≤ ENNReal.ofReal Rc := by
    rw [lintegral_tsum fun n => (F.measurable_Maj E hM hL hΓ hN hC hL0 n).aemeasurable]
    exact hRare
  have hMtfin : ∫⁻ r, Mt r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMtint
  set g : ℝ → ℝ := fun r => Ka * (Ici T).indicator G.Dt r + (Dc + Lc) * Φ.L T + (Mt r).toReal
  have hLT0 : 0 ≤ Φ.L T := by
    have hr : T ∈ Ico 0 Φ.ω := ⟨hT0.le, lt_of_le_of_lt hTt htω⟩
    have h1 := Φ.hSper 0 T hr 1
    simp only [zero_add, Int.cast_one, one_mul] at h1
    have := (Φ.strictMono_S hr).monotone (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  -- integrability
  have hDi : IntegrableOn G.Dt (Ioc 0 t) :=
    (G.Dt_continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hD1 : IntegrableOn ((Ici T).indicator G.Dt) (Ioc 0 t) := hDi.indicator measurableSet_Ici
  have hMi : IntegrableOn (fun r => (Mt r).toReal) (Ioc 0 t) :=
    integrable_toReal_of_lintegral_ne_top hMtm.aemeasurable
      (ne_top_of_le_ne_top hMtfin (setLIntegral_le_lintegral _ _))
  have hgi : IntegrableOn g (Ioc 0 t) :=
    ((hD1.const_mul Ka).add (integrableOn_const (by simp) )).add hMi
  refine ⟨g, hgi, ?_, ?_⟩
  · -- the pointwise bound
    have hfin : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), Mt r < ⊤ :=
      ae_lt_top hMtm (ne_top_of_le_ne_top hMtfin (setLIntegral_le_lintegral _ _))
    filter_upwards [hfin, ae_restrict_mem measurableSet_Ioc] with r hrfin hr
    have hrI : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hrω : r ∈ Ico 0 Φ.ω := ⟨hr.1.le, lt_of_le_of_lt hr.2 htω⟩
    have hden0 : ∀ x, 0 ≤ (if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0) := fun x => by
      split_ifs
      · have := Φ.hκ x r hrω; have := Φ.hν x r hrω
        unfold OmegaFlow.IIden; have := le_max_right (log (Φ.τ x r / Φ.κ x r ^ 2) - 2) 0; positivity
      · exact le_rfl
    have hD0 : 0 ≤ ∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => by
        have := Φ.hκ x r hrω; have := Φ.hν x r hrω; positivity
    have hg0 : 0 ≤ g r := by
      simp only [g]
      have : 0 ≤ (Ici T).indicator G.Dt r := by
        by_cases h : r ∈ Ici T
        · rw [indicator_of_mem h]; exact G.Dt_nonneg hrI
        · rw [indicator_of_notMem h]
      have := ENNReal.toReal_nonneg (a := Mt r)
      positivity
    by_cases hrT : r ≤ T
    · -- before `T`: no super-flat points
      have hz : (∫ x in (0 : ℝ)..1, if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x _ => by
          simp only
          rw [if_neg (not_lt.2 (hnosf x r ⟨hr.1, hrT⟩))]]
        simp
      rw [hz]; linarith
    · push Not at hrT
      have hr' : r ∈ Icc T t := ⟨hrT.le, hr.2⟩
      have hb := F.time_bound E hM hL hΓ hN hC hL0 hTt hr' htri hPC hNC n₁
      have hc := (Φ.continuous_IIden hrω).mul (Φ.slice_cont Φ.hcν hrω)
      have hκc := Φ.slice_cont Φ.hcκ hrω
      have hint : IntegrableOn (fun x => if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0)
          (Ioc 0 1) := by
        refine MeasureTheory.Integrable.mono (hc.intervalIntegrable 0 1).1 ?_
          (Eventually.of_forall fun x => ?_)
        · exact (Measurable.ite (measurableSet_lt hκc.measurable measurable_const) hc.measurable
            measurable_const).aestronglyMeasurable
        · beta_reduce
          split_ifs <;> simp [abs_of_nonneg] <;> positivity
      have e1 : ∫⁻ x in Ioc 0 1, Φ.Fsf (Γ ^ (-N)) r x = ENNReal.ofReal
          (∫ x in (0 : ℝ)..1, if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hden0)]
        refine lintegral_congr fun x => ?_
        simp only [OmegaFlow.Fsf]
        split_ifs <;> simp
      have hcD : Continuous fun x => Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r :=
        (Φ.continuous_dirN hrω).mul (Φ.slice_cont Φ.hcν hrω)
      have e2 : ∫⁻ x in Ioc 0 1, Φ.Gd r x = ENNReal.ofReal
          (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal (hcD.intervalIntegrable 0 1).1
            (Eventually.of_forall fun x => by
              have := Φ.hκ x r hrω; have := Φ.hν x r hrω
              show 0 ≤ Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r; positivity)]
        rfl
      have hcd : Continuous fun x => Φ.dissN x r * Φ.ν x r :=
        (Φ.continuous_dissN hrω).mul (Φ.slice_cont Φ.hcν hrω)
      have e3 : ∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.dissN x r * Φ.ν x r) = ENNReal.ofReal (G.Dt r) := by
        rw [show G.Dt r = ∫ x in (0 : ℝ)..1, Φ.dissN x r * Φ.ν x r from rfl,
          intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal (hcd.intervalIntegrable 0 1).1
            (Eventually.of_forall fun x => by
              have := Φ.hκ x r hrω; have := Φ.hν x r hrω
              show 0 ≤ Φ.dissN x r * Φ.ν x r; unfold OmegaFlow.dissN; positivity)]
      have hLr : Φ.L r ≤ Φ.L T := OmegaFlow.L_le hT0.le hrT.le (lt_of_le_of_lt hr.2 htω)
      have hdeep : (∑' n : ℕ, if n₁ ≤ n then ENNReal.ofReal (F.Kbar E N C n)
            * (ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2))
              * ENNReal.ofReal (Φ.L r)) else 0)
          ≤ ENNReal.ofReal (Dc * Φ.L T) := by
        have e : ∀ n : ℕ, (if n₁ ≤ n then ENNReal.ofReal (F.Kbar E N C n)
            * (ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2))
              * ENNReal.ofReal (Φ.L r)) else 0)
            = (if n₁ ≤ n then ENNReal.ofReal (F.Kbar E N C n)
              * ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2)) else 0)
              * ENNReal.ofReal (Φ.L r) := fun n => by split_ifs <;> simp [mul_assoc]
        rw [tsum_congr e, ENNReal.tsum_mul_right, ENNReal.ofReal_mul hDc]
        exact mul_le_mul' hDeep (ENNReal.ofReal_le_ofReal hLr)
      have hleft : (∑' m : ℕ, if (F.pc r hr').κmin E m < Γ ^ (-N) then
            ENNReal.ofReal ((F.pc r hr').cL E m) else 0) * ENNReal.ofReal (Φ.L r)
          ≤ ENNReal.ofReal (Lc * Φ.L T) := by
        rw [ENNReal.ofReal_mul hLc]
        refine mul_le_mul' (le_of_eq_of_le (tsum_congr fun m => ?_) hLeft)
          (ENNReal.ofReal_le_ofReal hLr)
        rw [F.κmin_eq E hr', F.cL_eq E hr']
      have hMt : (∑' n : ℕ, F.Maj E hM hL hΓ hN hC hL0 n r) = ENNReal.ofReal (Mt r).toReal :=
        (ENNReal.ofReal_toReal hrfin.ne).symm
      rw [e1, e2, e3, hMt] at hb
      have hind : (Ici T).indicator G.Dt r = G.Dt r := indicator_of_mem (show r ∈ Ici T from hrT.le) _
      have hDt0 := G.Dt_nonneg hrI
      have hbig : ENNReal.ofReal (∫ x in (0 : ℝ)..1,
            if Φ.κ x r < Γ ^ (-N) then Φ.IIden x r * Φ.ν x r else 0)
          ≤ ENNReal.ofReal ((∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r)
            + g r) := by
        refine hb.trans ?_
        have hsplitg : (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r) + g r
            = (∫ x in (0 : ℝ)..1, Φ.κ x r * (Φ.τs x r / Φ.τ x r) ^ 2 * Φ.ν x r)
              + (Ka * G.Dt r + Dc * Φ.L T + (Mt r).toReal) + Lc * Φ.L T := by
          simp only [g, hind]; ring
        rw [hsplitg]
        have h1 : 0 ≤ Ka * G.Dt r := mul_nonneg hKa0 hDt0
        have h2 : 0 ≤ Dc * Φ.L T := mul_nonneg hDc hLT0
        have h3 : 0 ≤ (Mt r).toReal := ENNReal.toReal_nonneg
        have h4 : 0 ≤ Lc * Φ.L T := mul_nonneg hLc hLT0
        rw [ENNReal.ofReal_add (by linarith) h4, ENNReal.ofReal_add hD0 (by linarith),
          ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add h1 h2]
        refine add_le_add (add_le_add le_rfl (add_le_add (add_le_add ?_ hdeep) le_rfl)) hleft
        rw [← ENNReal.ofReal_mul hKb0, ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hbig
  · -- the integral of `g`
    have hcI : IntegrableOn (fun _ : ℝ => (Dc + Lc) * Φ.L T) (Ioc 0 t) :=
      integrableOn_const (by simp)
    have eg : ∫ r in Ioc 0 t, g r = Ka * (∫ r in Ioc 0 t, (Ici T).indicator G.Dt r)
        + t * ((Dc + Lc) * Φ.L T) + ∫ r in Ioc 0 t, (Mt r).toReal := by
      simp only [g]
      rw [integral_add (f := fun r => Ka * (Ici T).indicator G.Dt r + (Dc + Lc) * Φ.L T)
          ((hD1.const_mul Ka).add hcI) hMi,
        integral_add (f := fun r => Ka * (Ici T).indicator G.Dt r) (hD1.const_mul Ka) hcI,
        MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le htI.1,
        smul_eq_mul, sub_zero]
    have hDT : ∫ r in Ioc 0 t, (Ici T).indicator G.Dt r = Φ.Kt T - Φ.Kt t := by
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : Ioc 0 t ∩ Ici T = Icc T t := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
      rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTt]
      exact G.F2_integrated hT0.le hTt le_rfl
    have hMI : ∫ r in Ioc 0 t, (Mt r).toReal ≤ Rc := by
      rw [integral_toReal hMtm.aemeasurable (ae_lt_top hMtm
        (ne_top_of_le_ne_top hMtfin (setLIntegral_le_lintegral _ _)))]
      exact ENNReal.toReal_le_of_le_ofReal hRc ((setLIntegral_le_lintegral _ _).trans hMtint)
    rw [eg]
    rw [hDT]
    linarith

end PatchFamily

end Untwisting
