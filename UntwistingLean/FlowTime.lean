import UntwistingLean.FlowFamily
import UntwistingLean.FlowAssembly

/-!
# Assembling Step 3 on the flow, second part: the bound at one time

* `weight_shift` (`lem:weight`): `Σ_n = log(1/(ε_n² w_n)) = Σ_0 + n log(4Γ⁷/9) ≤ Σ_0⁺ + 7n log Γ`.
* `charge_bound`: the charge of a charged minimum of own level `n` is at most
  `|ψ_s| K̄_n` plus its deficit term, with `K̄_n = L + 40(log 8 + 3N log Γ + Σ_0⁺ + 7n log Γ)`
  increasing in `n`.
-/

open Set Filter Topology Real MeasureTheory

namespace Untwisting

namespace PatchFamily
variable {Φ : OmegaFlow} {Γ t₀ t₁ : ℝ} (F : PatchFamily Φ Γ t₀ t₁)

/-- `lem:weight`. -/
lemma weight_shift (h01 : t₀ ≤ t₁) (hΓ : 6 ≤ Γ) (n : ℕ) :
    max (log (1 / (F.epsL n ^ 2 * F.wL n))) 0
      ≤ max (log (1 / (F.eps0 ^ 2 * F.w0))) 0 + 7 * n * log Γ := by
  have hΓ0 : 0 < Γ := by linarith
  have hlog0 : 0 < log Γ := Real.log_pos (by linarith)
  obtain ⟨hwL, -, -, -, heL⟩ := F.pos_facts h01 (by linarith) hlog0 n
  have ht : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, h01⟩
  have hw0 : 0 < F.w0 := by
    rw [← F.hw t₀ ht, ← (F.pc t₀ ht).hw 0]; exact ((F.pc t₀ ht).pat 0).hw
  have he0 : 0 < F.eps0 := by
    rw [← F.heps t₀ ht, ← (F.pc t₀ ht).heps 0]; exact ((F.pc t₀ ht).pat 0).hε
  have hlε : log (F.epsL n) = n * (log 3 - 3 * log Γ) + log F.eps0 := by
    unfold epsL
    rw [Real.log_mul (by positivity) he0.ne', Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  have hlw : log (F.wL n) = log F.w0 - n * (log 4 + log Γ) := by
    unfold wL
    rw [Real.log_div hw0.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) hΓ0.ne']
  have hle : ∀ a b : ℝ, 0 < a → 0 < b → log (1 / (a ^ 2 * b)) = -(2 * log a + log b) := by
    intro a b ha hb
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hb.ne', Real.log_pow]; push_cast; ring
  have e : log (1 / (F.epsL n ^ 2 * F.wL n))
      = log (1 / (F.eps0 ^ 2 * F.w0)) + n * (log 4 - 2 * log 3 + 7 * log Γ) := by
    rw [hle _ _ heL hwL, hle _ _ he0 hw0, hlε, hlw]; ring
  have h49 : log 4 - 2 * log 3 + 7 * log Γ ≤ 7 * log Γ := by
    have : log (4 : ℝ) ≤ log 9 := Real.log_le_log (by norm_num) (by norm_num)
    have e9 : log (9 : ℝ) = 2 * log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  rw [e]
  have := le_max_left (log (1 / (F.eps0 ^ 2 * F.w0))) 0
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hlog : 0 ≤ log Γ := Real.log_nonneg (by linarith)
  refine max_le ?_ (by positivity)
  have : (n : ℝ) * (log 4 - 2 * log 3 + 7 * log Γ) ≤ n * (7 * log Γ) := mul_le_mul_of_nonneg_left h49 hn
  linarith

variable (E : Expo) (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) (hΓ : 1e27 ≤ Γ) {N C : ℝ}
  (hN : E.N0 ≤ N) (hC : 0 ≤ C) (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)

/-- The loss factor at level `n`. -/
noncomputable def Kbar (N C : ℝ) (n : ℕ) : ℝ :=
  (8 * (E.P1 + 1) + 4 * C + 9) * log Γ
    + 40 * (log 8 + 3 * log (1 / Γ ^ (-N)) + (max (log (1 / (F.eps0 ^ 2 * F.w0))) 0 + 7 * n * log Γ))

omit hM hL hΓ hN hC in
lemma Kbar_mono (hΓ1 : 1 ≤ Γ) {n k : ℕ} (h : n ≤ k) : F.Kbar E N C n ≤ F.Kbar E N C k := by
  unfold Kbar
  have : (n : ℝ) ≤ k := by exact_mod_cast h
  have hlog : 0 ≤ log Γ := Real.log_nonneg hΓ1
  nlinarith

omit hM hL hΓ hN hC in
lemma Kbar_nonneg (hΓ1 : 1 ≤ Γ) (hN0 : 0 ≤ N) (hL0 : 0 ≤ (8 * (E.P1 + 1) + 4 * C + 9) * log Γ)
    (n : ℕ) : 0 ≤ F.Kbar E N C n := by
  unfold Kbar
  have hlog : 0 ≤ log Γ := Real.log_nonneg hΓ1
  have h1 : 0 ≤ log (1 / Γ ^ (-N)) := Real.log_nonneg (by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    simpa using Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith : -N ≤ 0))
  have h8 : 0 ≤ log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have := le_max_right (log (1 / (F.eps0 ^ 2 * F.w0))) 0
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  positivity

open Classical in
include hN hL0 in
set_option maxHeartbeats 2000000 in
/-- The charge of one charged minimum, sorted by level. -/
lemma charge_split (h01 : t₀ ≤ t₁) {r : ℝ} (hr : r ∈ Icc t₀ t₁) (n₁ : ℕ) (q : ℝ) :
    ((F.pc r hr).own E hM hL q).charge N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ)
      ≤ ENNReal.ofReal (F.Kbar E N C n₁) * ENNReal.ofReal (Φ.slope q r)
        + ∑' n : ℕ, (if n₁ ≤ n ∧ FlowPatch.ownLevel E ((F.pc r hr).pat q) hM hL = n then
            ENNReal.ofReal (F.Kbar E N C n) * ENNReal.ofReal (Φ.slope q r) else 0)
        + ∑' n : ℕ, (if FlowPatch.ownLevel E ((F.pc r hr).pat q) hM hL = n ∧
            ((F.pc r hr).own E hM hL q).IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ) then
            ENNReal.ofReal (((F.pc r hr).own E hM hL q).Iloc N) else 0) := by
  classical
  have hΓ1 : (1 : ℝ) ≤ Γ := by linarith
  set P := (F.pc r hr).own E hM hL q
  set m := FlowPatch.ownLevel E ((F.pc r hr).pat q) hM hL
  obtain ⟨hc1, hc2⟩ := (F.pc r hr).own_centre E hM hL q
  obtain ⟨he, hw, -⟩ := F.own_scales E hM hL hr q
  have hsl0 : 0 ≤ Φ.slope q r := (Φ.slope_pos (x := q) (PatchChoice.r_mem (F.pc r hr))).le
  -- the loss factor of `q` is at most `K̄_m`
  have hK : (8 * (E.P1 + 1) + 4 * C + 9) * log Γ
      + 40 * (log 8 + 3 * log (1 / Γ ^ (-N)) + max (log (1 / (P.ε ^ 2 * P.w))) 0)
      ≤ F.Kbar E N C m := by
    unfold Kbar
    rw [he, hw]
    have := F.weight_shift h01 hM m
    linarith
  have hfirst : ENNReal.ofReal (Φ.slope (P.y P.xc) P.tc * ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ
      + 40 * (log 8 + 3 * log (1 / Γ ^ (-N)) + max (log (1 / (P.ε ^ 2 * P.w))) 0)))
      ≤ ENNReal.ofReal (F.Kbar E N C n₁) * ENNReal.ofReal (Φ.slope q r)
        + ∑' n : ℕ, (if n₁ ≤ n ∧ m = n then
            ENNReal.ofReal (F.Kbar E N C n) * ENNReal.ofReal (Φ.slope q r) else 0) := by
    rw [hc1, hc2]
    by_cases hm : m < n₁
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_mul (F.Kbar_nonneg E hΓ1 (by linarith [E.hN1, FlowPatch.P1_ge E, hN]) hL0 n₁)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hK.trans (F.Kbar_mono E hΓ1 hm.le)) hsl0
    · push Not at hm
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum (f := fun n : ℕ => if n₁ ≤ n ∧ m = n then
        ENNReal.ofReal (F.Kbar E N C n) * ENNReal.ofReal (Φ.slope q r) else 0) m)
      rw [if_pos ⟨hm, rfl⟩, ← ENNReal.ofReal_mul (F.Kbar_nonneg E hΓ1
        (by linarith [E.hN1, FlowPatch.P1_ge E, hN]) hL0 m)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hK hsl0
  have hsecond : (if P.IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ) then
        ENNReal.ofReal (P.Iloc N) else 0)
      ≤ ∑' n : ℕ, (if m = n ∧ P.IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ) then
          ENNReal.ofReal (P.Iloc N) else 0) := by
    split_ifs with hd
    · refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun n : ℕ => if m = n ∧
        P.IsDeficit N C ((8 * (E.P1 + 1) + 4 * C + 9) * log Γ) then ENNReal.ofReal (P.Iloc N) else 0) m)
      rw [if_pos ⟨rfl, hd⟩]
    · exact zero_le
  unfold FlowPatch.charge
  exact add_le_add hfirst hsecond

open Classical in
set_option maxHeartbeats 8000000 in
/-- **The bound at one time.** The weighted dissipation at the super-flat points of one period is at
most the Dirichlet energy, plus the absorbed loss `K̄_{n₁} (2/3) ∫κτ²`, plus the deep losses of the
levels `≥ n₁`, plus the deficit majorants, plus the leftover term. -/
theorem time_bound (h01 : t₀ ≤ t₁) {r : ℝ} (hr : r ∈ Icc t₀ t₁)
    (htri : ∀ P : FlowPatch Φ Γ, FlowPatch.IsModerate E P ∨ FlowPatch.IsRegular E P ∨
      FlowPatch.IsFlat E P)
    (hPC : 4 * (E.P1 + 1) + 7 ≤ C) (hNC : 2 * C + 2 ≤ N) (n₁ : ℕ) :
    ∫⁻ x in Ioc 0 1, Φ.Fsf (Γ ^ (-N)) r x
      ≤ (∫⁻ x in Ioc 0 1, Φ.Gd r x)
        + (ENNReal.ofReal (F.Kbar E N C n₁) * ENNReal.ofReal (2 / 3)
            * (∫⁻ x in Ioc 0 1, ENNReal.ofReal (Φ.dissN x r * Φ.ν x r))
          + (∑' n : ℕ, if n₁ ≤ n then ENNReal.ofReal (F.Kbar E N C n)
              * (ENNReal.ofReal (192 * F.epsL n / (NormWindow.lamR ^ 3 * F.wL n ^ 2))
                * ENNReal.ofReal (Φ.L r)) else 0)
          + ∑' n : ℕ, F.Maj E hM hL hΓ hN hC hL0 n r)
        + (∑' m : ℕ, if (F.pc r hr).κmin E m < Γ ^ (-N) then
            ENNReal.ofReal ((F.pc r hr).cL E m) else 0) * ENNReal.ofReal (Φ.L r) := by
  set S := F.sys E hM hL hΓ hN hC hL0 hr
  set pc := F.pc r hr
  have hrω := PatchChoice.r_mem pc
  have h2 := S.part2_time hrω
  have hleft := pc.leftover_time E hM hL hΓ (θ := Γ ^ (-N)) hN hC hL0 htri
  refine h2.trans (add_le_add (add_le_add le_rfl ?_) hleft)
  set Lw := (8 * (E.P1 + 1) + 4 * C + 9) * log Γ
  set lev : ℝ → ℕ := fun q => FlowPatch.ownLevel E (pc.pat q) hM hL
  -- the charges, sorted
  have hc : ∀ q : ↥(S.Q ∩ Ioc 0 1), S.c q
      ≤ ENNReal.ofReal (F.Kbar E N C n₁) * ENNReal.ofReal (Φ.slope q r)
        + ∑' n : ℕ, (if n₁ ≤ n ∧ lev q = n then
            ENNReal.ofReal (F.Kbar E N C n) * ENNReal.ofReal (Φ.slope q r) else 0)
        + ∑' n : ℕ, (if lev q = n ∧ (pc.own E hM hL q).IsDeficit N C Lw then
            ENNReal.ofReal ((pc.own E hM hL q).Iloc N) else 0) :=
    fun q => F.charge_split E hM hL hN hL0 h01 hr n₁ q
  refine (ENNReal.tsum_le_tsum hc).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  apply add_le_add
  apply add_le_add
  · -- absorbed
    rw [ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hs := pc.slopes_time E hM hL hΓ (θ := Γ ^ (-N)) hN hC hL0
    have e : ∀ q : ↥(S.Q ∩ Ioc 0 1), ENNReal.ofReal (1.5 * Φ.slope q r)
        = ENNReal.ofReal 1.5 * ENNReal.ofReal (Φ.slope q r) := fun q =>
      ENNReal.ofReal_mul (by norm_num)
    rw [tsum_congr e, ENNReal.tsum_mul_left] at hs
    calc ∑' q : ↥(S.Q ∩ Ioc 0 1), ENNReal.ofReal (Φ.slope q r)
        = ENNReal.ofReal (2 / 3) * (ENNReal.ofReal 1.5
            * ∑' q : ↥(S.Q ∩ Ioc 0 1), ENNReal.ofReal (Φ.slope q r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul' le_rfl hs
  · -- deep
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases hn : n₁ ≤ n
    · simp only [hn, true_and, if_true]
      have e : ∀ q : ↥(S.Q ∩ Ioc 0 1), (if lev q = n then
            ENNReal.ofReal (F.Kbar E N C n) * ENNReal.ofReal (Φ.slope q r) else 0)
          = ENNReal.ofReal (F.Kbar E N C n)
            * (if lev q = n then ENNReal.ofReal (Φ.slope q r) else 0) := fun q => by
        split_ifs <;> simp
      rw [tsum_congr e, ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      have hb := pc.slopes_level E hM hL hΓ (θ := Γ ^ (-N)) hN hC hL0 n
      rw [F.heps r hr, F.hw r hr] at hb
      exact hb
    · simp [hn]
  · -- deficits
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hDS : ∑' q : ↥(S.Q ∩ Ioc 0 1), (if lev q = n ∧ (pc.own E hM hL q).IsDeficit N C Lw then
          ENNReal.ofReal ((pc.own E hM hL q).Iloc N) else 0)
        = ∑' q : ↥(F.DS E hM hL hΓ hN hC hL0 n hr), ENNReal.ofReal ((pc.own E hM hL q).Iloc N) := by
      rw [tsum_subtype (S.Q ∩ Ioc 0 1) (fun q => if lev q = n ∧ (pc.own E hM hL q).IsDeficit N C Lw
          then ENNReal.ofReal ((pc.own E hM hL q).Iloc N) else 0),
        tsum_subtype (F.DS E hM hL hΓ hN hC hL0 n hr) (fun q => ENNReal.ofReal ((pc.own E hM hL q).Iloc N))]
      refine tsum_congr fun q => ?_
      by_cases hq : q ∈ S.Q ∩ Ioc 0 1
      · rw [indicator_of_mem hq]
        by_cases hd : lev q = n ∧ (pc.own E hM hL q).IsDeficit N C Lw
        · rw [if_pos hd, indicator_of_mem (show q ∈ F.DS E hM hL hΓ hN hC hL0 n hr from ⟨hq, hd⟩)]
        · rw [if_neg hd, indicator_of_notMem
            (show q ∉ F.DS E hM hL hΓ hN hC hL0 n hr from fun h => hd h.2)]
      · rw [indicator_of_notMem hq, indicator_of_notMem
          (show q ∉ F.DS E hM hL hΓ hN hC hL0 n hr from fun h => hq h.1)]
    rw [hDS]
    exact (F.deficits_time E hM hL hΓ hN hC hL0 h01 n hr hPC hNC).trans (F.Maj_ge E hM hL hΓ hN hC hL0 h01 n hr)

end PatchFamily

end Untwisting
