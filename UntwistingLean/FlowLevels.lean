import UntwistingLean.FlowPatch
import UntwistingLean.FiniteWindow

/-!
# Levels on the flow (Step 3 on the flow, part (C))

Types of a flow patch at its centre (def:types, normalised quantities of the patch's window):
moderate (`κ̂ ≥ Γ^{-N₀'}`), regular (`κ̂ < Γ^{-N₀'}`, slope `≥ Γ^{-P₁}`), flat (`κ̂ < Γ^{-N₀'}`,
`|∂^j ψ̂| < Γ^{-P_j}`, `j = 1, 2, 3`). `trichotomy`: by `finite_window`, every patch is of one of the
three types (`Γ ≥ Γ₀`). A flat patch descends (`flat_desc`), so from a level-0 patch the chain
`chain P₀ n` of descended patches (`cor:descend`) is defined; `own_level` (lem:assign): since
`κ > 0` and `ε_n → 0`, there is a least level at which the centre is not flat.
-/

open Set Metric Real

namespace Untwisting

/-- Exponents of the descent, with the hierarchy of `finite_window` and `P_j, N₀' ≥ 3`. -/
structure Expo where
  (P1 P2 P3 N0 : ℝ)
  hP3 : 3 ≤ P3
  h23 : 2 * P3 + 10 ≤ P2
  h12 : 2 * P2 + 10 ≤ P1
  hN : 4 * P2 + 10 ≤ N0
  /-- charged minima are Morse with long monotone arcs and dissipating cores (`N₀' ≥ 4P₁ + C`) -/
  hN1 : 4 * P1 + 30 ≤ N0

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (E : Expo) (P : FlowPatch Φ Γ)

/-- The centre is moderate at the patch's level. -/
def IsModerate : Prop := Γ ^ (-E.N0) ≤ ‖P.window.ψ (0, 0)‖

/-- The centre is regular at the patch's level. -/
def IsRegular : Prop :=
  ‖P.window.ψ (0, 0)‖ < Γ ^ (-E.N0) ∧ Γ ^ (-E.P1) ≤ ‖P.window.ac 0 1‖

/-- The centre is flat at the patch's level. -/
def IsFlat : Prop :=
  ‖P.window.ψ (0, 0)‖ < Γ ^ (-E.N0) ∧ ‖P.window.ac 0 1‖ < Γ ^ (-E.P1) ∧
    ‖P.window.ac 0 2‖ < Γ ^ (-E.P2) ∧ ‖P.window.ac 0 3‖ < Γ ^ (-E.P3)

/-- `|ψ̂(0, 0)| = κ/ε` at the centre. -/
lemma window_center_norm : ‖P.window.ψ (0, 0)‖ = Φ.κ (P.y P.xc) P.tc / P.ε := by
  have hT := P.T_pos
  have hmem : ((P.xc : ℂ), (P.tc : ℂ)) ∈ P.U := by
    refine ⟨mem_ball_self P.hw, mem_ball_self (by have := P.hw; positivity)⟩
  have h := P.hκ P.xc P.tc hmem
  show ‖(P.ε : ℂ)⁻¹ * P.ψ (P.A (0, 0))‖ = _
  have hA : P.A (0, 0) = ((P.xc : ℂ), (P.tc : ℂ)) := by simp [Patch.A]
  rw [hA, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hε, h]
  ring

/-- **The trichotomy** (def:types with Window Theorem (d)). -/
lemma trichotomy {Γ0 : ℝ}
    (hfin : ∀ {Γ : ℝ} (w : NormWindow Γ), Γ0 ≤ Γ → ∀ p : ℝ, |p| ≤ 1 / 8 →
      ‖w.ψ ((p : ℂ), 0)‖ < Γ ^ (-E.N0) →
      Γ ^ (-E.P1) ≤ ‖w.ac p 1‖ ∨
        (‖w.ac p 1‖ < Γ ^ (-E.P1) ∧ ‖w.ac p 2‖ < Γ ^ (-E.P2) ∧ ‖w.ac p 3‖ < Γ ^ (-E.P3)))
    (hΓ : Γ0 ≤ Γ) : IsModerate E P ∨ IsRegular E P ∨ IsFlat E P := by
  by_cases hm : IsModerate E P
  · exact Or.inl hm
  · right
    have hlt : ‖P.window.ψ (0, 0)‖ < Γ ^ (-E.N0) := lt_of_not_ge hm
    have := hfin P.window hΓ 0 (by norm_num) (by simpa using hlt)
    rcases this with h | h
    · exact Or.inl ⟨hlt, by simpa using h⟩
    · exact Or.inr ⟨hlt, by simpa using h⟩

/-- A flat centre satisfies the hypothesis of the descent. -/
lemma flat_desc (hΓ : 1 ≤ Γ) (hf : IsFlat E P) :
    ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / Nat.factorial j ≤ (1 / Γ) ^ 3 := by
  have hΓ0 : 0 < Γ := by linarith
  have h3 : ∀ x : ℝ, 3 ≤ x → Γ ^ (-x) ≤ (1 / Γ) ^ 3 := fun x hx => by
    rw [show (1 / Γ) ^ 3 = Γ ^ (-(3 : ℝ)) by
      rw [Real.rpow_neg hΓ0.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div_pow, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hΓ (by linarith)
  have hP2 : 3 ≤ E.P2 := by linarith [E.hP3, E.h23]
  have hP1 : 3 ≤ E.P1 := by linarith [E.h12]
  have hN0 : 3 ≤ E.N0 := by linarith [E.hN]
  obtain ⟨h0, h1, h2, h3'⟩ := hf
  intro j hj
  have hfac : (1 : ℝ) ≤ Nat.factorial j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  have key : ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ ≤ (1 / Γ) ^ 3 := by
    interval_cases j
    · simp only [iteratedDeriv_zero]; exact (h0.trans_le (h3 _ hN0)).le
    · have : P.window.ac 0 1 = iteratedDeriv 1 (fun ξ => P.window.ψ (ξ, 0)) 0 := by
        simp [NormWindow.ac]
      rw [← this]; exact (h1.trans_le (h3 _ hP1)).le
    · have : P.window.ac 0 2 = iteratedDeriv 2 (fun ξ => P.window.ψ (ξ, 0)) 0 := by
        simp [NormWindow.ac]
      rw [← this]; exact (h2.trans_le (h3 _ hP2)).le
    · have : P.window.ac 0 3 = iteratedDeriv 3 (fun ξ => P.window.ψ (ξ, 0)) 0 := by
        simp [NormWindow.ac]
      rw [← this]; exact (h3'.trans_le (h3 _ E.hP3)).le
  calc ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / Nat.factorial j
      ≤ ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ := div_le_self (norm_nonneg _) hfac
    _ ≤ _ := key

/-- **The descent chain** from a patch: descend while the centre is flat (`cor:descend`). -/
noncomputable def chain (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) (P0 : FlowPatch Φ Γ) :
    ℕ → FlowPatch Φ Γ
  | 0 => P0
  | n + 1 => by
    classical
    exact if h : IsFlat E (chain hM hL P0 n) then
      (chain hM hL P0 n).descend hM hL (flat_desc E _ (by linarith) h)
    else chain hM hL P0 n

variable (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)

lemma chain_const (n : ℕ) :
    (chain E hM hL P n).y = P.y ∧ (chain E hM hL P n).xc = P.xc ∧ (chain E hM hL P n).tc = P.tc := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [chain]
    split_ifs with h
    · exact ih
    · exact ih

lemma chain_succ_flat {n : ℕ} (h : IsFlat E (chain E hM hL P n)) :
    (chain E hM hL P (n + 1)).ε = 3 * (1 / Γ) ^ 3 * (chain E hM hL P n).ε ∧
    (chain E hM hL P (n + 1)).w = (chain E hM hL P n).w / (4 * Γ) ∧
    (chain E hM hL P (n + 1)).T = 1 / (300 * Real.log Γ) := by
  simp only [chain, dif_pos h]
  exact ⟨rfl, rfl, rfl⟩

/-- Along flat levels the chain has `ε_n = (3Γ^{-3})^n ε₀`, `w_n = w₀/(4Γ)^n`. -/
lemma chain_scales {n : ℕ} (h : ∀ m < n, IsFlat E (chain E hM hL P m)) :
    (chain E hM hL P n).ε = (3 * (1 / Γ) ^ 3) ^ n * P.ε ∧
    (chain E hM hL P n).w = P.w / (4 * Γ) ^ n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    obtain ⟨e1, e2, -⟩ := chain_succ_flat E P hM hL hn
    obtain ⟨i1, i2⟩ := ih fun m hm => h m (by omega)
    rw [e1, e2, i1, i2]
    constructor
    · rw [pow_succ]; ring
    · rw [pow_succ]; field_simp

/-- **Own level** (lem:assign): the chain from a patch reaches a level at which the centre is not
flat. -/
lemma exists_not_flat : ∃ n, ¬ IsFlat E (chain E hM hL P n) := by
  by_contra hall
  push_neg at hall
  have hΓ0 : 0 < Γ := by linarith
  set κ0 := Φ.κ (P.y P.xc) P.tc
  have hκ0 : 0 < κ0 := Φ.hκ _ _ P.tc_mem
  set q := 3 * (1 / Γ) ^ 3
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have : (1 / Γ) ^ 3 ≤ (1 / 6) ^ 3 := by
      gcongr
    have : q ≤ 3 * (1 / 6) ^ 3 := by simp only [q]; linarith
    linarith [show (3 : ℝ) * (1 / 6) ^ 3 < 1 by norm_num]
  have hbound : ∀ n, κ0 < q ^ n * P.ε * Γ ^ (-E.N0) := by
    intro n
    have hflat := (hall n).1
    rw [window_center_norm, (chain_const E P hM hL n).1, (chain_const E P hM hL n).2.1,
      (chain_const E P hM hL n).2.2, (chain_scales E P hM hL fun m _ => hall m).1] at hflat
    have hεn : 0 < q ^ n * P.ε := by have := P.hε; positivity
    rwa [div_lt_iff₀ hεn, mul_comm] at hflat
  -- `q^n → 0`
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hc : 0 < P.ε * Γ ^ (-E.N0) := by have := P.hε; have := Real.rpow_pos_of_pos hΓ0 (-E.N0); positivity
  have hev := (hlim.eventually (gt_mem_nhds (div_pos hκ0 hc)))
  obtain ⟨n, hn⟩ := hev.exists
  have := hbound n
  rw [lt_div_iff₀ hc] at hn
  linarith [show q ^ n * P.ε * Γ ^ (-E.N0) = q ^ n * (P.ε * Γ ^ (-E.N0)) by ring]

/-- The own level of the centre of a patch. -/
noncomputable def ownLevel : ℕ := by
  classical
  exact Nat.find (exists_not_flat E P hM hL)

lemma ownLevel_spec :
    ¬ IsFlat E (chain E hM hL P (ownLevel E P hM hL)) ∧
      ∀ m < ownLevel E P hM hL, IsFlat E (chain E hM hL P m) := by
  classical
  refine ⟨Nat.find_spec (exists_not_flat E P hM hL), fun m hm => ?_⟩
  have := Nat.find_min (exists_not_flat E P hM hL) hm
  push_neg at this
  exact this

end FlowPatch

end Untwisting
