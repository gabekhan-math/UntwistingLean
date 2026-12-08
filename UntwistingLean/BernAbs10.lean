import Mathlib
import UntwistingLean.BernAbs9

/-!
# Layer B, part 3: the normalised hypotheses of Layer A (stage (c), part 12)

From `RawData`: the arrays `L̂ = W·|D^b L'|`, `R̂ = W|R|`, `N̂Z = W²|∇Z|²`, `Ĉ = W_{a+1,b}|C|`,
`H = W_{a+2,b}(|C_{a+1,b}| + (∇C-terms))`, and the four pointwise hypotheses of `layerA`:
`Lc_le` (`L̂ ≤ ρ̂⊛x + ζ̂'⊛x + ρ̂⊛(a x)`), `good_le`, `trade_le`, `R_le`.
-/

open Finset Real

namespace Untwisting
namespace Bern

namespace RawData
variable {N : ℕ} (D : RawData N) (p r s : ℝ)

noncomputable def xx (a b : ℕ) : ℝ := xt N p r s D.z a b
noncomputable def xp (a b : ℕ) : ℝ := (a : ℝ) * xt N p r s D.z a b
noncomputable def Lc (a b : ℕ) : ℝ := if a + 2 * b ≤ N then Wt p r s a b * D.Lp a b else 0
noncomputable def Rn (a b : ℕ) : ℝ := Wt p r s a b * D.rr a b
noncomputable def NZ (a b : ℕ) : ℝ := Wt p r s a b ^ 2 * D.nz a b ^ 2
noncomputable def Ch (a b : ℕ) : ℝ :=
  if a + 2 * b ≤ N + 1 ∧ 2 * b ≤ N then Wt p r s (a + 1) b * D.c a b else 0

/-- The `∇C`- and `C`-terms of `R_{ab}`, raw. -/
noncomputable def NCraw (a b : ℕ) : ℝ := D.c (a + 1) b
    + ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (D.dsg (m + 1) * D.z (a + 1) (b - (m + 1))
        + D.sg (m + 1) * (D.z (a + 2) (b - (m + 1)) + D.c (a + 1) (b - (m + 1))))
    + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.dth l * D.z a (b - 1 - l)
        + D.th l * (D.z (a + 1) (b - 1 - l) + D.c a (b - 1 - l)))

noncomputable def Hn (a b : ℕ) : ℝ := Wt p r s (a + 2) b * D.NCraw a b

variable {p r s}

lemma xt_eq {a b : ℕ} (h : a + 2 * b ≤ N) : xt N p r s D.z a b = Wt p r s a b * D.z a b := by
  unfold xt; rw [if_pos h]

lemma xt_zero {a b : ℕ} (h : N < a + 2 * b) : xt N p r s D.z a b = 0 := by
  unfold xt; rw [if_neg (by omega)]

/-- The good term. -/
lemma good_le (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < s) {τ : ℝ} (hsτ : s ^ 2 = τ) {a b : ℕ}
    (hab : a + 2 * b ≤ N) :
    mu a / (p ^ 2 * τ) * xt N p r s D.z (a + 1) b ^ 2
      - 2 * (mu a / (p ^ 2 * τ)) * D.Ch p r s a b ^ 2 ≤ 2 * D.NZ p r s a b := by
  have hW := Wt_ratio_a1 (r := r) hp hs a b
  have hWa : Wt p r s a b ^ 2 = Wt p r s (a + 1) b ^ 2 * (mu a / (p ^ 2 * τ)) := by
    rw [hW, ← hsτ]; unfold mu; field_simp
  have hnz := D.hnz a b hab
  have hz := D.z0 (a + 1) b
  have hsq : D.z (a + 1) b ^ 2 ≤ 2 * D.nz a b ^ 2 + 2 * D.c a b ^ 2 := by
    have := pow_le_pow_left₀ hz hnz 2
    nlinarith [sq_nonneg (D.nz a b - D.c a b)]
  have hmu : 0 ≤ mu a / (p ^ 2 * τ) := by
    have := mu_nonneg a; rw [← hsτ]; positivity
  have hx : mu a / (p ^ 2 * τ) * xt N p r s D.z (a + 1) b ^ 2
      ≤ Wt p r s a b ^ 2 * D.z (a + 1) b ^ 2 := by
    rw [hWa]
    rcases le_or_gt (a + 1 + 2 * b) N with h | h
    · rw [D.xt_eq h]; nlinarith
    · rw [D.xt_zero h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hmu) (sq_nonneg _)
  have hC : D.Ch p r s a b = Wt p r s (a + 1) b * D.c a b := by
    unfold Ch; rw [if_pos ⟨by omega, by omega⟩]
  unfold NZ
  rw [hC]
  have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (Wt p r s a b))
  have e : 2 * (mu a / (p ^ 2 * τ)) * (Wt p r s (a + 1) b * D.c a b) ^ 2
      = 2 * (Wt p r s a b ^ 2 * D.c a b ^ 2) := by rw [hWa]; ring
  nlinarith

/-- The trade. -/
lemma trade_le (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < s) {τ : ℝ} (hsτ : s ^ 2 = τ) {a b : ℕ}
    (hab : a + 2 * b ≤ N) (hb : 1 ≤ b) :
    xt N p r s D.z a b ≤ t1 p r a b * xt N p r s D.z (a + 2) (b - 1)
      + t2 r τ b * D.Lc p r s a (b - 1) := by
  have htr := D.htrade a (b - 1) (by omega)
  rw [show b - 1 + 1 = b by omega] at htr
  have ht1 : 0 ≤ t1 p r a b := by
    unfold t1; have := mN_pos a; have := mN_pos (a + 2); have := mN_pos b; have := mN_pos (b - 1)
    positivity
  have ht2 : 0 ≤ t2 r τ b := by
    unfold t2; rw [← hsτ]; have := mN_pos b; have := mN_pos (b - 1); positivity
  rw [D.xt_eq hab, D.xt_eq (show a + 2 + 2 * (b - 1) ≤ N by omega)]
  unfold Lc
  rw [if_pos (show a + 2 * (b - 1) ≤ N by omega)]
  have hW := Wt_nonneg hp.le hr hs.le a b
  have e1 := Wt_ratio_t1 (s := s) (r := r) hp (a := a) hb
  have e2 := Wt_ratio_t2 (p := p) (r := r) (s := s) (a := a) hb hsτ
  have := mul_le_mul_of_nonneg_left htr hW
  calc Wt p r s a b * D.z a b ≤ Wt p r s a b * (D.z (a + 2) (b - 1) + D.Lp a (b - 1)) := this
    _ = Wt p r s a b * D.z (a + 2) (b - 1) + Wt p r s a b * D.Lp a (b - 1) := by ring
    _ = t1 p r a b * (Wt p r s (a + 2) (b - 1) * D.z (a + 2) (b - 1))
        + t2 r τ b * (Wt p r s a (b - 1) * D.Lp a (b - 1)) := by
        rw [← mul_assoc, ← e1, ← mul_assoc, ← e2]

/-- The remainder. -/
lemma R_le (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < s) {τ : ℝ} (hsτ : s ^ 2 = τ) {a b : ℕ}
    (hab : a + 2 * b ≤ N) :
    D.Rn p r s a b ≤ D.Lc p r s a b
      + √(mu a * mu (a + 1)) / (p ^ 2 * τ) * D.Hn p r s a b := by
  have hrr := D.hrr a b hab
  have hrr' : D.rr a b ≤ D.Lp a b + D.NCraw a b := by unfold NCraw; linarith
  have hW := Wt_nonneg hp.le hr hs.le a b
  have e := Wt_ratio_a2 (r := r) hp hs a b
  unfold Rn Lc Hn
  rw [if_pos hab, ← hsτ]
  calc Wt p r s a b * D.rr a b ≤ Wt p r s a b * (D.Lp a b + D.NCraw a b) :=
        mul_le_mul_of_nonneg_left hrr' hW
    _ = Wt p r s a b * D.Lp a b
        + √(mu a * mu (a + 1)) / (p ^ 2 * s ^ 2) * (Wt p r s (a + 2) b * D.NCraw a b) := by
        rw [mul_add]; congr 1; rw [e]; ring

/-- **The normalised `L`-bound**: `L̂ ≤ (ρ̂ ⊛ x + ζ̂' ⊛ x) + ρ̂ ⊛ (a x)`. -/
lemma Lc_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℕ) :
    D.Lc p r s a b ≤ (conv2 (rh N p r s D.rho) (xt N p r s D.z) a b
      + conv2 (ze N p r s D.zet) (xt N p r s D.z) a b)
      + conv2 (rh N p r s D.rho) (D.xp p r s) a b := by
  have hx0 := xt_nonneg hp hr hs D.z0 (N := N)
  have hrh0 := rh_nonneg hp hr hs D.rho0 (N := N) (p := p) (r := r) (s := s)
  have hze0 := ze_nonneg hp hr hs D.zet0 (N := N) (p := p) (r := r) (s := s)
  have hxp0 : ∀ a b, 0 ≤ D.xp p r s a b := fun a b => mul_nonneg (Nat.cast_nonneg _) (hx0 a b)
  have c1 := conv2_nonneg' hp hr hs hrh0 hx0 a b
  have c2' := conv2_nonneg' hp hr hs hze0 hx0 a b
  have c3 := conv2_nonneg' hp hr hs hrh0 hxp0 a b
  unfold Lc
  split_ifs with hab
  swap
  · linarith
  have hW := Wt_nonneg hp hr hs a b
  refine (mul_le_mul_of_nonneg_left (D.hLp a b hab) hW).trans ?_
  rw [mul_add]
  -- the first sum is `ρ̂ ⊛ x`
  have e1 : Wt p r s a b * ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), (a.choose i : ℝ)
      * (b.choose j : ℝ) * (D.rho i j * D.z (a - i) (b - j))
      = conv2 (rh N p r s D.rho) (xt N p r s D.z) a b := by
    unfold conv2
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' : j ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [rh_eq (show i + 2 * j ≤ N by omega), D.xt_eq (show a - i + 2 * (b - j) ≤ N by omega)]
    linear_combination (D.rho i j * D.z (a - i) (b - j)) * Wt_LS p r s hi' hj'
  -- the second sum
  have e2 : Wt p r s a b * ∑ i ∈ range a, ∑ j ∈ range (b + 1), (a.choose (i + 1) : ℝ)
      * (b.choose j : ℝ) * (D.rho i j * D.z (a - i) (b - j) + D.zet i j * D.z (a - 1 - i) (b - j))
      ≤ conv2 (rh N p r s D.rho) (D.xp p r s) a b
        + conv2 (ze N p r s D.zet) (xt N p r s D.z) a b := by
    rw [mul_sum]
    have hsplit : ∀ i ∈ range a, Wt p r s a b * ∑ j ∈ range (b + 1), (a.choose (i + 1) : ℝ)
        * (b.choose j : ℝ) * (D.rho i j * D.z (a - i) (b - j) + D.zet i j * D.z (a - 1 - i) (b - j))
        ≤ ∑ j ∈ range (b + 1), kern a i * kern b j * rh N p r s D.rho i j * D.xp p r s (a - i) (b - j)
          + ∑ j ∈ range (b + 1), kern a (i + 1) * kern b j * ze N p r s D.zet (i + 1) j
            * xt N p r s D.z (a - (i + 1)) (b - j) := by
      intro i hi
      have hia : i < a := mem_range.1 hi
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hj' : j ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hj)
      -- `C(a, i+1) ≤ (a - i) C(a, i)`
      have hc : (a.choose (i + 1) : ℝ) ≤ ((a - i : ℕ) : ℝ) * (a.choose i : ℝ) := by
        have h := Nat.choose_succ_right_eq a i
        have : ((a.choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((a.choose i * (a - i) : ℕ) : ℝ) := by
          rw [h]
        push_cast at this
        have hci : (0 : ℝ) ≤ (a.choose (i + 1) : ℝ) := Nat.cast_nonneg _
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rw [Nat.cast_sub hia.le] at this ⊢
        have h1 : (a.choose (i + 1) : ℝ) * 1 ≤ (a.choose (i + 1) : ℝ) * ((i : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hci
        linarith
      have hL1 := Wt_LS p r s hia.le hj'
      have hL2 := Wt_LS p r s (show i + 1 ≤ a by omega) hj'
      have hcj : (0 : ℝ) ≤ (b.choose j : ℝ) := Nat.cast_nonneg _
      have hρz : 0 ≤ D.rho i j * D.z (a - i) (b - j) := mul_nonneg (D.rho0 _ _) (D.z0 _ _)
      rw [rh_eq (show i + 2 * j ≤ N by omega)]
      unfold xp
      rw [D.xt_eq (show a - i + 2 * (b - j) ≤ N by omega),
        D.xt_eq (show a - (i + 1) + 2 * (b - j) ≤ N by omega)]
      unfold ze
      rw [if_pos ⟨by omega, by omega⟩, show i + 1 - 1 = i by omega,
        show a - (i + 1) = a - 1 - i by omega]
      rw [show a - (i + 1) = a - 1 - i by omega] at hL2
      have hrho : Wt p r s a b * ((a.choose (i + 1) : ℝ) * (b.choose j : ℝ)
          * (D.rho i j * D.z (a - i) (b - j)))
          ≤ kern a i * kern b j * (Wt p r s i j * D.rho i j)
            * ((a - i : ℕ) * (Wt p r s (a - i) (b - j) * D.z (a - i) (b - j))) := by
        have := mul_le_mul_of_nonneg_right hc (mul_nonneg hcj hρz)
        have := mul_le_mul_of_nonneg_left this hW
        calc _ ≤ Wt p r s a b * (((a - i : ℕ) : ℝ) * (a.choose i : ℝ)
              * ((b.choose j : ℝ) * (D.rho i j * D.z (a - i) (b - j)))) := by nlinarith
          _ = _ := by linear_combination ((a - i : ℕ) * (D.rho i j * D.z (a - i) (b - j))) * hL1
      have hzet : Wt p r s a b * ((a.choose (i + 1) : ℝ) * (b.choose j : ℝ)
          * (D.zet i j * D.z (a - 1 - i) (b - j)))
          = kern a (i + 1) * kern b j * (Wt p r s (i + 1) j * D.zet i j)
            * (Wt p r s (a - 1 - i) (b - j) * D.z (a - 1 - i) (b - j)) := by
        linear_combination (D.zet i j * D.z (a - 1 - i) (b - j)) * hL2
      rw [mul_add, mul_add]
      linarith
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib]
    unfold conv2
    refine add_le_add ?_ ?_
    · refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
        sum_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg (kern_nonneg _ _)
          (kern_nonneg _ _)) (hrh0 _ _)) (hxp0 _ _)
    · rw [sum_range_succ' (fun i => ∑ j ∈ range (b + 1), kern a i * kern b j
        * ze N p r s D.zet i j * xt N p r s D.z (a - i) (b - j))]
      have h0 : 0 ≤ ∑ j ∈ range (b + 1), kern a 0 * kern b j * ze N p r s D.zet 0 j
          * xt N p r s D.z (a - 0) (b - j) :=
        sum_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg (kern_nonneg _ _)
          (kern_nonneg _ _)) (hze0 _ _)) (hx0 _ _)
      linarith
  linarith

end RawData

end Bern
end Untwisting
