import Mathlib
import UntwistingLean.BernAbs1

/-!
# `ℓ²` bounds for the normalised `ς`, `θ`, `∂_sς`, `∂_sθ` (stage (c), part 4)

`notes/thm-AN-bernstein.md` §7.4 (the table), from the recursions of stage (b):
* `sgh_succ_le`: `ς̂_{m+1} ≤ 4 r s² (ρ̂_0 ⊛ ς̂)_m`; `rec_l2`: a recursion `v_{m+1} ≤ A (w ⊛ v)_m`
  bounds `∑ v_{m+1}²` by absorption.
* `thh_le`: `θ̂ ≤ ς̂ ⊛ ζ̂'_1`; `dsgh_succ_le`; `dthh_le`.

Here `ς̂_m = W_{0m} |ς_m|`, `θ̂_l = W_{1l} |θ_l|`, `(∂_sς)^_m = W_{1m} |∂_s ς_m|`,
`(∂_sθ)^_l = W_{2l} |∂_s θ_l|`, each truncated where its inputs have order `≤ N`.
-/

open Finset Real

namespace Untwisting
namespace Bern

lemma conv1_nonneg {u v : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) (n : ℕ) :
    0 ≤ conv1 u v n :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (kern_nonneg _ _) (hu _)) (hv _)

lemma conv1_mono {u u' v v' : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m)
    (huu : ∀ m, u m ≤ u' m) (hvv : ∀ m, v m ≤ v' m) (n : ℕ) : conv1 u v n ≤ conv1 u' v' n :=
  sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (huu i) (kern_nonneg _ _)) (hvv _)
    (hv _) (mul_nonneg (kern_nonneg _ _) ((hu i).trans (huu i)))

/-- **Absorption for a recursion**: if `v_{m+1} ≤ A (w ⊛ v)_m + g_m` for all `m`, then
`∑_{m<K} v_{m+1}² ≤ 2 A² c₁² ‖w‖² (v₀² + ∑_{m<K} v_{m+1}²) + 2 ∑ g²`. -/
lemma rec_l2 {v w g : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hv : ∀ m, 0 ≤ v m) (hw : ∀ m, 0 ≤ w m)
    (hg : ∀ m, 0 ≤ g m) (hrec : ∀ m, v (m + 1) ≤ A * conv1 w v m + g m) (K : ℕ) :
    ∑ m ∈ range K, v (m + 1) ^ 2
      ≤ 2 * A ^ 2 * c1 ^ 2 * nsq1 K w * (v 0 ^ 2 + ∑ m ∈ range K, v (m + 1) ^ 2)
        + 2 * nsq1 K g := by
  have h1 : ∀ m ∈ range K, v (m + 1) ^ 2 ≤ 2 * (A ^ 2 * conv1 w v m ^ 2) + 2 * g m ^ 2 := by
    intro m _
    have h0 := hv (m + 1)
    have hc := conv1_nonneg hw hv m
    have := hrec m
    have hsq : v (m + 1) ^ 2 ≤ (A * conv1 w v m + g m) ^ 2 := pow_le_pow_left₀ h0 this 2
    nlinarith [sq_nonneg (A * conv1 w v m - g m)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hconv := conv1_l2 w v K
  have hsplit : ∑ m ∈ range K, v m ^ 2 ≤ v 0 ^ 2 + ∑ m ∈ range K, v (m + 1) ^ 2 := by
    rcases K with _ | K
    · simp; positivity
    · rw [sum_range_succ', sum_range_succ (fun m => v (m + 1) ^ 2)]
      linarith [sq_nonneg (v (K + 1))]
  have hw0 : 0 ≤ nsq1 K w := nsq1_nonneg K w
  unfold nsq1 at hw0 ⊢
  have : ∑ m ∈ range K, conv1 w v m ^ 2
      ≤ c1 ^ 2 * (∑ i ∈ range K, w i ^ 2) * (v 0 ^ 2 + ∑ m ∈ range K, v (m + 1) ^ 2) := by
    rw [mul_assoc]
    exact hconv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hw0)
      (sq_nonneg _))
  nlinarith [sq_nonneg A]

/-- Solving the absorption: if `S ≤ B (v₀² + S) + G` with `B ≤ 1/2`, then `S ≤ 2 B v₀² + 2 G`. -/
lemma absorb {S B v0 G : ℝ} (hB : B ≤ 1 / 2) (hB0 : 0 ≤ B) (hS : 0 ≤ S)
    (h : S ≤ B * (v0 + S) + G) : S ≤ 2 * B * v0 + 2 * G := by
  nlinarith

section scal
variable {N : ℕ} {p r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s)
variable {z rho zet : ℕ → ℕ → ℝ} {sg th dsg dth : ℕ → ℝ}
include hp hr hs

/-- `ς̂_m` (truncated at `2m ≤ N`). -/
noncomputable def sgh (N : ℕ) (p r s : ℝ) (sg : ℕ → ℝ) (m : ℕ) : ℝ :=
  if 2 * m ≤ N then Wt p r s 0 m * sg m else 0

/-- `θ̂_l` (truncated at `1 + 2l ≤ N`). -/
noncomputable def thh (N : ℕ) (p r s : ℝ) (th : ℕ → ℝ) (l : ℕ) : ℝ :=
  if 1 + 2 * l ≤ N then Wt p r s 1 l * th l else 0

/-- `(∂_sς)^_m` (truncated at `2m ≤ N`). -/
noncomputable def dsgh (N : ℕ) (p r s : ℝ) (dsg : ℕ → ℝ) (m : ℕ) : ℝ :=
  if 2 * m ≤ N then Wt p r s 1 m * dsg m else 0

/-- `(∂_sθ)^_l` (truncated at `2 + 2l ≤ N`). -/
noncomputable def dthh (N : ℕ) (p r s : ℝ) (dth : ℕ → ℝ) (l : ℕ) : ℝ :=
  if 2 + 2 * l ≤ N then Wt p r s 2 l * dth l else 0

omit hp hr hs in
lemma Wt00 : Wt p r s 0 0 = 1 := by unfold Wt; simp [mN]

lemma sgh_zero (hsg0 : sg 0 = 1) : sgh N p r s sg 0 = 1 := by
  unfold sgh; rw [if_pos (by omega), hsg0, Wt00, mul_one]

lemma sgh_nonneg (hsg : ∀ m, 0 ≤ sg m) (m : ℕ) : 0 ≤ sgh N p r s sg m := by
  unfold sgh; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hsg m)
  · exact le_rfl

lemma rh_nonneg (hρ0 : ∀ i j, 0 ≤ rho i j) (i j : ℕ) : 0 ≤ rh N p r s rho i j := by
  unfold rh; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hρ0 i j)
  · exact le_rfl

/-- `ς̂_{m+1} ≤ 4 r s² (ρ̂_0 ⊛ ς̂)_m`. -/
lemma sgh_succ_le (hρ0 : ∀ i j, 0 ≤ rho i j) (hsg0 : ∀ m, 0 ≤ sg m)
    (hsg : ∀ m, 2 * (m + 1) ≤ N → sg (m + 1)
      ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (rho 0 j * sg (m - j))) (m : ℕ) :
    sgh N p r s sg (m + 1)
      ≤ 4 * (r * s ^ 2) * conv1 (fun j => rh N p r s rho 0 j) (sgh N p r s sg) m := by
  have hc0 : 0 ≤ conv1 (fun j => rh N p r s rho 0 j) (sgh N p r s sg) m :=
    conv1_nonneg (fun j => rh_nonneg hp hr hs hρ0 0 j) (sgh_nonneg hp hr hs hsg0) m
  unfold sgh
  split_ifs with hm
  · rw [Wt_succ_t]
    have hW := Wt_nonneg hp hr hs 0 m
    have hq : mN m / mN (m + 1) ≤ 4 := by
      rw [div_le_iff₀ (mN_pos _)]; exact mN_succ_ratio m
    have hq0 : 0 ≤ mN m / mN (m + 1) := div_nonneg (mN_pos _).le (mN_pos _).le
    have hrs : 0 ≤ r * s ^ 2 := by positivity
    have key : Wt p r s 0 m * sg (m + 1)
        ≤ conv1 (fun j => rh N p r s rho 0 j) (sgh N p r s sg) m := by
      refine (mul_le_mul_of_nonneg_left (hsg m hm) hW).trans (le_of_eq ?_)
      unfold conv1
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h := Wt_LS_F p r s 0 0 hjm
      simp only [Nat.add_zero, Ff_zero_left] at h
      unfold rh sgh
      simp only [if_pos (show 0 + 2 * j ≤ N by omega), if_pos (show 2 * (m - j) ≤ N by omega)]
      linear_combination (rho 0 j * sg (m - j)) * h
    calc Wt p r s 0 m * (r * s ^ 2) * (mN m / mN (m + 1)) * sg (m + 1)
        = (mN m / mN (m + 1)) * (r * s ^ 2) * (Wt p r s 0 m * sg (m + 1)) := by ring
      _ ≤ 4 * (r * s ^ 2) * conv1 (fun j => rh N p r s rho 0 j) (sgh N p r s sg) m := by
          have := mul_le_mul_of_nonneg_left key (mul_nonneg hq0 hrs)
          nlinarith [mul_le_mul_of_nonneg_right hq (mul_nonneg hrs hc0)]
  · exact mul_nonneg (by positivity) hc0

lemma ze_nonneg (hζ0 : ∀ i j, 0 ≤ zet i j) (i j : ℕ) : 0 ≤ ze N p r s zet i j := by
  unfold ze; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hζ0 _ j)
  · exact le_rfl

lemma thh_nonneg (hth : ∀ l, 0 ≤ th l) (l : ℕ) : 0 ≤ thh N p r s th l := by
  unfold thh; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hth l)
  · exact le_rfl

lemma dsgh_nonneg (hd : ∀ m, 0 ≤ dsg m) (m : ℕ) : 0 ≤ dsgh N p r s dsg m := by
  unfold dsgh; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hd m)
  · exact le_rfl

lemma dthh_nonneg (hd : ∀ l, 0 ≤ dth l) (l : ℕ) : 0 ≤ dthh N p r s dth l := by
  unfold dthh; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (hd l)
  · exact le_rfl

omit hp hr hs in
lemma sgh_eq {m : ℕ} (h : 2 * m ≤ N) : sgh N p r s sg m = Wt p r s 0 m * sg m := by
  unfold sgh; rw [if_pos h]

omit hp hr hs in
lemma rh_eq {i j : ℕ} (h : i + 2 * j ≤ N) : rh N p r s rho i j = Wt p r s i j * rho i j := by
  unfold rh; rw [if_pos h]

omit hp hr hs in
lemma dsgh_eq {m : ℕ} (h : 2 * m ≤ N) : dsgh N p r s dsg m = Wt p r s 1 m * dsg m := by
  unfold dsgh; rw [if_pos h]

/-- `θ̂ ≤ ς̂ ⊛ ζ̂'_1`. -/
lemma thh_le (hζ0 : ∀ i j, 0 ≤ zet i j) (hsg0 : ∀ m, 0 ≤ sg m) (hth0 : ∀ l, 0 ≤ th l)
    (hth : ∀ l, 1 + 2 * l ≤ N → th l
      ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (sg j * zet 0 (l - j))) (l : ℕ) :
    thh N p r s th l ≤ conv1 (sgh N p r s sg) (fun n => ze N p r s zet 1 n) l := by
  have hc0 := conv1_nonneg (sgh_nonneg hp hr hs hsg0 (N := N))
    (fun n => ze_nonneg hp hr hs hζ0 (N := N) 1 n) l
  unfold thh
  split_ifs with hl
  · have hW := Wt_nonneg hp hr hs 1 l
    refine (mul_le_mul_of_nonneg_left (hth l hl) hW).trans (le_of_eq ?_)
    unfold conv1
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h := Wt_LS_F p r s 0 1 hjl
    simp only [Nat.zero_add, Ff_zero_left, one_mul] at h
    unfold sgh ze
    simp only [if_pos (show 2 * j ≤ N by omega), if_pos (show 1 ≤ 1 ∧ 1 + 2 * (l - j) ≤ N by omega),
      Nat.sub_self]
    linear_combination (sg j * zet 0 (l - j)) * h
  · exact hc0

/-- `(∂_sς)^_{m+1} ≤ 4 r s² ((ς̂ ⊛ ρ̂_1) ⊛ ς̂ + ρ̂_0 ⊛ (∂_sς)^)_m`. -/
lemma dsgh_succ_le (hρ0 : ∀ i j, 0 ≤ rho i j) (hsg0 : ∀ m, 0 ≤ sg m) (hd0 : ∀ m, 0 ≤ dsg m)
    (hd : ∀ m, 2 * (m + 1) ≤ N → dsg (m + 1) ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ)
      * ((∑ q ∈ range (j + 1), (j.choose q : ℝ) * (sg q * rho 1 (j - q))) * sg (m - j)
        + rho 0 j * dsg (m - j))) (m : ℕ) :
    dsgh N p r s dsg (m + 1)
      ≤ 4 * (r * s ^ 2) * (conv1 (conv1 (sgh N p r s sg) (fun n => rh N p r s rho 1 n))
          (sgh N p r s sg) m
        + conv1 (fun j => rh N p r s rho 0 j) (dsgh N p r s dsg) m) := by
  have hsgh := sgh_nonneg hp hr hs hsg0 (N := N)
  have hrh := rh_nonneg hp hr hs hρ0 (N := N)
  have hc1 := conv1_nonneg hsgh (fun n => hrh 1 n)
  have hc0 : 0 ≤ conv1 (conv1 (sgh N p r s sg) (fun n => rh N p r s rho 1 n)) (sgh N p r s sg) m
      + conv1 (fun j => rh N p r s rho 0 j) (dsgh N p r s dsg) m :=
    add_nonneg (conv1_nonneg hc1 hsgh m) (conv1_nonneg (fun j => hrh 0 j)
      (dsgh_nonneg hp hr hs hd0) m)
  unfold dsgh
  split_ifs with hm
  · rw [Wt_succ_t]
    have hW := Wt_nonneg hp hr hs 1 m
    have hq : mN m / mN (m + 1) ≤ 4 := by
      rw [div_le_iff₀ (mN_pos _)]; exact mN_succ_ratio m
    have hq0 : 0 ≤ mN m / mN (m + 1) := div_nonneg (mN_pos _).le (mN_pos _).le
    have hrs : 0 ≤ r * s ^ 2 := by positivity
    have key : Wt p r s 1 m * dsg (m + 1)
        ≤ conv1 (conv1 (sgh N p r s sg) (fun n => rh N p r s rho 1 n)) (sgh N p r s sg) m
          + conv1 (fun j => rh N p r s rho 0 j) (dsgh N p r s dsg) m := by
      refine (mul_le_mul_of_nonneg_left (hd m hm) hW).trans (le_of_eq ?_)
      unfold conv1
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h1 := Wt_LS_F p r s 1 0 hjm
      have h2 := Wt_LS_F p r s 0 1 hjm
      simp only [Nat.add_zero, Nat.zero_add, Ff_zero_left, Ff_zero_right, one_mul] at h1 h2
      have hinner : Wt p r s 1 j * ∑ q ∈ range (j + 1), (j.choose q : ℝ) * (sg q * rho 1 (j - q))
          = ∑ q ∈ range (j + 1), kern j q * sgh N p r s sg q * rh N p r s rho 1 (j - q) := by
        rw [mul_sum]
        refine sum_congr rfl fun q hq => ?_
        have hqj : q ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hq)
        have h3 := Wt_LS_F p r s 0 1 hqj
        simp only [Nat.zero_add, Ff_zero_left, one_mul] at h3
        rw [sgh_eq (show 2 * q ≤ N by omega), rh_eq (show 1 + 2 * (j - q) ≤ N by omega)]
        linear_combination (sg q * rho 1 (j - q)) * h3
      beta_reduce
      rw [sgh_eq (show 2 * (m - j) ≤ N by omega), rh_eq (show 0 + 2 * j ≤ N by omega),
        dsgh_eq (show 2 * (m - j) ≤ N by omega), ← hinner]
      linear_combination ((∑ q ∈ range (j + 1), (j.choose q : ℝ) * (sg q * rho 1 (j - q)))
        * sg (m - j)) * h1 + (rho 0 j * dsg (m - j)) * h2
    set X := conv1 (conv1 (sgh N p r s sg) (fun n => rh N p r s rho 1 n)) (sgh N p r s sg) m
      + conv1 (fun j => rh N p r s rho 0 j) (dsgh N p r s dsg) m
    calc Wt p r s 1 m * (r * s ^ 2) * (mN m / mN (m + 1)) * dsg (m + 1)
        = (mN m / mN (m + 1)) * (r * s ^ 2) * (Wt p r s 1 m * dsg (m + 1)) := by ring
      _ ≤ (mN m / mN (m + 1)) * (r * s ^ 2) * X :=
          mul_le_mul_of_nonneg_left key (mul_nonneg hq0 hrs)
      _ ≤ 4 * (r * s ^ 2) * X := by
          have := mul_le_mul_of_nonneg_right hq (mul_nonneg hrs hc0)
          linarith
  · exact mul_nonneg (by positivity) hc0

/-- `(∂_sθ)^ ≤ 4 (∂_sς)^ ⊛ ζ̂'_1 + ς̂ ⊛ (ς̂ ⊛ ζ̂'_2)`. -/
lemma dthh_le (hζ0 : ∀ i j, 0 ≤ zet i j) (hsg0 : ∀ m, 0 ≤ sg m) (hd0 : ∀ m, 0 ≤ dsg m)
    (hdt0 : ∀ l, 0 ≤ dth l)
    (hdt : ∀ l, 2 + 2 * l ≤ N → dth l ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ)
      * (dsg j * zet 0 (l - j) + sg j * ∑ q ∈ range (l - j + 1), ((l - j).choose q : ℝ)
          * (sg q * zet 1 (l - j - q)))) (l : ℕ) :
    dthh N p r s dth l
      ≤ 4 * conv1 (dsgh N p r s dsg) (fun n => ze N p r s zet 1 n) l
        + conv1 (sgh N p r s sg) (conv1 (sgh N p r s sg) (fun n => ze N p r s zet 2 n)) l := by
  have hsgh := sgh_nonneg hp hr hs hsg0 (N := N)
  have hze := ze_nonneg hp hr hs hζ0 (N := N)
  have hds := dsgh_nonneg hp hr hs hd0 (N := N)
  have hc0 : 0 ≤ 4 * conv1 (dsgh N p r s dsg) (fun n => ze N p r s zet 1 n) l
      + conv1 (sgh N p r s sg) (conv1 (sgh N p r s sg) (fun n => ze N p r s zet 2 n)) l :=
    add_nonneg (mul_nonneg (by norm_num) (conv1_nonneg hds (fun n => hze 1 n) l))
      (conv1_nonneg hsgh (conv1_nonneg hsgh fun n => hze 2 n) l)
  unfold dthh
  split_ifs with hl
  · have hW := Wt_nonneg hp hr hs 2 l
    refine (mul_le_mul_of_nonneg_left (hdt l hl) hW).trans ?_
    unfold conv1
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 := Wt_LS_F p r s 1 1 hjl
    have h2 := Wt_LS_F p r s 0 2 hjl
    simp only [Nat.zero_add, Ff_zero_left, one_mul] at h2
    have hF := Ff_le_four 1 1
    have hF0 := Ff_nonneg 1 1
    have hinner : Wt p r s 2 (l - j) * ∑ q ∈ range (l - j + 1), ((l - j).choose q : ℝ)
          * (sg q * zet 1 (l - j - q))
        = ∑ q ∈ range (l - j + 1), kern (l - j) q * sgh N p r s sg q
          * ze N p r s zet 2 (l - j - q) := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hq' : q ≤ l - j := Nat.lt_succ_iff.1 (mem_range.1 hq)
      have h3 := Wt_LS_F p r s 0 2 hq'
      simp only [Nat.zero_add, Ff_zero_left, one_mul] at h3
      unfold sgh ze
      simp only [if_pos (show 2 * q ≤ N by omega),
        if_pos (show 1 ≤ 2 ∧ 2 + 2 * (l - j - q) ≤ N by omega), show 2 - 1 = 1 from rfl]
      linear_combination (sg q * zet 1 (l - j - q)) * h3
    have e1 : Wt p r s 2 l * ((l.choose j : ℝ) * (dsg j * zet 0 (l - j)))
        = Ff 1 1 * (kern l j * dsgh N p r s dsg j * ze N p r s zet 1 (l - j)) := by
      unfold dsgh ze
      simp only [if_pos (show 2 * j ≤ N by omega),
        if_pos (show 1 ≤ 1 ∧ 1 + 2 * (l - j) ≤ N by omega), Nat.sub_self]
      have : (1 : ℕ) + 1 = 2 := rfl
      rw [this] at h1
      linear_combination (dsg j * zet 0 (l - j)) * h1
    have e2 : Wt p r s 2 l * ((l.choose j : ℝ) * (sg j * ∑ q ∈ range (l - j + 1),
        ((l - j).choose q : ℝ) * (sg q * zet 1 (l - j - q))))
        = kern l j * sgh N p r s sg j * (∑ q ∈ range (l - j + 1), kern (l - j) q
          * sgh N p r s sg q * ze N p r s zet 2 (l - j - q)) := by
      rw [← hinner]
      unfold sgh
      simp only [if_pos (show 2 * j ≤ N by omega)]
      linear_combination (sg j * ∑ q ∈ range (l - j + 1), ((l - j).choose q : ℝ)
        * (sg q * zet 1 (l - j - q))) * h2
    rw [mul_add, mul_add, e1, e2]
    have hk := kern_nonneg l j
    have hX : 0 ≤ kern l j * dsgh N p r s dsg j * ze N p r s zet 1 (l - j) :=
      mul_nonneg (mul_nonneg hk (hds j)) (hze 1 _)
    nlinarith
  · exact hc0

end scal

end Bern
end Untwisting
