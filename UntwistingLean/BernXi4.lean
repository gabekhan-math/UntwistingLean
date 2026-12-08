import Mathlib
import UntwistingLean.BernXi3

/-!
# Stage (d), part 10: Lemmas 4.2 and 4.3 (the joint induction on the spatial order)

On a time interval `I = [t'-h, t'+h]` inside the open window, assume Theorem 7.1 in the form
`|Z_{jb}| ≤ K₀ m_j m_b P^j Q^b` (all `x`, `t ∈ I`), and the smallness
`h K₀² c₁³ ≤ 1/2`, `4 K₀² c₁⁴ ≤ Q`. With `R = 2c₁² P`:
* `|V_{a,j,b}| ≤ K₀ P^j m_{a+j} m_b R^a Q^b` (Lemma 4.2; `Y_{ab} = V_{a,0,b}`);
* `|∂_t^l 𝔇^i N| ≤ 2 m_i m_l R^i Q^l` (Lemma 4.3);
* `|∂_t^l 𝔇^i ρ| ≤ c₁² K₀² m_i m_l R^i Q^l`.
The circularity of the note is resolved by inducting on the spatial order, as there.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset
open Untwisting.Bern

namespace Untwisting
namespace Curve
namespace CurveFlow

/-- The hypotheses of the `ξ`-induction. -/
structure XiHyp (C : CurveFlow E3) (t' h K0 P Q : ℝ) : Prop where
  hh : 0 ≤ h
  hK0 : 0 ≤ K0
  hP : 0 ≤ P
  hQ : 0 < Q
  hW : Icc (t' - h) (t' + h) ⊆ Ioo C.a C.b
  hZ : ∀ j b x, ∀ t ∈ Icc (t' - h) (t' + h),
    ‖C.Zf j b (x, t)‖ ≤ K0 * (mN j * mN b) * (P ^ j * Q ^ b)
  s1 : h * K0 ^ 2 * c1 ^ 3 ≤ 1 / 2
  s2 : 4 * K0 ^ 2 * c1 ^ 4 ≤ Q

variable {C : CurveFlow E3} {t' h K0 P Q : ℝ} (H : XiHyp C t' h K0 P Q)
include H

local notation "I" => Icc (t' - h) (t' + h)
local notation "R" => 2 * c1 ^ 2 * P

lemma XiHyp.win {x t : ℝ} (ht : t ∈ I) : (x, t) ∈ C.Win := ⟨mem_univ _, H.hW ht⟩
lemma XiHyp.mem : t' ∈ I := ⟨by linarith [H.hh], by linarith [H.hh]⟩
lemma XiHyp.hR : 0 ≤ R := by have := c1_pos; have := H.hP; positivity

/-- **Leibniz bound for `ρ`.** -/
lemma XiHyp.rho_bound {i : ℕ}
    (hV : ∀ a ≤ i, ∀ b x, ∀ t ∈ I,
      ‖Vt C.γ t' a 0 b (x, t)‖ ≤ K0 * P ^ 0 * (mN (a + 0) * mN b) * (R ^ a * Q ^ b))
    (l : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |rhoξ C.γ t' i l (x, t)| ≤ c1 ^ 2 * (K0 * (K0 * 1)) * (mN i * mN l) * (R ^ i * Q ^ l) := by
  refine (rho_le t' C.hsm C.himm i l (x, t)).trans ?_
  refine sum2_le (n := i) le_rfl H.hR H.hQ.le H.hK0 (by simpa using H.hK0)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun i₁ hi₁ l₁ _ => ?_)
    (fun i₁ hi₁ l₁ _ => ?_)
  · have := hV i₁ hi₁ l₁ x t ht; simpa using this
  · have := hV (i - i₁) (by omega) (l - l₁) x t ht
    simpa using this

/-- **The spatial derivatives of `u = log N`** (mean value in time from `t'`). -/
lemma XiHyp.u_bound {i : ℕ}
    (hρ : ∀ x, ∀ t ∈ I, |rhoξ C.γ t' i 0 (x, t)| ≤ c1 ^ 2 * (K0 * (K0 * 1)) * (mN i * mN 0) * (R ^ i * Q ^ 0))
    (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |(Dξ C.γ t')^[i] (uN C.γ t') (x, t)| ≤ h * (c1 ^ 2 * (K0 * K0) * mN i * R ^ i) := by
  have hsm := C.hsm; have him := C.himm
  have hu := sm_iter_Dξ t' hsm him (sm_uN t' hsm him) i
  set f := fun s => (Dξ C.γ t')^[i] (uN C.γ t') (x, s)
  have hd : ∀ s ∈ I, HasDerivWithinAt f (Pt ((Dξ C.γ t')^[i] (uN C.γ t')) (x, s)) I s :=
    fun s _ => (hasDerivAt_t hu x s).hasDerivWithinAt
  have hb : ∀ s ∈ I, ‖Pt ((Dξ C.γ t')^[i] (uN C.γ t')) (x, s)‖ ≤ c1 ^ 2 * (K0 * K0) * mN i * R ^ i := by
    intro s hs
    rw [C.u_Pt t' i (H.win hs), Real.norm_eq_abs, abs_mul, abs_neg, abs_one, one_mul]
    have := hρ x s hs
    simp only [rhoξ, Function.iterate_zero, id, pow_zero, mul_one] at this
    have hm0 : mN 0 = 1 := by simp [mN]
    rw [hm0, mul_one] at this
    exact this
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb H.mem ht
  have h0 : f t' = 0 := u_init t' hsm him i x
  rw [h0, sub_zero, Real.norm_eq_abs] at hmvt
  have hth : ‖t - t'‖ ≤ h := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hc : 0 ≤ c1 ^ 2 * (K0 * K0) * mN i * R ^ i := by
    have := (mN_pos i).le; have := H.hR; have := H.hK0; positivity
  calc |f t| ≤ c1 ^ 2 * (K0 * K0) * mN i * R ^ i * ‖t - t'‖ := hmvt
    _ ≤ c1 ^ 2 * (K0 * K0) * mN i * R ^ i * h := mul_le_mul_of_nonneg_left hth hc
    _ = _ := by ring

lemma XiHyp.small_u : h * (c1 ^ 2 * (K0 * K0)) ≤ 1 / 2 := by
  have h1 := H.s1
  have hc := four_le_c1
  have : h * (c1 ^ 2 * (K0 * K0)) ≤ h * K0 ^ 2 * c1 ^ 3 := by
    have hh := H.hh
    have : c1 ^ 2 * (K0 * K0) ≤ K0 ^ 2 * c1 ^ 3 := by
      have : c1 ^ 2 ≤ c1 ^ 3 := by nlinarith [sq_nonneg c1]
      nlinarith [sq_nonneg K0]
    nlinarith
  linarith

/-- `|N| ≤ 2`. -/
lemma XiHyp.N00_bound
    (hu : ∀ x, ∀ t ∈ I, |(Dξ C.γ t')^[0] (uN C.γ t') (x, t)| ≤ h * (c1 ^ 2 * (K0 * K0) * mN 0 * R ^ 0))
    (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |Nt C.γ t' 0 0 (x, t)| ≤ 2 * (mN 0 * mN 0) * (R ^ 0 * Q ^ 0) := by
  have hm0 : mN 0 = 1 := by simp [mN]
  have hpos := Nf_pos t' C.hsm C.himm (x, t)
  have h1 := hu x t ht
  simp only [Function.iterate_zero, id, hm0, pow_zero, mul_one] at h1 ⊢
  unfold Nt
  simp only [Function.iterate_zero, id]
  rw [abs_of_pos hpos, ← Real.exp_log hpos]
  have hs := H.small_u
  have hle : Real.log (Nf C.γ t' (x, t)) ≤ 1 / 2 := (le_abs_self _).trans (h1.trans hs)
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  exact (Real.exp_le_exp.2 hle).trans he

/-- The spatial step of Lemma 4.3. -/
lemma XiHyp.Nx_bound {i : ℕ}
    (hu : ∀ k ≤ i + 1, ∀ x, ∀ t ∈ I,
      |(Dξ C.γ t')^[k] (uN C.γ t') (x, t)| ≤ h * (c1 ^ 2 * (K0 * K0) * mN k * R ^ k))
    (hN : ∀ k ≤ i, ∀ x, ∀ t ∈ I, |Nt C.γ t' k 0 (x, t)| ≤ 2 * (mN k * mN 0) * (R ^ k * Q ^ 0))
    (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |Nt C.γ t' (i + 1) 0 (x, t)| ≤ 2 * (mN (i + 1) * mN 0) * (R ^ (i + 1) * Q ^ 0) := by
  have hm0 : mN 0 = 1 := by simp [mN]
  refine (Nx_succ_le t' C.hsm C.himm i (x, t)).trans ?_
  have hR := H.hR
  set A := h * (c1 ^ 2 * (K0 * K0))
  have hA : 0 ≤ A := by have := H.hh; have := H.hK0; positivity
  have hterm : ∀ i₁ ∈ range (i + 1), (i.choose i₁ : ℝ)
      * (|(Dξ C.γ t')^[i₁ + 1] (uN C.γ t') (x, t)| * |Nt C.γ t' (i - i₁) 0 (x, t)|)
      ≤ (2 * A * R ^ (i + 1)) * ((i.choose i₁ : ℝ) * (mN (i₁ + 1) * mN (i - i₁))) := by
    intro i₁ hi₁
    have hi : i₁ ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hi₁)
    have h1 := hu (i₁ + 1) (by omega) x t ht
    have h2 := hN (i - i₁) (by omega) x t ht
    simp only [hm0, pow_zero, mul_one] at h2
    have hRR : R ^ (i₁ + 1) * R ^ (i - i₁) = R ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    have hc : (0 : ℝ) ≤ i.choose i₁ := Nat.cast_nonneg _
    calc (i.choose i₁ : ℝ) * (|(Dξ C.γ t')^[i₁ + 1] (uN C.γ t') (x, t)| * |Nt C.γ t' (i - i₁) 0 (x, t)|)
        ≤ (i.choose i₁ : ℝ) * ((h * (c1 ^ 2 * (K0 * K0) * mN (i₁ + 1) * R ^ (i₁ + 1)))
          * (2 * mN (i - i₁) * R ^ (i - i₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)) hc
      _ = _ := by rw [← hRR]; simp only [A]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hs := sum_choose_m_succ_le i
  have hA2 : A * c1 ≤ 1 := by
    have := H.s1; have hc := c1_pos
    simp only [A]
    nlinarith [sq_nonneg K0]
  simp only [hm0, pow_zero, mul_one]
  have hm := (mN_pos (i + 1)).le
  have hRi : 0 ≤ R ^ (i + 1) := pow_nonneg hR _
  calc 2 * A * R ^ (i + 1) * ∑ i₁ ∈ range (i + 1), (i.choose i₁ : ℝ) * (mN (i₁ + 1) * mN (i - i₁))
      ≤ 2 * A * R ^ (i + 1) * (c1 * mN (i + 1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * (A * c1) * mN (i + 1) * R ^ (i + 1) := by ring
    _ ≤ 2 * 1 * mN (i + 1) * R ^ (i + 1) := by gcongr
    _ = _ := by ring

/-- The time step of Lemma 4.3. -/
lemma XiHyp.Nt_bound {i l : ℕ}
    (hρ : ∀ i₁ ≤ i, ∀ l₁ ≤ l, ∀ x, ∀ t ∈ I,
      |rhoξ C.γ t' i₁ l₁ (x, t)| ≤ c1 ^ 2 * (K0 * (K0 * 1)) * (mN i₁ * mN l₁) * (R ^ i₁ * Q ^ l₁))
    (hN : ∀ i₁ ≤ i, ∀ l₁ ≤ l, ∀ x, ∀ t ∈ I,
      |Nt C.γ t' i₁ l₁ (x, t)| ≤ 2 * (mN i₁ * mN l₁) * (R ^ i₁ * Q ^ l₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    |Nt C.γ t' i (l + 1) (x, t)| ≤ 2 * (mN i * mN (l + 1)) * (R ^ i * Q ^ (l + 1)) := by
  refine (C.Nt_succ_le t' i l (H.win ht)).trans ?_
  have hc := c1_pos
  have h1 := sum2_le (a := i) (b := l) (n := i) le_rfl H.hR H.hQ.le
    (by have := H.hK0; positivity : 0 ≤ c1 ^ 2 * (K0 * (K0 * 1))) (by norm_num : (0:ℝ) ≤ 2 * 1)
    (X := fun i₁ l₁ => |rhoξ C.γ t' i₁ l₁ (x, t)|) (Y := fun i₁ l₁ => |Nt C.γ t' (i - i₁) (l - l₁) (x, t)|)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _) (fun i₁ hi₁ l₁ hl₁ => hρ i₁ hi₁ l₁ hl₁ x t ht)
    (fun i₁ hi₁ l₁ hl₁ => by
      have := hN (i - i₁) (by omega) (l - l₁) (by omega) x t ht; simpa using this)
  refine h1.trans ?_
  have hml := mN_succ_ratio l
  have hmi := (mN_pos i).le
  have hRQ : 0 ≤ R ^ i * Q ^ l := by have := H.hR; have := H.hQ.le; positivity
  have hs2 := H.s2
  have hQl : Q ^ (l + 1) = Q ^ l * Q := pow_succ Q l
  rw [hQl]
  calc c1 ^ 2 * (c1 ^ 2 * (K0 * (K0 * 1)) * (2 * 1)) * (mN i * mN l) * (R ^ i * Q ^ l)
      = 2 * (c1 ^ 4 * K0 ^ 2) * mN i * mN l * (R ^ i * Q ^ l) := by ring
    _ ≤ 2 * (c1 ^ 4 * K0 ^ 2) * mN i * (4 * mN (l + 1)) * (R ^ i * Q ^ l) := by gcongr
    _ = 2 * mN i * mN (l + 1) * (R ^ i * Q ^ l) * (4 * K0 ^ 2 * c1 ^ 4) := by ring
    _ ≤ 2 * mN i * mN (l + 1) * (R ^ i * Q ^ l) * Q := by
        have := (mN_pos (l + 1)).le; gcongr
    _ = _ := by ring

/-- The step of Lemma 4.2. -/
lemma XiHyp.V_bound {a : ℕ}
    (hN : ∀ i ≤ a, ∀ l, ∀ x, ∀ t ∈ I, |Nt C.γ t' i l (x, t)| ≤ 2 * (mN i * mN l) * (R ^ i * Q ^ l))
    (hV : ∀ a' ≤ a, ∀ j b x, ∀ t ∈ I,
      ‖Vt C.γ t' a' j b (x, t)‖ ≤ K0 * P ^ j * (mN (a' + j) * mN b) * (R ^ a' * Q ^ b))
    (j b : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    ‖Vt C.γ t' (a + 1) j b (x, t)‖ ≤ K0 * P ^ j * (mN (a + 1 + j) * mN b) * (R ^ (a + 1) * Q ^ b) := by
  refine (V_succ_le t' C.hsm C.himm a j b (x, t)).trans ?_
  have h1 := sum2_le (a := a) (b := b) (n := a + j + 1) (by omega) H.hR H.hQ.le
    (by norm_num : (0 : ℝ) ≤ 2) (by have := H.hK0; have := H.hP; positivity : 0 ≤ K0 * P ^ (j + 1))
    (X := fun i l => |Nt C.γ t' i l (x, t)|) (Y := fun i l => ‖Vt C.γ t' (a - i) (j + 1) (b - l) (x, t)‖)
    (fun _ _ => abs_nonneg _) (fun _ _ => norm_nonneg _) (fun i _ l _ => hN i (by omega) l x t ht)
    (fun i hi l hl => by
      have := hV (a - i) (by omega) (j + 1) (b - l) x t ht
      rw [show a - i + (j + 1) = a + j + 1 - i by omega] at this
      exact this)
  refine h1.trans (le_of_eq ?_)
  rw [show a + 1 + j = a + j + 1 by omega]
  ring

/-- **Lemmas 4.2 and 4.3.** -/
theorem XiHyp.bounds :
    (∀ a j b x, ∀ t ∈ I,
      ‖Vt C.γ t' a j b (x, t)‖ ≤ K0 * P ^ j * (mN (a + j) * mN b) * (R ^ a * Q ^ b)) ∧
    (∀ i l x, ∀ t ∈ I, |Nt C.γ t' i l (x, t)| ≤ 2 * (mN i * mN l) * (R ^ i * Q ^ l)) ∧
    (∀ i l x, ∀ t ∈ I,
      |rhoξ C.γ t' i l (x, t)| ≤ c1 ^ 2 * (K0 * (K0 * 1)) * (mN i * mN l) * (R ^ i * Q ^ l)) := by
  have hm0 : mN 0 = 1 := by simp [mN]
  have S : ∀ A : ℕ, (∀ a ≤ A, ∀ j b x, ∀ t ∈ I,
      ‖Vt C.γ t' a j b (x, t)‖ ≤ K0 * P ^ j * (mN (a + j) * mN b) * (R ^ a * Q ^ b)) ∧
      (∀ i < A, ∀ l x, ∀ t ∈ I, |Nt C.γ t' i l (x, t)| ≤ 2 * (mN i * mN l) * (R ^ i * Q ^ l)) := by
    intro A
    induction A with
    | zero =>
      refine ⟨fun a ha j b x t ht => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      obtain rfl : a = 0 := by omega
      rw [Vt_zero_j t' C.hsm C.himm j b C rfl]
      have := H.hZ j b x t ht
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    | succ A ih =>
      obtain ⟨hV, hN⟩ := ih
      have hρ : ∀ i ≤ A, ∀ l x, ∀ t ∈ I, |rhoξ C.γ t' i l (x, t)|
          ≤ c1 ^ 2 * (K0 * (K0 * 1)) * (mN i * mN l) * (R ^ i * Q ^ l) :=
        fun i hi l x t ht => H.rho_bound (fun a ha b x t ht => hV a (ha.trans hi) 0 b x t ht) l x ht
      have hu : ∀ k ≤ A, ∀ x, ∀ t ∈ I,
          |(Dξ C.γ t')^[k] (uN C.γ t') (x, t)| ≤ h * (c1 ^ 2 * (K0 * K0) * mN k * R ^ k) :=
        fun k hk x t ht => H.u_bound (fun x t ht => hρ k hk 0 x t ht) x ht
      have hNA : ∀ l, ∀ l' ≤ l, ∀ x, ∀ t ∈ I,
          |Nt C.γ t' A l' (x, t)| ≤ 2 * (mN A * mN l') * (R ^ A * Q ^ l') := by
        intro l
        induction l with
        | zero =>
          intro l' hl' x t ht
          obtain rfl : l' = 0 := by omega
          rcases A with _ | i
          · exact H.N00_bound (fun x t ht => hu 0 le_rfl x t ht) x ht
          · exact H.Nx_bound (fun k hk x t ht => hu k hk x t ht)
              (fun k hk x t ht => hN k (by omega) 0 x t ht) x ht
        | succ l ihl =>
          intro l' hl' x t ht
          rcases Nat.lt_or_ge l' (l + 1) with h1 | h1
          · exact ihl l' (by omega) x t ht
          · obtain rfl : l' = l + 1 := by omega
            refine H.Nt_bound (fun i₁ hi₁ l₁ _ x t ht => hρ i₁ hi₁ l₁ x t ht)
              (fun i₁ hi₁ l₁ hl₁ x t ht => ?_) x ht
            rcases Nat.lt_or_ge i₁ A with h2 | h2
            · exact hN i₁ h2 l₁ x t ht
            · obtain rfl : i₁ = A := by omega
              exact ihl l₁ hl₁ x t ht
      have hNall : ∀ i ≤ A, ∀ l x, ∀ t ∈ I,
          |Nt C.γ t' i l (x, t)| ≤ 2 * (mN i * mN l) * (R ^ i * Q ^ l) := by
        intro i hi l x t ht
        rcases Nat.lt_or_ge i A with h2 | h2
        · exact hN i h2 l x t ht
        · obtain rfl : i = A := by omega
          exact hNA l l le_rfl x t ht
      refine ⟨fun a ha j b x t ht => ?_, fun i hi l x t ht => hNall i (by omega) l x t ht⟩
      rcases Nat.lt_or_ge a (A + 1) with h3 | h3
      · exact hV a (by omega) j b x t ht
      · obtain rfl : a = A + 1 := by omega
        exact H.V_bound hNall hV j b x ht
  refine ⟨fun a j b x t ht => (S a).1 a le_rfl j b x t ht,
    fun i l x t ht => (S (i + 1)).2 i (Nat.lt_succ_self i) l x t ht,
    fun i l x t ht => H.rho_bound (fun a ha b x t ht => (S i).1 a ha 0 b x t ht) l x ht⟩

end CurveFlow
end Curve
end Untwisting
