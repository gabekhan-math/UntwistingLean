import Mathlib
import UntwistingLean.BernAbs12

/-!
# Layer B, part 6: the weighted bounds `hC` and `hH` (stage (c), part 15)

With `Q = r² (τΦ)²`, `S ≤ A₁ Q`, `‖θ̂‖² ≤ A₂ Φ²`, `D ≤ A₃ Q`, `‖(∂_sθ)^‖² ≤ A₄ Φ²`:
* `CC_le`: `∑_T μ_a Ĉ² ≤ K_C Q (Φ + Gs)`;
* `HH_le`: `∑_T μ_{a+1} H² ≤ K_H Q (Φ + Gs)`.
The constants `K_C`, `K_H` are explicit polynomials in `c₁` (not optimised).
-/

open Finset Real

namespace Untwisting
namespace Bern

noncomputable def A1 : ℝ := 64 * c1 ^ 2 * c2 ^ 2
noncomputable def A2 : ℝ := 2 * c1 ^ 2 * c2 ^ 2
noncomputable def A3 : ℝ := 256 * c1 ^ 4 * c2 ^ 2
noncomputable def A4 : ℝ := 32 * c1 ^ 2 * c2 ^ 2 * A3 + 8 * c1 ^ 4 * c2 ^ 2
noncomputable def KCc : ℝ := 2 * c1 ^ 2 * A1 + 512 * c1 ^ 2 * A2 * 65
noncomputable def KT1 : ℝ := 2 * c1 ^ 2 * A1 + 32768 * c1 ^ 2 * A2
noncomputable def KT7 : ℝ := 256 * c1 ^ 2 * A2 * (128 * c1 ^ 2 + 512 * c1 ^ 2 * A2 * 144)
noncomputable def KHc : ℝ := 7 * (KT1 + 16 * 64 * c1 ^ 2 * A3 + 16 * c1 ^ 2 * A1 + 16 * c1 ^ 2 * KT1
  + 256 * c1 ^ 2 * A4 * 144 + 256 * c1 ^ 2 * A2 * 64 + KT7)

lemma A_nonneg : 0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ A3 ∧ 0 ≤ A4 ∧ 0 ≤ KCc ∧ 0 ≤ KT1 ∧ 0 ≤ KT7 ∧ 0 ≤ KHc := by
  have := c1_pos
  have h1 : 0 ≤ A1 := by unfold A1; positivity
  have h2 : 0 ≤ A2 := by unfold A2; positivity
  have h3 : 0 ≤ A3 := by unfold A3; positivity
  have h4 : 0 ≤ A4 := by unfold A4; positivity
  have h6 : 0 ≤ KT1 := by unfold KT1; positivity
  have h7 : 0 ≤ KT7 := by unfold KT7; positivity
  refine ⟨h1, h2, h3, h4, by unfold KCc; positivity, h6, h7, by unfold KHc; positivity⟩

lemma rconv_succ (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e a b : ℕ) :
    rconv u f e (a + 1) b = rconv u f (e + 1) a b := by
  unfold rconv; rw [show a + 1 + e = a + (e + 1) by ring]

lemma rconvS_succ (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e a b : ℕ) :
    rconvS u f e (a + 1) b = rconvS u f (e + 1) a b := by
  unfold rconvS; rw [show a + 1 + e = a + (e + 1) by ring]

/-- Weighted sum of a sum of squares. -/
lemma wsum_sq_le {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) {F G : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, F a b ^ 2 ≤ G a b) :
    ∑ a ∈ range K, w a * ∑ b ∈ range K, F a b ^ 2 ≤ ∑ a ∈ range K, w a * ∑ b ∈ range K, G a b :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => h a b) (hw a)

namespace RawData
variable {N K : ℕ} (D : RawData N) {p r s τ : ℝ}

/-- The weighted sum `∑_a w_a ∑_b F_{ab}²` of a two-index array. -/
def ws (K : ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ range K, w a * ∑ b ∈ range K, F a b ^ 2

lemma ws_two {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) {F F₁ F₂ : ℕ → ℕ → ℝ} {k₂ : ℝ}
    (hF0 : ∀ a b, 0 ≤ F a b) (hF : ∀ a b, F a b ≤ F₁ a b + k₂ * F₂ a b) (hk : 0 ≤ k₂)
    (h1 : ∀ a b, 0 ≤ F₁ a b) (h2 : ∀ a b, 0 ≤ F₂ a b) :
    ws K w F ≤ 2 * ws K w F₁ + 2 * k₂ ^ 2 * ws K w F₂ := by
  unfold ws
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := hF a b
  have := pow_le_pow_left₀ (hF0 a b) h 2
  have hw' := hw a
  nlinarith [sq_nonneg (F₁ a b - k₂ * F₂ a b), mul_nonneg hw' (sq_nonneg (F₁ a b - k₂ * F₂ a b))]

lemma nsq1_sgh0_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (K : ℕ) :
    nsq1 K (D.sgh0 p r s) ≤ D.Sg (p := p) (r := r) (s := s) K := by
  unfold nsq1 Sg
  rcases K with _ | K
  · simp
  rw [sum_range_succ', sum_range_succ (fun m => sgh N p r s D.sg (m + 1) ^ 2)]
  have h0 : D.sgh0 p r s 0 = 0 := by unfold sgh0; simp
  simp only [h0, D.sgh0_succ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have := sq_nonneg (sgh N p r s D.sg (K + 1))
  linarith

lemma ws_nonneg {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (F : ℕ → ℕ → ℝ) : 0 ≤ ws K w F :=
  sum_nonneg fun a _ => mul_nonneg (hw a) (sum_nonneg fun _ _ => sq_nonneg _)

lemma ws_Cb_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (e : ℕ) :
    ws K w (fun a b => D.Ch p r s (a + e) b)
      ≤ 2 * (c1 ^ 2 * D.Sg (p := p) (r := r) (s := s) K * wrow K w (xt N p r s D.z) (e + 1))
        + 2 * (16 * (r * s ^ 2)) ^ 2 * (c1 ^ 2 * nsq1 K (thh N p r s D.th)
          * wrow K w (xt N p r s D.z) e) := by
  have hx0 := xt_nonneg hp hr hs D.z0 (N := N) (p := p) (r := r) (s := s)
  have hs00 := D.sgh0_nonneg hp hr hs (p := p) (r := r) (s := s)
  have hth0 := thh_nonneg hp hr hs D.th0 (N := N) (p := p) (r := r) (s := s)
  have h := ws_two (K := K) hw (F := fun a b => D.Ch p r s (a + e) b)
    (F₁ := fun a b => rconv (D.sgh0 p r s) (xt N p r s D.z) (e + 1) a b)
    (F₂ := fun a b => rconvS (thh N p r s D.th) (xt N p r s D.z) e a b) (k₂ := 16 * (r * s ^ 2))
    (fun a b => D.Ch_nonneg hp hr hs _ _)
    (fun a b => by
      have := D.Ch_le hp hr hs (a + e) b
      unfold Cb at this
      rw [rconv, show a + e + 1 = a + (e + 1) by ring] at this
      unfold rconv rconvS at *
      simpa [add_assoc] using this)
    (by positivity) (fun a b => rconv_nonneg hs00 hx0 _ _ _)
    (fun a b => rconvS_nonneg hth0 hx0 _ _ _)
  refine h.trans ?_
  have h1 := wrconv_l2 (K := K) hw (D.sgh0 p r s) (xt N p r s D.z) (e + 1)
  have h2 := wrconvS_l2 (K := K) hw (thh N p r s D.th) (xt N p r s D.z) e
  have h3 := D.nsq1_sgh0_le hp hr hs K
  have hwr := wrow_nonneg (K := K) hw (xt N p r s D.z) (e + 1)
  unfold ws
  have h1' : ∑ a ∈ range K, w a * ∑ b ∈ range K, rconv (D.sgh0 p r s) (xt N p r s D.z) (e + 1) a b ^ 2
      ≤ c1 ^ 2 * D.Sg (p := p) (r := r) (s := s) K * wrow K w (xt N p r s D.z) (e + 1) :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) hwr)
  have hk : 0 ≤ 2 * (16 * (r * s ^ 2)) ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h2 hk]

/-- **`hC`**. -/
lemma CC_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsτ : s ^ 2 = τ) (hK : N + 3 ≤ K)
    (hS : D.Sg (p := p) (r := r) (s := s) K ≤ A1 * (r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2))
    (hth : nsq1 K (thh N p r s D.th) ≤ A2 * nsq K (xt N p r s D.z) ^ 2) :
    bsum K (fun a b => if a + 2 * b ≤ N then mu a * D.Ch p r s a b ^ 2 else 0)
      ≤ KCc * (r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2)
        * (nsq K (xt N p r s D.z) + Gs K (xt N p r s D.z)) := by
  set Φ := nsq K (xt N p r s D.z)
  set G := Gs K (xt N p r s D.z)
  set Q := r ^ 2 * (τ * Φ) ^ 2
  have hxT : ∀ a b, N < a + 2 * b → xt N p r s D.z a b = 0 := fun a b h => D.xt_zero h
  have hQ : 0 ≤ Q := by positivity
  have hΦ0 : 0 ≤ Φ := nsq_nonneg _ _
  have hG0 : 0 ≤ G := Gs_nonneg _ _
  have hA := A_nonneg
  have step1 : bsum K (fun a b => if a + 2 * b ≤ N then mu a * D.Ch p r s a b ^ 2 else 0)
      ≤ ws K mu (fun a b => D.Ch p r s (a + 0) b) := by
    unfold bsum ws
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    simp only [Nat.add_zero]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mu_nonneg a) (sq_nonneg _)
  refine step1.trans ((D.ws_Cb_le hp hr hs mu_nonneg 0).trans ?_)
  have w1 := Vx1_le hK hxT
  have w0 := Vx0_le hK hxT
  have hc := sq_nonneg c1
  have hsgn : 0 ≤ D.Sg (p := p) (r := r) (s := s) K := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (16 * (r * s ^ 2)) ^ 2 = 256 * r ^ 2 * τ ^ 2 := by rw [← hsτ]; ring
  rw [e1]
  have t1 : c1 ^ 2 * D.Sg (p := p) (r := r) (s := s) K * wrow K mu (xt N p r s D.z) (0 + 1)
      ≤ c1 ^ 2 * A1 * Q * G := by
    have := mul_le_mul hS w1 (wrow_nonneg mu_nonneg _ _) (mul_nonneg hA.1 hQ)
    nlinarith
  have hth' := nsq1_nonneg K (thh N p r s D.th)
  have t2 : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * nsq1 K (thh N p r s D.th) * wrow K mu (xt N p r s D.z) 0)
      ≤ 256 * c1 ^ 2 * A2 * Q * (Φ / 16 + 64 * G) := by
    have h := mul_le_mul hth w0 (wrow_nonneg mu_nonneg _ _) (mul_nonneg hA.2.1 (sq_nonneg _))
    have e : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A2 * Φ ^ 2 * (Φ / 16 + 64 * G)))
        = 256 * c1 ^ 2 * A2 * Q * (Φ / 16 + 64 * G) := by simp only [Q]; ring
    rw [← e]
    have hk : 0 ≤ 256 * r ^ 2 * τ ^ 2 * c1 ^ 2 := by positivity
    nlinarith
  have hfin : 2 * (c1 ^ 2 * A1 * Q * G) + 2 * (256 * c1 ^ 2 * A2 * Q * (Φ / 16 + 64 * G))
      ≤ KCc * Q * (Φ + G) := by
    unfold KCc
    have : 0 ≤ c1 ^ 2 * A1 * Q * Φ := by have := hA.1; positivity
    have : 0 ≤ c1 ^ 2 * A2 * Q * Φ := by have := hA.2.1; positivity
    have : 0 ≤ c1 ^ 2 * A2 * Q * G := by have := hA.2.1; positivity
    nlinarith
  simp only [Nat.zero_add] at t1
  linarith

lemma sq_seven (t1 t2 t3 t4 t5 t6 t7 : ℝ) :
    (t1 + t2 + t3 + t4 + t5 + t6 + t7) ^ 2
      ≤ 7 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 + t6 ^ 2 + t7 ^ 2) := by
  have e : 7 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 + t6 ^ 2 + t7 ^ 2)
      - (t1 + t2 + t3 + t4 + t5 + t6 + t7) ^ 2
      = (t1-t2)^2 + (t1-t3)^2 + (t1-t4)^2 + (t1-t5)^2 + (t1-t6)^2 + (t1-t7)^2
        + (t2-t3)^2 + (t2-t4)^2 + (t2-t5)^2 + (t2-t6)^2 + (t2-t7)^2
        + (t3-t4)^2 + (t3-t5)^2 + (t3-t6)^2 + (t3-t7)^2
        + (t4-t5)^2 + (t4-t6)^2 + (t4-t7)^2
        + (t5-t6)^2 + (t5-t7)^2 + (t6-t7)^2 := by ring
  have : 0 ≤ (t1-t2)^2 + (t1-t3)^2 + (t1-t4)^2 + (t1-t5)^2 + (t1-t6)^2 + (t1-t7)^2
        + (t2-t3)^2 + (t2-t4)^2 + (t2-t5)^2 + (t2-t6)^2 + (t2-t7)^2
        + (t3-t4)^2 + (t3-t5)^2 + (t3-t6)^2 + (t3-t7)^2
        + (t4-t5)^2 + (t4-t6)^2 + (t4-t7)^2
        + (t5-t6)^2 + (t5-t7)^2 + (t6-t7)^2 := by positivity
  linarith

lemma ws_seven {K : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (F1 F2 F3 F4 F5 F6 F7 : ℕ → ℕ → ℝ) :
    ws K w (fun a b => F1 a b + F2 a b + F3 a b + F4 a b + F5 a b + F6 a b + F7 a b)
      ≤ 7 * (ws K w F1 + ws K w F2 + ws K w F3 + ws K w F4 + ws K w F5 + ws K w F6
        + ws K w F7) := by
  unfold ws
  have key : ∀ a, w a * ∑ b ∈ range K,
      (F1 a b + F2 a b + F3 a b + F4 a b + F5 a b + F6 a b + F7 a b) ^ 2
      ≤ 7 * (w a * ∑ b ∈ range K, F1 a b ^ 2 + w a * ∑ b ∈ range K, F2 a b ^ 2
        + w a * ∑ b ∈ range K, F3 a b ^ 2 + w a * ∑ b ∈ range K, F4 a b ^ 2
        + w a * ∑ b ∈ range K, F5 a b ^ 2 + w a * ∑ b ∈ range K, F6 a b ^ 2
        + w a * ∑ b ∈ range K, F7 a b ^ 2) := fun a => by
    have h : ∑ b ∈ range K, (F1 a b + F2 a b + F3 a b + F4 a b + F5 a b + F6 a b + F7 a b) ^ 2
        ≤ ∑ b ∈ range K, 7 * (F1 a b ^ 2 + F2 a b ^ 2 + F3 a b ^ 2 + F4 a b ^ 2 + F5 a b ^ 2
          + F6 a b ^ 2 + F7 a b ^ 2) := sum_le_sum fun b _ => sq_seven _ _ _ _ _ _ _
    rw [← mul_sum] at h
    simp only [sum_add_distrib] at h
    calc _ ≤ w a * (7 * (∑ b ∈ range K, F1 a b ^ 2 + ∑ b ∈ range K, F2 a b ^ 2
          + ∑ b ∈ range K, F3 a b ^ 2 + ∑ b ∈ range K, F4 a b ^ 2 + ∑ b ∈ range K, F5 a b ^ 2
          + ∑ b ∈ range K, F6 a b ^ 2 + ∑ b ∈ range K, F7 a b ^ 2)) :=
          mul_le_mul_of_nonneg_left h (hw a)
      _ = _ := by ring
  calc _ ≤ _ := sum_le_sum fun a _ => key a
    _ = _ := by rw [← mul_sum]; simp only [sum_add_distrib]

lemma ws_smul {K : ℕ} (w : ℕ → ℝ) (k : ℝ) (F : ℕ → ℕ → ℝ) :
    ws K w (fun a b => k * F a b) = k ^ 2 * ws K w F := by
  unfold ws; rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show ∑ b ∈ range K, (k * F a b) ^ 2 = k ^ 2 * ∑ b ∈ range K, F a b ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring]
  ring

lemma Hn_nonneg (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℕ) : 0 ≤ D.Hn p r s a b := by
  unfold Hn NCraw
  have := D.c0; have := D.z0; have := D.sg0'; have := D.th0; have := D.dsg0'; have := D.dth0
  refine mul_nonneg (Wt_nonneg hp hr hs _ _) (add_nonneg (add_nonneg (D.c0 _ _) ?_) ?_)
  · exact sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (mul_nonneg (D.dsg0' _) (D.z0 _ _)) (mul_nonneg (D.sg0' _) (add_nonneg (D.z0 _ _) (D.c0 _ _))))
  · exact sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (mul_nonneg (D.dth0 _) (D.z0 _ _)) (mul_nonneg (D.th0 _) (add_nonneg (D.z0 _ _) (D.c0 _ _))))

/-- **`hH`**. -/
lemma HH_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsτ : s ^ 2 = τ) (hK : N + 3 ≤ K)
    (hS : D.Sg (p := p) (r := r) (s := s) K ≤ A1 * (r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2))
    (hS1 : D.Sg (p := p) (r := r) (s := s) K ≤ 1)
    (hth : nsq1 K (thh N p r s D.th) ≤ A2 * nsq K (xt N p r s D.z) ^ 2)
    (hD : D.Dg (p := p) (r := r) (s := s) K ≤ A3 * (r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2))
    (hdth : nsq1 K (dthh N p r s D.dth) ≤ A4 * nsq K (xt N p r s D.z) ^ 2)
    (hQ1 : r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2 ≤ 1) :
    bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * D.Hn p r s a b ^ 2 else 0)
      ≤ KHc * (r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2)
        * (nsq K (xt N p r s D.z) + Gs K (xt N p r s D.z)) := by
  set x := xt N p r s D.z
  set Φ := nsq K x
  set G := Gs K x
  set Q := r ^ 2 * (τ * Φ) ^ 2
  set w : ℕ → ℝ := fun a => mu (a + 1) with hwdef
  have hw : ∀ a, 0 ≤ w a := fun a => mu_nonneg _
  have hxT : ∀ a b, N < a + 2 * b → x a b = 0 := fun a b h => D.xt_zero h
  have hQ : 0 ≤ Q := by positivity
  have hΦ0 : 0 ≤ Φ := nsq_nonneg _ _
  have hG0 : 0 ≤ G := Gs_nonneg _ _
  obtain ⟨hA1, hA2, hA3, hA4, -, hT1, hT7, -⟩ := A_nonneg
  have hc := sq_nonneg c1
  have hx0 := xt_nonneg hp hr hs D.z0 (N := N) (p := p) (r := r) (s := s)
  have hCh0 := D.Ch_nonneg hp hr hs (p := p) (r := r) (s := s)
  have hs00 := D.sgh0_nonneg hp hr hs (p := p) (r := r) (s := s)
  have hds0 := dsgh_nonneg hp hr hs D.dsg0' (N := N) (p := p) (r := r) (s := s)
  have hth0 := thh_nonneg hp hr hs D.th0 (N := N) (p := p) (r := r) (s := s)
  have hdth0 := dthh_nonneg hp hr hs D.dth0 (N := N) (p := p) (r := r) (s := s)
  have hsgn : 0 ≤ D.Sg (p := p) (r := r) (s := s) K := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (16 * (r * s ^ 2)) ^ 2 = 256 * r ^ 2 * τ ^ 2 := by rw [← hsτ]; ring
  have eQ : r ^ 2 * τ ^ 2 * Φ ^ 2 = Q := by simp only [Q]; ring
  -- the Hn → Hb step
  have step1 : bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * D.Hn p r s a b ^ 2 else 0)
      ≤ ws K w (D.Hb p r s) := by
    unfold bsum ws
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases hab : a + 2 * b ≤ N
    · simp only [hab, if_true]
      have h := D.Hn_le hp hr hs hab
      have h0 := D.Hn_nonneg hp hr hs a b
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (hw a)
    · simp only [hab, if_false]
      exact mul_nonneg (hw a) (sq_nonneg _)
  have hHb : ws K w (D.Hb p r s) ≤ 7 * (ws K w (fun a b => D.Ch p r s (a + 1) b)
      + ws K w (fun a b => 4 * rconv (dsgh N p r s D.dsg) x 1 a b)
      + ws K w (fun a b => 4 * rconv (D.sgh0 p r s) x 2 a b)
      + ws K w (fun a b => 4 * rconv (D.sgh0 p r s) (D.Ch p r s) 1 a b)
      + ws K w (fun a b => 16 * (r * s ^ 2) * rconvS (dthh N p r s D.dth) x 0 a b)
      + ws K w (fun a b => 16 * (r * s ^ 2) * rconvS (thh N p r s D.th) x 1 a b)
      + ws K w (fun a b => 16 * (r * s ^ 2) * rconvS (thh N p r s D.th) (D.Ch p r s) 0 a b)) := by
    have := ws_seven (K := K) hw (fun a b => D.Ch p r s (a + 1) b)
      (fun a b => 4 * rconv (dsgh N p r s D.dsg) x 1 a b)
      (fun a b => 4 * rconv (D.sgh0 p r s) x 2 a b)
      (fun a b => 4 * rconv (D.sgh0 p r s) (D.Ch p r s) 1 a b)
      (fun a b => 16 * (r * s ^ 2) * rconvS (dthh N p r s D.dth) x 0 a b)
      (fun a b => 16 * (r * s ^ 2) * rconvS (thh N p r s D.th) x 1 a b)
      (fun a b => 16 * (r * s ^ 2) * rconvS (thh N p r s D.th) (D.Ch p r s) 0 a b)
    refine le_trans (le_of_eq ?_) this
    unfold ws Hb
    refine sum_congr rfl fun a _ => ?_
    congr 1
    refine sum_congr rfl fun b _ => ?_
    ring
  simp only [ws_smul] at hHb
  rw [e1] at hHb
  -- the row-sum bounds
  have w1 : wrow K w x 1 ≤ 64 * G := Wx1_le hK hxT
  have w2 : wrow K w x 2 ≤ G := Wx2_le hK hxT
  have w0 : wrow K w x 0 ≤ 4 * Φ + 144 * G := Wx0_le hK hxT
  have hsg0 : nsq1 K (D.sgh0 p r s) ≤ D.Sg (p := p) (r := r) (s := s) K := D.nsq1_sgh0_le hp hr hs K
  have hds : nsq1 K (dsgh N p r s D.dsg) ≤ D.Dg (p := p) (r := r) (s := s) K :=
    D.nsq1_dsgh_le hp hr hs K
  have hthn := nsq1_nonneg K (thh N p r s D.th)
  -- T1: the shifted C-term
  have T1 : ws K w (fun a b => D.Ch p r s (a + 1) b) ≤ KT1 * Q * G := by
    have h := D.ws_Cb_le (K := K) hp hr hs hw 1
    rw [e1] at h
    have u1 := mul_le_mul hS w2 (wrow_nonneg hw _ _) (mul_nonneg hA1 hQ)
    have u2 := mul_le_mul hth w1 (wrow_nonneg hw _ _) (mul_nonneg hA2 (sq_nonneg _))
    have k1 : 0 ≤ 2 * c1 ^ 2 := by positivity
    have k2 : 0 ≤ 2 * (256 * r ^ 2 * τ ^ 2) * c1 ^ 2 := by positivity
    have v1 := mul_le_mul_of_nonneg_left u1 k1
    have v2 := mul_le_mul_of_nonneg_left u2 k2
    have e : 2 * (256 * r ^ 2 * τ ^ 2) * c1 ^ 2 * (A2 * Φ ^ 2 * (64 * G))
        = 32768 * c1 ^ 2 * A2 * Q * G := by rw [← eQ]; ring
    unfold KT1
    linarith
  -- T7's inner sum (weight `μ_{a+1}` on `Ĉ_a`), crude
  have T7i : ws K w (fun a b => D.Ch p r s (a + 0) b)
      ≤ (128 * c1 ^ 2 + 512 * c1 ^ 2 * A2 * 144) * (Φ + G) := by
    have h := D.ws_Cb_le (K := K) hp hr hs hw 0
    rw [e1] at h
    have u1 := mul_le_mul hS1 w1 (wrow_nonneg hw _ _) zero_le_one
    have u2 := mul_le_mul hth w0 (wrow_nonneg hw _ _) (mul_nonneg hA2 (sq_nonneg _))
    have k1 : 0 ≤ 2 * c1 ^ 2 := by positivity
    have k2 : 0 ≤ 2 * (256 * r ^ 2 * τ ^ 2) * c1 ^ 2 := by positivity
    have v1 := mul_le_mul_of_nonneg_left u1 k1
    have v2 := mul_le_mul_of_nonneg_left u2 k2
    have e : 2 * (256 * r ^ 2 * τ ^ 2) * c1 ^ 2 * (A2 * Φ ^ 2 * (4 * Φ + 144 * G))
        = 512 * c1 ^ 2 * A2 * Q * (4 * Φ + 144 * G) := by rw [← eQ]; ring
    have hk : 0 ≤ 512 * c1 ^ 2 * A2 := by positivity
    have h0 : Q * (4 * Φ + 144 * G) ≤ 144 * (Φ + G) := by
      have := mul_le_of_le_one_left (show 0 ≤ 4 * Φ + 144 * G by positivity) hQ1; linarith
    have hq : 512 * c1 ^ 2 * A2 * Q * (4 * Φ + 144 * G) ≤ 512 * c1 ^ 2 * A2 * 144 * (Φ + G) := by
      have := mul_le_mul_of_nonneg_left h0 hk
      calc _ = 512 * c1 ^ 2 * A2 * (Q * (4 * Φ + 144 * G)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    simp only [Nat.add_zero, Nat.zero_add] at h ⊢
    have := mul_nonneg hc hΦ0
    linarith
  have T2 : 4 ^ 2 * ws K w (fun a b => rconv (dsgh N p r s D.dsg) x 1 a b)
      ≤ 16 * 64 * c1 ^ 2 * A3 * Q * G := by
    have h := wrconv_l2 (K := K) hw (dsgh N p r s D.dsg) x 1
    have u := mul_le_mul_of_nonneg_left
      (mul_le_mul (hds.trans hD) w1 (wrow_nonneg hw _ _) (mul_nonneg hA3 hQ)) hc
    unfold ws
    linarith
  have T3 : 4 ^ 2 * ws K w (fun a b => rconv (D.sgh0 p r s) x 2 a b)
      ≤ 16 * c1 ^ 2 * A1 * Q * G := by
    have h := wrconv_l2 (K := K) hw (D.sgh0 p r s) x 2
    have u := mul_le_mul_of_nonneg_left
      (mul_le_mul (hsg0.trans hS) w2 (wrow_nonneg hw _ _) (mul_nonneg hA1 hQ)) hc
    unfold ws
    linarith
  have T4 : 4 ^ 2 * ws K w (fun a b => rconv (D.sgh0 p r s) (D.Ch p r s) 1 a b)
      ≤ 16 * c1 ^ 2 * KT1 * Q * G := by
    have h := wrconv_l2 (K := K) hw (D.sgh0 p r s) (D.Ch p r s) 1
    have hrw : wrow K w (D.Ch p r s) 1 = ws K w (fun a b => D.Ch p r s (a + 1) b) := rfl
    rw [hrw] at h
    have u := mul_le_mul_of_nonneg_left
      (mul_le_mul (hsg0.trans hS1) T1 (ws_nonneg hw _) zero_le_one) hc
    unfold ws at h u ⊢
    linarith
  have T5 : 256 * r ^ 2 * τ ^ 2 * ws K w (fun a b => rconvS (dthh N p r s D.dth) x 0 a b)
      ≤ 256 * c1 ^ 2 * A4 * 144 * Q * (Φ + G) := by
    have h := wrconvS_l2 (K := K) hw (dthh N p r s D.dth) x 0
    have u := mul_le_mul hdth w0 (wrow_nonneg hw _ _) (mul_nonneg hA4 (sq_nonneg _))
    have hk : 0 ≤ 256 * r ^ 2 * τ ^ 2 := by positivity
    have e : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A4 * Φ ^ 2 * (4 * Φ + 144 * G)))
        = 256 * c1 ^ 2 * A4 * Q * (4 * Φ + 144 * G) := by rw [← eQ]; ring
    have hq : 256 * c1 ^ 2 * A4 * Q * (4 * Φ + 144 * G) ≤ 256 * c1 ^ 2 * A4 * 144 * Q * (Φ + G) := by
      have hk' : 0 ≤ 256 * c1 ^ 2 * A4 * Q := by positivity
      have := mul_le_mul_of_nonneg_left (show 4 * Φ + 144 * G ≤ 144 * (Φ + G) by linarith) hk'
      linarith
    unfold ws
    have v' : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * nsq1 K (dthh N p r s D.dth) * wrow K w x 0)
        ≤ 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A4 * Φ ^ 2 * (4 * Φ + 144 * G))) := by
      refine mul_le_mul_of_nonneg_left ?_ hk
      rw [mul_assoc (c1 ^ 2)]; exact mul_le_mul_of_nonneg_left u hc
    have h' := mul_le_mul_of_nonneg_left h hk
    linarith
  have T6 : 256 * r ^ 2 * τ ^ 2 * ws K w (fun a b => rconvS (thh N p r s D.th) x 1 a b)
      ≤ 256 * c1 ^ 2 * A2 * 64 * Q * G := by
    have h := wrconvS_l2 (K := K) hw (thh N p r s D.th) x 1
    have u := mul_le_mul hth w1 (wrow_nonneg hw _ _) (mul_nonneg hA2 (sq_nonneg _))
    have hk : 0 ≤ 256 * r ^ 2 * τ ^ 2 := by positivity
    have e : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A2 * Φ ^ 2 * (64 * G)))
        = 256 * c1 ^ 2 * A2 * 64 * Q * G := by rw [← eQ]; ring
    have v' : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * nsq1 K (thh N p r s D.th) * wrow K w x 1)
        ≤ 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A2 * Φ ^ 2 * (64 * G))) := by
      refine mul_le_mul_of_nonneg_left ?_ hk
      rw [mul_assoc (c1 ^ 2)]; exact mul_le_mul_of_nonneg_left u hc
    have h' := mul_le_mul_of_nonneg_left h hk
    unfold ws
    linarith
  have T7 : 256 * r ^ 2 * τ ^ 2 * ws K w (fun a b => rconvS (thh N p r s D.th) (D.Ch p r s) 0 a b)
      ≤ KT7 * Q * (Φ + G) := by
    have h := wrconvS_l2 (K := K) hw (thh N p r s D.th) (D.Ch p r s) 0
    have hrw : wrow K w (D.Ch p r s) 0 = ws K w (fun a b => D.Ch p r s (a + 0) b) := rfl
    rw [hrw] at h
    have u := mul_le_mul hth T7i (ws_nonneg hw _) (mul_nonneg hA2 (sq_nonneg _))
    have hk : 0 ≤ 256 * r ^ 2 * τ ^ 2 := by positivity
    have e : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A2 * Φ ^ 2
        * ((128 * c1 ^ 2 + 512 * c1 ^ 2 * A2 * 144) * (Φ + G)))) = KT7 * Q * (Φ + G) := by
      unfold KT7; rw [← eQ]; ring
    have v' : 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * nsq1 K (thh N p r s D.th)
          * ws K w (fun a b => D.Ch p r s (a + 0) b))
        ≤ 256 * r ^ 2 * τ ^ 2 * (c1 ^ 2 * (A2 * Φ ^ 2
          * ((128 * c1 ^ 2 + 512 * c1 ^ 2 * A2 * 144) * (Φ + G)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hk
      rw [mul_assoc (c1 ^ 2)]; exact mul_le_mul_of_nonneg_left u hc
    have h' := mul_le_mul_of_nonneg_left h hk
    unfold ws
    linarith
  refine step1.trans (hHb.trans ?_)
  unfold KHc
  have hle : G ≤ Φ + G := by linarith
  have g1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hT1 hQ)
  have g2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * 64 * c1 ^ 2 * A3 * Q by positivity)
  have g3 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * c1 ^ 2 * A1 * Q by positivity)
  have g4 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * c1 ^ 2 * KT1 * Q by positivity)
  have g6 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 256 * c1 ^ 2 * A2 * 64 * Q by positivity)
  linarith

end RawData

end Bern
end Untwisting
