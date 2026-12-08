import Mathlib
import UntwistingLean.BernAbs6

/-!
# Layer A with constants (stage (c), part 9)

`layerA`: with `p = 1/16`, `r = 1/4096` and the norm bounds of Layer B,
`E ≤ (4 + 4c₂⁴ + K_H/4096) Φ²` whenever `τ Φ (1 + K_H + K_C + c₂⁴) ≤ 1`.
-/

open Finset Real

namespace Untwisting
namespace Bern

lemma c2_pos : 0 < c2 := by unfold c2; have := c1_pos; positivity

/-- `‖a x‖² ≤ 16 Gs`. -/
lemma nsq_xp_le {K : ℕ} {x xp : ℕ → ℕ → ℝ} (hxp : ∀ a b, xp a b = a * x a b) :
    nsq K xp ≤ 16 * Gs K x := by
  unfold nsq Gs bsum
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  dsimp only
  rw [hxp, mul_pow]
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp; have := mub_nonneg 0; positivity
  · have := mub_ge (show 1 ≤ a by omega)
    nlinarith [sq_nonneg (x a b)]

set_option maxHeartbeats 4000000 in
theorem layerA {K N : ℕ} (hK : N + 3 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    {x xp rhoh zeh Ch H Lc Rn NZ : ℕ → ℕ → ℝ} {KH KC : ℝ} (hKH : 0 ≤ KH) (hKC : 0 ≤ KC)
    (hx0 : ∀ a b, 0 ≤ x a b) (hxT : ∀ a b, N < a + 2 * b → x a b = 0)
    (hxp : ∀ a b, xp a b = a * x a b)
    (hL0 : ∀ a b, 0 ≤ Lc a b)
    (hΦ : 0 < nsq K x)
    (hrhn : nsq K rhoh ≤ c2 ^ 2 * nsq K x ^ 2) (hzen : nsq K zeh ≤ c2 ^ 2 * nsq K x ^ 2)
    (hLc : ∀ a b, Lc a b ≤ (conv2 rhoh x a b + conv2 zeh x a b) + conv2 rhoh xp a b)
    (hgood : ∀ a b, a + 2 * b ≤ N → mu a / ((1 / 16) ^ 2 * τ) * x (a + 1) b ^ 2
      - 2 * (mu a / ((1 / 16) ^ 2 * τ)) * Ch a b ^ 2 ≤ 2 * NZ a b)
    (hR : ∀ a b, a + 2 * b ≤ N →
      Rn a b ≤ Lc a b + √(mu a * mu (a + 1)) / ((1 / 16) ^ 2 * τ) * H a b)
    (htr : ∀ a b, a + 2 * b ≤ N → 1 ≤ b →
      x a b ≤ t1 (1 / 16) (1 / 4096) a b * x (a + 2) (b - 1) + t2 (1 / 4096) τ b * Lc a (b - 1))
    (hH : bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0)
      ≤ KH * ((1 / 4096) * τ * nsq K x) ^ 2 * (nsq K x + Gs K x))
    (hC : bsum K (fun a b => if a + 2 * b ≤ N then mu a * Ch a b ^ 2 else 0)
      ≤ KC * ((1 / 4096) * τ * nsq K x) ^ 2 * (nsq K x + Gs K x))
    (hsmall : τ * nsq K x * (1 + KH + KC + c2 ^ 4) ≤ 1) :
    bsum K (fun a b => if a + 2 * b ≤ N then
        ((a : ℝ) + 2 * b) / τ * x a b ^ 2 + 2 * (x a b * Rn a b) - 2 * NZ a b else 0)
      ≤ (4 + 4 * c2 ^ 4 + KH / 4096) * nsq K x ^ 2 := by
  set Φ := nsq K x
  set G := Gs K x
  set p : ℝ := 1 / 16
  set r : ℝ := 1 / 4096
  have hp : 0 < p := by norm_num
  have hr : 0 ≤ r := by norm_num
  have hc2 := c2_pos
  have hG0 : 0 ≤ G := Gs_nonneg K x
  set u := τ * Φ with hu
  have hu0 : 0 < u := by positivity
  have hc4 : 0 < c2 ^ 4 := by positivity
  set lQ := 320 * c2 ^ 4 * p ^ 2 * τ * Φ ^ 2
  have hlQ : 0 < lQ := by positivity
  set l0 := p ^ 2 * τ * Φ
  have hl0 : 0 < l0 := by positivity
  have hraw := layerA_raw hK hp hr hτ hx0 hxT hL0 hΦ hlQ (show (0 : ℝ) < 1 / 1280 by norm_num)
    hl0 hLc hgood hR htr (lQ := lQ) (l1 := 1 / 1280) (l0 := l0)
  refine hraw.trans ?_
  -- the norm bounds
  have hP : nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b) ≤ 4 * c2 ^ 4 * Φ ^ 3 := by
    have h1 : nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b)
        ≤ 2 * nsq K (conv2 rhoh x) + 2 * nsq K (conv2 zeh x) := by
      unfold nsq bsum
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun b _ => by
        nlinarith [sq_nonneg (conv2 rhoh x a b - conv2 zeh x a b)]
    have h2 := conv2_l2' rhoh x K K le_rfl
    have h3 := conv2_l2' zeh x K K le_rfl
    have hc22 : 0 ≤ c2 ^ 2 := sq_nonneg _
    have h4 : c2 ^ 2 * (nsq K rhoh * Φ) ≤ c2 ^ 2 * (c2 ^ 2 * Φ ^ 2 * Φ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrhn hΦ.le) hc22
    have h5 : c2 ^ 2 * (nsq K zeh * Φ) ≤ c2 ^ 2 * (c2 ^ 2 * Φ ^ 2 * Φ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzen hΦ.le) hc22
    have : c2 ^ 2 * (c2 ^ 2 * Φ ^ 2 * Φ) = c2 ^ 4 * Φ ^ 3 := by ring
    linarith
  have hQ : nsq K (conv2 rhoh xp) ≤ 16 * c2 ^ 4 * Φ ^ 2 * G := by
    have h1 := conv2_l2' rhoh xp K K le_rfl
    have h2 := nsq_xp_le (K := K) hxp
    have h3 : c2 ^ 2 * (nsq K rhoh * nsq K xp) ≤ c2 ^ 2 * (c2 ^ 2 * Φ ^ 2 * (16 * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hrhn h2 (nsq_nonneg _ _) (by positivity))
        (sq_nonneg _)
    nlinarith
  have hLn : nsq K Lc ≤ 8 * c2 ^ 4 * Φ ^ 3 + 32 * c2 ^ 4 * Φ ^ 2 * G := by
    have h1 : nsq K Lc ≤ 2 * nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b)
        + 2 * nsq K (conv2 rhoh xp) := by
      unfold nsq bsum
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      have hl := hLc a b
      have hl0' := hL0 a b
      have := pow_le_pow_left₀ hl0' hl 2
      nlinarith [sq_nonneg (conv2 rhoh x a b + conv2 zeh x a b - conv2 rhoh xp a b)]
    linarith
  -- the eight bound terms
  have hpt : 0 < p ^ 2 * τ := by positivity
  set g := G / (p ^ 2 * τ) with hg
  have hg0 : 0 ≤ g := by positivity
  have eG : G = p ^ 2 * τ * g := by rw [hg]; field_simp
  have esm : τ * Φ * (1 + KH + KC + c2 ^ 4) = u + KH * u + KC * u + c2 ^ 4 * u := by
    rw [hu]; ring
  rw [esm] at hsmall
  have q1 : 0 ≤ KH * u := by positivity
  have q2 : 0 ≤ KC * u := by positivity
  have q3 : 0 ≤ c2 ^ 4 * u := by positivity
  have hsm1 : u ≤ 1 := by linarith
  have hsmH : KH * u ≤ 1 := by linarith
  have hsmC : KC * u ≤ 1 := by linarith
  have hsm4 : c2 ^ 4 * u ≤ 1 := by linarith
  have t3 : 96 * r ^ 2 * τ * nsq K Lc ≤ 768 * r ^ 2 * Φ ^ 2 + 3072 * r ^ 2 * p ^ 2 * u * g := by
    have := mul_le_mul_of_nonneg_left hLn (show 0 ≤ 96 * r ^ 2 * τ by positivity)
    have e1 : 96 * r ^ 2 * τ * (8 * c2 ^ 4 * Φ ^ 3 + 32 * c2 ^ 4 * Φ ^ 2 * G)
        = 768 * r ^ 2 * (c2 ^ 4 * u) * Φ ^ 2 + 3072 * r ^ 2 * p ^ 2 * (c2 ^ 4 * u) * u * g := by
      rw [eG, hu]; ring
    have h1 : 768 * r ^ 2 * (c2 ^ 4 * u) * Φ ^ 2 ≤ 768 * r ^ 2 * Φ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsm4 (show 0 ≤ 768 * r ^ 2 * Φ ^ 2 by positivity)
      nlinarith
    have h2 : 3072 * r ^ 2 * p ^ 2 * (c2 ^ 4 * u) * u * g ≤ 3072 * r ^ 2 * p ^ 2 * u * g := by
      have := mul_le_mul_of_nonneg_left hsm4 (show 0 ≤ 3072 * r ^ 2 * p ^ 2 * u * g by positivity)
      nlinarith
    linarith
  have t4 : nsq K (fun a b => conv2 rhoh x a b + conv2 zeh x a b) / Φ ≤ 4 * c2 ^ 4 * Φ ^ 2 := by
    rw [div_le_iff₀ hΦ]; nlinarith
  have t5 : lQ * Φ ≤ 320 * p ^ 2 * Φ ^ 2 := by
    have e : lQ * Φ = 320 * p ^ 2 * (c2 ^ 4 * u) * Φ ^ 2 := by simp only [lQ, hu]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsm4 (show 0 ≤ 320 * p ^ 2 * Φ ^ 2 by positivity)
    nlinarith
  have t6 : nsq K (conv2 rhoh xp) / lQ ≤ g / 20 := by
    rw [div_le_iff₀ hlQ]
    have e : g / 20 * lQ = 16 * c2 ^ 4 * Φ ^ 2 * G := by
      simp only [lQ]; rw [eG]; field_simp; ring
    linarith
  have t7 : l0 * Φ / (p ^ 2 * τ) = Φ ^ 2 := by simp only [l0]; field_simp
  have t8 : (1 / (1 / 1280) + 1 / (16 * l0)) / (p ^ 2 * τ)
      * bsum K (fun a b => if a + 2 * b ≤ N then mu (a + 1) * H a b ^ 2 else 0)
      ≤ 1280 * (r ^ 2 / p ^ 2) * Φ ^ 2 + 1280 * r ^ 2 * u * g
        + KH * r ^ 2 / (16 * p ^ 4) * Φ ^ 2 + KH * r ^ 2 / (16 * p ^ 2) * u * g := by
    have hc : 0 ≤ (1 / (1 / 1280) + 1 / (16 * l0)) / (p ^ 2 * τ) := by positivity
    refine (mul_le_mul_of_nonneg_left hH hc).trans ?_
    have e : (1 / (1 / 1280) + 1 / (16 * l0)) / (p ^ 2 * τ)
        * (KH * (r * τ * Φ) ^ 2 * (Φ + G))
        = 1280 * (r ^ 2 / p ^ 2) * (KH * u) * Φ ^ 2 + 1280 * r ^ 2 * (KH * u) * u * g
          + KH * r ^ 2 / (16 * p ^ 4) * Φ ^ 2 + KH * r ^ 2 / (16 * p ^ 2) * u * g := by
      simp only [l0, hu]; rw [eG]; field_simp; try ring
    rw [e]
    have hX : 0 ≤ (1 - KH * u) * (1280 * (r ^ 2 / p ^ 2) * Φ ^ 2 + 1280 * r ^ 2 * u * g) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [hX]
  have t9 : 2 / (p ^ 2 * τ)
      * bsum K (fun a b => if a + 2 * b ≤ N then mu a * Ch a b ^ 2 else 0)
      ≤ 2 * (r ^ 2 / p ^ 2) * Φ ^ 2 + 2 * r ^ 2 * u * g := by
    have hc : 0 ≤ 2 / (p ^ 2 * τ) := by positivity
    refine (mul_le_mul_of_nonneg_left hC hc).trans ?_
    have e : 2 / (p ^ 2 * τ) * (KC * (r * τ * Φ) ^ 2 * (Φ + G))
        = 2 * (r ^ 2 / p ^ 2) * (KC * u) * Φ ^ 2 + 2 * r ^ 2 * (KC * u) * u * g := by
      simp only [hu]; rw [eG]; field_simp; try ring
    rw [e]
    have hX : 0 ≤ (1 - KC * u) * (2 * (r ^ 2 / p ^ 2) * Φ ^ 2 + 2 * r ^ 2 * u * g) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [hX]
  -- numerics
  have hp2 : p ^ 2 = 1 / 256 := by norm_num [p]
  have hr2 : r ^ 2 = 1 / 16777216 := by norm_num [r]
  have hp4 : p ^ 4 = 1 / 65536 := by norm_num [p]
  rw [hp2] at t3 t5 t8 t9 ⊢
  rw [hr2] at t3 t8 t9 ⊢
  rw [hp4] at t8
  have hug : u * g ≤ g := by nlinarith
  have hKHug : KH * u * g ≤ g := by nlinarith
  norm_num at t3 t5 t8 t9 ⊢
  nlinarith [hug, hKHug, hg0, hu0]

end Bern
end Untwisting
