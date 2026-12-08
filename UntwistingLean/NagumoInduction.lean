import Mathlib
import UntwistingLean.NagumoNorm
import UntwistingLean.CombReal

/-!
# Time derivatives from one time slice: the induction (`thm:nagumo`, abstract form)

On `D = D(x, w)`, `δ(z) = w - |z - x|`, let `P_l, S_l, R_l, V_l` be holomorphic (the `l`-th time
derivatives of `ψ, ψ*, ρ = ν⁻², ϖ` at the slice) with `R_0 = 1`, `V_l(x) = 0`, and the recursion
that (W3) imposes:
* `P_{l+1} = Σ_j C(l,j)(R_j P_{l-j}'' + ½ R_j' P_{l-j}') + η Σ_{a+b+c=l} (l;a,b,c) P_a S_b P_c
  + iη Σ_j C(l,j) V_j P_{l-j}` (and the conjugate one for `S`),
* `R_{l+1} = 2η Σ_{a+b+c=l} (l;a,b,c) P_a S_b R_c`,
* `V_l' = (1/2i) Σ_j C(l,j)(S_j P_{l-j}' - P_j S_{l-j}')`.
If `|P_0|, |S_0| ≤ ε` on `D`, `εw ≤ 1/6` and `0 ≤ η ≤ 1`, then with `A = e² + 1`:
`|P_l| δ^{2l}, |S_l| δ^{2l} ≤ ε A^l (2l)!` (`nagumo_induction`). The bound `(c_l)` for `V_l` is proved at
weight `2l+2` and integrated (`nagumo_integral`), which also covers `l = 0`.
-/

open Metric Set Finset Nat Real

namespace Untwisting

/-- Products of weighted bounds. -/
lemma wmul {a b : ℂ} {δ X Y : ℝ} {m n : ℕ} (hδ : 0 ≤ δ) (ha : ‖a‖ * δ ^ m ≤ X)
    (hb : ‖b‖ * δ ^ n ≤ Y) : ‖a * b‖ * δ ^ (m + n) ≤ X * Y := by
  rw [norm_mul, pow_add]
  calc ‖a‖ * ‖b‖ * (δ ^ m * δ ^ n) = (‖a‖ * δ ^ m) * (‖b‖ * δ ^ n) := by ring
    _ ≤ X * Y := mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)

lemma exp_two_lt : exp 1 ^ 2 < 7.4 := by
  have := exp_one_lt_d9; nlinarith [exp_pos 1]

section
variable {x : ℂ} {w ε η : ℝ}

/-- `‖f'‖_{k+1} ≤ e(k+1)‖f‖_k` and `‖f''‖_{k+2} ≤ e²(k+1)(k+2)‖f‖_k`, pointwise. -/
lemma nd1 {f : ℂ → ℂ} {k : ℕ} {N : ℝ} (hf : DifferentiableOn ℂ f (ball x w))
    (h : ∀ ζ ∈ ball x w, ‖f ζ‖ * (w - ‖ζ - x‖) ^ k ≤ N) :
    ∀ z ∈ ball x w, ‖deriv f z‖ * (w - ‖z - x‖) ^ (k + 1) ≤ exp 1 * (k + 1) * N :=
  nagumo_deriv hf h

lemma nd2 {f : ℂ → ℂ} {k : ℕ} {N : ℝ} (hf : DifferentiableOn ℂ f (ball x w))
    (h : ∀ ζ ∈ ball x w, ‖f ζ‖ * (w - ‖ζ - x‖) ^ k ≤ N) :
    ∀ z ∈ ball x w, ‖deriv (deriv f) z‖ * (w - ‖z - x‖) ^ (k + 2)
      ≤ exp 1 * (k + 2) * (exp 1 * (k + 1) * N) := by
  have h1 := nd1 hf h
  have h2 := nagumo_deriv (hf.deriv isOpen_ball) h1
  intro z hz
  have := h2 z hz
  push_cast at this ⊢
  linarith

end

section
variable {x : ℂ} {w ε A : ℝ}

set_option maxHeartbeats 4000000 in
/-- `(c_l)`: the gauge term. -/
theorem nagumo_V {P S V : ℕ → ℂ → ℂ} (hw : 0 < w) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hdP : ∀ l, DifferentiableOn ℂ (P l) (ball x w)) (hdS : ∀ l, DifferentiableOn ℂ (S l) (ball x w))
    (hV : ∀ l, ∀ z ∈ ball x w, HasDerivAt (V l) (1 / (2 * Complex.I) * ∑ j ∈ range (l + 1),
      (l.choose j : ℂ) * (S j z * deriv (P (l - j)) z - P j z * deriv (S (l - j)) z)) z)
    (hV0 : ∀ l, V l x = 0) (l : ℕ)
    (haP : ∀ j ≤ l, ∀ z ∈ ball x w, ‖P j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
    (haS : ∀ j ≤ l, ∀ z ∈ ball x w, ‖S j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!) :
    ∀ z ∈ ball x w, ‖V l z‖ * (w - ‖z - x‖) ^ (2 * l + 1) ≤ 10 * ε ^ 2 * w * A ^ l * (2 * l)! := by
  have he := exp_one_lt_d9
  have he0 := exp_pos 1
  -- the derivative of `V_l` at weight `2l + 1`
  have hterm : ∀ ζ ∈ ball x w, ∀ j ∈ range (l + 1),
      ‖(l.choose j : ℂ) * (S j ζ * deriv (P (l - j)) ζ - P j ζ * deriv (S (l - j)) ζ)‖
        * (w - ‖ζ - x‖) ^ (2 * l + 1)
      ≤ l.choose j * (2 * (ε * A ^ j * (2 * j)! * (exp 1 * (2 * (l - j) + 1 : ℕ)
          * (ε * A ^ (l - j) * (2 * (l - j))!)))) := by
    intro ζ hζ j hj
    have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hδ : 0 ≤ w - ‖ζ - x‖ := by rw [mem_ball, dist_eq_norm] at hζ; linarith
    have hexp : 2 * l + 1 = 2 * j + (2 * (l - j) + 1) := by omega
    have dP := nd1 (hdP (l - j)) (haP (l - j) (Nat.sub_le l j)) ζ hζ
    have dS := nd1 (hdS (l - j)) (haS (l - j) (Nat.sub_le l j)) ζ hζ
    have t1 := wmul hδ (haS j hjl ζ hζ) dP
    have t2 := wmul hδ (haP j hjl ζ hζ) dS
    rw [← hexp] at t1 t2
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := norm_sub_le (S j ζ * deriv (P (l - j)) ζ) (P j ζ * deriv (S (l - j)) ζ)
    have hx : ‖S j ζ * deriv (P (l - j)) ζ - P j ζ * deriv (S (l - j)) ζ‖ * (w - ‖ζ - x‖) ^ (2 * l + 1)
        ≤ ‖S j ζ * deriv (P (l - j)) ζ‖ * (w - ‖ζ - x‖) ^ (2 * l + 1)
          + ‖P j ζ * deriv (S (l - j)) ζ‖ * (w - ‖ζ - x‖) ^ (2 * l + 1) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at t1 t2 ⊢
    linarith
  set N := w * (exp 1 * ε ^ 2 * A ^ l * (2 * l + 1) * (12 / 5 * (2 * l)!))
  have hN : ∀ ζ ∈ ball x w, ‖1 / (2 * Complex.I) * ∑ j ∈ range (l + 1),
      (l.choose j : ℂ) * (S j ζ * deriv (P (l - j)) ζ - P j ζ * deriv (S (l - j)) ζ)‖
        * (w - ‖ζ - x‖) ^ (2 * l + 2) ≤ N := by
    intro ζ hζ
    have hδ : 0 ≤ w - ‖ζ - x‖ := by rw [mem_ball, dist_eq_norm] at hζ; linarith
    have hδw : w - ‖ζ - x‖ ≤ w := by linarith [norm_nonneg (ζ - x)]
    have hsum : ‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (S j ζ * deriv (P (l - j)) ζ
        - P j ζ * deriv (S (l - j)) ζ)‖ * (w - ‖ζ - x‖) ^ (2 * l + 1)
        ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (2 * (ε * A ^ j * (2 * j)! * (exp 1
          * (2 * (l - j) + 1 : ℕ) * (ε * A ^ (l - j) * (2 * (l - j))!)))) := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [sum_mul]
      exact sum_le_sum (hterm ζ hζ)
    have hcomb : ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (2 * (ε * A ^ j * (2 * j)! * (exp 1
          * (2 * (l - j) + 1 : ℕ) * (ε * A ^ (l - j) * (2 * (l - j))!))))
        ≤ 2 * (exp 1 * ε ^ 2 * A ^ l * (2 * l + 1) * (12 / 5 * (2 * l)!)) := by
      have hc := comb_i_real l
      calc ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (2 * (ε * A ^ j * (2 * j)! * (exp 1
            * (2 * (l - j) + 1 : ℕ) * (ε * A ^ (l - j) * (2 * (l - j))!))))
          ≤ ∑ j ∈ range (l + 1), 2 * exp 1 * ε ^ 2 * A ^ l * (2 * l + 1)
              * ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) := by
            refine sum_le_sum fun j hj => ?_
            have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
            have hAl : A ^ j * A ^ (l - j) = A ^ l := by rw [← pow_add, Nat.add_sub_cancel' hjl]
            have h2 : 2 * (l - j) = 2 * l - 2 * j := by omega
            have h3 : ((2 * (l - j) + 1 : ℕ) : ℝ) ≤ 2 * l + 1 := by
              have : 2 * (l - j) + 1 ≤ 2 * l + 1 := by omega
              exact_mod_cast this
            have h2' : (((2 * (l - j))! : ℕ) : ℝ) = (((2 * l - 2 * j)! : ℕ) : ℝ) := by rw [h2]
            rw [h2']
            have hpos : 0 ≤ (l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)! := by positivity
            have hA2 : 0 ≤ A ^ l := by positivity
            calc (l.choose j : ℝ) * (2 * (ε * A ^ j * (2 * j)! * (exp 1 * (2 * (l - j) + 1 : ℕ)
                  * (ε * A ^ (l - j) * (2 * l - 2 * j)!))))
                = 2 * exp 1 * ε ^ 2 * (A ^ j * A ^ (l - j)) * ((2 * (l - j) + 1 : ℕ) : ℝ)
                    * ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) := by ring
              _ ≤ 2 * exp 1 * ε ^ 2 * A ^ l * (2 * l + 1)
                    * ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) := by
                  rw [hAl]; gcongr
        _ = 2 * exp 1 * ε ^ 2 * A ^ l * (2 * l + 1)
              * ∑ j ∈ range (l + 1), ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) := by
            rw [mul_sum]
        _ ≤ 2 * exp 1 * ε ^ 2 * A ^ l * (2 * l + 1) * (12 / 5 * (2 * l)!) := by gcongr
        _ = _ := by ring
    rw [norm_mul, show ‖1 / (2 * Complex.I)‖ = 1 / 2 by simp, pow_succ]
    have hXY := hsum.trans hcomb
    calc 1 / 2 * ‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (S j ζ * deriv (P (l - j)) ζ
          - P j ζ * deriv (S (l - j)) ζ)‖ * ((w - ‖ζ - x‖) ^ (2 * l + 1) * (w - ‖ζ - x‖))
        = 1 / 2 * (‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (S j ζ * deriv (P (l - j)) ζ
          - P j ζ * deriv (S (l - j)) ζ)‖ * (w - ‖ζ - x‖) ^ (2 * l + 1)) * (w - ‖ζ - x‖) := by ring
      _ ≤ 1 / 2 * (2 * (exp 1 * ε ^ 2 * A ^ l * (2 * l + 1) * (12 / 5 * (2 * l)!))) * w := by
          gcongr
      _ = N := by simp only [N]; ring
  intro z hz
  have := nagumo_integral (m := 2 * l) (hV l) (hV0 l) (by
    intro ζ hζ; have := hN ζ hζ; rwa [show 2 * l + 2 = 2 * l + 2 from rfl] at this) z hz
  have hfin : N / ((2 * l : ℕ) + 1 : ℝ) ≤ 10 * ε ^ 2 * w * A ^ l * (2 * l)! := by
    have h1 : ((2 * l : ℕ) + 1 : ℝ) = 2 * l + 1 := by push_cast; ring
    rw [h1, div_le_iff₀ (by positivity)]
    simp only [N]
    have : 0 ≤ ε ^ 2 * w * A ^ l * (2 * l)! * (2 * l + 1) := by positivity
    nlinarith
  exact this.trans hfin

end

section
variable {x : ℂ} {w ε η A : ℝ}

/-- The multinomial coefficient as a complex number. -/
noncomputable def mco (l a b : ℕ) : ℂ := ((l ! / (a ! * b ! * (l - a - b)!) : ℝ) : ℂ)

lemma mco_norm (l a b : ℕ) : ‖mco l a b‖ = l ! / (a ! * b ! * (l - a - b)!) := by
  rw [mco, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- A triple product of weighted bounds summed against `comb_iii`. -/
lemma triple_sum {F G H : ℕ → ℂ → ℂ} {X Y Z : ℕ → ℝ} {δ : ℝ} {z : ℂ} (hδ : 0 ≤ δ) (l : ℕ)
    (hF : ∀ j ≤ l, ‖F j z‖ * δ ^ (2 * j) ≤ X j) (hG : ∀ j ≤ l, ‖G j z‖ * δ ^ (2 * j) ≤ Y j)
    (hH : ∀ j ≤ l, ‖H j z‖ * δ ^ (2 * j) ≤ Z j) {K : ℝ}
    (hXYZ : ∀ a b c, a + b + c = l → X a * Y b * Z c ≤ K * ((2 * a)! * (2 * b)! * (2 * c)!)) (hK : 0 ≤ K) :
    ‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1), mco l a b * (F a z * G b z * H (l - a - b) z)‖
        * δ ^ (2 * l) ≤ K * (43 / 10 * (2 * l)!) := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  calc ∑ a ∈ range (l + 1), ‖∑ b ∈ range (l - a + 1), mco l a b * (F a z * G b z * H (l - a - b) z)‖
        * δ ^ (2 * l)
      ≤ ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          K * ((l ! : ℝ) / (a ! * b ! * (l - a - b)!) * ((2 * a)! * (2 * b)! * (2 * (l - a - b))!)) := by
        refine sum_le_sum fun a ha => ?_
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun b hb => ?_
        have hal : a ≤ l := Nat.lt_succ_iff.1 (mem_range.1 ha)
        have hbl : b ≤ l - a := Nat.lt_succ_iff.1 (mem_range.1 hb)
        have hc : a + b + (l - a - b) = l := by omega
        have e : 2 * l = 2 * a + 2 * b + 2 * (l - a - b) := by omega
        have t := wmul hδ (wmul hδ (hF a hal) (hG b (by omega))) (hH (l - a - b) (by omega))
        rw [← e] at t
        rw [norm_mul, mco_norm, mul_assoc]
        have hco : 0 ≤ (l ! : ℝ) / (a ! * b ! * (l - a - b)!) := by positivity
        calc (l ! : ℝ) / (a ! * b ! * (l - a - b)!) * (‖F a z * G b z * H (l - a - b) z‖ * δ ^ (2 * l))
            ≤ (l ! : ℝ) / (a ! * b ! * (l - a - b)!) * (X a * Y b * Z (l - a - b)) :=
              mul_le_mul_of_nonneg_left t hco
          _ ≤ (l ! : ℝ) / (a ! * b ! * (l - a - b)!)
                * (K * ((2 * a)! * (2 * b)! * (2 * (l - a - b))!)) :=
              mul_le_mul_of_nonneg_left (hXYZ a b _ hc) hco
          _ = _ := by ring
    _ = K * ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          ((l ! : ℝ) / (a ! * b ! * (l - a - b)!) * ((2 * a)! * (2 * b)! * (2 * (l - a - b))!)) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    _ ≤ K * (43 / 10 * (2 * l)!) := mul_le_mul_of_nonneg_left (comb_iii_real l) hK

set_option maxHeartbeats 4000000 in
/-- `(b_{l+1})`: the metric factor `ρ = ν⁻²`. -/
theorem nagumo_R {P S R : ℕ → ℂ → ℂ} (hw : 0 < w) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA : 43 / 10 ≤ A)
    (hRr : ∀ l, ∀ z ∈ ball x w, R (l + 1) z = 2 * η * ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      mco l a b * (P a z * S b z * R (l - a - b) z)) (l : ℕ)
    (haP : ∀ j ≤ l, ∀ z ∈ ball x w, ‖P j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
    (haS : ∀ j ≤ l, ∀ z ∈ ball x w, ‖S j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
    (hbR : ∀ j ≤ l, ∀ z ∈ ball x w, ‖R j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ A ^ j * (2 * j)!) :
    ∀ z ∈ ball x w, ‖R (l + 1) z‖ * (w - ‖z - x‖) ^ (2 * (l + 1))
      ≤ (ε * w) ^ 2 * A ^ (l + 1) * (2 * (l + 1))! := by
  intro z hz
  have hδ : 0 ≤ w - ‖z - x‖ := by rw [mem_ball, dist_eq_norm] at hz; linarith
  have hδw : w - ‖z - x‖ ≤ w := by linarith [norm_nonneg (z - x)]
  have hA0 : 0 ≤ A := by linarith
  have hT := triple_sum (F := P) (G := S) (H := R) (z := z) hδ l
    (fun j hj => haP j hj z hz) (fun j hj => haS j hj z hz) (fun j hj => hbR j hj z hz)
    (K := ε ^ 2 * A ^ l) (fun a b c habc => by
      have : A ^ a * A ^ b * A ^ c = A ^ l := by rw [← pow_add, ← pow_add, habc]
      calc ε * A ^ a * (2 * a)! * (ε * A ^ b * (2 * b)!) * (A ^ c * (2 * c)!)
          = ε ^ 2 * (A ^ a * A ^ b * A ^ c) * ((2 * a)! * (2 * b)! * (2 * c)!) := by ring
        _ ≤ _ := by rw [this]) (by positivity)
  rw [hRr l z hz]
  have e2 : 2 * (l + 1) = 2 * l + 2 := by ring
  rw [e2, pow_add, norm_mul]
  have hη2 : ‖(2 : ℂ) * η‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]; simp; linarith
  have hfac : ((2 * l + 2)! : ℝ) = (2 * l + 2) * (2 * l + 1) * (2 * l)! := by
    rw [show 2 * l + 2 = (2 * l + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hδ2 : (w - ‖z - x‖) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hδ hδw 2
  have hsum0 : 0 ≤ ‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      mco l a b * (P a z * S b z * R (l - a - b) z)‖ * (w - ‖z - x‖) ^ (2 * l) := by positivity
  calc ‖(2 : ℂ) * η‖ * ‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
        mco l a b * (P a z * S b z * R (l - a - b) z)‖ * ((w - ‖z - x‖) ^ (2 * l) * (w - ‖z - x‖) ^ 2)
      = ‖(2 : ℂ) * η‖ * (‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
        mco l a b * (P a z * S b z * R (l - a - b) z)‖ * (w - ‖z - x‖) ^ (2 * l)) * (w - ‖z - x‖) ^ 2 := by
        ring
    _ ≤ 2 * (ε ^ 2 * A ^ l * (43 / 10 * (2 * l)!)) * w ^ 2 := by gcongr
    _ ≤ (ε * w) ^ 2 * A ^ (l + 1) * (2 * l + 2)! := by
        rw [hfac, pow_succ A l]
        have h1 : (0 : ℝ) ≤ ε ^ 2 * w ^ 2 * A ^ l * (2 * l)! := by positivity
        have h2 : (86 / 10 : ℝ) ≤ A * ((2 * l + 2) * (2 * l + 1)) := by
          have h3 : (2 : ℝ) ≤ (2 * l + 2) * (2 * l + 1) := by nlinarith
          have := mul_le_mul hA h3 (by norm_num) hA0
          linarith
        have h4 := mul_le_mul_of_nonneg_left h2 h1
        nlinarith [h4]

end

lemma fac_two (n : ℕ) : ((2 * n + 2)! : ℝ) = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

lemma fac_one (n : ℕ) : ((2 * n + 1)! : ℝ) = (2 * n + 1) * (2 * n)! := by
  rw [Nat.factorial_succ]; push_cast; ring

section
variable {x : ℂ} {w ε η A : ℝ}

set_option maxHeartbeats 32000000 in
/-- `(a_{l+1})`: the main step, for `ψ` (and, with `F, G` swapped and `c = -iη`, for `ψ*`). -/
theorem nagumo_a {F G R V : ℕ → ℂ → ℂ} {c : ℂ} (hw : 0 < w) (hε : 0 ≤ ε)
    (hεw : ε * w ≤ 1 / 6) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hc : ‖c‖ ≤ 1) (hA : exp 1 ^ 2 + 1 ≤ A)
    (hdF : ∀ l, DifferentiableOn ℂ (F l) (ball x w)) (hdR : ∀ l, DifferentiableOn ℂ (R l) (ball x w))
    (hR0 : ∀ z ∈ ball x w, R 0 z = 1)
    (hF : ∀ l, ∀ z ∈ ball x w, F (l + 1) z =
      (∑ j ∈ range (l + 1), (l.choose j : ℂ) * (R j z * deriv (deriv (F (l - j))) z
        + 1 / 2 * deriv (R j) z * deriv (F (l - j)) z))
      + (η : ℂ) * (∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (F a z * G b z * F (l - a - b) z))
      + c * ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * F (l - j) z))
    (l : ℕ)
    (haF : ∀ j ≤ l, ∀ z ∈ ball x w, ‖F j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
    (haG : ∀ j ≤ l, ∀ z ∈ ball x w, ‖G j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
    (hbR' : ∀ j ≤ l, 1 ≤ j → ∀ z ∈ ball x w,
      ‖R j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ (ε * w) ^ 2 * A ^ j * (2 * j)!)
    (hcV : ∀ j ≤ l, ∀ z ∈ ball x w,
      ‖V j z‖ * (w - ‖z - x‖) ^ (2 * j + 1) ≤ 10 * ε ^ 2 * w * A ^ j * (2 * j)!) :
    ∀ z ∈ ball x w, ‖F (l + 1) z‖ * (w - ‖z - x‖) ^ (2 * (l + 1))
      ≤ ε * A ^ (l + 1) * (2 * (l + 1))! := by
  intro z hz
  set D := w - ‖z - x‖ with hD
  have hδ : 0 ≤ D := by rw [mem_ball, dist_eq_norm] at hz; simp only [D]; linarith
  have hδw : D ≤ w := by simp only [D]; linarith [norm_nonneg (z - x)]
  have he := exp_one_lt_d9
  have he0 := exp_pos 1
  have he2 := exp_two_lt
  set E := exp 1
  have hA0 : 0 ≤ A := by nlinarith
  -- `R_0 = 1` near `z`, so `R_0' = 0`
  have hR0d : deriv (R 0) z = 0 := by
    have heq : R 0 =ᶠ[nhds z] fun _ => (1 : ℂ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun ζ hζ => hR0 ζ hζ
    exact ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq heq).deriv
  -- the `j = 0` term
  have T0 : ‖(l.choose 0 : ℂ) * (R 0 z * deriv (deriv (F (l - 0))) z
      + 1 / 2 * deriv (R 0) z * deriv (F (l - 0)) z)‖ * D ^ (2 * l + 2)
      ≤ E ^ 2 * ε * A ^ l * (2 * l + 2)! := by
    rw [Nat.choose_zero_right, Nat.sub_zero, hR0 z hz, hR0d]
    simp only [Nat.cast_one, one_mul, mul_zero, zero_mul, add_zero]
    have := nd2 (k := 2 * l) (hdF l) (haF l le_rfl) z hz
    rw [fac_two]; push_cast at this ⊢; nlinarith
  -- the terms `j = i + 1`
  set k : ℕ → ℕ := fun i => l - (i + 1)
  have T1 : ∀ i ∈ range l, ‖(l.choose (i + 1) : ℂ) * (R (i + 1) z * deriv (deriv (F (l - (i + 1)))) z
      + 1 / 2 * deriv (R (i + 1)) z * deriv (F (l - (i + 1))) z)‖ * D ^ (2 * l + 2)
      ≤ E ^ 2 * (ε * w) ^ 2 * ε * A ^ l * ((l.choose (i + 1) : ℝ) * (2 * (i + 1))!
          * (2 * l + 2 - 2 * (i + 1))!
        + 1 / 2 * ((l.choose (i + 1) : ℝ) * (2 * (i + 1) + 1)! * (2 * l - 2 * (i + 1) + 1)!)) := by
    intro i hi
    have hil : i < l := mem_range.1 hi
    have hkl : i + 1 + (l - (i + 1)) = l := by omega
    set kk := l - (i + 1)
    have hRi := hbR' (i + 1) (by omega) (by omega) z hz
    have hF2 := nd2 (k := 2 * kk) (hdF kk) (haF kk (by omega)) z hz
    have hRd := nd1 (k := 2 * (i + 1)) (hdR (i + 1)) (hbR' (i + 1) (by omega) (by omega)) z hz
    have hF1 := nd1 (k := 2 * kk) (hdF kk) (haF kk (by omega)) z hz
    have t1 := wmul hδ hRi hF2
    have t2 := wmul hδ hRd hF1
    have e1 : 2 * (i + 1) + (2 * kk + 2) = 2 * l + 2 := by omega
    have e2 : 2 * (i + 1) + 1 + (2 * kk + 1) = 2 * l + 2 := by omega
    rw [e1] at t1; rw [e2] at t2
    have hAl : A ^ (i + 1) * A ^ kk = A ^ l := by rw [← pow_add, hkl]
    have f1 : ((2 * l + 2 - 2 * (i + 1))! : ℝ) = (2 * kk + 2) * (2 * kk + 1) * (2 * kk)! := by
      rw [show 2 * l + 2 - 2 * (i + 1) = 2 * kk + 2 by omega]; exact fac_two kk
    have f2 : ((2 * l - 2 * (i + 1) + 1)! : ℝ) = (2 * kk + 1) * (2 * kk)! := by
      rw [show 2 * l - 2 * (i + 1) + 1 = 2 * kk + 1 by omega]; exact fac_one kk
    have f3 : ((2 * (i + 1) + 1)! : ℝ) = (2 * (i + 1) + 1) * (2 * (i + 1))! := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [f1, f2, f3, norm_mul, Complex.norm_natCast, mul_assoc]
    have hpow : 0 ≤ D ^ (2 * l + 2) := by positivity
    have hn := mul_le_mul_of_nonneg_right (norm_add_le (R (i + 1) z * deriv (deriv (F kk)) z)
        (1 / 2 * deriv (R (i + 1)) z * deriv (F kk) z)) hpow
    have hh : ‖1 / 2 * deriv (R (i + 1)) z * deriv (F kk) z‖
        = 1 / 2 * ‖deriv (R (i + 1)) z * deriv (F kk) z‖ := by
      rw [mul_assoc, norm_mul]; norm_num
    rw [hh] at hn
    have key : ‖R (i + 1) z * deriv (deriv (F kk)) z + 1 / 2 * deriv (R (i + 1)) z * deriv (F kk) z‖
          * D ^ (2 * l + 2)
        ≤ E ^ 2 * (ε * w) ^ 2 * ε * A ^ l * ((2 * (i + 1))!
          * ((2 * kk + 2) * (2 * kk + 1) * (2 * kk)!) + 1 / 2 * ((2 * (i + 1) + 1)
          * (2 * (i + 1))! * ((2 * kk + 1) * (2 * kk)!))) := by
      rw [← hAl]
      have := add_le_add t1 (mul_le_mul_of_nonneg_left t2 (by norm_num : (0:ℝ) ≤ 1 / 2))
      refine le_trans (by nlinarith) (this.trans (le_of_eq ?_))
      push_cast; ring
    have hc0 : (0 : ℝ) ≤ l.choose (i + 1) := Nat.cast_nonneg _
    calc (l.choose (i + 1) : ℝ) * (‖R (i + 1) z * deriv (deriv (F kk)) z
          + 1 / 2 * deriv (R (i + 1)) z * deriv (F kk) z‖ * D ^ (2 * l + 2))
        ≤ (l.choose (i + 1) : ℝ) * (E ^ 2 * (ε * w) ^ 2 * ε * A ^ l * ((2 * (i + 1))!
          * ((2 * kk + 2) * (2 * kk + 1) * (2 * kk)!) + 1 / 2 * ((2 * (i + 1) + 1)
          * (2 * (i + 1))! * ((2 * kk + 1) * (2 * kk)!)))) := mul_le_mul_of_nonneg_left key hc0
      _ = _ := by ring
  -- the cubic term
  have hD2 : D ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hδ hδw 2
  have B2 : ‖(η : ℂ) * (∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (F a z * G b z * F (l - a - b) z))‖ * D ^ (2 * l + 2)
      ≤ (ε * w) ^ 2 * ε * A ^ l * (43 / 10 * (2 * l)!) := by
    have ht := triple_sum (F := F) (G := G) (H := F) (X := fun j => ε * A ^ j * (2 * j)!)
      (Y := fun j => ε * A ^ j * (2 * j)!) (Z := fun j => ε * A ^ j * (2 * j)!) hδ l
      (fun j hj => haF j hj z hz) (fun j hj => haG j hj z hz) (fun j hj => haF j hj z hz)
      (K := ε ^ 3 * A ^ l) (by
        intro a b c habc
        rw [show A ^ l = A ^ a * A ^ b * A ^ c by rw [← pow_add, ← pow_add, habc]]; ring_nf; rfl)
      (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0,
      show 2 * l + 2 = 2 * l + 2 from rfl, pow_add, ← mul_assoc]
    have h0 : 0 ≤ ‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (F a z * G b z * F (l - a - b) z)‖ * D ^ (2 * l) := by positivity
    have hK : 0 ≤ ε ^ 3 * A ^ l * (43 / 10 * (2 * l)!) := by positivity
    calc η * ‖∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (F a z * G b z * F (l - a - b) z)‖ * D ^ (2 * l) * D ^ 2
        ≤ 1 * (ε ^ 3 * A ^ l * (43 / 10 * (2 * l)!)) * w ^ 2 := by
          rw [mul_assoc η]
          exact mul_le_mul (mul_le_mul hη1 ht h0 zero_le_one) hD2 (by positivity) (by positivity)
      _ = _ := by ring
  -- the gauge term
  have B3 : ‖c * ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * F (l - j) z)‖ * D ^ (2 * l + 2)
      ≤ (ε * w) ^ 2 * ε * A ^ l * (10 * (12 / 5 * (2 * l)!)) := by
    have hci := comb_i_real l
    rw [norm_mul]
    have hs : ‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * F (l - j) z)‖ * D ^ (2 * l + 2)
        ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (10 * ε ^ 2 * w * A ^ j * (2 * j)!
            * (ε * A ^ (l - j) * (2 * (l - j))!)) * w := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hw2 := wmul hδ (hcV j hjl z hz) (haF (l - j) (by omega) z hz)
      rw [show 2 * j + 1 + 2 * (l - j) = 2 * l + 1 by omega] at hw2
      rw [norm_mul, Complex.norm_natCast, show 2 * l + 2 = (2 * l + 1) + 1 from rfl, pow_succ]
      have hc0 : (0 : ℝ) ≤ l.choose j := Nat.cast_nonneg _
      have h0 : 0 ≤ ‖V j z * F (l - j) z‖ * D ^ (2 * l + 1) := by positivity
      calc (l.choose j : ℝ) * ‖V j z * F (l - j) z‖ * (D ^ (2 * l + 1) * D)
          = (l.choose j : ℝ) * (‖V j z * F (l - j) z‖ * D ^ (2 * l + 1)) * D := by ring
        _ ≤ (l.choose j : ℝ) * (10 * ε ^ 2 * w * A ^ j * (2 * j)!
            * (ε * A ^ (l - j) * (2 * (l - j))!)) * w :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw2 hc0) hδw hδ (by positivity)
    have heq : ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (10 * ε ^ 2 * w * A ^ j * (2 * j)!
            * (ε * A ^ (l - j) * (2 * (l - j))!)) * w
        = (ε * w) ^ 2 * ε * A ^ l * 10 * ∑ j ∈ range (l + 1),
            ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjl : j ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [show 2 * (l - j) = 2 * l - 2 * j by omega,
        show A ^ l = A ^ j * A ^ (l - j) by rw [← pow_add, Nat.add_sub_cancel' hjl]]
      ring
    rw [heq] at hs
    have hX : 0 ≤ (ε * w) ^ 2 * ε * A ^ l * 10 := by positivity
    calc ‖c‖ * ‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * F (l - j) z)‖ * D ^ (2 * l + 2)
        ≤ 1 * ((ε * w) ^ 2 * ε * A ^ l * 10 * ∑ j ∈ range (l + 1),
            ((l.choose j : ℝ) * (2 * j)! * (2 * l - 2 * j)!)) := by
          rw [mul_assoc]; exact mul_le_mul hc hs (by positivity) zero_le_one
      _ ≤ 1 * ((ε * w) ^ 2 * ε * A ^ l * 10 * (12 / 5 * (2 * l)!)) := by gcongr
      _ = _ := by ring
  -- the metric terms
  have B1 : ‖∑ j ∈ range (l + 1), (l.choose j : ℂ) * (R j z * deriv (deriv (F (l - j))) z
        + 1 / 2 * deriv (R j) z * deriv (F (l - j)) z)‖ * D ^ (2 * l + 2)
      ≤ E ^ 2 * ε * A ^ l * (2 * l + 2)! + E ^ 2 * (ε * w) ^ 2 * ε * A ^ l
          * (1 / 5 * (2 * l + 2)! + 1 / 2 * (3 / 5 * (2 * l + 2)!)) := by
    rw [sum_range_succ']
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul, add_comm]
    refine add_le_add T0 ?_
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum T1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    have hX : 0 ≤ E ^ 2 * (ε * w) ^ 2 * ε * A ^ l := by positivity
    gcongr
    · exact comb_ii_real l
    · exact comb_iv_real l
  -- adding up
  rw [show 2 * (l + 1) = 2 * l + 2 by ring, hF l z hz]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (by positivity)).trans ?_
  rw [add_mul, add_mul]
  have hsum := add_le_add (add_le_add B1 B2) B3
  refine hsum.trans ?_
  set X := ε * A ^ l
  set f : ℝ := ((2 * l)! : ℝ)
  set q := (ε * w) ^ 2
  have hF2 : ((2 * l + 2)! : ℝ) = (2 * l + 2) * (2 * l + 1) * f := fac_two l
  rw [hF2]
  have hX0 : 0 ≤ X := by positivity
  have hf0 : 0 ≤ f := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 36 := by
    have h0 : 0 ≤ ε * w := by positivity
    simp only [q]; nlinarith
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hF2f : 2 * f ≤ (2 * l + 2) * (2 * l + 1) * f := by
    have : (2 : ℝ) ≤ (2 * l + 2) * (2 * l + 1) := by nlinarith
    nlinarith
  have hE2q : E ^ 2 * q ≤ 7.4 / 36 := by
    have hE0 : 0 ≤ E ^ 2 := by positivity
    calc E ^ 2 * q ≤ 7.4 * (1 / 36) := mul_le_mul he2.le hq hq0 (by norm_num)
      _ = 7.4 / 36 := by norm_num
  have h1 : 0 ≤ X * ((2 * l + 2) * (2 * l + 1) * f - 2 * f) * (1 - E ^ 2 * q / 2) :=
    mul_nonneg (mul_nonneg hX0 (by linarith)) (by linarith)
  have h2 : 0 ≤ X * f * (2 - E ^ 2 * q - 28.3 * q) :=
    mul_nonneg (mul_nonneg hX0 hf0) (by linarith)
  have h3 : 0 ≤ X * ((2 * l + 2) * (2 * l + 1) * f) * (A - (E ^ 2 + 1)) :=
    mul_nonneg (mul_nonneg hX0 (by positivity)) (by linarith)
  have hAs : ε * A ^ (l + 1) = X * A := by simp only [X]; ring
  rw [hAs]
  nlinarith [h1, h2, h3]

/-- **thm:nagumo** (the Nagumo-norm induction): if the time-derivative sequences `P = ∂^l ψ`,
`S = ∂^l ψ*`, `R = ∂^l ρ`, `V = ∂^l ϖ` obey the recursions coming from the window equations, and
`|ψ|, |ψ*| ≤ ε` with `εw ≤ 1/6`, then at every order `l` the Nagumo bounds hold:
`‖P_l‖δ^{2l}, ‖S_l‖δ^{2l} ≤ ε A^l (2l)!`, `‖R_l‖δ^{2l} ≤ (εw)² A^l (2l)!` for `l ≥ 1`, and
`‖V_l‖δ^{2l+1} ≤ 10 ε² w A^l (2l)!`, where `δ = w - |z - x|`. -/
theorem nagumo_induction {P S R V : ℕ → ℂ → ℂ} {cP cS : ℂ} (hw : 0 < w) (hε : 0 ≤ ε)
    (hεw : ε * w ≤ 1 / 6) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcP : ‖cP‖ ≤ 1) (hcS : ‖cS‖ ≤ 1)
    (hA : exp 1 ^ 2 + 1 ≤ A)
    (hdP : ∀ l, DifferentiableOn ℂ (P l) (ball x w)) (hdS : ∀ l, DifferentiableOn ℂ (S l) (ball x w))
    (hdR : ∀ l, DifferentiableOn ℂ (R l) (ball x w))
    (hR0 : ∀ z ∈ ball x w, R 0 z = 1)
    (hP : ∀ l, ∀ z ∈ ball x w, P (l + 1) z =
      (∑ j ∈ range (l + 1), (l.choose j : ℂ) * (R j z * deriv (deriv (P (l - j))) z
        + 1 / 2 * deriv (R j) z * deriv (P (l - j)) z))
      + (η : ℂ) * (∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (P a z * S b z * P (l - a - b) z))
      + cP * ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * P (l - j) z))
    (hS : ∀ l, ∀ z ∈ ball x w, S (l + 1) z =
      (∑ j ∈ range (l + 1), (l.choose j : ℂ) * (R j z * deriv (deriv (S (l - j))) z
        + 1 / 2 * deriv (R j) z * deriv (S (l - j)) z))
      + (η : ℂ) * (∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (S a z * P b z * S (l - a - b) z))
      + cS * ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (V j z * S (l - j) z))
    (hRr : ∀ l, ∀ z ∈ ball x w, R (l + 1) z = 2 * η * ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      mco l a b * (P a z * S b z * R (l - a - b) z))
    (hV : ∀ l, ∀ z ∈ ball x w, HasDerivAt (V l) (1 / (2 * Complex.I) * ∑ j ∈ range (l + 1),
      (l.choose j : ℂ) * (S j z * deriv (P (l - j)) z - P j z * deriv (S (l - j)) z)) z)
    (hV0 : ∀ l, V l x = 0)
    (hP0 : ∀ z ∈ ball x w, ‖P 0 z‖ ≤ ε) (hS0 : ∀ z ∈ ball x w, ‖S 0 z‖ ≤ ε) (l : ℕ) :
    (∀ z ∈ ball x w, ‖P l z‖ * (w - ‖z - x‖) ^ (2 * l) ≤ ε * A ^ l * (2 * l)!)
    ∧ (∀ z ∈ ball x w, ‖S l z‖ * (w - ‖z - x‖) ^ (2 * l) ≤ ε * A ^ l * (2 * l)!)
    ∧ (1 ≤ l → ∀ z ∈ ball x w, ‖R l z‖ * (w - ‖z - x‖) ^ (2 * l) ≤ (ε * w) ^ 2 * A ^ l * (2 * l)!)
    ∧ (∀ z ∈ ball x w, ‖V l z‖ * (w - ‖z - x‖) ^ (2 * l + 1) ≤ 10 * ε ^ 2 * w * A ^ l * (2 * l)!) := by
  have he2 := exp_two_lt
  have hA43 : 43 / 10 ≤ A := by nlinarith [exp_pos 1, exp_one_gt_d9]
  have hA0 : 0 ≤ A := by linarith
  have hq : (ε * w) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ε * w := by positivity
    nlinarith
  -- all four bounds up to order `l`
  suffices H : ∀ l, ∀ j ≤ l,
      (∀ z ∈ ball x w, ‖P j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
      ∧ (∀ z ∈ ball x w, ‖S j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)!)
      ∧ (1 ≤ j → ∀ z ∈ ball x w,
          ‖R j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ (ε * w) ^ 2 * A ^ j * (2 * j)!)
      ∧ (∀ z ∈ ball x w,
          ‖V j z‖ * (w - ‖z - x‖) ^ (2 * j + 1) ≤ 10 * ε ^ 2 * w * A ^ j * (2 * j)!) from
    H l l le_rfl
  have hbase0 : (∀ z ∈ ball x w, ‖P 0 z‖ * (w - ‖z - x‖) ^ (2 * 0) ≤ ε * A ^ 0 * (2 * 0)!)
      ∧ (∀ z ∈ ball x w, ‖S 0 z‖ * (w - ‖z - x‖) ^ (2 * 0) ≤ ε * A ^ 0 * (2 * 0)!) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> simp only [mul_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one]
    · exact hP0 z hz
    · exact hS0 z hz
  intro l
  induction l with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj]
    refine ⟨hbase0.1, hbase0.2, fun h => absurd h (by norm_num), ?_⟩
    exact nagumo_V hw hε hA0 hdP hdS hV hV0 0
      (fun j hj => by rw [Nat.le_zero.1 hj]; exact hbase0.1)
      (fun j hj => by rw [Nat.le_zero.1 hj]; exact hbase0.2)
  | succ l ih =>
    intro j hj
    rcases Nat.lt_or_ge j (l + 1) with hjl | hjl
    · exact ih j (by omega)
    have hj1 : j = l + 1 := le_antisymm hj hjl
    subst hj1
    have aP : ∀ j ≤ l, _ := fun j hj => (ih j hj).1
    have aS : ∀ j ≤ l, _ := fun j hj => (ih j hj).2.1
    have bR : ∀ j ≤ l, 1 ≤ j → _ := fun j hj => (ih j hj).2.2.1
    have cV : ∀ j ≤ l, _ := fun j hj => (ih j hj).2.2.2
    have aP1 := nagumo_a hw hε hεw hη0 hη1 hcP hA hdP hdR hR0 hP l aP aS bR cV
    have aS1 := nagumo_a hw hε hεw hη0 hη1 hcS hA hdS hdR hR0 hS l aS aP bR cV
    -- the crude bound `‖R_j‖ δ^{2j} ≤ A^j (2j)!` for `nagumo_R`
    have bR0 : ∀ j ≤ l, ∀ z ∈ ball x w, ‖R j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ A ^ j * (2 * j)! := by
      intro j hj z hz
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp [hR0 z hz]
      · have := bR j hj h0 z hz
        have hp : 0 ≤ A ^ j * ((2 * j)! : ℝ) := by positivity
        nlinarith
    have bR1 := nagumo_R hw hε hη0 hη1 hA43 hRr l aP aS bR0
    have aPl : ∀ j ≤ l + 1, ∀ z ∈ ball x w,
        ‖P j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)! := by
      intro j hj
      rcases Nat.lt_or_ge j (l + 1) with h | h
      · exact aP j (by omega)
      · rw [le_antisymm hj h]; exact aP1
    have aSl : ∀ j ≤ l + 1, ∀ z ∈ ball x w,
        ‖S j z‖ * (w - ‖z - x‖) ^ (2 * j) ≤ ε * A ^ j * (2 * j)! := by
      intro j hj
      rcases Nat.lt_or_ge j (l + 1) with h | h
      · exact aS j (by omega)
      · rw [le_antisymm hj h]; exact aS1
    exact ⟨aP1, aS1, fun _ => bR1, nagumo_V hw hε hA0 hdP hdS hV hV0 (l + 1) aPl aSl⟩

end

end Untwisting
