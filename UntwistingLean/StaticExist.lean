import UntwistingLean.DeficitFast
import UntwistingLean.Cutoff

/-!
# The static hypotheses of `prop:noopen` hold (`NOStatic` exists)

`StaticHyp d b h T`: nine primitive smallness conditions on the gap `d`, the slope `b`, the horizon
`h` and the window time radius `T`. From them, with the choices `ℓ = b/96`, `ρ = 72(d + e²h)/(bT)`,
`λ = √h`, the explicit cutoff `cutχ ℓ` (`C₁ = 120/ℓ`, `C₂ = 7680/ℓ²`) and `R = d log(1/d)/b`, every
field of `NOStatic` holds (`NormWindow.mkStatic`). The primitive conditions follow from the setting
(NM) for `Γ` large.
-/

open Real Set

namespace Untwisting

/-- The primitive smallness conditions. -/
structure StaticHyp (d b h T : ℝ) : Prop where
  hd : 0 < d
  hb : 0 < b
  hb6 : b ≤ 6
  hT : 0 < T
  hT1 : T ≤ 1
  hh : 0 < h
  hdh : d ≤ h
  h3 : h ≤ 1e-12 * b ^ 4 * T ^ 4
  h4 : h ^ 2 ≤ 1e-11 * d * b ^ 3 * T ^ 4
  h5 : exp (-(b ^ 2 / (294912 * exp 2 * h))) ≤ 1e-13 * d * b ^ 2
  h6 : 96 ≤ log (1 / d)
  h7 : log (1 / d) ^ 3 * d ≤ 1e-8 * b ^ 4
  h8 : log (3.42 * (b + 48 / b)) ≤ log (1 / d)
  h9 : √h * (log (1 / d) + 3) ≤ 1e-4 * b

namespace StaticHyp
variable {d b h T : ℝ} (H : StaticHyp d b h T)
include H

lemma e2_lt : exp 2 < 7.4 := by have := exp_one_lt_d9; nlinarith [exp_pos 1, exp_two_eq]
  where exp_two_eq : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num

lemma h_le_one : h ≤ 1e-12 * 1296 := by
  have := H.h3
  have hb4 : b ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ H.hb.le H.hb6 4
  have hT4 : T ^ 4 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
  have : b ^ 4 * T ^ 4 ≤ 1296 := by nlinarith [pow_nonneg H.hb.le 4, pow_nonneg H.hT.le 4]
  nlinarith

lemma sqrt_h_le : √h ≤ 1e-6 * b ^ 2 * T ^ 2 := by
  rw [show (1e-6 : ℝ) * b ^ 2 * T ^ 2 = √((1e-6 * b ^ 2 * T ^ 2) ^ 2) by
    rw [Real.sqrt_sq (by have := H.hb; have := H.hT; positivity)]]
  apply Real.sqrt_le_sqrt
  have := H.h3; nlinarith

lemma hhT : exp 2 * h < T / 2 := by
  have h1 := H.h3
  have hb4 : b ^ 4 ≤ 1296 := by nlinarith [pow_le_pow_left₀ H.hb.le H.hb6 4]
  have hT4 : T ^ 4 ≤ T := by
    have := H.hT; have := H.hT1
    have : T ^ 3 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
    nlinarith [pow_nonneg H.hT.le 3]
  have hh' : h ≤ 1e-12 * 1296 * T := by nlinarith [pow_nonneg H.hb.le 4, pow_nonneg H.hT.le 4]
  have := e2_lt H
  have := H.hT
  nlinarith [exp_pos 2]

lemma hℓ2 : b / 96 < 1 / 2 := by have := H.hb6; linarith

lemma sqrt_lt_b : √h < b := by
  have hs := H.sqrt_h_le
  have : b ^ 2 * T ^ 2 ≤ 6 * b := by
    have : T ^ 2 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
    nlinarith [H.hb6, H.hb, sq_nonneg T]
  nlinarith [H.hb]

lemma hgap : d / b < √h := by
  have hsh : 0 < √h := Real.sqrt_pos.2 H.hh
  rw [div_lt_iff₀ H.hb]
  have hhs : h = √h * √h := (Real.mul_self_sqrt H.hh.le).symm
  have : d ≤ √h * √h := by rw [← hhs]; exact H.hdh
  nlinarith [mul_lt_mul_of_pos_left H.sqrt_lt_b hsh]

lemma bT_le : b * T ≤ 6 := by nlinarith [H.hb6, H.hT1, H.hb, H.hT]

/-- `h/(bT) ≤ 10⁻¹² b³T³`. -/
lemma mu_le : h / (b * T) ≤ 1e-12 * b ^ 3 * T ^ 3 := by
  have hbT : 0 < b * T := mul_pos H.hb H.hT
  rw [div_le_iff₀ hbT]; have := H.h3; nlinarith

lemma b3T3_le : b ^ 3 * T ^ 3 ≤ 36 * b := by
  have : b ^ 2 ≤ 36 := by nlinarith [H.hb6, H.hb]
  have : T ^ 3 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
  have : b ^ 3 * T ^ 3 ≤ b ^ 3 := by nlinarith [pow_pos H.hb 3, pow_pos H.hT 3]
  nlinarith [H.hb]

/-- `ρ = 72(d + e²h)/(bT) ≤ 605 h/(bT)`. -/
lemma rho_le : 72 * (d + exp 2 * h) / (b * T) ≤ 605 * (h / (b * T)) := by
  have hbT : 0 < b * T := mul_pos H.hb H.hT
  have := e2_lt H
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hbT]
  nlinarith [H.hdh, H.hh]

lemma rho_pos : 0 < 72 * (d + exp 2 * h) / (b * T) := by
  have := H.hd; have := H.hh; have := H.hb; have := H.hT; positivity

lemma hρ2 : 72 * (d + exp 2 * h) / (b * T) < 1 / 2 := by
  have h1 := H.rho_le; have h2 := H.mu_le; have h3 := H.b3T3_le; have := H.hb6
  nlinarith

lemma hs1 : 48 * (72 * (d + exp 2 * h) / (b * T)) + 12 / T * (exp 2 * h) ≤ b / 2 := by
  have h1 := H.rho_le; have h2 := H.mu_le; have h3 := H.b3T3_le
  have he := e2_lt H
  have hT := H.hT
  have e1 : 12 / T * (exp 2 * h) = 12 * exp 2 * b * (h / (b * T)) := by
    field_simp [H.hb.ne']
  rw [e1]
  have hmu0 : 0 ≤ h / (b * T) := by have := H.hh; have := H.hb; positivity
  have : 12 * exp 2 * b * (h / (b * T)) ≤ 12 * 7.4 * 6 * (h / (b * T)) := by
    have := H.hb6; have := exp_pos 2
    have : exp 2 * b ≤ 7.4 * 6 := by nlinarith [H.hb]
    nlinarith
  nlinarith

lemma hs2 : 48 * (6 / T * (d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h)) ≤ b ^ 2 / 8 := by
  have h1 := H.rho_le; have h2 := H.mu_le; have h3 := H.b3T3_le
  have he := e2_lt H
  have hbT := H.bT_le
  have hT := H.hT
  have hmu0 : 0 ≤ h / (b * T) := by have := H.hh; have := H.hb; positivity
  -- `d + e²h ≤ 8.4 h ≤ 50.4 h/(bT)`
  have hdh : d + exp 2 * h ≤ 50.4 * (h / (b * T)) := by
    have : h ≤ 6 * (h / (b * T)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos H.hb H.hT)]; nlinarith [H.hh]
    nlinarith [H.hdh, H.hh]
  have hsum : d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h ≤ 656 * (h / (b * T)) := by linarith
  have e1 : 48 * (6 / T * (d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h))
      = 288 * b * ((d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h) / (b * T)) := by
    field_simp [H.hb.ne']; ring
  rw [e1]
  have hq : (d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h) / (b * T)
      ≤ 656 * (1e-12 * b ^ 3 * T ^ 3) / (b * T) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos H.hb H.hT).le
  have hq2 : 656 * (1e-12 * b ^ 3 * T ^ 3) / (b * T) = 656e-12 * b ^ 2 * T ^ 2 := by
    field_simp [H.hb.ne']; ring
  rw [hq2] at hq
  have : T ^ 2 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
  have hb2 : 0 < b ^ 2 := by have := H.hb; positivity
  have h5 : 288 * b * ((d + 72 * (d + exp 2 * h) / (b * T) + exp 2 * h) / (b * T))
      ≤ 288 * b * (656e-12 * b ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hq (by linarith [H.hb])
  have h6 : b * (b ^ 2 * T ^ 2) ≤ 6 * b ^ 2 := by
    have : b ^ 2 * T ^ 2 ≤ b ^ 2 := by nlinarith
    have : b * b ^ 2 ≤ 6 * b ^ 2 := by nlinarith [H.hb6]
    nlinarith [H.hb]
  have e2 : 288 * b * (656e-12 * b ^ 2 * T ^ 2) = 288 * 656e-12 * (b * (b ^ 2 * T ^ 2)) := by ring
  rw [e2] at h5
  nlinarith

lemma hs3 : 12 * (6 / T) * (d + exp 2 * h) / b = 72 * (d + exp 2 * h) / (b * T) := by
  field_simp; ring

lemma hwin : exp 1 * √h ≤ b / 96 / 2 := by
  have hs := H.sqrt_h_le
  have : b ^ 2 * T ^ 2 ≤ 6 * b := by
    have : T ^ 2 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
    nlinarith [H.hb6, H.hb, sq_nonneg T]
  have := exp_one_lt_d9
  nlinarith [Real.sqrt_nonneg h, H.hb, exp_pos 1]

lemma hδ : 48 * (exp 1 * √h) / b ≤ 1 / 1000 := by
  rw [div_le_iff₀ H.hb]
  have hs := H.sqrt_h_le
  have : b ^ 2 * T ^ 2 ≤ 6 * b := by
    have : T ^ 2 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
    nlinarith [H.hb6, H.hb, sq_nonneg T]
  have : √h ≤ 6e-6 * b := by nlinarith
  have := exp_one_lt_d9
  nlinarith [Real.sqrt_nonneg h, exp_pos 1, H.hb]

lemma hΞ : log 83 ≤ 2 * log (√h / (d / b)) := by
  have hsh : 0 < √h := Real.sqrt_pos.2 H.hh
  have hdb : 0 < d / b := div_pos H.hd H.hb
  -- `√h b/d ≥ b/√h ≥ 10`
  have h1 : 10 ≤ √h / (d / b) := by
    rw [le_div_iff₀ hdb]
    have hs := H.sqrt_h_le
    have hhs : h = √h * √h := (Real.mul_self_sqrt H.hh.le).symm
    have hd : d ≤ √h * √h := by rw [← hhs]; exact H.hdh
    have : 10 * √h ≤ b := by
      have : b ^ 2 * T ^ 2 ≤ 6 * b := by
        have : T ^ 2 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
        nlinarith [H.hb6, H.hb, sq_nonneg T]
      nlinarith [H.hb]
    rw [mul_div_assoc', div_le_iff₀ H.hb]; nlinarith
  have h2 : log 83 ≤ log (10 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have h3 : log 10 ≤ log (√h / (d / b)) := Real.log_le_log (by norm_num) h1
  push_cast at h2; linarith

lemma hδΞ : 48 * (exp 1 * √h) / b * log (exp 1 * √h / (d / b)) ≤ 1 / 32 := by
  have hsh : 0 < √h := Real.sqrt_pos.2 H.hh
  have hdb : 0 < d / b := div_pos H.hd H.hb
  have hL := H.h9
  -- `log(e√h b/d) ≤ log(1/d) + 3`
  have hlog : log (exp 1 * √h / (d / b)) ≤ log (1 / d) + 3 := by
    have e : exp 1 * √h / (d / b) = (exp 1 * √h * b) * (1 / d) := by field_simp
    have hp1 : 0 < exp 1 * √h := mul_pos (exp_pos 1) hsh
    rw [e, Real.log_mul (mul_pos hp1 H.hb).ne' (by have := H.hd; positivity),
      Real.log_mul hp1.ne' H.hb.ne', Real.log_mul (exp_pos 1).ne' hsh.ne', Real.log_exp]
    have : log √h ≤ 0 := Real.log_nonpos (Real.sqrt_nonneg h) (by
      have := H.sqrt_lt_b; linarith [H.hb6, H.sqrt_lt_b, show √h < 1 from by
        have := H.h_le_one
        rw [Real.sqrt_lt' one_pos]; nlinarith])
    have : log b ≤ log 6 := Real.log_le_log H.hb H.hb6
    have : log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 := Real.exp_one_gt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    linarith
  have hlpos : 0 ≤ log (exp 1 * √h / (d / b)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hdb, one_mul]
    have := H.hgap
    have : √h ≤ exp 1 * √h := le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp zero_le_one)
    linarith
  have hL6 := H.h6
  calc 48 * (exp 1 * √h) / b * log (exp 1 * √h / (d / b))
      ≤ 48 * (exp 1 * √h) / b * (log (1 / d) + 3) :=
        mul_le_mul_of_nonneg_left hlog (div_nonneg (by positivity) H.hb.le)
    _ = 48 * exp 1 * (√h * (log (1 / d) + 3)) / b := by ring
    _ ≤ 48 * exp 1 * (1e-4 * b) / b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) H.hb.le
    _ = 48 * exp 1 * 1e-4 := by rw [mul_div_assoc, mul_div_assoc, div_self H.hb.ne', mul_one]
    _ ≤ 1 / 32 := by have := exp_one_lt_d9; nlinarith

lemma hpar3 : d * 768 * (exp 1 * √h) ^ 2 + 2 * 48 * 768 * (exp 1 * √h) ^ 4 ≤ b * d := by
  have hs2 : √h ^ 2 = h := Real.sq_sqrt H.hh.le
  have e1 : (exp 1 * √h) ^ 2 = exp 2 * h := by
    rw [mul_pow, hs2, ← Real.exp_nat_mul]; norm_num
  have e2 : (exp 1 * √h) ^ 4 = exp 2 ^ 2 * h ^ 2 := by
    rw [show (exp 1 * √h) ^ 4 = ((exp 1 * √h) ^ 2) ^ 2 by ring, e1]; ring
  rw [e1, e2]
  have he := e2_lt H
  have he0 := exp_pos 2
  have h3 := H.h3; have h4 := H.h4; have h3' := H.b3T3_le
  have hb4 : b ^ 4 * T ^ 4 ≤ 216 * b := by
    have : T ^ 4 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
    have : b ^ 3 ≤ 216 := by nlinarith [pow_le_pow_left₀ H.hb.le H.hb6 3]
    nlinarith [pow_pos H.hb 4, pow_pos H.hT 4, pow_pos H.hb 3]
  have t1 : d * 768 * (exp 2 * h) ≤ b * d / 2 := by
    have : exp 2 * h ≤ 7.4 * (1e-12 * (216 * b)) := by nlinarith
    nlinarith [H.hd]
  have t2 : 2 * 48 * 768 * (exp 2 ^ 2 * h ^ 2) ≤ b * d / 2 := by
    have : exp 2 ^ 2 ≤ 7.4 ^ 2 := pow_le_pow_left₀ he0.le he.le 2
    have hT43 : b ^ 3 * T ^ 4 ≤ b ^ 3 * T ^ 3 := by
      have : T ^ 4 ≤ T ^ 3 := pow_le_pow_of_le_one H.hT.le H.hT1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this (pow_nonneg H.hb.le 3)
    have : h ^ 2 ≤ 1e-11 * d * (36 * b) := by nlinarith [H.hd]
    nlinarith [H.hd, sq_nonneg h]
  linarith

lemma hd1 : d ≤ 1 := by have := H.h_le_one; linarith [H.hdh]

lemma hε : 48 * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000 := by
  have hb2 : 0 < b ^ 2 := by have := H.hb; positivity
  rw [div_le_iff₀ hb2]
  have := H.h7
  have hb2' : b ^ 2 ≤ 36 := by nlinarith [H.hb6, H.hb]
  have : b ^ 4 ≤ 36 * b ^ 2 := by
    have := mul_le_mul_of_nonneg_right hb2' (sq_nonneg b)
    nlinarith
  nlinarith

lemma hlb : max (log b) 0 ≤ log (1 / d) := by
  have : log b ≤ log 6 := Real.log_le_log H.hb H.hb6
  have : log 6 < 6 := by have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 6) (by norm_num); linarith
  have := H.h6
  exact max_le (by linarith) (by linarith)

lemma hRℓ : log (1 / d) * d / b ≤ b / (4 * 48) := by
  rw [div_le_div_iff₀ H.hb (by norm_num)]
  have h7 := H.h7; have h6 := H.h6
  have hL1 : log (1 / d) ≤ log (1 / d) ^ 3 := by
    have h1 : 1 ≤ log (1 / d) := by linarith
    have h2 : 1 ≤ log (1 / d) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ log (1 / d))
    nlinarith
  have : log (1 / d) * d ≤ 1e-8 * b ^ 4 := by nlinarith [H.hd]
  have hb3 : b ^ 3 ≤ 216 := by
    have := pow_le_pow_left₀ H.hb.le H.hb6 3; norm_num at this; linarith
  have : b ^ 4 ≤ 216 * b := by
    have := mul_le_mul_of_nonneg_left hb3 H.hb.le
    nlinarith
  nlinarith [H.hb]

lemma hR : 96 * log (1 / d) * 48 ^ 2 * (log (1 / d) * d / b) ^ 2 ≤ b ^ 2 := by
  have hb2 : 0 < b ^ 2 := by have := H.hb; positivity
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hb2]
  have h7 := H.h7; have hd1 := H.hd1
  have : log (1 / d) * (log (1 / d) * d) ^ 2 = (log (1 / d) ^ 3 * d) * d := by ring
  have : log (1 / d) ^ 3 * d * d ≤ 1e-8 * b ^ 4 * 1 := by
    have := H.hd
    have : 0 ≤ log (1 / d) ^ 3 * d := by have := H.h6; positivity
    nlinarith
  nlinarith

end StaticHyp

/-- `gapErr` as a function of real variables. -/
noncomputable def gapErrR (T d b h ℓ ρ lam C₁ C₂ : ℝ) : ℝ :=
  2 / b * (48 * (6 / T * (d + ρ + h)) * (12 * (6 / T) * (d + h) / b)
      + 6 / T * h * (12 / T * h)
      + 6 / T * (d + h) * (48 * (12 * (6 / T) * (d + h) / b) + 12 / T * h))
    + h * ((3000 * h + 4 * (6 / T) ^ 3 * (d + h) ^ 3 + 6 * (6 / T) ^ 2 * (d + h) ^ 2 * lam)
      + 5 * (6 * (6 / T) ^ 2 * (d + h) ^ 2 / lam
        + (2 * (6 / T) ^ 3 + 6 * (6 / T) ^ 2) * lam) * h
      + 250 * ((2 * (6 / T) ^ 3 + 6 * (6 / T) ^ 2) / lam) * h ^ 2
      + (C₂ + 2 * C₁) * 250 * (√2 * exp (-(ℓ ^ 2 / (32 * h)))))
    + 2 * h * (2 * (2 * (48 * (C₁ + 1)) / ℓ + 4 * (48 + d) / ℓ ^ 2))
      * (√2 * exp (-(ℓ ^ 2 / (32 * h))))

lemma gapErr_eq {Γ : ℝ} (W : NormWindow Γ) (d b h ℓ ρ lam C₁ C₂ : ℝ) :
    W.gapErr d b h ℓ ρ lam C₁ C₂ = gapErrR W.T d b h ℓ ρ lam C₁ C₂ := rfl

section aux
variable {K T b d h μ : ℝ}

lemma aux_K2μ2 (hKT : K * T = 6) (hμ2 : μ ^ 2 ≤ 1e-11 * d * b * T ^ 2) :
    K ^ 2 * μ ^ 2 ≤ 3.6e-10 * d * b := by
  have : K ^ 2 * μ ^ 2 ≤ K ^ 2 * (1e-11 * d * b * T ^ 2) :=
    mul_le_mul_of_nonneg_left hμ2 (sq_nonneg K)
  have e : K ^ 2 * (1e-11 * d * b * T ^ 2) = 1e-11 * d * b * (K * T) ^ 2 := by ring
  rw [e, hKT] at this; linarith

lemma aux_b3T4 (hb : 0 < b) (hb6 : b ≤ 6) (hT : 0 < T) (hT1 : T ≤ 1) :
    b ^ 3 * T ^ 2 ≤ 216 := by
  have h1 : b ^ 3 ≤ 216 := by have := pow_le_pow_left₀ hb.le hb6 3; norm_num at this; linarith
  have h2 : T ^ 2 ≤ 1 := pow_le_one₀ hT.le hT1
  calc b ^ 3 * T ^ 2 ≤ 216 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 216 := by norm_num

lemma aux_K2h2 (hKT : K * T = 6) (hb : 0 < b) (hb6 : b ≤ 6) (hT : 0 < T) (hT1 : T ≤ 1)
    (hd : 0 ≤ d) (hh2 : h ^ 2 ≤ 1e-11 * d * b ^ 3 * T ^ 4) : K ^ 2 * h ^ 2 ≤ 7.8e-8 * d := by
  have hT2 : 0 < T ^ 2 := by positivity
  have e : K ^ 2 * h ^ 2 * T ^ 2 = 36 * h ^ 2 := by
    rw [show K ^ 2 * h ^ 2 * T ^ 2 = (K * T) ^ 2 * h ^ 2 by ring, hKT]; norm_num
  have hb3 := aux_b3T4 hb hb6 hT hT1
  have h1 : 1e-11 * d * b ^ 3 * T ^ 4 = (1e-11 * d) * (b ^ 3 * T ^ 2) * T ^ 2 := by ring
  have h2 : (1e-11 * d) * (b ^ 3 * T ^ 2) * T ^ 2 ≤ (1e-11 * d) * 216 * T ^ 2 := by
    gcongr
  have : K ^ 2 * h ^ 2 * T ^ 2 ≤ 7.8e-8 * d * T ^ 2 := by rw [e]; nlinarith
  exact le_of_mul_le_mul_right this hT2

lemma aux_Kh (hKT : K * T = 6) (hb : 0 < b) (hb6 : b ≤ 6) (hT : 0 < T) (hT1 : T ≤ 1)
    (hh3 : h ≤ 1e-12 * b ^ 4 * T ^ 4) : K * h ≤ 1e-8 := by
  have e : K * h * T = 6 * h := by rw [mul_right_comm, hKT]
  have hb4 : b ^ 4 ≤ 1296 := by have := pow_le_pow_left₀ hb.le hb6 4; norm_num at this; linarith
  have hT3 : T ^ 3 ≤ 1 := pow_le_one₀ hT.le hT1
  have h1 : 1e-12 * b ^ 4 * T ^ 4 = 1e-12 * (b ^ 4 * T ^ 3) * T := by ring
  have h2 : b ^ 4 * T ^ 3 ≤ 1296 * 1 := mul_le_mul hb4 hT3 (by positivity) (by norm_num)
  have : 6 * h ≤ 6 * (1e-12 * 1296 * T) := by
    rw [h1] at hh3
    have : 1e-12 * (b ^ 4 * T ^ 3) * T ≤ 1e-12 * 1296 * T := by nlinarith
    linarith
  have : K * h * T ≤ 1e-8 * T := by rw [e]; nlinarith
  exact le_of_mul_le_mul_right this hT

lemma aux_Ks (hKT : K * T = 6) (hb : 0 < b) (hb6 : b ≤ 6) (hT : 0 < T) (hT1 : T ≤ 1)
    (hh3 : h ≤ 1e-12 * b ^ 4 * T ^ 4) : K * √h ≤ 1 := by
  have hs : √h ≤ 1e-6 * b ^ 2 * T ^ 2 := by
    rw [show (1e-6 : ℝ) * b ^ 2 * T ^ 2 = √((1e-6 * b ^ 2 * T ^ 2) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt; nlinarith
  have e : K * √h * T = 6 * √h := by rw [mul_right_comm, hKT]
  have hb2 : b ^ 2 ≤ 36 := by nlinarith
  have hTT : T ^ 2 ≤ T := by nlinarith
  have hbT : b ^ 2 * T ^ 2 ≤ 36 * T := mul_le_mul hb2 hTT (by positivity) (by norm_num)
  have : 6 * √h ≤ 1 * T := by nlinarith
  have : K * √h * T ≤ 1 * T := by rw [e]; exact this
  exact le_of_mul_le_mul_right this hT

end aux

set_option maxHeartbeats 2000000 in
/-- The bound `gapErr ≤ d/10`, term by term. -/
theorem gapErrR_le {T d b g h μ ρ lam C₁ C₂ ℓ E : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hb : 0 < b)
    (hb6 : b ≤ 6) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h) (hdg : d + g ≤ 8.4 * h) (hgh : g ≤ 7.4 * h)
    (hμ : μ * (b * T) = h) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 605 * μ) (hlam : lam = √h) (hh1 : h ≤ 1)
    (hC₁0 : 0 ≤ C₁) (hC₁ : C₁ ≤ 11520 / b) (hC₂0 : 0 ≤ C₂) (hC₂ : C₂ ≤ 7.1e7 / b ^ 2)
    (hℓ : ℓ = b / 96) (hE0 : 0 ≤ E) (hEdef : exp (-(ℓ ^ 2 / (32 * g))) = E) (hE : E ≤ 1e-13 * d * b ^ 2)
    (hh2 : h ^ 2 ≤ 1e-11 * d * b ^ 3 * T ^ 4) (hh3 : h ≤ 1e-12 * b ^ 4 * T ^ 4) :
    gapErrR T d b g ℓ ρ lam C₁ C₂ ≤ d / 10 := by
  unfold gapErrR
  rw [hEdef]
  have h12 : 12 / T = 2 * (6 / T) := by ring
  rw [h12]
  have hμ0 : 0 < μ := by
    by_contra hc; push_neg at hc
    have : μ * (b * T) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hbT6 : b * T ≤ 6 := by nlinarith
  have hhμ : h ≤ 6 * μ := by rw [← hμ]; nlinarith
  have hμ2 : μ ^ 2 ≤ 1e-11 * d * b * T ^ 2 := by
    have hpos : 0 < (b * T) ^ 2 := by positivity
    have e : μ ^ 2 * (b * T) ^ 2 = h ^ 2 := by rw [← hμ]; ring
    have : μ ^ 2 * (b * T) ^ 2 ≤ (1e-11 * d * b * T ^ 2) * (b * T) ^ 2 := by
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this hpos
  -- abbreviations
  set K := 6 / T with hK
  have hK0 : 0 < K := by positivity
  have hKT : K * T = 6 := by rw [hK, div_mul_cancel₀ _ hT.ne']
  have hK6 : 6 ≤ K := by rw [hK, le_div_iff₀ hT]; linarith
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hhs : h ≤ √h := by
    have := Real.sqrt_le_sqrt hh1
    nlinarith [Real.mul_self_sqrt hh.le, Real.sqrt_nonneg h]
  -- part A
  have q1 : 12 * K * (d + g) / b ≤ 605 * μ := by
    rw [div_le_iff₀ hb]
    have : 12 * K * (d + g) ≤ 12 * K * (8.4 * h) := by gcongr
    have : 12 * K * (8.4 * h) = 100.8 * (K * T) * μ * b := by rw [← hμ]; ring
    rw [hKT] at this
    nlinarith
  have q2 : d + ρ + g ≤ 656 * μ := by
    have : 8.4 * h ≤ 51 * μ := by linarith
    linarith
  have hb2 : 0 < b ^ 2 := by positivity
  have hq0 : 0 ≤ 12 * K * (d + g) / b := by positivity
  -- the basic small quantities
  have hK2μ := aux_K2μ2 hKT hμ2
  have hK2h2 := aux_K2h2 hKT hb hb6 hT hT1 hd.le hh2
  have hKh := aux_Kh hKT hb hb6 hT hT1 hh3
  have hKs := aux_Ks hKT hb hb6 hT hT1 hh3
  have hg2 : g ≤ 7.4 * h := hgh
  have hdg' : d + g ≤ 8.4 * h := hdg
  -- part A
  have hA : 2 / b * (48 * (K * (d + ρ + g)) * (12 * K * (d + g) / b) + K * g * (2 * K * g)
      + K * (d + g) * (48 * (12 * K * (d + g) / b) + 2 * K * g)) ≤ 2.5e-3 * d := by
    have a1 : 48 * (K * (d + ρ + g)) * (12 * K * (d + g) / b) ≤ 48 * (K * (656 * μ)) * (605 * μ) :=
      mul_le_mul (by gcongr) q1 hq0 (by positivity)
    have a2 : K * g * (2 * K * g) ≤ K * (7.4 * h) * (2 * K * (7.4 * h)) := by gcongr
    have a3 : K * (d + g) * (48 * (12 * K * (d + g) / b) + 2 * K * g)
        ≤ K * (8.4 * h) * (48 * (605 * μ) + 2 * K * (7.4 * h)) := by gcongr
    have hKμ : K * μ ^ 2 ≤ K ^ 2 * μ ^ 2 / 6 := by
      have : 0 ≤ (K - 6) * (K * μ ^ 2) := mul_nonneg (by linarith) (by positivity)
      linarith
    have hKhμ : K * h * μ ≤ K ^ 2 * μ ^ 2 := by
      have : 0 ≤ K * μ * (6 * μ - h) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hK2h : K ^ 2 * h ^ 2 ≤ 36 * (K ^ 2 * μ ^ 2) := by
      have : h ^ 2 ≤ (6 * μ) ^ 2 := pow_le_pow_left₀ hh.le hhμ 2
      have := mul_le_mul_of_nonneg_left this (sq_nonneg K)
      linarith
    have hsum : 48 * (K * (656 * μ)) * (605 * μ) + K * (7.4 * h) * (2 * K * (7.4 * h))
        + K * (8.4 * h) * (48 * (605 * μ) + 2 * K * (7.4 * h)) ≤ 3.43e6 * (K ^ 2 * μ ^ 2) := by
      nlinarith
    have : 2 / b * (48 * (K * (d + ρ + g)) * (12 * K * (d + g) / b) + K * g * (2 * K * g)
        + K * (d + g) * (48 * (12 * K * (d + g) / b) + 2 * K * g))
        ≤ 2 / b * (3.43e6 * (3.6e-10 * d * b)) := by
      gcongr; linarith
    calc _ ≤ 2 / b * (3.43e6 * (3.6e-10 * d * b)) := this
      _ = 2.4696e-3 * d := by field_simp; ring
      _ ≤ 2.5e-3 * d := by nlinarith
  -- part B
  have hl0 : 0 < lam := by rw [hlam]; exact hsh
  have hl1 : lam ≤ 1 := by rw [hlam]; exact hs1
  have hlh : h ≤ lam := by rw [hlam]; exact hhs
  have hlsq : lam * lam = h := by rw [hlam]; exact Real.mul_self_sqrt hh.le
  have hKl : K * lam ≤ 1 := by rw [hlam]; exact hKs
  have hg0 : 0 ≤ g := hg.le
  have hK3 : 2 * K ^ 3 + 6 * K ^ 2 ≤ 3 * K ^ 3 := by
    have : 0 ≤ K ^ 2 * (K - 6) := mul_nonneg (sq_nonneg K) (by linarith)
    nlinarith
  have hK2 : 36 ≤ K ^ 2 := by nlinarith
  have hh2' : h ^ 2 ≤ 2.2e-9 * d := by
    have : 36 * h ^ 2 ≤ K ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg h)
    linarith
  have hKKh : 0 ≤ K ^ 2 * h ^ 2 := by positivity
  have b1 : g * (3000 * g) ≤ 4e-4 * d := by
    have h1 : g * (3000 * g) ≤ 7.4 * h * (3000 * (7.4 * h)) := by gcongr
    have e : 7.4 * h * (3000 * (7.4 * h)) = 164280 * h ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left hh2' (by norm_num : (0 : ℝ) ≤ 164280)]
  have b2 : g * (4 * K ^ 3 * (d + g) ^ 3) ≤ 1e-10 * d := by
    have h1 : g * (4 * K ^ 3 * (d + g) ^ 3) ≤ 7.4 * h * (4 * K ^ 3 * (8.4 * h) ^ 3) := by gcongr
    have e : 7.4 * h * (4 * K ^ 3 * (8.4 * h) ^ 3) = 17544.0384 * ((K * h) * (K ^ 2 * h ^ 2) * h) := by
      ring
    have h2 : (K * h) * (K ^ 2 * h ^ 2) * h ≤ 1e-8 * (7.8e-8 * d) * 1 :=
      mul_le_mul (mul_le_mul hKh hK2h2 hKKh (by norm_num)) hh1 hh.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 17544.0384)]
  have b3 : g * (6 * K ^ 2 * (d + g) ^ 2 * lam) ≤ 3e-4 * d := by
    have h1 : g * (6 * K ^ 2 * (d + g) ^ 2 * lam) ≤ 7.4 * h * (6 * K ^ 2 * (8.4 * h) ^ 2 * 1) := by
      gcongr
    have e : 7.4 * h * (6 * K ^ 2 * (8.4 * h) ^ 2 * 1) = 3132.864 * ((K ^ 2 * h ^ 2) * h) := by ring
    have h2 : (K ^ 2 * h ^ 2) * h ≤ (7.8e-8 * d) * 1 := mul_le_mul hK2h2 hh1 hh.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3132.864)]
  have b45 : g * (5 * (6 * K ^ 2 * (d + g) ^ 2 / lam + (2 * K ^ 3 + 6 * K ^ 2) * lam) * g)
      ≤ 0.01 * d := by
    have i1 : 6 * K ^ 2 * (d + g) ^ 2 / lam ≤ 423.36 * K ^ 2 * h := by
      rw [div_le_iff₀ hl0]
      have : 6 * K ^ 2 * (d + g) ^ 2 ≤ 6 * K ^ 2 * (8.4 * h) ^ 2 := by gcongr
      have : 423.36 * K ^ 2 * h * h ≤ 423.36 * K ^ 2 * h * lam := by gcongr
      nlinarith
    have i2 : (2 * K ^ 3 + 6 * K ^ 2) * lam ≤ 3 * K ^ 3 * lam :=
      mul_le_mul_of_nonneg_right hK3 hl0.le
    have h1 : g * (5 * (6 * K ^ 2 * (d + g) ^ 2 / lam + (2 * K ^ 3 + 6 * K ^ 2) * lam) * g)
        ≤ 7.4 * h * (5 * (423.36 * K ^ 2 * h + 3 * K ^ 3 * lam) * (7.4 * h)) := by
      have : 0 ≤ 6 * K ^ 2 * (d + g) ^ 2 / lam + (2 * K ^ 3 + 6 * K ^ 2) * lam := by positivity
      gcongr
    have e : 7.4 * h * (5 * (423.36 * K ^ 2 * h + 3 * K ^ 3 * lam) * (7.4 * h))
        = 115915.968 * ((K ^ 2 * h ^ 2) * h) + 821.4 * ((K ^ 2 * h ^ 2) * (K * lam)) := by ring
    have h2 : (K ^ 2 * h ^ 2) * h ≤ (7.8e-8 * d) * 1 := mul_le_mul hK2h2 hh1 hh.le (by positivity)
    have h3 : (K ^ 2 * h ^ 2) * (K * lam) ≤ (7.8e-8 * d) * 1 :=
      mul_le_mul hK2h2 hKl (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 115915.968),
      mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 821.4)]
  have b6 : g * (250 * ((2 * K ^ 3 + 6 * K ^ 2) / lam) * g ^ 2) ≤ 0.025 * d := by
    have h1 : g * (250 * ((2 * K ^ 3 + 6 * K ^ 2) / lam) * g ^ 2)
        ≤ 7.4 * h * (250 * (3 * K ^ 3 / lam) * (7.4 * h) ^ 2) := by gcongr
    have e0 : 7.4 * h * (250 * (3 * K ^ 3 / lam) * (7.4 * h) ^ 2) = 303918 * K ^ 3 * (h ^ 3 / lam) := by
      ring
    have e1 : h ^ 3 / lam = h ^ 2 * lam := by
      rw [div_eq_iff hl0.ne', ← hlsq]; ring
    have e : 7.4 * h * (250 * (3 * K ^ 3 / lam) * (7.4 * h) ^ 2)
        = 303918 * ((K ^ 2 * h ^ 2) * (K * lam)) := by rw [e0, e1]; ring
    have h3 : (K ^ 2 * h ^ 2) * (K * lam) ≤ (7.8e-8 * d) * 1 :=
      mul_le_mul hK2h2 hKl (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 303918)]
  have hs2 : √2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hEb : E ≤ 1e-13 * d * b ^ 2 := hE
  have hC12 : C₂ + 2 * C₁ ≤ 7.12e7 / b ^ 2 := by
    have : 2 * C₁ ≤ 138240 / b ^ 2 := by
      have : 2 * (11520 / b) ≤ 138240 / b ^ 2 := by
        have e : 2 * (11520 / b) = 23040 * b / b ^ 2 := by field_simp; ring
        rw [e]; exact div_le_div_of_nonneg_right (by nlinarith) hb2.le
      linarith
    have : C₂ + 2 * C₁ ≤ 7.1e7 / b ^ 2 + 138240 / b ^ 2 := by linarith
    have e : 7.1e7 / b ^ 2 + 138240 / b ^ 2 ≤ 7.12e7 / b ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hb2.le
    linarith
  have b7 : g * ((C₂ + 2 * C₁) * 250 * (√2 * E)) ≤ 0.021 * d := by
    have h1 : g * ((C₂ + 2 * C₁) * 250 * (√2 * E)) ≤ 7.4 * 1 * (7.12e7 / b ^ 2 * 250 * (1.5 * E)) := by
      gcongr; linarith
    have e : 7.4 * 1 * (7.12e7 / b ^ 2 * 250 * (1.5 * E)) = 1.9758e11 * (E / b ^ 2) := by ring
    have h2 : E / b ^ 2 ≤ 1e-13 * d := by rw [div_le_iff₀ hb2]; linarith
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1.9758e11)]
  -- part C
  have hC : 2 * g * (2 * (2 * (48 * (C₁ + 1)) / ℓ + 4 * (48 + d) / ℓ ^ 2)) * (√2 * E) ≤ 6e-4 * d := by
    subst hℓ
    have hd9 : d ≤ 9 := by linarith
    have i1 : 2 * (48 * (C₁ + 1)) / (b / 96) ≤ 1.0623e8 / b ^ 2 := by
      have hC1' : C₁ + 1 ≤ 11526 / b := by
        have : 1 ≤ 6 / b := by rw [le_div_iff₀ hb]; linarith
        have : 11520 / b + 6 / b = 11526 / b := by ring
        linarith
      rw [show 2 * (48 * (C₁ + 1)) / (b / 96) = 9216 * (C₁ + 1) / b by field_simp; ring]
      rw [div_le_div_iff₀ hb hb2]
      have := mul_le_mul_of_nonneg_left hC1' (by norm_num : (0 : ℝ) ≤ 9216)
      rw [le_div_iff₀ hb] at hC1'
      nlinarith
    have i2 : 4 * (48 + d) / (b / 96) ^ 2 ≤ 2.1e6 / b ^ 2 := by
      rw [div_pow, show 4 * (48 + d) / (b ^ 2 / 96 ^ 2) = 36864 * (48 + d) / b ^ 2 by field_simp; norm_num]
      gcongr; nlinarith
    have h1 : 2 * g * (2 * (2 * (48 * (C₁ + 1)) / (b / 96) + 4 * (48 + d) / (b / 96) ^ 2)) * (√2 * E)
        ≤ 2 * (7.4 * 1) * (2 * (1.0623e8 / b ^ 2 + 2.1e6 / b ^ 2)) * (1.5 * E) := by
      have : 0 ≤ 2 * (48 * (C₁ + 1)) / (b / 96) + 4 * (48 + d) / (b / 96) ^ 2 := by positivity
      gcongr; linarith
    have e : 2 * (7.4 * 1) * (2 * (1.0623e8 / b ^ 2 + 2.1e6 / b ^ 2)) * (1.5 * E)
        = 4.809852e9 * (E / b ^ 2) := by ring
    have h2 : E / b ^ 2 ≤ 1e-13 * d := by rw [div_le_iff₀ hb2]; linarith
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4.809852e9)]
  have eB : g * (3000 * g + 4 * K ^ 3 * (d + g) ^ 3 + 6 * K ^ 2 * (d + g) ^ 2 * lam +
      5 * (6 * K ^ 2 * (d + g) ^ 2 / lam + (2 * K ^ 3 + 6 * K ^ 2) * lam) * g +
      250 * ((2 * K ^ 3 + 6 * K ^ 2) / lam) * g ^ 2 + (C₂ + 2 * C₁) * 250 * (√2 * E))
      = g * (3000 * g) + g * (4 * K ^ 3 * (d + g) ^ 3) + g * (6 * K ^ 2 * (d + g) ^ 2 * lam)
        + g * (5 * (6 * K ^ 2 * (d + g) ^ 2 / lam + (2 * K ^ 3 + 6 * K ^ 2) * lam) * g)
        + g * (250 * ((2 * K ^ 3 + 6 * K ^ 2) / lam) * g ^ 2)
        + g * ((C₂ + 2 * C₁) * 250 * (√2 * E)) := by ring
  rw [eB]
  linarith


namespace StaticHyp
variable {d b h T : ℝ} (H : StaticHyp d b h T)
include H

lemma exp_bound {g : ℝ} (hg : 0 < g) (hgh : g ≤ exp 2 * h) :
    exp (-((b / 96) ^ 2 / (32 * g))) ≤ 1e-13 * d * b ^ 2 := by
  refine le_trans (Real.exp_le_exp.2 ?_) H.h5
  rw [neg_le_neg_iff, div_pow, div_div]
  have hb2 : 0 < b ^ 2 := by have := H.hb; positivity
  rw [div_le_div_iff₀ (by have := H.hh; positivity) (by positivity)]
  nlinarith [exp_pos 2]

lemma gapE {g : ℝ} (hg : 0 < g) (hgh : g ≤ exp 2 * h) :
    gapErrR T d b g (b / 96) (72 * (d + exp 2 * h) / (b * T)) √h (120 / (b / 96))
      (7680 / (b / 96) ^ 2) ≤ d / 10 := by
  have he := e2_lt H
  have hg74 : g ≤ 7.4 * h := by nlinarith [H.hh]
  refine gapErrR_le H.hT H.hT1 H.hb H.hb6 H.hd hg H.hh (by linarith [H.hdh]) hg74
    (μ := h / (b * T)) (by field_simp [H.hb.ne', H.hT.ne']) H.rho_pos.le H.rho_le rfl
    (by have := H.h_le_one; linarith) (by have := H.hb; positivity) (le_of_eq (by field_simp; norm_num))
    (by have := H.hb; positivity) ?_ rfl (Real.exp_pos _).le rfl (H.exp_bound hg hgh) H.h4 H.h3
  have hb2 : 0 < b ^ 2 := by have := H.hb; positivity
  rw [div_pow, show 7680 / (b ^ 2 / 96 ^ 2) = 70778880 / b ^ 2 by field_simp; norm_num]
  exact div_le_div_of_nonneg_right (by norm_num) hb2.le

set_option maxHeartbeats 2000000 in
lemma hsmall :
    (1 / 2 * d * 768 * √(π / (1 / (4 * (exp 2 * h))))
      + 48 * 768 * (2 / (exp 1 * (1 / (4 * (exp 2 * h)))) * √(π / (1 / (4 * (exp 2 * h)) / 2)))) / b
      + 4 * (6 * (b / 96) + 3 + d) / (b / 96) ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2)
        * (2 * (b / 96))
      ≤ 1 / 10 * d * √(π / h) := by
  have hh := H.hh
  have hb := H.hb
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsq : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hpq : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have he2 : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have he0 := exp_pos 1
  -- the square roots
  have r1 : √(π / (1 / (4 * (exp 2 * h)))) = 2 * exp 1 * √π * √h := by
    have e1 : π / (1 / (4 * (exp 2 * h))) = π * (4 * (exp 2 * h)) := by
      rw [one_div, div_inv_eq_mul]
    have e2 : (2 * exp 1 * √π * √h) ^ 2 = π * (4 * (exp 2 * h)) := by
      rw [mul_pow, mul_pow, mul_pow, hsq, hpq, he2]; ring
    rw [e1, ← e2]
    exact Real.sqrt_sq (by positivity)
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r2 : √(π / (1 / (4 * (exp 2 * h)) / 2)) = 2 * √2 * exp 1 * √π * √h := by
    have e1 : π / (1 / (4 * (exp 2 * h)) / 2) = π * (2 * (4 * (exp 2 * h))) := by
      rw [div_div, one_div, div_inv_eq_mul]
      ring
    have e2 : (2 * √2 * exp 1 * √π * √h) ^ 2 = π * (2 * (4 * (exp 2 * h))) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq, hpq, s2, he2]; ring
    rw [e1, ← e2]
    exact Real.sqrt_sq (by positivity)
  have r3 : √(π / h) = √π / √h := Real.sqrt_div' π hh.le
  have r4 : 2 / (exp 1 * (1 / (4 * (exp 2 * h)))) = 8 * exp 1 * h := by
    rw [he2, div_eq_iff (by positivity)]
    field_simp; norm_num
  rw [r1, r2, r3, r4]
  -- the exponential term
  have hexp : exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2) ≤ 1e-13 * d * b ^ 2 := by
    refine le_trans (Real.exp_le_exp.2 ?_) H.h5
    have e : 1 / (4 * (exp 2 * h)) * (b / 96 / 2) ^ 2 = 2 * (b ^ 2 / (294912 * exp 2 * h)) := by
      field_simp; ring
    have : 0 ≤ b ^ 2 / (294912 * exp 2 * h) := by positivity
    rw [neg_mul, e]; linarith
  have hd9 : d ≤ 1 := H.hd1
  have hb6 := H.hb6
  have t3 : 4 * (6 * (b / 96) + 3 + d) / (b / 96) ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2)
      * (2 * (b / 96)) ≤ 1e-8 * d := by
    have e : 4 * (6 * (b / 96) + 3 + d) / (b / 96) ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2)
        * (2 * (b / 96)) = 768 * (6 * (b / 96) + 3 + d) * exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2) / b := by
      field_simp; ring
    rw [e, div_le_iff₀ hb]
    have : 6 * (b / 96) + 3 + d ≤ 5 := by linarith
    have hx0 := (Real.exp_pos (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2)).le
    have : 768 * (6 * (b / 96) + 3 + d) * exp (-(1 / (4 * (exp 2 * h))) * (b / 96 / 2) ^ 2)
        ≤ 768 * 5 * (1e-13 * d * b ^ 2) := by
      have : 0 ≤ 6 * (b / 96) + 3 + d := by have := H.hd; positivity
      gcongr
    have : b ^ 2 ≤ 6 * b := by nlinarith
    nlinarith [H.hd]
  -- the first two terms
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.mpr (by have := H.h_le_one; linarith)
  have s2' : √2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- multiply through by `√h b`
  have key : (1 / 2 * d * 768 * (2 * exp 1 * √π * √h)
      + 48 * 768 * (8 * exp 1 * h * (2 * √2 * exp 1 * √π * √h))) / b * √h
      ≤ (1 / 15) * d * √π := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    have h1 : 1 / 2 * d * 768 * (2 * exp 1 * √π * √h) * √h = 768 * exp 1 * √π * (d * h) := by
      rw [show 1 / 2 * d * 768 * (2 * exp 1 * √π * √h) * √h = 768 * exp 1 * √π * d * (√h * √h) by ring,
        Real.mul_self_sqrt hh.le]; ring
    have h2 : 48 * 768 * (8 * exp 1 * h * (2 * √2 * exp 1 * √π * √h)) * √h
        = 589824 * √2 * exp 1 ^ 2 * √π * h ^ 2 := by
      rw [show 48 * 768 * (8 * exp 1 * h * (2 * √2 * exp 1 * √π * √h)) * √h
        = 589824 * √2 * exp 1 ^ 2 * √π * h * (√h * √h) by ring, Real.mul_self_sqrt hh.le]; ring
    rw [add_mul, h1, h2]
    have hdh : d * h ≤ d * (1e-12 * 1296 * b) := by
      have : h ≤ 1e-12 * 1296 * b := by
        have := H.h3
        have : b ^ 4 * T ^ 4 ≤ 1296 * b := by
          have hb3 : b ^ 3 ≤ 216 := by
            have := pow_le_pow_left₀ hb.le hb6 3; norm_num at this; linarith
          have hT4 : T ^ 4 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
          have : b ^ 4 * T ^ 4 ≤ b ^ 4 := by nlinarith [pow_pos hb 4, pow_pos H.hT 4]
          nlinarith [pow_pos hb 3]
        nlinarith
      exact mul_le_mul_of_nonneg_left this H.hd.le
    have hh2 : h ^ 2 ≤ 1e-11 * d * (36 * b) := by
      have := H.h4
      have : b ^ 3 * T ^ 4 ≤ 36 * b := by
        have : b ^ 2 ≤ 36 := by nlinarith
        have hT4 : T ^ 4 ≤ 1 := pow_le_one₀ H.hT.le H.hT1
        nlinarith [pow_pos H.hT 4, pow_pos hb 3, sq_nonneg b]
      nlinarith [H.hd]
    have ee : exp 1 ^ 2 < 7.4 := by nlinarith
    have c1a : 768 * exp 1 * √π * (d * h) ≤ 768 * 2.72 * √π * (d * h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : exp 1 ≤ 2.72) (by norm_num)) hsp.le)
        (by have := H.hd; positivity)
    have c1b : 768 * 2.72 * √π * (d * h) ≤ 768 * 2.72 * √π * (d * (1e-12 * 1296 * b)) :=
      mul_le_mul_of_nonneg_left hdh (by positivity)
    have c1 := c1a.trans c1b
    have c2 : 589824 * √2 * exp 1 ^ 2 * √π * h ^ 2 ≤ 589824 * 1.5 * 7.4 * √π * (1e-11 * d * (36 * b)) := by
      gcongr
    have : 0 ≤ √π * d * b := by have := H.hd; positivity
    linarith
  -- conclude
  have hmain : (1 / 2 * d * 768 * (2 * exp 1 * √π * √h)
      + 48 * 768 * (8 * exp 1 * h * (2 * √2 * exp 1 * √π * √h))) / b ≤ (1 / 15) * d * (√π / √h) := by
    rw [mul_div_assoc', le_div_iff₀ hsh]; exact key
  have hlast : 1e-8 * d ≤ (1 / 30) * d * (√π / √h) := by
    have : 1 ≤ √π / √h := by rw [le_div_iff₀ hsh]; linarith
    nlinarith [H.hd]
  linarith

end StaticHyp

namespace NormWindow
variable {Γ : ℝ} (W : NormWindow Γ)

/-- **The static hypotheses of `prop:noopen` hold**: in normal form at the centre, with the
primitive smallness conditions, an `NOStatic` exists, with the given `d, b, h` and
`R = d log(1/d)/b`. -/
noncomputable def mkStatic {d b h : ℝ} (H : StaticHyp d b h W.T)
    (hψ0 : W.ψ (0, 0) = -((d : ℂ) * Complex.I)) (hψ'0 : pξ W.ψ (0, 0) = (b : ℂ)) : NOStatic W where
  d := d
  b := b
  h := h
  ℓ := b / 96
  ρ := 72 * (d + exp 2 * h) / (b * W.T)
  lam := √h
  C₁ := 120 / (b / 96)
  C₂ := 7680 / (b / 96) ^ 2
  R := log (1 / d) * d / b
  χ := cutχ (b / 96)
  χ' := cutχ' (b / 96)
  χ'' := cutχ'' (b / 96)
  hd := H.hd
  hb := H.hb
  hh := H.hh
  hhT := H.hhT
  hℓ := by have := H.hb; positivity
  hℓ2 := H.hℓ2
  hρ := H.rho_pos
  hρ2 := H.hρ2
  hlam := Real.sqrt_pos.2 H.hh
  hC₁ := by have := H.hb; positivity
  hC₂ := by have := H.hb; positivity
  hχ := hasDerivAt_cutχ
  hχ' := hasDerivAt_cutχ'
  hcχ'' := continuous_cutχ''
  hχ0 := fun y => (cutχ_bounds y).1
  hχ1 := fun y => (cutχ_bounds y).2
  hC₁b := cutχ'_le (by have := H.hb; positivity)
  hC₂b := cutχ''_le (by have := H.hb; positivity)
  hχin := fun y hy => cutχ_flat (by have := H.hb; positivity) hy
  hχone := fun y hy => cutχ_one (by have := H.hb; positivity) hy
  hχout := fun y hy => cutχ_zero (by have := H.hb; positivity) hy
  hψ0 := hψ0
  hψ'0 := hψ'0
  hs1 := H.hs1
  hs2 := H.hs2
  hs3 := le_of_eq H.hs3
  hE1 := by
    rw [gapErr_eq]
    exact H.gapE H.hh (by nlinarith [Real.one_le_exp (zero_le_two (α := ℝ)), H.hh])
  hE2 := by
    rw [gapErr_eq]
    exact H.gapE (by have := H.hh; positivity) le_rfl
  hℓA := by linarith
  hwin := H.hwin
  hsmall := H.hsmall
  hgap := H.hgap
  hδ := H.hδ
  hΞ := H.hΞ
  hδΞ := H.hδΞ
  hpar3 := H.hpar3
  hd1 := H.hd1
  hL96 := H.h6
  hε := H.hε
  hlb := H.hlb
  hWb := H.h8
  haR := le_rfl
  hRℓ := H.hRℓ
  hR := H.hR

end NormWindow

end Untwisting
