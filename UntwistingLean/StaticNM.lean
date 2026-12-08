import UntwistingLean.StaticExist

/-!
# The primitive static conditions from the setting (NM)

For `b ≥ Γ^{-P}`, `b ≤ 6`, `0 < d ≤ Γ^{-N}`, `T ∈ [1/(300 log Γ), 1]` and a horizon
`√d Γ^{-(C+1)} ≤ h ≤ √d Γ^{-C}`, with `P ≥ 0`, `C ≥ 4P + 3`, `N ≥ 2C + 2` and `Γ ≥ 10²⁷`, all nine
conditions of `StaticHyp` hold (`staticHyp_of_NM`). With `mkStatic` this gives the static
hypotheses of `prop:noopen` in the setting of the paper (`C = C_*`, the horizon `H₂ = √d Γ^{-C_*}`).
-/

open Real

namespace Untwisting

section
variable {G : ℝ}

lemma rp_mul (hG : 0 < G) (x y : ℝ) : G ^ (-x) * G ^ (-y) = G ^ (-(x + y)) := by
  rw [← Real.rpow_add hG]; ring_nf

lemma rp_anti (hG : 1 ≤ G) {x y : ℝ} (h : x ≤ y) : G ^ (-y) ≤ G ^ (-x) :=
  Real.rpow_le_rpow_of_exponent_le hG (by linarith)

lemma rp_pos (hG : 0 < G) (x : ℝ) : 0 < G ^ (-x) := Real.rpow_pos_of_pos hG _

lemma rp_pow (hG : 0 < G) (x : ℝ) (n : ℕ) : (G ^ (-x)) ^ n = G ^ (-(n * x)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]; ring_nf

lemma rp_one (hG : 0 < G) : G ^ (-(1 : ℝ)) = 1 / G := by
  rw [Real.rpow_neg hG.le, Real.rpow_one, one_div]

lemma rp_sqrt (hG : 0 < G) (x : ℝ) : √(G ^ (-x)) = G ^ (-(x / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hG.le]; ring_nf

end

lemma aux_h9 {P C G d h b : ℝ} (hG0 : 0 < G) (hG1 : 1 ≤ G) (hd : 0 < d) (hd1 : d ≤ 1) (hhpos : 0 < h)
    (hh1 : h ≤ √d * G ^ (-C)) (hP : 0 ≤ P) (hC : 4 * P + 3 ≤ C)
    (hstep : ∀ x : ℝ, G ^ (-(x + 1)) ≤ 1e-27 * G ^ (-x)) (hbpos : 0 < b) (hb : G ^ (-P) ≤ b)
    (hL96 : 96 ≤ log (1 / d)) : √h * (log (1 / d) + 3) ≤ 1e-4 * b := by
  have hl12 : log (1 / d) ≤ 12 * (1 / d) ^ (1 / 12 : ℝ) := by
    have := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1 / 12)
    have e : (1 / d) ^ (1 / 12 : ℝ) / (1 / 12) = 12 * (1 / d) ^ (1 / 12 : ℝ) := by ring
    linarith
  have hsh : √h ≤ d ^ (1 / 4 : ℝ) * G ^ (-(C / 2)) := by
    have e : √(√d * G ^ (-C)) = d ^ (1 / 4 : ℝ) * G ^ (-(C / 2)) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), rp_sqrt hG0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hd.le]
      norm_num
    rw [← e]; exact Real.sqrt_le_sqrt hh1
  have hprod : d ^ (1 / 4 : ℝ) * (1 / d) ^ (1 / 12 : ℝ) ≤ 1 := by
    rw [Real.div_rpow zero_le_one hd.le, Real.one_rpow, mul_one_div,
      div_le_one (Real.rpow_pos_of_pos hd _)]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hC2 : G ^ (-(C / 2)) ≤ 1e-27 * G ^ (-P) := (rp_anti hG1 (by linarith)).trans (hstep P)
  have h3 : log (1 / d) + 3 ≤ 2 * (12 * (1 / d) ^ (1 / 12 : ℝ)) := by linarith
  have hq0 : 0 ≤ (1 / d) ^ (1 / 12 : ℝ) := by positivity
  have hd4 : 0 ≤ d ^ (1 / 4 : ℝ) := by positivity
  have hg0 : 0 ≤ G ^ (-(C / 2)) := (rp_pos hG0 _).le
  calc √h * (log (1 / d) + 3)
      ≤ (d ^ (1 / 4 : ℝ) * G ^ (-(C / 2))) * (2 * (12 * (1 / d) ^ (1 / 12 : ℝ))) :=
        mul_le_mul hsh h3 (by linarith) (by positivity)
    _ = 24 * (d ^ (1 / 4 : ℝ) * (1 / d) ^ (1 / 12 : ℝ)) * G ^ (-(C / 2)) := by ring
    _ ≤ 24 * 1 * (1e-27 * G ^ (-P)) := by gcongr
    _ ≤ 1e-4 * b := by have := rp_pos hG0 P; linarith

theorem staticHyp_of_NM {P C N G d b h T : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 3 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hG : 1e27 ≤ G) (hb : G ^ (-P) ≤ b) (hb6 : b ≤ 6) (hd : 0 < d) (hdN : d ≤ G ^ (-N))
    (hT0 : 1 / (300 * log G) ≤ T) (hT1 : T ≤ 1) (hh0 : √d * G ^ (-(C + 1)) ≤ h)
    (hh1 : h ≤ √d * G ^ (-C)) : StaticHyp d b h T := by
  have hG0 : 0 < G := by linarith
  have hG1 : 1 ≤ G := by linarith
  have hlogG : log G ≤ G := by have := Real.log_le_sub_one_of_pos hG0; linarith
  have hlog0 : 0 < log G := Real.log_pos (by linarith)
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT0
  have hTG : 1 / (300 * G) ≤ T := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hT0
  have hT4 : G ^ (-(4 : ℝ)) / 8.1e9 ≤ T ^ 4 := by
    have h1 : (1 / (300 * G)) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hTG 4
    have e : (1 / (300 * G)) ^ 4 = G ^ (-(4 : ℝ)) / 8.1e9 := by
      rw [Real.rpow_neg hG0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp; norm_num
    rw [← e]; exact h1
  have hg1 : 1 / G ≤ 1e-27 := by rw [div_le_iff₀ hG0]; linarith
  have hgP : 0 < G ^ (-P) := rp_pos hG0 P
  have hbpos : 0 < b := lt_of_lt_of_le hgP hb
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hsdN : √d ≤ G ^ (-(N / 2)) := by
    rw [← rp_sqrt hG0]; exact Real.sqrt_le_sqrt hdN
  have hd1 : d ≤ 1 := hdN.trans (Real.rpow_le_one_of_one_le_of_nonpos hG1 (by linarith))
  have hhpos : 0 < h := lt_of_lt_of_le (mul_pos hsd (rp_pos hG0 _)) hh0
  -- `b^n ≥ Γ^{-nP}`
  have hbn : ∀ n : ℕ, G ^ (-(n * P)) ≤ b ^ n := fun n => by
    rw [← rp_pow hG0]; exact pow_le_pow_left₀ hgP.le hb n
  have hb3 : G ^ (-(3 * P)) ≤ b ^ 3 := by have := hbn 3; push_cast at this; exact this
  have hb4 : G ^ (-(4 * P)) ≤ b ^ 4 := by have := hbn 4; push_cast at this; exact this
  have hb6n : G ^ (-(6 * P)) ≤ b ^ 6 := by have := hbn 6; push_cast at this; exact this
  have hG4 : 0 < G ^ (-(4 : ℝ)) := rp_pos hG0 _
  -- `G^{-(x+1)} ≤ 10⁻²⁷ G^{-x}`
  have hstep : ∀ x : ℝ, G ^ (-(x + 1)) ≤ 1e-27 * G ^ (-x) := fun x => by
    rw [← rp_mul hG0, rp_one hG0]
    have := rp_pos hG0 x
    nlinarith
  -- the `log(1/d)` bounds
  set L := log (1 / d) with hL
  have hNlog : N * log G ≤ L := by
    rw [hL, ← Real.log_rpow hG0]
    apply Real.log_le_log (Real.rpow_pos_of_pos hG0 N)
    rw [le_div_iff₀ hd]
    calc G ^ N * d ≤ G ^ N * G ^ (-N) := mul_le_mul_of_nonneg_left hdN (by positivity)
      _ = 1 := by rw [← Real.rpow_add hG0]; simp
  have hlog12 : 12 ≤ log G := by
    have : exp 12 ≤ G := by
      have h3 : exp 12 < 3 ^ 12 := by
        have := Real.exp_one_lt_d9
        calc exp 12 = exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 12 := by gcongr; linarith
      linarith [show (3 : ℝ) ^ 12 ≤ 1e27 by norm_num]
    rw [Real.le_log_iff_exp_le hG0]; exact this
  have hN8 : 8 ≤ N := by linarith
  have hL96 : 96 ≤ L := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  refine ⟨hd, hbpos, hb6, hT, hT1, hhpos, ?_, ?_, ?_, ?_, hL96, ?_, ?_, ?_⟩
  · -- `d ≤ h`
    calc d = √d * √d := (Real.mul_self_sqrt hd.le).symm
      _ ≤ √d * G ^ (-(C + 1)) := by
          gcongr; exact hsdN.trans (rp_anti hG1 (by linarith))
      _ ≤ h := hh0
  · -- `h ≤ 10⁻¹² b⁴ T⁴`
    have h1 : h ≤ G ^ (-(4 * P + 4 + 1)) := by
      calc h ≤ √d * G ^ (-C) := hh1
        _ ≤ G ^ (-(N / 2)) * G ^ (-C) := by gcongr
        _ = G ^ (-(N / 2 + C)) := rp_mul hG0 _ _
        _ ≤ G ^ (-(4 * P + 4 + 1)) := rp_anti hG1 (by linarith)
    have h2 := hstep (4 * P + 4)
    have h3 : G ^ (-(4 * P + 4)) = G ^ (-(4 * P)) * G ^ (-(4 : ℝ)) := (rp_mul hG0 _ _).symm
    have h4 : G ^ (-(4 * P)) * (G ^ (-(4 : ℝ)) / 8.1e9) ≤ b ^ 4 * T ^ 4 :=
      mul_le_mul hb4 hT4 (by positivity) (by positivity)
    have h5 : G ^ (-(4 * P + 4)) / 8.1e9 ≤ b ^ 4 * T ^ 4 := by rw [h3]; linarith [h4]
    have h6 : 0 ≤ b ^ 4 * T ^ 4 := by positivity
    linarith
  · -- `h² ≤ 10⁻¹¹ d b³ T⁴`
    have h1 : h ^ 2 ≤ d * G ^ (-(3 * P + 4 + 1)) := by
      have : h ^ 2 ≤ (√d * G ^ (-C)) ^ 2 := pow_le_pow_left₀ hhpos.le hh1 2
      rw [mul_pow, Real.sq_sqrt hd.le, rp_pow hG0] at this
      refine this.trans (mul_le_mul_of_nonneg_left (rp_anti hG1 ?_) hd.le)
      push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left (hstep (3 * P + 4)) hd.le
    have h3 : G ^ (-(3 * P + 4)) = G ^ (-(3 * P)) * G ^ (-(4 : ℝ)) := (rp_mul hG0 _ _).symm
    have h4 : G ^ (-(3 * P)) * (G ^ (-(4 : ℝ)) / 8.1e9) ≤ b ^ 3 * T ^ 4 :=
      mul_le_mul hb3 hT4 (by positivity) (by positivity)
    have h5 : G ^ (-(3 * P + 4)) / 8.1e9 ≤ b ^ 3 * T ^ 4 := by rw [h3]; linarith [h4]
    have h6 := mul_le_mul_of_nonneg_left h5 hd.le
    have h7 : 0 ≤ d * (b ^ 3 * T ^ 4) := by positivity
    have e1 : d * (G ^ (-(3 * P + 4)) / 8.1e9) = d * G ^ (-(3 * P + 4)) / 8.1e9 := by ring
    have e2 : 1e-11 * d * b ^ 3 * T ^ 4 = 1e-11 * (d * (b ^ 3 * T ^ 4)) := by ring
    rw [e2]
    have : d * (1e-27 * G ^ (-(3 * P + 4))) = 1e-27 * (d * G ^ (-(3 * P + 4))) := by ring
    linarith
  · -- the exponential condition
    set x := b ^ 2 / (294912 * exp 2 * h) with hx
    have hx0 : 0 < x := by positivity
    have hex : exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
      have := Real.quadratic_le_exp_of_nonneg hx0.le
      have : 0 ≤ 1 + x := by linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    refine hex.trans ?_
    have he : exp 2 < 7.4 := by
      have := Real.exp_one_lt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [exp_pos 1]
    have e1 : 2 / x ^ 2 = 2 * (294912 * exp 2) ^ 2 * h ^ 2 / b ^ 4 := by
      rw [hx]; field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have hh2 : h ^ 2 ≤ d * G ^ (-(6 * P + 1)) := by
      have : h ^ 2 ≤ (√d * G ^ (-C)) ^ 2 := pow_le_pow_left₀ hhpos.le hh1 2
      rw [mul_pow, Real.sq_sqrt hd.le, rp_pow hG0] at this
      refine this.trans (mul_le_mul_of_nonneg_left (rp_anti hG1 ?_) hd.le)
      push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left (hstep (6 * P)) hd.le
    have hc : 2 * (294912 * exp 2) ^ 2 ≤ 1e13 := by
      have : (294912 * exp 2) ^ 2 ≤ (294912 * 7.4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hh3 : h ^ 2 ≤ 1e-27 * (d * G ^ (-(6 * P))) := by
      have : d * (1e-27 * G ^ (-(6 * P))) = 1e-27 * (d * G ^ (-(6 * P))) := by ring
      linarith
    have hX : d * G ^ (-(6 * P)) ≤ d * b ^ 6 := mul_le_mul_of_nonneg_left hb6n hd.le
    have hh20 : 0 ≤ h ^ 2 := sq_nonneg h
    have t1 : 2 * (294912 * exp 2) ^ 2 * h ^ 2 ≤ 1e13 * h ^ 2 := mul_le_mul_of_nonneg_right hc hh20
    have e2 : 1e-13 * d * b ^ 2 * b ^ 4 = 1e-13 * (d * b ^ 6) := by ring
    rw [e2]
    linarith
  · -- `L³ d ≤ 10⁻⁸ b⁴`
    have hl6 : L ≤ 6 * (1 / d) ^ (1 / 6 : ℝ) := by
      have := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1 / 6)
      rw [hL]; linarith [show (1 / d) ^ (1 / 6 : ℝ) / (1 / 6) = 6 * (1 / d) ^ (1 / 6 : ℝ) by ring]
    have hL3 : L ^ 3 ≤ 216 * (1 / √d) := by
      have := pow_le_pow_left₀ hL0 hl6 3
      have e : (6 * (1 / d) ^ (1 / 6 : ℝ)) ^ 3 = 216 * (1 / √d) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 / d) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity),
          Real.sqrt_eq_rpow, Real.div_rpow zero_le_one hd.le, Real.one_rpow]
        norm_num
      linarith
    have : L ^ 3 * d ≤ 216 * √d := by
      calc L ^ 3 * d ≤ 216 * (1 / √d) * d := mul_le_mul_of_nonneg_right hL3 hd.le
        _ = 216 * √d := by
            field_simp
            rw [Real.sq_sqrt hd.le]
    have h1 : √d ≤ 1e-27 * G ^ (-((4 : ℕ) * P)) := by
      refine hsdN.trans ((rp_anti hG1 ?_).trans (hstep _))
      push_cast; linarith
    have hb4 := hbn 4
    nlinarith
  · -- `log(3.42(b + 48/b)) ≤ L`
    apply Real.log_le_log (by positivity)
    have hgPinv : G ^ (-P) * G ^ P = 1 := by rw [← Real.rpow_add hG0]; simp
    have hGP : 1 ≤ G ^ P := Real.one_le_rpow hG1 hP
    have h48 : 48 / b ≤ 48 * G ^ P := by
      rw [div_le_iff₀ hbpos]
      have : 1 ≤ b * G ^ P := by
        calc (1 : ℝ) = G ^ (-P) * G ^ P := hgPinv.symm
          _ ≤ b * G ^ P := mul_le_mul_of_nonneg_right hb (by positivity)
      linarith
    have hdinv : G * G ^ P ≤ 1 / d := by
      rw [le_div_iff₀ hd]
      have : G * G ^ P = G ^ (P + 1) := by rw [Real.rpow_add hG0, Real.rpow_one]; ring
      rw [this]
      calc G ^ (P + 1) * d ≤ G ^ (P + 1) * G ^ (-N) := mul_le_mul_of_nonneg_left hdN (by positivity)
        _ = G ^ (-(N - (P + 1))) := by rw [← Real.rpow_add hG0]; ring_nf
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hG1 (by linarith)
    have h185 : 185 * G ^ P ≤ G * G ^ P := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb48 : 0 < 48 / b := by positivity
    linarith
  · exact aux_h9 hG0 hG1 hd hd1 hhpos hh1 hP hC hstep hbpos hb hL96

end Untwisting
