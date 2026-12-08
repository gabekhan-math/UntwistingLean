import UntwistingLean.Doubling

/-!
# thm:IE, part 1: the Bernstein–Shi argument

`ShiData C` packages periodic functions `F i ≥ 0` on `ℝ × [0, 1]` (in the application,
`F i = |∇^i k|²` after the parabolic rescaling `M = 1`, `t₀ = 0`), with `F 0 ≤ 1`, arclength
derivatives in a material coordinate (`∂_x F = ν F'`, `∂_x F' = ν F''`, so `∂_s² F = F''`), and the
evolution inequalities of lem:evol,
`∂_t F_i ≤ ∂_s² F_i - 2 F_{i+1} + C_i √F_i Σ_{a+b+c=i} √F_a √F_b √F_c`.

`shi_estimate`: for every `j` there is `K_j`, depending only on `C` and `j`, with
`t^j F_j ≤ K_j` on `(0, 1]`. Proof as in the paper: induction on `j`, the weighted sum
`G = Σ_{i ≤ j} β_i t^i F_i` with `β_j = 1`, `2β_{i-1} ≥ A_i β_i`, which satisfies
`∂_t G ≤ ∂_s² G + C'`, and the maximum principle (`first_touch_min`, `second_order_max`).
-/

open Set Filter Topology
open Finset (range sum_le_sum sum_const card_range)

namespace Untwisting

/-- The cubic sum `Σ_{a+b+c=i} √F_a √F_b √F_c`. -/
noncomputable def cub (F : ℕ → ℝ → ℝ → ℝ) (i : ℕ) (x t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a),
    √(F a x t) * √(F b x t) * √(F (i - a - b) x t)

/-- The data of the Bernstein–Shi argument (rescaled to `M = 1`, `t₀ = 0`). -/
structure ShiData (C : ℕ → ℝ) where
  P : ℝ
  hP : 0 < P
  ν : ℝ → ℝ → ℝ
  hν : ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, 0 < ν x t
  (F F1 F2 Ft : ℕ → ℝ → ℝ → ℝ)
  hF : ∀ i x, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F i x t
  hF0 : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F 0 x t ≤ 1
  hper : ∀ i x, ∀ t ∈ Icc (0 : ℝ) 1, F i (x + P) t = F i x t
  hcont : ∀ i, ContinuousOn (Function.uncurry (F i)) (univ ×ˢ Icc 0 1)
  hx : ∀ i x, ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun x => F i x t) (ν x t * F1 i x t) x
  hxx : ∀ i x, ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun x => F1 i x t) (ν x t * F2 i x t) x
  ht : ∀ i x, ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (fun t => F i x t) (Ft i x t) (Iic t) t
  hevol : ∀ i x, ∀ t ∈ Ioc (0 : ℝ) 1,
    Ft i x t ≤ F2 i x t - 2 * F (i + 1) x t + C i * √(F i x t) * cub F i x t

/-- Each cubic term is at most `√F_i + S³ t^{-i/2}`, given `√F_a ≤ S t^{-a/2}` for `a < i`. -/
lemma cub_le {F : ℕ → ℝ → ℝ → ℝ} {i : ℕ} {x t S : ℝ} (ht : 0 < t) (hS : 0 ≤ S)
    (hF0 : F 0 x t ≤ 1) (hF : ∀ a, 0 ≤ F a x t)
    (hIH : ∀ a < i, √(F a x t) ≤ S * (√t)⁻¹ ^ a) :
    cub F i x t ≤ ((i : ℝ) + 1) ^ 2 * (√(F i x t) + S ^ 3 * (√t)⁻¹ ^ i) := by
  have h0 : √(F 0 x t) ≤ 1 := Real.sqrt_le_one.mpr hF0
  have hs0 : 0 ≤ √(F 0 x t) := Real.sqrt_nonneg _
  have hsi : 0 ≤ √(F i x t) := Real.sqrt_nonneg _
  have hq : 0 ≤ (√t)⁻¹ := by positivity
  have hX : 0 ≤ √(F i x t) + S ^ 3 * (√t)⁻¹ ^ i := by positivity
  have hterm : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (i + 1 - a),
      √(F a x t) * √(F b x t) * √(F (i - a - b) x t) ≤ √(F i x t) + S ^ 3 * (√t)⁻¹ ^ i := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    have hab : a + b ≤ i := by omega
    by_cases hall : a < i ∧ b < i ∧ i - a - b < i
    · obtain ⟨h1, h2, h3⟩ := hall
      have e : (√t)⁻¹ ^ i = (√t)⁻¹ ^ a * (√t)⁻¹ ^ b * (√t)⁻¹ ^ (i - a - b) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hA := hIH a h1
      have hB := hIH b h2
      have hC := hIH _ h3
      have : √(F a x t) * √(F b x t) * √(F (i - a - b) x t)
          ≤ (S * (√t)⁻¹ ^ a) * (S * (√t)⁻¹ ^ b) * (S * (√t)⁻¹ ^ (i - a - b)) := by
        gcongr
      calc _ ≤ (S * (√t)⁻¹ ^ a) * (S * (√t)⁻¹ ^ b) * (S * (√t)⁻¹ ^ (i - a - b)) := this
        _ = S ^ 3 * (√t)⁻¹ ^ i := by rw [e]; ring
        _ ≤ _ := le_add_of_nonneg_left hsi
    · -- one index equals `i`, the other two are `0`
      have key : √(F a x t) * √(F b x t) * √(F (i - a - b) x t)
          = √(F i x t) * √(F 0 x t) * √(F 0 x t) := by
        by_cases h1 : a < i
        · by_cases h2 : b < i
          · have h3 : i - a - b = i := by
              by_contra h; exact hall ⟨h1, h2, by omega⟩
            have ha0 : a = 0 := by omega
            have hb0 : b = 0 := by omega
            rw [h3, ha0, hb0]; ring
          · have hb : b = i := by omega
            have ha0 : a = 0 := by omega
            rw [hb, ha0, show i - 0 - i = 0 by omega]; ring
        · have ha : a = i := by omega
          have hb0 : b = 0 := by omega
          rw [ha, hb0, show i - i - 0 = 0 by omega]
      rw [key]
      have : √(F i x t) * √(F 0 x t) * √(F 0 x t) ≤ √(F i x t) := by
        have : √(F 0 x t) * √(F 0 x t) ≤ 1 := by nlinarith
        nlinarith
      linarith [show 0 ≤ S ^ 3 * (√t)⁻¹ ^ i by positivity]
  unfold cub
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a),
        √(F a x t) * √(F b x t) * √(F (i - a - b) x t)
      ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a), (√(F i x t) + S ^ 3 * (√t)⁻¹ ^ i) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a ha b hb
    _ ≤ ∑ a ∈ Finset.range (i + 1), ((i : ℝ) + 1) * (√(F i x t) + S ^ 3 * (√t)⁻¹ ^ i) := by
        refine sum_le_sum fun a ha => ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hX
        rw [Finset.mem_range] at ha
        have : ((i + 1 - a : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
          rw [Nat.cast_sub ha.le]; push_cast; linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]
        exact this
    _ = ((i : ℝ) + 1) ^ 2 * (√(F i x t) + S ^ 3 * (√t)⁻¹ ^ i) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

namespace ShiData
variable {C : ℕ → ℝ} (D : ShiData C)

/-- The absorption coefficient `A_i = i + C_i (i+1)² (1 + S³/2)`. -/
noncomputable def Acoef (C : ℕ → ℝ) (S : ℝ) (i : ℕ) : ℝ := i + C i * ((i : ℝ) + 1) ^ 2 * (1 + S ^ 3 / 2)

/-- The constant term `E_i = C_i (i+1)² (1 + S³)`. -/
noncomputable def Ecoef (C : ℕ → ℝ) (S : ℝ) (i : ℕ) : ℝ := C i * ((i : ℝ) + 1) ^ 2 * (1 + S ^ 3)

/-- One summand of `∂_t G`: `i t^{i-1} F_i + t^i ∂_t F_i ≤ t^i (F''_i - 2F_{i+1}) + [i ≥ 1] A_i t^{i-1} F_i + E_i`. -/
lemma summand_le (hC : ∀ i, 0 ≤ C i) {i : ℕ} {x t S : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hS : 0 ≤ S)
    (hIH : ∀ a < i, √(D.F a x t) ≤ S * (√t)⁻¹ ^ a) :
    (i : ℝ) * t ^ (i - 1) * D.F i x t + t ^ i * D.Ft i x t
      ≤ t ^ i * (D.F2 i x t - 2 * D.F (i + 1) x t)
        + (if i = 0 then 0 else Acoef C S i * t ^ (i - 1) * D.F i x t) + Ecoef C S i := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hF : ∀ a, 0 ≤ D.F a x t := fun a => D.hF a x t ht'
  have hcub := cub_le ht.1 hS (D.hF0 x t ht') hF hIH
  have hev := D.hevol i x t ht
  have hCi := hC i
  have hti : 0 ≤ t ^ i := pow_nonneg ht.1.le i
  have hsq : √(D.F i x t) * √(D.F i x t) = D.F i x t := Real.mul_self_sqrt (hF i)
  have hs0 : 0 ≤ √(D.F i x t) := Real.sqrt_nonneg _
  have hN : (0 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by positivity
  have hS3 : 0 ≤ S ^ 3 := by positivity
  -- the cubic term after multiplying by `t^i`
  have hcubt : t ^ i * (C i * √(D.F i x t) * cub D.F i x t)
      ≤ C i * ((i : ℝ) + 1) ^ 2 * (t ^ i * D.F i x t + S ^ 3 * ((√t) ^ i * √(D.F i x t))) := by
    have e : t ^ i * (√t)⁻¹ ^ i = (√t) ^ i := by
      rw [← mul_pow, ← div_eq_mul_inv, Real.div_sqrt]
    calc t ^ i * (C i * √(D.F i x t) * cub D.F i x t)
        ≤ t ^ i * (C i * √(D.F i x t) * (((i : ℝ) + 1) ^ 2 * (√(D.F i x t) + S ^ 3 * (√t)⁻¹ ^ i))) := by
          gcongr
      _ = C i * ((i : ℝ) + 1) ^ 2 * (t ^ i * (√(D.F i x t) * √(D.F i x t))
            + S ^ 3 * ((t ^ i * (√t)⁻¹ ^ i) * √(D.F i x t))) := by ring
      _ = _ := by rw [hsq, e]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add, ite_true]
    have hF0 := D.hF0 x t ht'
    have h1 : √(D.F 0 x t) ≤ 1 := Real.sqrt_le_one.mpr hF0
    have h2 : C 0 * √(D.F 0 x t) * cub D.F 0 x t ≤ Ecoef C S 0 := by
      have := hcubt; simp only [pow_zero, one_mul] at this
      unfold Ecoef
      have : C 0 * ((0 : ℝ) + 1) ^ 2 * (D.F 0 x t + S ^ 3 * √(D.F 0 x t))
          ≤ C 0 * ((0 : ℝ) + 1) ^ 2 * (1 + S ^ 3) := by
        gcongr
        · exact mul_le_of_le_one_right hS3 h1
      push_cast at *
      linarith
    linarith
  · have hne : i ≠ 0 := hpos.ne'
    rw [if_neg hne]
    -- `t^i F_i ≤ t^{i-1} F_i` and AM-GM for `t^{i/2} √F_i`
    have hti1 : t ^ i = t ^ (i - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hA : t ^ i * D.F i x t ≤ t ^ (i - 1) * D.F i x t := by
      rw [hti1]
      have : 0 ≤ t ^ (i - 1) * D.F i x t := mul_nonneg (pow_nonneg ht.1.le _) (hF i)
      nlinarith [ht.2]
    have hB : (√t) ^ i * √(D.F i x t) ≤ (t ^ (i - 1) * D.F i x t + 1) / 2 := by
      set u := (√t) ^ (i - 1) * √(D.F i x t)
      set v := √t
      have hu2 : u ^ 2 = t ^ (i - 1) * D.F i x t := by
        simp only [u]; rw [mul_pow, ← pow_mul, mul_comm (i - 1) 2, pow_mul, Real.sq_sqrt ht.1.le,
          Real.sq_sqrt (hF i)]
      have hv2 : v ^ 2 = t := Real.sq_sqrt ht.1.le
      have e : (√t) ^ i * √(D.F i x t) = u * v := by
        simp only [u, v]
        rw [show (√t) ^ i = (√t) ^ (i - 1) * √t by rw [← pow_succ, Nat.sub_add_cancel hpos]]
        ring
      rw [e]
      nlinarith [sq_nonneg (u - v), ht.2]
    have hevt : t ^ i * D.Ft i x t
        ≤ t ^ i * (D.F2 i x t - 2 * D.F (i + 1) x t) + t ^ i * (C i * √(D.F i x t) * cub D.F i x t) := by
      have := mul_le_mul_of_nonneg_left hev hti
      linarith
    have hcub2 : C i * ((i : ℝ) + 1) ^ 2 * (t ^ i * D.F i x t + S ^ 3 * ((√t) ^ i * √(D.F i x t)))
        ≤ C i * ((i : ℝ) + 1) ^ 2 * (t ^ (i - 1) * D.F i x t
          + S ^ 3 * ((t ^ (i - 1) * D.F i x t + 1) / 2)) := by
      gcongr
    have hfin : C i * ((i : ℝ) + 1) ^ 2 * (t ^ (i - 1) * D.F i x t
          + S ^ 3 * ((t ^ (i - 1) * D.F i x t + 1) / 2))
        ≤ (Acoef C S i - i) * t ^ (i - 1) * D.F i x t + Ecoef C S i := by
      unfold Acoef Ecoef
      have : 0 ≤ C i * ((i : ℝ) + 1) ^ 2 := mul_nonneg hCi hN
      nlinarith
    unfold Acoef at hfin ⊢
    linarith

/-- **`∂_t G ≤ ∂_s² G + C'`** for `G = Σ_{i ≤ j} β_i t^i F_i`, when `2β_{i-1} ≥ A_i β_i`. -/
lemma G_evol (hC : ∀ i, 0 ≤ C i) {j : ℕ} {x t S : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hS : 0 ≤ S)
    (hIH : ∀ a < j, √(D.F a x t) ≤ S * (√t)⁻¹ ^ a) (β : ℕ → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hrec : ∀ i < j, β (i + 1) * Acoef C S (i + 1) ≤ 2 * β i) :
    ∑ i ∈ Finset.range (j + 1), β i * ((i : ℝ) * t ^ (i - 1) * D.F i x t + t ^ i * D.Ft i x t)
      ≤ ∑ i ∈ Finset.range (j + 1), β i * (t ^ i * D.F2 i x t)
        + ∑ i ∈ Finset.range (j + 1), β i * Ecoef C S i := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  set term : ℕ → ℝ := fun i => if i = 0 then 0 else Acoef C S i * t ^ (i - 1) * D.F i x t
  have h1 : ∑ i ∈ Finset.range (j + 1), β i * ((i : ℝ) * t ^ (i - 1) * D.F i x t + t ^ i * D.Ft i x t)
      ≤ ∑ i ∈ Finset.range (j + 1), (β i * (t ^ i * D.F2 i x t)
          - 2 * (β i * t ^ i * D.F (i + 1) x t) + β i * term i + β i * Ecoef C S i) := by
    refine sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := D.summand_le hC (i := i) ht hS (fun a ha => hIH a (by omega))
    have := mul_le_mul_of_nonneg_left this (hβ i)
    simp only [term]
    nlinarith
  have h2 : ∑ i ∈ Finset.range (j + 1), β i * term i
      ≤ ∑ i ∈ Finset.range (j + 1), 2 * (β i * t ^ i * D.F (i + 1) x t) := by
    rw [Finset.sum_range_succ']
    simp only [term, if_pos rfl, mul_zero, add_zero]
    calc ∑ i ∈ Finset.range j, β (i + 1) * (if i + 1 = 0 then 0
            else Acoef C S (i + 1) * t ^ (i + 1 - 1) * D.F (i + 1) x t)
        ≤ ∑ i ∈ Finset.range j, 2 * (β i * t ^ i * D.F (i + 1) x t) := by
          refine sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
          have hF := D.hF (i + 1) x t ht'
          have hti := pow_nonneg ht.1.le i
          have := mul_le_mul_of_nonneg_right (hrec i hi) (mul_nonneg hti hF)
          nlinarith
      _ ≤ ∑ i ∈ Finset.range (j + 1), 2 * (β i * t ^ i * D.F (i + 1) x t) := by
          rw [Finset.sum_range_succ]
          have : 0 ≤ 2 * (β j * t ^ j * D.F (j + 1) x t) :=
            mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (hβ j) (pow_nonneg ht.1.le j))
              (D.hF _ x t ht'))
          linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  linarith

end ShiData

set_option maxHeartbeats 4000000 in
/-- **thm:IE, the Bernstein–Shi argument.** For every `j` there is `K_j`, depending only on `C`
and `j`, such that `t^j F_j ≤ K_j` on `(0, 1]` for all data. -/
theorem shi_estimate (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∀ j : ℕ, ∃ K : ℝ, ∀ D : ShiData C, ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, t ^ j * D.F j x t ≤ K := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  choose Kf hKf using IH
  set Kb : ℕ → ℝ := fun a => if h : a < j then max (Kf a h) 0 else 0 with hKb
  set S : ℝ := 1 + ∑ a ∈ Finset.range j, √(Kb a) with hSdef
  have hS0 : 0 ≤ S := by
    have := Finset.sum_nonneg (s := Finset.range j) fun a _ => Real.sqrt_nonneg (Kb a)
    linarith
  have hSa : ∀ a < j, √(Kb a) ≤ S := fun a ha => by
    have := Finset.single_le_sum (f := fun a => √(Kb a)) (fun a _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 ha)
    linarith
  set β : ℕ → ℝ := fun i => ∏ l ∈ Finset.Ico (i + 1) (j + 1), max 1 (ShiData.Acoef C S l / 2)
    with hβdef
  have hβ0 : ∀ i, 0 ≤ β i := fun i =>
    Finset.prod_nonneg fun l _ => le_trans zero_le_one (le_max_left _ _)
  have hrec : ∀ i < j, β (i + 1) * ShiData.Acoef C S (i + 1) ≤ 2 * β i := fun i hi => by
    have e : β i = max 1 (ShiData.Acoef C S (i + 1) / 2) * β (i + 1) := by
      simp only [β]
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : i + 1 < j + 1)]
    rw [e]
    have hm := le_max_right 1 (ShiData.Acoef C S (i + 1) / 2)
    have := hβ0 (i + 1)
    nlinarith
  have hβj : β j = 1 := by simp [β]
  set C' : ℝ := ∑ i ∈ Finset.range (j + 1), β i * ShiData.Ecoef C S i with hC'def
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hβ0 i) (by unfold ShiData.Ecoef; have := hC i; positivity)
  refine ⟨β 0 + C' + 2, fun D x t ht => ?_⟩
  -- the inductive bounds in square-root form
  have hIH : ∀ y, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ a < j, √(D.F a y r) ≤ S * (√r)⁻¹ ^ a := by
    intro y r hr a ha
    have hb := hKf a ha D y r hr
    have hKba : Kf a ha ≤ Kb a := by simp only [Kb, dite_eq_left_iff, dif_pos ha]; exact le_max_left _ _
    have hF := D.hF a y r ⟨hr.1.le, hr.2⟩
    have hsr : 0 < √r := Real.sqrt_pos.2 hr.1
    have hpow : √(r ^ a) = (√r) ^ a := by
      rw [show r ^ a = ((√r) ^ a) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.1.le]]
      exact Real.sqrt_sq (pow_nonneg hsr.le a)
    have e : √(r ^ a * D.F a y r) = (√r) ^ a * √(D.F a y r) := by
      rw [Real.sqrt_mul (pow_nonneg hr.1.le a), hpow]
    have h1 : (√r) ^ a * √(D.F a y r) ≤ S := by
      rw [← e]
      exact (Real.sqrt_le_sqrt (hb.trans hKba)).trans (hSa a ha)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hsr a), mul_comm]
    exact h1
  -- the weighted sum and the barrier
  set G : ℝ → ℝ → ℝ := fun y r => ∑ i ∈ Finset.range (j + 1), β i * (r ^ i * D.F i y r) with hG
  set G1 : ℝ → ℝ → ℝ := fun y r => ∑ i ∈ Finset.range (j + 1), β i * (r ^ i * D.F1 i y r)
  set G2 : ℝ → ℝ → ℝ := fun y r => ∑ i ∈ Finset.range (j + 1), β i * (r ^ i * D.F2 i y r)
  set Gt : ℝ → ℝ → ℝ := fun y r => ∑ i ∈ Finset.range (j + 1),
    β i * ((i : ℝ) * r ^ (i - 1) * D.F i y r + r ^ i * D.Ft i y r)
  set z : ℝ → ℝ → ℝ := fun y r => β 0 + 1 + (C' + 1) * r - G y r with hz
  set zt : ℝ → ℝ → ℝ := fun y r => (C' + 1) - Gt y r
  have hper : ∀ y, ∀ r ∈ Icc (0 : ℝ) 1, z (y + D.P) r = z y r := fun y r hr => by
    simp only [z, G]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [D.hper i y r hr]
  have hcont : ContinuousOn (Function.uncurry z) (univ ×ˢ Icc 0 1) := by
    have hGc : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (univ ×ˢ Icc 0 1) := by
      simp only [G]
      exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.mul ((continuous_snd.pow i).continuousOn.mul (D.hcont i))
    exact ((continuousOn_const.add (continuousOn_const.mul continuous_snd.continuousOn)).sub hGc)
  have hzt : ∀ y, ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (fun r => z y r) (zt y r) (Iic r) r := by
    intro y r hr
    have hs : HasDerivWithinAt (fun r => G y r) (Gt y r) (Iic r) r := by
      simp only [G, Gt]
      exact HasDerivWithinAt.fun_sum fun i _ =>
        (((hasDerivAt_pow i r).hasDerivWithinAt).mul (D.ht i y r hr)).const_mul (β i)
    have hl : HasDerivWithinAt (fun r => β 0 + 1 + (C' + 1) * r) (C' + 1) (Iic r) r := by
      simpa using ((hasDerivWithinAt_id r (Iic r)).const_mul (C' + 1)).const_add (β 0 + 1)
    exact hl.sub hs
  have hinit : ∀ y, 0 < z y 0 := fun y => by
    have hG0 : G y 0 = β 0 * D.F 0 y 0 := by
      simp only [G]
      rw [Finset.sum_range_succ']
      simp
    have hF0 := D.hF0 y 0 ⟨le_rfl, zero_le_one⟩
    have hb := hβ0 0
    simp only [z]
    rw [hG0]
    nlinarith
  have htouch : ∀ y, ∀ r ∈ Ioc (0 : ℝ) 1, z y r = 0 → (∀ y', 0 ≤ z y' r) → 0 < zt y r := by
    intro y r hr hz0 hzpos
    have hmax : ∀ y', G y' r ≤ G y r := fun y' => by
      have := hzpos y'
      simp only [z] at this hz0
      linarith
    have hg : ∀ y', HasDerivAt (fun y => G y r) (D.ν y' r * G1 y' r) y' := fun y' => by
      have := HasDerivAt.fun_sum (u := Finset.range (j + 1)) fun i _ =>
        (D.hx i y' r hr).const_mul (β i * r ^ i)
      simp only [G, G1]
      convert this using 1
      · funext y; exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hh : ∀ y', HasDerivAt (fun y => G1 y r) (D.ν y' r * G2 y' r) y' := fun y' => by
      have := HasDerivAt.fun_sum (u := Finset.range (j + 1)) fun i _ =>
        (D.hxx i y' r hr).const_mul (β i * r ^ i)
      simp only [G1, G2]
      convert this using 1
      · funext y; exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := (second_order_max (g := fun y => G y r) (h := fun y => G1 y r)
      (k := fun y => G2 y r) (ν := fun y => D.ν y r) (fun y' => D.hν y' r hr) hg hh hmax).2
    have hev := D.G_evol hC (j := j) hr hS0 (hIH y r hr) β hβ0 hrec
    simp only [zt, Gt]
    simp only [G2] at h2
    linarith
  have hpos := first_touch_min D.hP zero_le_one hper hcont hzt hinit htouch x t ⟨ht.1.le, ht.2⟩
  have hsingle : t ^ j * D.F j x t ≤ G x t := by
    have := Finset.single_le_sum (f := fun i => β i * (t ^ i * D.F i x t))
      (fun i _ => mul_nonneg (hβ0 i) (mul_nonneg (pow_nonneg ht.1.le i)
        (D.hF i x t ⟨ht.1.le, ht.2⟩))) (Finset.self_mem_range_succ j)
    simp only [hβj, one_mul] at this
    exact this
  simp only [z] at hpos
  have : (C' + 1) * t ≤ C' + 1 := by nlinarith [ht.2]
  linarith

end Untwisting
