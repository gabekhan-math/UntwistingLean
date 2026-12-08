import UntwistingLean.StaticNM
import UntwistingLean.DeficitInt

/-!
# The numerics of a charged minimum

At a minimum that is regular at its own level, the normalised gap `k = κ̂ < Γ^{-N₀}` and the
normalised slope `b ∈ [Γ^{-P₁}, 8]`. With `N₀ ≥ 4P₁ + 30`, `η = Γ^{-N}`, `N ≥ N₀` and `Γ ≥ 10²⁷`:
* (`cn_small`) `λk < (λ²b)²/(32·48)`: the monotone arc of `CentreArc` exists;
* (`cn_range`) the window's `IIval` range `max(log(1/(λk)) k/b, 2η/b)` is `< λ`;
* (`cn_dir`) the window's `Dval` range `λ e √(√(λk) Γ^{-C})` (`C ≥ 0`) is `< λ · λ²b/192`, the radius
  of the charging arc in recentred units, so the Dirichlet arc lies strictly inside it;
* (`cn_core`) `λk ≤ 3` and `λk ≤ (λ²b)⁴/(10⁵·48²)`: the doubled core dissipates.
-/

open Real

namespace Untwisting

/-- `Γ^{-a} ≤ Γ^{-b}` for `b ≤ a`. -/
lemma rp_le {Γ a c : ℝ} (hΓ : 1 ≤ Γ) (h : c ≤ a) : Γ ^ (-a) ≤ Γ ^ (-c) :=
  Real.rpow_le_rpow_of_exponent_le hΓ (by linarith)

lemma big_pow {Γ e : ℝ} (hΓ : 1e27 ≤ Γ) (he : 1 ≤ e) (K : ℝ) (hK : K ≤ 1e27) : K ≤ Γ ^ e := by
  have h1 : (1e27 : ℝ) ≤ Γ := hΓ
  calc K ≤ 1e27 := hK
    _ ≤ Γ := h1
    _ = Γ ^ (1 : ℝ) := (Real.rpow_one Γ).symm
    _ ≤ Γ ^ e := Real.rpow_le_rpow_of_exponent_le (by linarith) he

section
variable {Γ k b P1 N0 N C : ℝ} (hΓ : 1e27 ≤ Γ) (hk0 : 0 < k) (hk : k < Γ ^ (-N0))
  (hb : Γ ^ (-P1) ≤ b) (hP1 : 3 ≤ P1) (hN0 : 4 * P1 + 30 ≤ N0) (hN : N0 ≤ N) (hC : 0 ≤ C)
include hΓ hk0 hk hb hP1 hN0

lemma cn_base : 0 < Γ ∧ 1 ≤ Γ ∧ 0 < b ∧ 0 < NormWindow.lamR ∧ NormWindow.lamR = 1 / 32 := by
  have hΓ0 : 0 < Γ := by linarith
  exact ⟨hΓ0, by linarith, lt_of_lt_of_le (Real.rpow_pos_of_pos hΓ0 _) hb, RecData.lamR_pos, rfl⟩

/-- The monotone arc exists. -/
lemma cn_small : NormWindow.lamR * k < (NormWindow.lamR ^ 2 * b) ^ 2 / (32 * 48) := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  rw [hlv]
  -- `Γ^{-N₀} · Γ^{2P₁} ≤ Γ^{-30}` and `Γ^{30} ≥ 10²⁷`
  have h1 : Γ ^ (-N0) ≤ Γ ^ (-(2 * P1 + 30)) := rp_le hΓ1 (by linarith)
  have h2 : Γ ^ (-(2 * P1 + 30)) = Γ ^ (-(2 * P1)) * Γ ^ (-(30 : ℝ)) := by
    rw [← Real.rpow_add hΓ0]; ring_nf
  have h3 : Γ ^ (-(2 * P1)) ≤ b ^ 2 := by
    rw [show -(2 * P1) = (-P1) * 2 by ring, Real.rpow_mul hΓ0.le]
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hΓ0 _).le hb 2
    simpa using this
  have h4 : Γ ^ (-(30 : ℝ)) ≤ 1e-27 := by
    rw [Real.rpow_neg hΓ0.le]
    have : (1e27 : ℝ) ≤ Γ ^ (30 : ℝ) := big_pow hΓ (by norm_num) _ le_rfl
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at this ⊢; linarith
  have hk' : k < b ^ 2 * 1e-27 := by
    calc k < Γ ^ (-N0) := hk
      _ ≤ Γ ^ (-(2 * P1)) * Γ ^ (-(30 : ℝ)) := h2 ▸ h1
      _ ≤ b ^ 2 * 1e-27 := mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith [sq_nonneg b]

/-- The window's `IIval` range is inside the recentred window. -/
lemma cn_range (hN : N0 ≤ N) :
    max (log (1 / (NormWindow.lamR * k)) * k / b) (2 * Γ ^ (-N) / b) < NormWindow.lamR := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  have hbinv : 1 / b ≤ Γ ^ P1 := by
    rw [div_le_iff₀ hb0]
    calc (1 : ℝ) = Γ ^ P1 * Γ ^ (-P1) := by rw [← Real.rpow_add hΓ0]; simp
      _ ≤ Γ ^ P1 * b := mul_le_mul_of_nonneg_left hb (by positivity)
  -- `Γ^{P₁ - N₀/2} ≤ Γ^{-1} ≤ 10^{-27}`
  have hsmall : Γ ^ P1 * Γ ^ (-(N0 / 2)) ≤ 1e-27 := by
    rw [← Real.rpow_add hΓ0]
    calc Γ ^ (P1 + -(N0 / 2)) ≤ Γ ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
      _ ≤ 1e-27 := by
        rw [Real.rpow_neg_one]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  set X := Γ ^ (-(N0 / 2)) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hΓ0 _
  have hkN : k ≤ X ^ 2 := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hΓ0.le]; push_cast
    rw [show -(N0 / 2) * 2 = -N0 by ring]; exact hk.le
  refine max_lt ?_ ?_
  · -- `k log(1/(λk)) ≤ 2√(k/λ) ≤ 2√32 X`
    set y := 1 / (NormWindow.lamR * k) with hydef
    have hy : 0 < y := by positivity
    have hlog : log y ≤ 2 * √y := by
      have := Real.log_le_rpow_div hy.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have hyk : √y * k = √(32 * k) := by
      rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul hy.le, Real.sqrt_sq hk0.le]
      congr 1; rw [hydef, hlv]; field_simp
    have h32 : √(32 * k) ≤ 6 * X := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (6 * X) ^ 2 = 36 * X ^ 2 := by ring
      rw [this]; nlinarith
    have h1 : log y * k ≤ 12 * X := by
      calc log y * k ≤ 2 * √y * k := mul_le_mul_of_nonneg_right hlog hk0.le
        _ = 2 * √(32 * k) := by rw [mul_assoc, hyk]
        _ ≤ 12 * X := by linarith
    have h2 : log y * k / b ≤ 12 * X * Γ ^ P1 := by
      rw [div_eq_mul_one_div]
      calc log y * k * (1 / b) ≤ 12 * X * (1 / b) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 12 * X * Γ ^ P1 := mul_le_mul_of_nonneg_left hbinv (by positivity)
    have : X * Γ ^ P1 ≤ 1e-27 := by rw [mul_comm]; exact hsmall
    rw [hlv]; nlinarith
  · have hN' : Γ ^ (-N) ≤ X := rp_le hΓ1 (by linarith)
    have h2 : 2 * Γ ^ (-N) / b ≤ 2 * X * Γ ^ P1 := by
      rw [div_eq_mul_one_div]
      calc 2 * Γ ^ (-N) * (1 / b) ≤ 2 * X * (1 / b) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * X * Γ ^ P1 := mul_le_mul_of_nonneg_left hbinv (by positivity)
    have : X * Γ ^ P1 ≤ 1e-27 := by rw [mul_comm]; exact hsmall
    rw [hlv]; nlinarith

omit hN in
/-- The Dirichlet arc lies strictly inside the charging arc. -/
lemma cn_dir (hC : 0 ≤ C) :
    NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR * k) * Γ ^ (-C)))
      < NormWindow.lamR * (NormWindow.lamR ^ 2 * b / (4 * 48)) := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  set Y := Γ ^ (-(N0 / 4)) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hΓ0 _
  have hkY : k ≤ Y ^ 4 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hΓ0.le]; push_cast
    rw [show -(N0 / 4) * 4 = -N0 by ring]; exact hk.le
  have hGC : Γ ^ (-C) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith)
  have hroot : √(√(NormWindow.lamR * k) * Γ ^ (-C)) ≤ Y := by
    have h1 : √(NormWindow.lamR * k) * Γ ^ (-C) ≤ √(Y ^ 4) := by
      calc √(NormWindow.lamR * k) * Γ ^ (-C) ≤ √(NormWindow.lamR * k) * 1 :=
            mul_le_mul_of_nonneg_left hGC (Real.sqrt_nonneg _)
        _ ≤ √(Y ^ 4) := by
            rw [mul_one]; refine Real.sqrt_le_sqrt ?_; rw [hlv]; nlinarith
    have h2 : √(Y ^ 4) = Y ^ 2 := by
      rw [show Y ^ 4 = (Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    calc √(√(NormWindow.lamR * k) * Γ ^ (-C)) ≤ √(Y ^ 2) := Real.sqrt_le_sqrt h1
      _ = Y := Real.sqrt_sq hY0.le
  -- `Y Γ^{P₁} ≤ 10^{-27}`
  have hsmall : Y * Γ ^ P1 ≤ 1e-27 := by
    rw [hY, ← Real.rpow_add hΓ0]
    calc Γ ^ (-(N0 / 4) + P1) ≤ Γ ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
      _ ≤ 1e-27 := by
        rw [Real.rpow_neg_one, inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have hbinv : 1 ≤ Γ ^ P1 * b := by
    calc (1 : ℝ) = Γ ^ P1 * Γ ^ (-P1) := by rw [← Real.rpow_add hΓ0]; simp
      _ ≤ Γ ^ P1 * b := mul_le_mul_of_nonneg_left hb (by positivity)
  have he : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine mul_lt_mul_of_pos_left ?_ hl
  have hYb : Y ≤ 1e-27 * b := by
    have : Y * (Γ ^ P1 * b) ≤ 1e-27 * b := by nlinarith
    nlinarith
  have h3 : exp 1 * √(√(NormWindow.lamR * k) * Γ ^ (-C)) ≤ 3 * Y := by
    have := Real.sqrt_nonneg (√(NormWindow.lamR * k) * Γ ^ (-C))
    nlinarith
  have h4 : 3 * Y < NormWindow.lamR ^ 2 * b / (4 * 48) := by rw [hlv]; nlinarith
  linarith

omit hN in
/-- The doubled core dissipates. -/
lemma cn_core : NormWindow.lamR * k ≤ 3 ∧
    NormWindow.lamR * k ≤ (NormWindow.lamR ^ 2 * b) ^ 4 / (10 ^ 5 * 48 ^ 2) := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  have hk1 : k < 1 := lt_of_lt_of_le hk (Real.rpow_le_one_of_one_le_of_nonpos hΓ1 (by linarith))
  refine ⟨by rw [hlv]; linarith, ?_⟩
  have h1 : Γ ^ (-N0) ≤ Γ ^ (-(4 * P1)) * Γ ^ (-(30 : ℝ)) := by
    rw [← Real.rpow_add hΓ0]; exact Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
  have h3 : Γ ^ (-(4 * P1)) ≤ b ^ 4 := by
    rw [show -(4 * P1) = (-P1) * 4 by ring, Real.rpow_mul hΓ0.le]
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hΓ0 _).le hb 4
    simpa using this
  have h4 : Γ ^ (-(30 : ℝ)) ≤ 1e-27 := by
    rw [Real.rpow_neg hΓ0.le]
    have : (1e27 : ℝ) ≤ Γ ^ (30 : ℝ) := big_pow hΓ (by norm_num) _ le_rfl
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at this ⊢; linarith
  have hk' : k ≤ b ^ 4 * 1e-27 := by
    calc k ≤ Γ ^ (-N0) := hk.le
      _ ≤ Γ ^ (-(4 * P1)) * Γ ^ (-(30 : ℝ)) := h1
      _ ≤ b ^ 4 * 1e-27 := mul_le_mul h3 h4 (by positivity) (by positivity)
  rw [hlv]
  have : (0 : ℝ) ≤ b ^ 4 := by positivity
  nlinarith

omit hN in
/-- The doubled core lies strictly inside the charging arc: `2k/b < λ · λ²b/192`. -/
lemma cn_core_in : 2 * k / b < NormWindow.lamR * (NormWindow.lamR ^ 2 * b / (4 * 48)) := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  have h1 : Γ ^ (-N0) ≤ Γ ^ (-(2 * P1)) * Γ ^ (-(30 : ℝ)) := by
    rw [← Real.rpow_add hΓ0]; exact Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
  have h3 : Γ ^ (-(2 * P1)) ≤ b ^ 2 := by
    rw [show -(2 * P1) = (-P1) * 2 by ring, Real.rpow_mul hΓ0.le]
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hΓ0 _).le hb 2
    simpa using this
  have h4 : Γ ^ (-(30 : ℝ)) ≤ 1e-27 := by
    rw [Real.rpow_neg hΓ0.le]
    have : (1e27 : ℝ) ≤ Γ ^ (30 : ℝ) := big_pow hΓ (by norm_num) _ le_rfl
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at this ⊢; linarith
  have hk' : k ≤ b ^ 2 * 1e-27 := by
    calc k ≤ Γ ^ (-N0) := hk.le
      _ ≤ Γ ^ (-(2 * P1)) * Γ ^ (-(30 : ℝ)) := h1
      _ ≤ b ^ 2 * 1e-27 := mul_le_mul h3 h4 (by positivity) (by positivity)
  rw [div_lt_iff₀ hb0, hlv]
  nlinarith [pow_pos hb0 3]

omit hN in
/-- For `lem:hyst`: the nearby minimum exists (`k < b²/(32·48)`), and its normalised distance
`2k/b` is less than a quarter-`Γ`-th of the arc radius at the minimal slope:
`2k/b < λ · (λ² Γ^{-P₁}/(4·48)) / (4Γ)`. -/
lemma cn_hyst : k < b ^ 2 / (32 * 48) ∧
    2 * k / b < NormWindow.lamR * (NormWindow.lamR ^ 2 * Γ ^ (-P1) / (4 * 48)) / (4 * Γ) := by
  obtain ⟨hΓ0, hΓ1, hb0, hl, hlv⟩ := cn_base hΓ hk0 hk hb hP1 hN0
  have hbinv : 1 ≤ Γ ^ P1 * b := by
    calc (1 : ℝ) = Γ ^ P1 * Γ ^ (-P1) := by rw [← Real.rpow_add hΓ0]; simp
      _ ≤ Γ ^ P1 * b := mul_le_mul_of_nonneg_left hb (by positivity)
  have h30 : Γ ^ (-(30 : ℝ)) ≤ 1e-27 := by
    rw [Real.rpow_neg hΓ0.le]
    have : (1e27 : ℝ) ≤ Γ ^ (30 : ℝ) := big_pow hΓ (by norm_num) _ le_rfl
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at this ⊢; linarith
  -- `k ≤ Γ^{-2P₁} Γ^{-30} ≤ b² 10^{-27}`
  have h3 : Γ ^ (-(2 * P1)) ≤ b ^ 2 := by
    rw [show -(2 * P1) = (-P1) * 2 by ring, Real.rpow_mul hΓ0.le]
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hΓ0 _).le hb 2
    simpa using this
  have hk2 : k ≤ b ^ 2 * 1e-27 := by
    calc k ≤ Γ ^ (-N0) := hk.le
      _ ≤ Γ ^ (-(2 * P1)) * Γ ^ (-(30 : ℝ)) := by
          rw [← Real.rpow_add hΓ0]; exact Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
      _ ≤ b ^ 2 * 1e-27 := mul_le_mul h3 h30 (by positivity) (by positivity)
  refine ⟨by nlinarith [sq_nonneg b, pow_pos hb0 2], ?_⟩
  -- `2k/b ≤ 2 Γ^{P₁} k ≤ 2 Γ^{P₁ - N₀}`, and `Γ^{P₁-N₀} · Γ^{P₁+1} ≤ Γ^{-1} · Γ^{-27}`
  have hkb : 2 * k / b ≤ 2 * (Γ ^ P1 * k) := by
    rw [div_le_iff₀ hb0]; nlinarith
  have hkey : Γ ^ P1 * k * (Γ ^ P1 * Γ) ≤ 1e-27 := by
    have e : Γ ^ P1 * Γ ^ (-N0) * (Γ ^ P1 * Γ) = Γ ^ (P1 + -N0 + (P1 + 1)) := by
      rw [Real.rpow_add hΓ0, Real.rpow_add hΓ0, Real.rpow_add hΓ0, Real.rpow_one]
    have hle : Γ ^ (P1 + -N0 + (P1 + 1)) ≤ Γ ^ (-(30 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hΓ1 (by linarith)
    have : Γ ^ P1 * k * (Γ ^ P1 * Γ) ≤ Γ ^ P1 * Γ ^ (-N0) * (Γ ^ P1 * Γ) := by
      have : 0 ≤ Γ ^ P1 * Γ := by positivity
      have : Γ ^ P1 * k ≤ Γ ^ P1 * Γ ^ (-N0) := mul_le_mul_of_nonneg_left hk.le (by positivity)
      nlinarith
    linarith
  have hGP : Γ ^ (-P1) * Γ ^ P1 = 1 := by rw [← Real.rpow_add hΓ0]; simp
  rw [hlv]
  have hpos : 0 < Γ ^ P1 * Γ := by positivity
  have hX : 2 * (Γ ^ P1 * k) < (1 / 32) * ((1 / 32) ^ 2 * Γ ^ (-P1) / (4 * 48)) / (4 * Γ) := by
    rw [lt_div_iff₀ (by positivity)]
    have : Γ ^ (-P1) = 1 / Γ ^ P1 := by rw [eq_div_iff (by positivity)]; exact hGP
    rw [this]
    rw [show (1 / 32 : ℝ) * ((1 / 32) ^ 2 * (1 / Γ ^ P1) / (4 * 48)) = 1 / (32 ^ 3 * 192 * Γ ^ P1) by
      field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    have e : 2 * (Γ ^ P1 * k) * (4 * Γ) * (32 ^ 3 * 192 * Γ ^ P1)
        = 8 * 32 ^ 3 * 192 * (Γ ^ P1 * k * (Γ ^ P1 * Γ)) := by ring
    rw [e]
    nlinarith
  linarith

end

end Untwisting
