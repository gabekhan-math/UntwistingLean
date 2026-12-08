import Mathlib
import UntwistingLean.ClusterTheorem

/-!
# No twisted cluster near a heat polynomial (`thm:finite`, from a uniform closeness bound)

`no_twisted_cluster`: for every `k ≥ 2` there are `δ, L > 0` such that no family `Ψ(σ, ·)`,
`σ ∈ [-T, T]`, analytic on `D̄(p, L√(2T))` (`p` real), without real zeros, with positive twist at
`σ = -T`, satisfies
`|Ψ(σ, z) - A H_k(z - p, σ)| ≤ δ |A| (|z - p| + √(2T))^k`.
This is the form in which `lem:heatpoly` is used: at the cluster scale `√(2T)` the error is a
small multiple of `|A| √(2T)^k`. The constants are chosen explicitly from the Hermite zeros:
`η`, `gs` from the minimal gap `G`, the radii from a bound `H` on the zeros, and `δ` from the
positive minima of `|H_k|` on the rescaled circles (compactness). Then every closeness hypothesis
of `cluster_contradiction` holds.
-/

open Complex Metric Set Filter Topology Polynomial

namespace Untwisting

/-- Homogeneity: `H_k(t w, t² σ) = t^k H_k(w, σ)`. -/
lemma heatPoly_scale (k : ℕ) (t w σ : ℂ) :
    heatPoly k (t * w) (t ^ 2 * σ) = t ^ k * heatPoly k w σ := by
  unfold heatPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h2j : 2 * j ≤ k := by simp only [Finset.mem_range] at hj; omega
  have e : t ^ k = (t ^ 2) ^ j * t ^ (k - 2 * j) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e, mul_pow, mul_pow]
  ring

/-- `H_k(w, 0) = w^k`. -/
lemma heatPoly_zero_param (k : ℕ) (w : ℂ) : heatPoly k w 0 = w ^ k := by
  unfold heatPoly
  rw [Finset.sum_eq_single 0]
  · have : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp [this]
  · intro j _ hj; simp [hj]
  · intro h; simp at h

lemma continuous_heatPoly (k : ℕ) : Continuous fun q : ℂ × ℂ => heatPoly k q.1 q.2 := by
  unfold heatPoly
  fun_prop

/-- A continuous function without zeros on a nonempty compact set has a positive lower bound. -/
lemma exists_pos_lower {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ m > 0, ∀ x ∈ K, m ≤ ‖f x‖ := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.norm
  exact ⟨‖f x₀‖, norm_pos_iff.2 (h0 x₀ hx₀), fun x hx => isMinOn_iff.1 hmin x hx⟩

/-- `H_k(w, σ) ≠ 0` for real `|σ| ≤ 1/2` and `|w|` beyond every zero of `He_k`. -/
lemma heatPoly_ne_zero_large {k : ℕ} {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ h ∈ hroots k, |h| ≤ H)
    {w : ℂ} (hw : H < ‖w‖) {σ : ℝ} (hσ : |σ| ≤ 1 / 2) : heatPoly k w σ ≠ 0 := by
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hH0 hw
  rcases lt_trichotomy σ 0 with hneg | hzero | hpos
  · set s : ℝ := √(-2 * σ)
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have e : (σ : ℂ) = -(s : ℂ) ^ 2 / 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
    rw [e]
    intro h0
    obtain ⟨h, hh, rfl⟩ := (heatPoly_eq_zero_iff k hsC w).1 h0
    have hs1 : s ≤ 1 := by
      rw [Real.sqrt_le_one]; rw [abs_le] at hσ; linarith
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs] at hw
    have := hH h hh
    nlinarith [abs_nonneg h]
  · rw [hzero, Complex.ofReal_zero, heatPoly_zero_param]
    exact pow_ne_zero _ (norm_pos_iff.1 hw0)
  · set s : ℝ := √(2 * σ)
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hsC : I * (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hs.ne')
    have e : (σ : ℂ) = -(I * (s : ℂ)) ^ 2 / 2 := by
      rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
    rw [e]
    intro h0
    obtain ⟨h, hh, rfl⟩ := (heatPoly_eq_zero_iff k hsC w).1 h0
    have hs1 : s ≤ 1 := by
      rw [Real.sqrt_le_one]; rw [abs_le] at hσ; linarith
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_eq_abs] at hw
    have := hH h hh
    nlinarith [abs_nonneg h]

/-- `(1 + q)^k ≤ 1/(1 - kq)` for `0 ≤ q`, `kq < 1`. -/
lemma one_add_pow_le {q : ℝ} (hq : 0 ≤ q) {k : ℕ} (hkq : k * q < 1) :
    (1 + q) ^ k ≤ 1 / (1 - k * q) := by
  have h1 : (1 + q) ^ k ≤ Real.exp (k * q) := by
    calc (1 + q) ^ k ≤ Real.exp q ^ k := by
          gcongr
          linarith [Real.add_one_le_exp q]
      _ = Real.exp (k * q) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp (k * q) ≤ 1 / (1 - k * q) := by
    rw [le_div_iff₀ (by linarith)]
    have := Real.add_one_le_exp (-(k * q))
    have h3 : Real.exp (k * q) * Real.exp (-(k * q)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (k * q)]
  linarith

/-- Rescaling the heat polynomial to the cluster scale `t`. -/
lemma heatPoly_rescale (k : ℕ) {t : ℝ} (ht : 0 < t) (w : ℂ) (σ : ℝ) :
    heatPoly k w σ = (t : ℂ) ^ k * heatPoly k (w / t) ((σ / t ^ 2 : ℝ) : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← heatPoly_scale]
  congr 1
  · field_simp
  · push_cast; field_simp

set_option maxHeartbeats 4000000 in
/-- `thm:finite` in uniform form: no twisted family is uniformly close to `A H_k`, `k ≥ 2`, at
its own scale. -/
theorem no_twisted_cluster (k : ℕ) (hk : 2 ≤ k) :
    ∃ δ > 0, ∃ L > 0, ∀ (Ψ : ℝ → ℂ → ℂ) (T p : ℝ) (A : ℂ), 0 < T → A ≠ 0 →
      Continuous (Function.uncurry Ψ) →
      (∀ σ ∈ Icc (-T) T, AnalyticOnNhd ℂ (Ψ σ) (closedBall (p : ℂ) (L * √(2 * T)))) →
      (∀ σ ∈ Icc (-T) T, ∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) (L * √(2 * T)) → Ψ σ x ≠ 0) →
      (∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) (L * √(2 * T)) →
        0 < (deriv (Ψ (-T)) x / Ψ (-T) x).im) →
      (∀ σ ∈ Icc (-T) T, ∀ z ∈ closedBall (p : ℂ) (L * √(2 * T)),
        ‖Ψ σ z - A * heatPoly k (z - p) σ‖ ≤ δ * ‖A‖ * (‖z - p‖ + √(2 * T)) ^ k) →
      False := by
  classical
  set R := hroots k
  have hcard : R.card = k := hroots_card k
  -- the minimal gap `G`
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.1 (show 1 < R.card by omega)
  have hoff : R.offDiag.Nonempty := ⟨(a₀, b₀), Finset.mem_offDiag.2 ⟨ha₀, hb₀, hab⟩⟩
  set S2 := R.offDiag.image fun q : ℝ × ℝ => |q.1 - q.2|
  have hS2 : S2.Nonempty := hoff.image _
  set G := S2.min' hS2
  have hG : 0 < G := by
    obtain ⟨q, hq, hqG⟩ := Finset.mem_image.1 (Finset.min'_mem S2 hS2)
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hq
    rw [show G = S2.min' hS2 from rfl, ← hqG]
    exact abs_pos.2 (sub_ne_zero.2 hne)
  have hGle : ∀ h ∈ R, ∀ h' ∈ R, h ≠ h' → G ≤ |h - h'| := fun h hh h' hh' hne =>
    Finset.min'_le S2 |h - h'| (Finset.mem_image.2 ⟨(h, h'), Finset.mem_offDiag.2 ⟨hh, hh', hne⟩,
      rfl⟩)
  -- a bound `H` on the zeros
  set H := ∑ h ∈ R, |h|
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun h _ => abs_nonneg h
  have hH : ∀ h ∈ R, |h| ≤ H := fun h hh =>
    Finset.single_le_sum (f := fun h => |h|) (fun i _ => abs_nonneg i) hh
  -- the constants
  set η := min (1 / 2) (G / (4 * (k + 1)))
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηG : η ≤ G / (4 * (k + 1)) := min_le_right _ _
  have hηG4 : η ≤ G / 4 := hηG.trans (div_le_div_of_nonneg_left hG.le (by norm_num)
    (by nlinarith))
  set rh := 2 * (H + 1) + 80 * k * η
  have hrh : 2 * (H + 1) ≤ rh := le_add_of_nonneg_right (by positivity)
  set L := rh + 1
  -- lower bounds by compactness
  have hsmall : ∃ m > 0, ∀ h ∈ R, ∀ x ∈ sphere (h : ℂ) η, m ≤ ‖aeval x (hermite k)‖ := by
    obtain ⟨m, hm, hmK⟩ := exists_pos_lower (K := ⋃ h ∈ R, sphere (h : ℂ) η)
      (f := fun x => aeval x (hermite k))
      (R.finite_toSet.isCompact_biUnion fun h _ => isCompact_sphere _ _)
      ⟨(a₀ : ℂ) + η, Set.mem_biUnion ha₀ (by simp [abs_of_pos hη])⟩
      (Polynomial.continuous_aeval _).continuousOn (by
        intro x hx h0
        obtain ⟨h, hh, hx⟩ := Set.mem_iUnion₂.1 hx
        obtain ⟨h', hh', rfl⟩ := aeval_hermite_eq_zero_iff.1 h0
        have hd : |h' - h| = η := by
          rw [mem_sphere, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hx
          exact hx
        by_cases heq : h' = h
        · rw [heq, sub_self, abs_zero] at hd; linarith
        · have := hGle h' hh' h hh heq
          have : G / (4 * (k + 1)) < G := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          linarith)
    exact ⟨m, hm, fun h hh x hx => hmK x (Set.mem_biUnion hh hx)⟩
  obtain ⟨m₁, hm₁, hm₁'⟩ := hsmall
  have hbig : ∀ ρh, H < ρh → ∃ m > 0, ∀ w : ℂ, ‖w‖ = ρh → ∀ σ : ℝ, |σ| ≤ 1 / 2 →
      m ≤ ‖heatPoly k w σ‖ := by
    intro ρh hρh
    obtain ⟨m, hm, hmK⟩ := exists_pos_lower
      (K := sphere (0 : ℂ) ρh ×ˢ (Icc (-1 / 2) (1 / 2) : Set ℝ))
      (f := fun q : ℂ × ℝ => heatPoly k q.1 q.2)
      ((isCompact_sphere _ _).prod isCompact_Icc)
      ⟨((ρh : ℂ), 0), by simp [abs_of_pos (lt_of_le_of_lt hH0 hρh)], by norm_num⟩
      ((continuous_heatPoly k).comp (continuous_fst.prodMk
        (Complex.continuous_ofReal.comp continuous_snd))).continuousOn (by
        rintro ⟨w, σ⟩ ⟨hw, hσ⟩
        rw [mem_sphere_zero_iff_norm] at hw
        exact heatPoly_ne_zero_large hH0 hH (by rw [hw]; exact hρh)
          (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩))
    refine ⟨m, hm, fun w hw σ hσ => hmK (w, σ) ⟨?_, ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm]; exact hw
    · rw [abs_le] at hσ; exact ⟨by linarith, hσ.2⟩
  obtain ⟨mL, hmL, hmL'⟩ := hbig L (by simp only [L]; linarith)
  obtain ⟨mr, hmr, hmr'⟩ := hbig rh (by linarith)
  set ε : ℝ := 1 / 25
  set δ := 1 / 2 * min (m₁ / (H + 2) ^ k) (min (mL / (L + 1) ^ k) (ε * mr / (rh + 1) ^ k))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ * (H + 2) ^ k ≤ 1 / 2 * m₁ := by
    have : δ ≤ 1 / 2 * (m₁ / (H + 2) ^ k) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    calc δ * (H + 2) ^ k ≤ 1 / 2 * (m₁ / (H + 2) ^ k) * (H + 2) ^ k := by gcongr
      _ = 1 / 2 * m₁ := by field_simp
  have hδ2 : δ * (L + 1) ^ k ≤ 1 / 2 * mL := by
    have : δ ≤ 1 / 2 * (mL / (L + 1) ^ k) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hp : (0 : ℝ) < (L + 1) ^ k := by positivity
    calc δ * (L + 1) ^ k ≤ 1 / 2 * (mL / (L + 1) ^ k) * (L + 1) ^ k := by gcongr
      _ = 1 / 2 * mL := by field_simp
  have hδ3 : δ * (rh + 1) ^ k ≤ 1 / 2 * (ε * mr) := by
    have : δ ≤ 1 / 2 * (ε * mr / (rh + 1) ^ k) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hp : (0 : ℝ) < (rh + 1) ^ k := by positivity
    calc δ * (rh + 1) ^ k ≤ 1 / 2 * (ε * mr / (rh + 1) ^ k) * (rh + 1) ^ k := by gcongr
      _ = 1 / 2 * (ε * mr) := by field_simp
  refine ⟨δ, hδ, L, by positivity, ?_⟩
  intro Ψ T p A hT hA hc han hreal htw hcl
  set t := √(2 * T) with ht_def
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht2 : t ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hA
  -- the error bound at points with `|z - p| ≤ c t`
  have herr : ∀ σ ∈ Icc (-T) T, ∀ z ∈ closedBall (p : ℂ) (L * t), ∀ c : ℝ, ‖z - p‖ ≤ c * t →
      ‖Ψ σ z - A * heatPoly k (z - p) σ‖ ≤ δ * ‖A‖ * t ^ k * (c + 1) ^ k := by
    intro σ hσ z hz c hc
    refine (hcl σ hσ z hz).trans ?_
    have : (‖z - p‖ + t) ^ k ≤ (c * t + t) ^ k := by gcongr
    calc δ * ‖A‖ * (‖z - p‖ + t) ^ k ≤ δ * ‖A‖ * (c * t + t) ^ k := by gcongr
      _ = δ * ‖A‖ * t ^ k * (c + 1) ^ k := by rw [show c * t + t = t * (c + 1) by ring, mul_pow]; ring
  have hσ1 : ∀ σ ∈ Icc (-T) T, |σ / t ^ 2| ≤ 1 / 2 := fun σ hσ => by
    rw [ht2, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * T), div_le_iff₀ (by linarith)]
    rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
  have hnormH : ∀ (z : ℂ) (σ : ℝ), ‖A * heatPoly k (z - p) σ‖
      = ‖A‖ * t ^ k * ‖heatPoly k ((z - p) / t) ((σ / t ^ 2 : ℝ) : ℂ)‖ := fun z σ => by
    rw [heatPoly_rescale k ht, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le]; ring
  have hzt : ∀ z : ℂ, ‖(z - p) / t‖ = ‖z - p‖ / t := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hTI : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hTI' : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hLt : rh * t < L * t := by simp only [L]; nlinarith
  refine cluster_contradiction (Ψ := Ψ) hk (T := T) (ρ := L * t) (r := rh * t) (η := η)
    (gs := G / 2) (ε := ε) (p := p) (a := A) hT hA hη (by linarith) (by positivity)
    (fun h hh h' hh' hne => by linarith [hGle h hh h' hh' hne]) ?_ ?_ ?_ hLt (by norm_num) ?_
    hc han ?_ hreal htw ?_ ?_ ?_
  · -- `(k - 1) η² ≤ (G/2)²/4`
    have h1 : η * (4 * (k + 1)) ≤ G := by rw [← le_div_iff₀ (by positivity)]; exact hηG
    have h2 : ((k : ℝ) - 1) ≤ (k + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg η]
  · intro h hh
    have := hH h hh
    rw [mul_div_assoc]
    have : |h| + η ≤ rh / 2 := by simp only [rh]; nlinarith
    nlinarith
  · have : 4 * η ≤ rh := by linarith
    nlinarith
  · -- the product factor on the middle circle
    have hrh0 : 0 < rh := by linarith
    have e : 4 * η * t / (rh * t) = 4 * η / rh := by field_simp
    rw [e]
    have hq : 0 ≤ 4 * η / rh := by positivity
    have hkq : (k : ℝ) * (4 * η / rh) ≤ 1 / 20 := by
      rw [mul_div_assoc', div_le_iff₀ hrh0]
      have : 80 * k * η ≤ rh := le_add_of_nonneg_left (by positivity)
      nlinarith
    have h1 := one_add_pow_le hq (by linarith : (k : ℝ) * (4 * η / rh) < 1)
    have h2 : 1 / (1 - (k : ℝ) * (4 * η / rh)) ≤ 20 / 19 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : (1 + 4 * η / rh) ^ k ≤ 20 / 19 := h1.trans h2
    calc (1 + 4 * η / rh) ^ k * (1 + ε) ≤ 20 / 19 * (1 + ε) := by gcongr
      _ ≤ 1.1 := by norm_num [ε]
  · -- the big circle
    intro σ hσ z hz
    have hzn : ‖z - p‖ = L * t := by rw [← dist_eq_norm]; exact hz
    have h1 := herr σ hσ z (sphere_subset_closedBall hz) L (le_of_eq hzn)
    rw [hnormH]
    have h2 := hmL' ((z - p) / t) (by rw [hzt, hzn]; field_simp) (σ / t ^ 2) (hσ1 σ hσ)
    have h3 : δ * ‖A‖ * t ^ k * (L + 1) ^ k ≤ ‖A‖ * t ^ k * (1 / 2 * mL) := by
      calc δ * ‖A‖ * t ^ k * (L + 1) ^ k = ‖A‖ * t ^ k * (δ * (L + 1) ^ k) := by ring
        _ ≤ _ := by gcongr
    have h4 : ‖A‖ * t ^ k * (1 / 2 * mL) < ‖A‖ * t ^ k * mL := by
      have : 0 < ‖A‖ * t ^ k := by positivity
      nlinarith
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ < _ := h4
      _ ≤ _ := by gcongr
  · -- small circles at `-T`
    intro h hh z hz
    have hzn : ‖z - ((p : ℂ) + t * h)‖ = η * t := by rw [← dist_eq_norm]; exact hz
    have hzp : ‖z - p‖ ≤ (H + 1) * t := by
      have : ‖z - p‖ ≤ ‖z - ((p : ℂ) + t * h)‖ + ‖(t : ℂ) * h‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_zero_right]
        calc dist z p ≤ dist z ((p : ℂ) + t * h) + dist ((p : ℂ) + t * h) p := dist_triangle _ _ _
          _ = _ := by rw [dist_eq_norm ((p : ℂ) + t * h), add_sub_cancel_left, dist_zero_right]
      rw [hzn, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Real.norm_eq_abs] at this
      have := hH h hh
      nlinarith
    have hzB : z ∈ closedBall (p : ℂ) (L * t) := by
      rw [mem_closedBall, dist_eq_norm]
      have : (H + 1) * t ≤ L * t := by simp only [L]; nlinarith
      linarith
    have h1 := herr (-T) hTI z hzB (H + 1) hzp
    push_cast at h1
    have hx : (z - p) / t ∈ sphere (h : ℂ) η := by
      rw [mem_sphere, dist_eq_norm]
      have e : (z - p) / t - h = (z - ((p : ℂ) + t * h)) / t := by field_simp; ring
      rw [e, norm_div, hzn, Complex.norm_real, Real.norm_of_nonneg ht.le]; field_simp
    have h2 := hm₁' h hh _ hx
    have hR : ‖A * heatPoly k (z - p) (-(T : ℂ))‖
        = ‖A‖ * (t ^ k * ‖aeval ((z - p) / t) (hermite k)‖) := by
      rw [heatPoly_neg k hT, ← ht_def, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
    rw [hR]
    have h3 : δ * ‖A‖ * t ^ k * (H + 1 + 1) ^ k ≤ ‖A‖ * t ^ k * (1 / 2 * m₁) := by
      calc δ * ‖A‖ * t ^ k * (H + 1 + 1) ^ k = ‖A‖ * t ^ k * (δ * (H + 2) ^ k) := by ring
        _ ≤ _ := by gcongr
    have h4 : 0 < ‖A‖ * t ^ k := by positivity
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ < ‖A‖ * t ^ k * m₁ := by nlinarith
      _ ≤ ‖A‖ * (t ^ k * ‖aeval ((z - p) / t) (hermite k)‖) := by
          rw [← mul_assoc]; gcongr
  · -- the middle circle at `-T`
    intro z hz
    have hzn : ‖z - p‖ = rh * t := by rw [← dist_eq_norm]; exact hz
    have hzB : z ∈ closedBall (p : ℂ) (L * t) := by
      rw [mem_closedBall, dist_eq_norm, hzn]; exact hLt.le
    have h1 := herr (-T) hTI z hzB rh (le_of_eq hzn)
    push_cast at h1
    have h2 := hmr' ((z - p) / t) (by rw [hzt, hzn]; field_simp) (-T / t ^ 2) (hσ1 (-T) hTI)
    have hn := hnormH z (-T)
    push_cast at hn
    rw [hn]
    have h3 : δ * ‖A‖ * t ^ k * (rh + 1) ^ k ≤ ‖A‖ * t ^ k * (1 / 2 * (ε * mr)) := by
      calc δ * ‖A‖ * t ^ k * (rh + 1) ^ k = ‖A‖ * t ^ k * (δ * (rh + 1) ^ k) := by ring
        _ ≤ _ := by gcongr
    have h4 : 0 < ‖A‖ * t ^ k := by positivity
    have h2' : mr ≤ ‖heatPoly k ((z - p) / t) (-(T : ℂ) / (t : ℂ) ^ 2)‖ := by
      have := h2; push_cast at this; exact this
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ ≤ ε * (‖A‖ * t ^ k * mr) := by nlinarith [hmr]
      _ ≤ ε * (‖A‖ * t ^ k * ‖heatPoly k ((z - p) / t) (-(T : ℂ) / (t : ℂ) ^ 2)‖) := by
          gcongr
  · -- the small circle at `+T`
    intro h hh z hz
    have hzn : ‖z - ((p : ℂ) + I * t * h)‖ = η * t := by rw [← dist_eq_norm]; exact hz
    have hzp : ‖z - p‖ ≤ (H + 1) * t := by
      have : ‖z - p‖ ≤ ‖z - ((p : ℂ) + I * t * h)‖ + ‖I * (t : ℂ) * h‖ := by
        calc ‖z - p‖ = ‖(z - ((p : ℂ) + I * t * h)) + I * t * h‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [hzn, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.le, Real.norm_eq_abs] at this
      have := hH h hh
      nlinarith
    have hzB : z ∈ closedBall (p : ℂ) (L * t) := by
      rw [mem_closedBall, dist_eq_norm]
      have : (H + 1) * t ≤ L * t := by simp only [L]; nlinarith
      linarith
    have h1 := herr T hTI' z hzB (H + 1) hzp
    have hx : (z - p) / (I * t) ∈ sphere (h : ℂ) η := by
      rw [mem_sphere, dist_eq_norm]
      have e : (z - p) / (I * t) - h = (z - ((p : ℂ) + I * t * h)) / (I * t) := by
        field_simp; ring
      rw [e, norm_div, hzn, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      field_simp
    have h2 := hm₁' h hh _ hx
    have hR : ‖A * heatPoly k (z - p) (T : ℂ)‖
        = ‖A‖ * (t ^ k * ‖aeval ((z - p) / (I * t)) (hermite k)‖) := by
      rw [heatPoly_pos k hT, ← ht_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [hR]
    have h3 : δ * ‖A‖ * t ^ k * (H + 1 + 1) ^ k ≤ ‖A‖ * t ^ k * (1 / 2 * m₁) := by
      calc δ * ‖A‖ * t ^ k * (H + 1 + 1) ^ k = ‖A‖ * t ^ k * (δ * (H + 2) ^ k) := by ring
        _ ≤ _ := by gcongr
    have h4 : 0 < ‖A‖ * t ^ k := by positivity
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ < ‖A‖ * t ^ k * m₁ := by nlinarith
      _ ≤ ‖A‖ * (t ^ k * ‖aeval ((z - p) / (I * t)) (hermite k)‖) := by
          rw [← mul_assoc]; gcongr

end Untwisting
