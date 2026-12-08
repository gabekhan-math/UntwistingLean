import Mathlib
import UntwistingLean.FastRare

/-!
# Fast openings over all levels

`fastrare` summed over the levels `λₖ = θ 2^{-k/2}`, with the horizon `H(x) = c √x` of `lem:lin`
(the paper's `H(λ) = λ^{1/2} Γ^{-C_*}`). Every gap in `(0, θ]` lies in some level
(`exists_level`), and `Σ_k (L + k) 2^{-k/4} ≤ 7L + 40`. This is the measure estimate inside
`prop:deficit`, for one branch.
-/

open Metric Set MeasureTheory Filter Topology

namespace Untwisting

lemma exists_level {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hxθ : x ≤ θ) :
    ∃ k, lam θ (k + 1) < x ∧ x ≤ lam θ k := by
  classical
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hex : ∃ n, lam θ n < x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx hθ)
      (show (Real.sqrt 2)⁻¹ < 1 from inv_lt_one_of_one_lt₀ hs2)
    refine ⟨n, ?_⟩
    have : lam θ n = θ * (Real.sqrt 2)⁻¹ ^ n := by rw [lam, inv_pow, div_eq_mul_inv]
    rw [this]
    calc θ * (Real.sqrt 2)⁻¹ ^ n < θ * (x / θ) := mul_lt_mul_of_pos_left hn hθ
      _ = x := by field_simp
  set n₀ := Nat.find hex
  have hn₀ : n₀ ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h, lam, pow_zero, div_one] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  refine ⟨k, ?_, ?_⟩
  · have := Nat.find_spec hex
    rwa [show Nat.find hex = k + 1 from hk] at this
  · have := Nat.find_min hex (show k < n₀ by omega)
    exact not_lt.1 this

lemma sqrt_lam (θ : ℝ) (k : ℕ) (hθ : 0 ≤ θ) :
    Real.sqrt (lam θ k) = Real.sqrt θ * (Real.sqrt (Real.sqrt 2))⁻¹ ^ k := by
  have h2 : Real.sqrt 2 ^ k = (Real.sqrt (Real.sqrt 2) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg 2)]
  rw [lam, Real.sqrt_div' _ (by positivity), h2, Real.sqrt_sq (by positivity), inv_pow,
    div_eq_mul_inv]

/-- `lem:fastrare` summed over all levels, for the horizon `H(x) = c √x`. -/
theorem fastrare_all {θ ρ 𝓜 a b c : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 < ρ)
    (hM : 1 ≤ 𝓜) (hlen : b - a ≤ 2 * ρ) (hc : 0 < c) (hcρ : c * Real.sqrt θ ≤ ρ)
    {g : ℝ → ℝ} (hgpos : ∀ x ∈ Icc a (b + ρ), 0 < g x) (hgc : ContinuousOn g (Icc a (b + ρ)))
    {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ))))
    (hGg : ∀ x ∈ Icc a (b + ρ), G x = ((g x ^ 2 : ℝ) : ℂ))
    (hGM : ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ)), ‖G z‖ ≤ 𝓜) :
    volume {σ ∈ Icc a b | g σ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt (g σ)), 2 * g σ < g (σ + h)}
      ≤ ENNReal.ofReal ((7 * Real.logb 2 (8 * 𝓜 / θ ^ 2) + 40) * (c * Real.sqrt θ)) := by
  set H : ℝ → ℝ := fun x => c * Real.sqrt x
  set L := Real.logb 2 (8 * 𝓜 / θ ^ 2)
  have hL : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    nlinarith
  have hHpos : ∀ x ∈ Ioc 0 θ, 0 < H x := fun x hx => by
    simp only [H]; exact mul_pos hc (Real.sqrt_pos.2 hx.1)
  have hHρ : ∀ x ∈ Ioc 0 θ, H x ≤ ρ := fun x hx =>
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hc.le).trans hcρ
  have hHmono : MonotoneOn H (Ioc 0 θ) := fun x _ y _ hxy =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hc.le
  set E : ℕ → Set ℝ := fun k => {σ ∈ Icc a b | lam θ (k + 1) < g σ ∧ g σ ≤ lam θ k ∧
        ∃ h ∈ Ioc 0 (H (g σ)), 2 * g σ < g (σ + h)}
  have hsub : {σ ∈ Icc a b | g σ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt (g σ)), 2 * g σ < g (σ + h)}
      ⊆ ⋃ k, E k := by
    rintro σ ⟨hσ, hgθ, hh⟩
    have hg0 : 0 < g σ := hgpos σ ⟨hσ.1, by linarith [hσ.2]⟩
    obtain ⟨k, hk1, hk2⟩ := exists_level hθ hg0 hgθ
    exact mem_iUnion.2 ⟨k, hσ, hk1, hk2, hh⟩
  -- the series
  set r : ℝ := (Real.sqrt (Real.sqrt 2))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr : r ≤ 17 / 20 := by
    have h1 : (20 / 17 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    simp only [r]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hr1 : r < 1 := by linarith
  set B : ℕ → ℝ := fun k => (L + k) * H (lam θ k)
  have hBeq : ∀ k, B k = c * Real.sqrt θ * (L * r ^ k + k * r ^ k) := fun k => by
    simp only [B, H]; rw [sqrt_lam θ k hθ.le]; ring
  have hg1 := hasSum_geometric_of_lt_one hr0 hr1
  have hg2 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hBsum : HasSum B (c * Real.sqrt θ * (L * (1 - r)⁻¹ + r / (1 - r) ^ 2)) := by
    have := ((hg1.mul_left L).add hg2).mul_left (c * Real.sqrt θ)
    convert this using 1
    funext k; exact hBeq k
  have hB0 : ∀ k, 0 ≤ B k := fun k => by rw [hBeq k]; positivity
  have h1r : (1 - r)⁻¹ ≤ 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2r : r / (1 - r) ^ 2 ≤ 40 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have hfinal : c * Real.sqrt θ * (L * (1 - r)⁻¹ + r / (1 - r) ^ 2)
      ≤ (7 * L + 40) * (c * Real.sqrt θ) := by
    have : L * (1 - r)⁻¹ ≤ L * 7 := mul_le_mul_of_nonneg_left h1r hL
    have hcs : 0 ≤ c * Real.sqrt θ := by positivity
    nlinarith
  calc volume {σ ∈ Icc a b | g σ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt (g σ)), 2 * g σ < g (σ + h)}
      ≤ volume (⋃ k, E k) := measure_mono hsub
    _ ≤ ∑' k, volume (E k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (B k) := ENNReal.tsum_le_tsum fun k =>
        fastrare k hθ hθ1 hρ hM hlen hHpos hHρ hHmono hgpos hgc hG hGg hGM
    _ = ENNReal.ofReal (∑' k, B k) := (ENNReal.ofReal_tsum_of_nonneg hB0 hBsum.summable).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hBsum.tsum_eq]; exact hfinal)

end Untwisting
