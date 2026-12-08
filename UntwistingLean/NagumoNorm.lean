import Mathlib

/-!
# Nagumo norms (Appendix B, the derivative estimate)

On the disc `D = D(x, w)` with `δ(z) = w - |z - x|`: if `|f| δ^k ≤ N` on `D`, then
`|f'| δ^{k+1} ≤ e (k+1) N` on `D` (`nagumo_deriv`). Proof: Cauchy on the circle of radius `r < δ(z)`
about `z`, where `δ ≥ δ(z) - r`, gives `|f'(z)| ≤ N / (r (δ(z) - r)^k)`; let `r → δ(z)/(k+1)` and use
`(1 + 1/k)^k ≤ e`.
-/

open Metric Filter Topology Real Set

namespace Untwisting

lemma one_add_inv_pow_le_exp (k : ℕ) : ((k + 1 : ℝ) / k) ^ k ≤ exp 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k + 1 : ℝ) / k = 1 + 1 / k := by field_simp
  rw [h1]
  calc (1 + 1 / (k : ℝ)) ^ k ≤ exp (1 / k) ^ k := by
        gcongr; have := add_one_le_exp (1 / (k : ℝ)); linarith
    _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp

theorem nagumo_deriv {f : ℂ → ℂ} {x : ℂ} {w N : ℝ} {k : ℕ}
    (hf : DifferentiableOn ℂ f (ball x w))
    (hN : ∀ ζ ∈ ball x w, ‖f ζ‖ * (w - ‖ζ - x‖) ^ k ≤ N) :
    ∀ z ∈ ball x w, ‖deriv f z‖ * (w - ‖z - x‖) ^ (k + 1) ≤ exp 1 * (k + 1) * N := by
  intro z hz
  set δ := w - ‖z - x‖
  have hδ : 0 < δ := by rw [mem_ball, dist_eq_norm] at hz; simp only [δ]; linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) (hN z hz)
  -- Cauchy on every circle of radius `r ∈ (0, δ)`
  have hcau : ∀ r, 0 < r → r < δ → ‖deriv f z‖ ≤ N / (r * (δ - r) ^ k) := by
    intro r hr hrδ
    have hsub : closedBall z r ⊆ ball x w := by
      intro ζ hζ
      rw [mem_closedBall, dist_eq_norm] at hζ
      rw [mem_ball, dist_eq_norm]
      have : ‖ζ - x‖ ≤ ‖ζ - z‖ + ‖z - x‖ := by
        calc ‖ζ - x‖ = ‖(ζ - z) + (z - x)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      simp only [δ] at hrδ; linarith
    have hd : DiffContOnCl ℂ f (ball z r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hr.ne']; exact hf.mono hsub
    have hb : ∀ ζ ∈ sphere z r, ‖f ζ‖ ≤ N / (δ - r) ^ k := by
      intro ζ hζ
      have hζm := hsub (sphere_subset_closedBall hζ)
      have h1 := hN ζ hζm
      have hδζ : δ - r ≤ w - ‖ζ - x‖ := by
        rw [mem_sphere, dist_eq_norm] at hζ
        have : ‖ζ - x‖ ≤ ‖ζ - z‖ + ‖z - x‖ := by
          calc ‖ζ - x‖ = ‖(ζ - z) + (z - x)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        simp only [δ]; linarith
      have hpos : 0 < δ - r := by linarith
      rw [le_div_iff₀ (by positivity)]
      calc ‖f ζ‖ * (δ - r) ^ k ≤ ‖f ζ‖ * (w - ‖ζ - x‖) ^ k := by gcongr
        _ ≤ N := h1
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hb
    rwa [div_div, mul_comm] at this
  -- let `r → δ/(k+1)` from below
  set r0 := δ / (k + 1)
  have hr0 : 0 < r0 := by positivity
  have hr0δ : r0 ≤ δ := div_le_self hδ.le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hlim : Tendsto (fun r => N / (r * (δ - r) ^ k)) (𝓝[<] r0) (𝓝 (N / (r0 * (δ - r0) ^ k))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [pow_zero, mul_one]
      exact ((continuousAt_const.div continuousAt_id hr0.ne').tendsto).mono_left nhdsWithin_le_nhds
    · have hr0δ' : r0 < δ := by
        simp only [r0]; rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hne : r0 * (δ - r0) ^ k ≠ 0 := mul_ne_zero hr0.ne' (pow_ne_zero _ (by linarith))
      exact ((continuousAt_const.div (continuousAt_id.mul ((continuousAt_const.sub continuousAt_id).pow k))
        hne).tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] r0, ‖deriv f z‖ ≤ N / (r * (δ - r) ^ k) := by
    filter_upwards [Ioo_mem_nhdsLT hr0] with r hr
    exact hcau r hr.1 (lt_of_lt_of_le hr.2 hr0δ)
  have hbound : ‖deriv f z‖ ≤ N / (r0 * (δ - r0) ^ k) := ge_of_tendsto hlim hev
  -- evaluate at `r0 = δ/(k+1)`
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hdr : δ - r0 = δ * k / (k + 1) := by simp only [r0]; field_simp; ring
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, pow_one] at hbound ⊢
    have : r0 = δ := by simp only [r0]; ring
    rw [this] at hbound
    have := one_le_exp (zero_le_one (α := ℝ))
    calc ‖deriv f z‖ * δ ≤ N / δ * δ := by gcongr
      _ = N := by field_simp
      _ ≤ exp 1 * N := by nlinarith
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have e1 : r0 * (δ - r0) ^ k = δ ^ (k + 1) * (k : ℝ) ^ k / (k + 1) ^ (k + 1) := by
      rw [hdr]; simp only [r0]; rw [div_pow, mul_pow]; field_simp; ring
    have hval : N / (r0 * (δ - r0) ^ k) = N * (((k + 1 : ℝ) / k) ^ k * (k + 1)) / δ ^ (k + 1) := by
      rw [e1, div_pow]; field_simp; ring
    rw [hval] at hbound
    have he := one_add_inv_pow_le_exp k
    calc ‖deriv f z‖ * δ ^ (k + 1)
        ≤ N * (((k + 1 : ℝ) / k) ^ k * (k + 1)) / δ ^ (k + 1) * δ ^ (k + 1) := by gcongr
      _ = N * (((k + 1 : ℝ) / k) ^ k * (k + 1)) := by field_simp
      _ ≤ N * (exp 1 * (k + 1)) := by gcongr
      _ = exp 1 * (k + 1) * N := by ring

/-- Nagumo's integration estimate: if `g' = f` on `D(x, w)`, `g(x) = 0` and `|f| δ^{m+2} ≤ N`,
then `|g| δ^{m+1} ≤ N/(m+1)` (integrate along the radius; fencing with the barrier
`B(u) = N/(m+1) ((w-u)^{-(m+1)} - w^{-(m+1)})`). -/
theorem nagumo_integral {f g : ℂ → ℂ} {x : ℂ} {w N : ℝ} {m : ℕ}
    (hg : ∀ z ∈ ball x w, HasDerivAt g (f z) z) (hg0 : g x = 0)
    (hN : ∀ ζ ∈ ball x w, ‖f ζ‖ * (w - ‖ζ - x‖) ^ (m + 2) ≤ N) :
    ∀ z ∈ ball x w, ‖g z‖ * (w - ‖z - x‖) ^ (m + 1) ≤ N / (m + 1) := by
  intro z hz
  set r := ‖z - x‖
  have hr : r < w := by rw [mem_ball, dist_eq_norm] at hz; exact hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have hw : 0 < w := lt_of_le_of_lt hr0 hr
  have hN0 : 0 ≤ N := le_trans (mul_nonneg (norm_nonneg _) (by rw [sub_self, norm_zero, sub_zero]; positivity))
    (hN x (mem_ball_self hw))
  rcases eq_or_lt_of_le hr0 with hr00 | hrpos
  · have : z = x := by rw [← sub_eq_zero, ← norm_eq_zero]; exact hr00.symm
    rw [this, hg0, norm_zero, zero_mul]; exact div_nonneg hN0 (by positivity)
  set v : ℂ := (z - x) / (r : ℂ)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    exact div_self hrpos.ne'
  set ℓ : ℝ → ℂ := fun u => x + (u : ℂ) * v
  have hℓ : ∀ u ∈ Icc (0 : ℝ) r, ℓ u ∈ ball x w ∧ w - ‖ℓ u - x‖ = w - u := by
    intro u hu
    have e : ‖ℓ u - x‖ = u := by
      simp only [ℓ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1, hv, mul_one]
    refine ⟨?_, by rw [e]⟩
    rw [mem_ball, dist_eq_norm, e]; linarith [hu.2]
  have hℓd : ∀ u, HasDerivAt ℓ v u := fun u =>
    (((hasDerivAt_id u).ofReal_comp.mul_const v).const_add x).congr_deriv (by simp)
  set F : ℝ → ℂ := fun u => g (ℓ u)
  have hF : ∀ u ∈ Icc (0 : ℝ) r, HasDerivAt F (f (ℓ u) * v) u := fun u hu =>
    (hg _ (hℓ u hu).1).comp u (hℓd u)
  -- the barrier
  set B : ℝ → ℝ := fun u => N / (m + 1) * (((w - u) ^ (m + 1))⁻¹ - (w ^ (m + 1))⁻¹)
  set B' : ℝ → ℝ := fun u => N / (w - u) ^ (m + 2)
  have hB : ∀ u ∈ Ico (0 : ℝ) r, HasDerivAt B (B' u) u := by
    intro u hu
    have hwu : 0 < w - u := by linarith [hu.2]
    have hp : HasDerivAt (fun u : ℝ => (w - u) ^ (m + 1)) ((m + 1) * (w - u) ^ m * (-1)) u := by
      have := (hasDerivAt_pow (m + 1) (w - u)).comp u ((hasDerivAt_id' u).const_sub w)
      exact this.congr_deriv (by simp only [Nat.add_sub_cancel]; push_cast; ring)
    have h1 := hp.inv (pow_ne_zero _ hwu.ne')
    have h2 := (h1.sub_const ((w ^ (m + 1))⁻¹)).const_mul (N / (m + 1))
    refine h2.congr_deriv ?_
    simp only [B']
    field_simp
    ring
  have hFc : ContinuousOn F (Icc 0 r) := fun u hu => (hF u hu).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Icc 0 r) := by
    intro u hu
    have hwu : 0 < w - u := by linarith [hu.2]
    exact ((continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).pow (m + 1)).inv₀
      (pow_ne_zero _ hwu.ne') |>.sub continuousAt_const))).continuousWithinAt
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hFc
    (fun u hu => (hF u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (B := B) (B' := B') (by simp [F, ℓ, hg0, B])
    hBc (fun u hu => (hB u hu).hasDerivWithinAt) (fun u hu => by
      have hm := hℓ u (Ico_subset_Icc_self hu)
      have hwu : 0 < w - u := by linarith [hu.2]
      rw [norm_mul, hv, mul_one]
      have := hN _ hm.1
      rw [hm.2] at this
      simp only [B']; rw [le_div_iff₀ (by positivity)]; exact this)
    (right_mem_Icc.2 hr0)
  have hFr : F r = g z := by
    simp only [F, ℓ, v]
    congr 1
    rw [mul_div_cancel₀ _ (by exact_mod_cast hrpos.ne')]; ring
  rw [hFr] at hfence
  have hwr : 0 < w - r := by linarith
  calc ‖g z‖ * (w - r) ^ (m + 1) ≤ B r * (w - r) ^ (m + 1) := by gcongr
    _ = N / (m + 1) * (1 - ((w - r) / w) ^ (m + 1)) := by
        simp only [B]; rw [div_pow]; field_simp
    _ ≤ N / (m + 1) := by
        have : 0 ≤ ((w - r) / w) ^ (m + 1) := by positivity
        have : 0 ≤ N / (m + 1) := div_nonneg hN0 (by positivity)
        nlinarith

end Untwisting
