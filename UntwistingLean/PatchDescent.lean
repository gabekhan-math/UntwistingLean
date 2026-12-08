import UntwistingLean.Scaling
import UntwistingLean.WindowDescent

/-!
# `cor:descend` on patches (the paper's units)

If the centre of a patch with parameters `(ε, w, T̂)` is `M̄^{-3}`-flat at the central time
(in the normalised window of `lem:scaling`), then the same functions form a patch with
`ε' = 3 M̄^{-3} ε`, `w' = w/(4M̄)`, `T̂' = 1/(300 log M̄)`: the level-`(n+1)` polydisc of
`def:levels`, `T_{n+1} = w_{n+1}² T̂'` (`J = 3`). Here `Γ = M̄ ≥ 6`, `log M̄ ≥ 15`.
-/

open Metric Set Filter Topology Nat

namespace Untwisting

lemma Ppoly_mono {xc tc w T w' T' : ℝ} (hw : w' ≤ w) (hT : w' ^ 2 * T' ≤ w ^ 2 * T) :
    Ppoly xc tc w' T' ⊆ Ppoly xc tc w T := fun _ hp =>
  ⟨ball_subset_ball hw hp.1, ball_subset_ball hT hp.2⟩

namespace Patch
variable {Γ : ℝ} (P : Patch Γ)

/-- The inverse of the affine map. -/
noncomputable def Ainv (p : ℂ × ℂ) : ℂ × ℂ := ((p.1 - P.xc) / P.w, (p.2 - P.tc) / (P.w : ℂ) ^ 2)

lemma A_Ainv (p : ℂ × ℂ) : P.A (P.Ainv p) = p := by
  have := P.w_ne
  simp only [A, Ainv]
  ext <;> field_simp <;> ring

lemma norm_Ainv1 (p : ℂ × ℂ) : ‖(P.Ainv p).1‖ = ‖p.1 - P.xc‖ / P.w := by
  simp only [Ainv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hw]

lemma norm_Ainv2 (p : ℂ × ℂ) : ‖(P.Ainv p).2‖ = ‖p.2 - P.tc‖ / P.w ^ 2 := by
  simp only [Ainv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hw]

/-- The bound of `cor:descend` at a point of the smaller polydisc. -/
lemma descend_bound (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / j ! ≤ (1 / Γ) ^ 3)
    {p : ℂ × ℂ} (hp : p ∈ Ppoly P.xc P.tc (P.w / (4 * Γ)) (1 / (300 * Real.log Γ))) :
    ‖P.ψ p‖ ≤ 3 * (3 * (1 / Γ) ^ 3 * P.ε) ∧ ‖P.ψs p‖ ≤ 3 * (3 * (1 / Γ) ^ 3 * P.ε) := by
  have hw := P.hw
  have hε := P.hε
  have hΓ0 : 0 < Γ := by linarith
  have hlog : 0 < Real.log Γ := by linarith
  obtain ⟨h1, h2⟩ := hp
  rw [mem_ball, dist_eq_norm] at h1 h2
  have hz : ‖(P.Ainv p).1‖ < 1 / (4 * Γ) := by
    rw [P.norm_Ainv1, div_lt_iff₀ hw]
    calc ‖p.1 - P.xc‖ < P.w / (4 * Γ) := h1
      _ = 1 / (4 * Γ) * P.w := by ring
  have hσ2 : ‖(P.Ainv p).2‖ < (1 / (4 * Γ)) ^ 2 / (300 * Real.log Γ) := by
    rw [P.norm_Ainv2, div_lt_iff₀ (by positivity)]
    calc ‖p.2 - P.tc‖ < (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ)) := h2
      _ = (1 / (4 * Γ)) ^ 2 / (300 * Real.log Γ) * P.w ^ 2 := by ring
  have hσ1 : ‖(P.Ainv p).2‖ < P.window.T / 2 := by
    refine hσ2.trans_le ?_
    have hT := P.hT0
    have hq : (1 / (4 * Γ)) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    show (1 / (4 * Γ)) ^ 2 / (300 * Real.log Γ) ≤ P.T / 2
    calc (1 / (4 * Γ)) ^ 2 / (300 * Real.log Γ) ≤ (1 / 2) / (300 * Real.log Γ) := by gcongr
      _ = 1 / (300 * Real.log Γ) / 2 := by ring
      _ ≤ P.T / 2 := by gcongr
  obtain ⟨b1, b2⟩ := P.window.descend hM hL hflat hz hσ1 hσ2
  have e1 : P.window.ψ (P.Ainv p) = (P.ε : ℂ)⁻¹ * P.ψ p := by
    show (P.ε : ℂ)⁻¹ * P.ψ (P.A (P.Ainv p)) = _; rw [P.A_Ainv]
  have e2 : P.window.ψs (P.Ainv p) = (P.ε : ℂ)⁻¹ * P.ψs p := by
    show (P.ε : ℂ)⁻¹ * P.ψs (P.A (P.Ainv p)) = _; rw [P.A_Ainv]
  rw [e1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
    inv_mul_le_iff₀ hε] at b1
  rw [e2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
    inv_mul_le_iff₀ hε] at b2
  constructor <;> linarith

/-- **cor:descend** on patches: a flat centre gives the next-level patch. -/
noncomputable def descend (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / j ! ≤ (1 / Γ) ^ 3) :
    Patch Γ :=
  have hw := P.hw
  have hε := P.hε
  have hΓ0 : 0 < Γ := by linarith
  have hlog : 0 < Real.log Γ := by linarith
  have hsub : Ppoly P.xc P.tc (P.w / (4 * Γ)) (1 / (300 * Real.log Γ)) ⊆ P.U := by
    apply Ppoly_mono
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · have hT := P.hT0
      have : (P.w / (4 * Γ)) ^ 2 ≤ P.w ^ 2 := by
        rw [div_pow]; apply _root_.div_le_self (by positivity); nlinarith
      exact mul_le_mul this hT (by positivity) (by positivity)
  have hsmall : (3 * (1 / Γ) ^ 3 * P.ε) * (P.w / (4 * Γ)) ≤ P.ε * P.w / 8 := by
    have h1 : (1 / Γ) ^ 3 ≤ 1 / 6 := by
      calc (1 / Γ) ^ 3 ≤ (1 / 6) ^ 3 := by gcongr
        _ ≤ 1 / 6 := by norm_num
    have h2 : P.w / (4 * Γ) ≤ P.w / 24 := by
      apply div_le_div_of_nonneg_left hw.le (by norm_num); linarith
    calc (3 * (1 / Γ) ^ 3 * P.ε) * (P.w / (4 * Γ)) ≤ (3 * (1 / 6) * P.ε) * (P.w / 24) := by gcongr
      _ ≤ P.ε * P.w / 8 := by nlinarith
  have hεw : P.ε * P.w ≤ 1 := by
    have := P.hη1; nlinarith [mul_pos hε hw]
  have hη' : (3 * (1 / Γ) ^ 3 * P.ε) ^ 2 * (P.w / (4 * Γ)) ^ 2 ≤ 1 / 64 := by
    rw [← mul_pow]
    have h0 : 0 ≤ (3 * (1 / Γ) ^ 3 * P.ε) * (P.w / (4 * Γ)) := by positivity
    calc ((3 * (1 / Γ) ^ 3 * P.ε) * (P.w / (4 * Γ))) ^ 2 ≤ (P.ε * P.w / 8) ^ 2 := by gcongr
      _ ≤ (1 / 8) ^ 2 := by gcongr <;> first | positivity | linarith
      _ = 1 / 64 := by norm_num
  have hT1 : 1 / (300 * Real.log Γ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  { xc := P.xc, tc := P.tc, ε := 3 * (1 / Γ) ^ 3 * P.ε, w := P.w / (4 * Γ),
    T := 1 / (300 * Real.log Γ),
    ψ := P.ψ, ψs := P.ψs, ν := P.ν, ϖ := P.ϖ
    hε := by positivity
    hw := by positivity
    hΓ := P.hΓ
    hη1 := by linarith
    hT0 := le_rfl
    hT1 := hT1
    hηT := by
      have h0 : 0 ≤ (3 * (1 / Γ) ^ 3 * P.ε) ^ 2 * (P.w / (4 * Γ)) ^ 2 := by positivity
      calc (3 * (1 / Γ) ^ 3 * P.ε) ^ 2 * (P.w / (4 * Γ)) ^ 2 * (1 / (300 * Real.log Γ))
          ≤ 1 / 64 * 1 := by gcongr
        _ ≤ 1 / 45 := by norm_num
    aψ := P.aψ.mono hsub
    aψs := P.aψs.mono hsub
    aν := P.aν.mono hsub
    aϖ := P.aϖ.mono hsub
    W1ψ := fun p hp => P.W1ψ p (hsub hp)
    W1ν := fun x t hp => P.W1ν x t (hsub hp)
    W1ϖ := fun x t hp => P.W1ϖ x t (hsub hp)
    W2ψ := fun p hp => (P.descend_bound hM hL hflat hp).1
    W2ψs := fun p hp => (P.descend_bound hM hL hflat hp).2
    W2ν := fun x hx => P.W2ν x (ball_subset_ball (by
      rw [div_le_iff₀ (by positivity)]; nlinarith) hx)
    W2ϖ := fun t ht => P.W2ϖ t (hsub (⟨mem_ball_self (by positivity), ht⟩ :
      ((P.xc : ℂ), t) ∈ Ppoly P.xc P.tc (P.w / (4 * Γ)) (1 / (300 * Real.log Γ)))).2
    W3ψ := fun p hp => P.W3ψ p (hsub hp)
    W3ν := fun p hp => P.W3ν p (hsub hp)
    W3ϖ := fun p hp => P.W3ϖ p (hsub hp)
    W4 := fun x t hp => P.W4 x t (hsub hp) }

lemma descend_spec (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)
    (hflat : ∀ j ≤ 3, ‖iteratedDeriv j (fun ξ => P.window.ψ (ξ, 0)) 0‖ / j ! ≤ (1 / Γ) ^ 3) :
    (P.descend hM hL hflat).xc = P.xc ∧ (P.descend hM hL hflat).tc = P.tc ∧
    (P.descend hM hL hflat).ψ = P.ψ ∧ (P.descend hM hL hflat).ψs = P.ψs ∧
    (P.descend hM hL hflat).ε = 3 * (1 / Γ) ^ 3 * P.ε ∧
    (P.descend hM hL hflat).w = P.w / (4 * Γ) ∧
    (P.descend hM hL hflat).T = 1 / (300 * Real.log Γ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Patch

end Untwisting
