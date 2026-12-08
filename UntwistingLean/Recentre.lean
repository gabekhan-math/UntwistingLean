import Mathlib
import UntwistingLean.WindowFastRare

/-!
# Recentring a window at a near-miss: the arclength reparametrisation

Stage 0 (`reflect_of_real`): a holomorphic function on a disc centred on `ℝ`, real on the reals,
satisfies `g(z̄) = conj g(z)` (identity theorem).

Stage 1 (`NormWindow.arclength`): at a real time `σ₀`, the arclength `S(ξ) = ∫_q^ξ ν(·, σ₀)` has a
holomorphic inverse `φ` on `D(0, 3/64)`, with `φ(0) = q`, `φ(D) ⊆ D̄(q, 1/8)`, `φ' = 1/ν(φ, σ₀)`,
and `φ(z̄) = conj φ(z)`. It is built by the Newton construction of `lem:holo` (`holo_branch` with
`f(ξ, z) = S(ξ) - z`, frozen derivative `a = ν(q, σ₀)`, `|a| ≥ 3/4`, `|ν_ξ| ≤ 5/2`).
See `notes/paper-fixes-from-lean.md`, item 1.
-/

open Set Metric Filter Topology

namespace Untwisting

/-- Stage 0: real on the reals implies the reflection identity on a disc centred on `ℝ`. -/
theorem reflect_of_real {g : ℂ → ℂ} {c R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball (c : ℂ) R))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → (g x).im = 0) :
    ∀ z ∈ ball (c : ℂ) R, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
  have hcc : starRingEnd ℂ (c : ℂ) = c := Complex.conj_ofReal c
  have hconjm : ∀ z ∈ ball (c : ℂ) R, starRingEnd ℂ z ∈ ball (c : ℂ) R := fun z hz => by
    rw [mem_ball, dist_eq_norm, ← hcc, ← map_sub, Complex.norm_conj, ← dist_eq_norm]; exact hz
  set h : ℂ → ℂ := fun z => starRingEnd ℂ (g (starRingEnd ℂ z))
  have hga : AnalyticOnNhd ℂ g (ball (c : ℂ) R) := hg.analyticOnNhd isOpen_ball
  have hha : AnalyticOnNhd ℂ h (ball (c : ℂ) R) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_ball
    have hd := ((hg _ (hconjm z hz)).differentiableAt
      (isOpen_ball.mem_nhds (hconjm z hz))).hasDerivAt.conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableAt.differentiableWithinAt
  have hc0 : (c : ℂ) ∈ ball (c : ℂ) R := mem_ball_self hR
  have hfreq : ∃ᶠ z in 𝓝[≠] (c : ℂ), h z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set δ := min ε R / 2
    have hδ : 0 < δ := by positivity
    have hδε : δ < ε := by have := min_le_left ε R; simp only [δ]; linarith
    have hδR : δ < R := by have := min_le_right ε R; simp only [δ]; linarith
    refine ⟨((c + δ : ℝ) : ℂ), hεU ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [show c + δ - c = δ by ring, abs_of_pos hδ]; exact hδε
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
    · have hm : (((c + δ : ℝ)) : ℂ) ∈ ball (c : ℂ) R := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [show c + δ - c = δ by ring, abs_of_pos hδ]; exact hδR
      simp only [h, Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.2 (hreal _ hm)
  have heq := hha.eqOn_of_preconnected_of_frequently_eq hga (convex_ball _ _).isPreconnected hc0 hfreq
  intro z hz
  have := heq hz
  simp only [h] at this
  rw [← this, Complex.conj_conj]

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

set_option maxHeartbeats 8000000 in
/-- Stage 1: the holomorphic arclength reparametrisation at a real time `σ₀`. -/
theorem arclength {σ0 q : ℝ} (hσ0 : |σ0| ≤ w.T / 4) (hq : |q| ≤ 1 / 4) :
    ∃ S φ : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt S (w.ν (z, σ0)) z) ∧ S q = 0 ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) (3 / 64)) ∧ φ 0 = q ∧
      ∀ z ∈ ball (0 : ℂ) (3 / 64), φ z ∈ closedBall (q : ℂ) (1 / 8) ∧ S (φ z) = z ∧
        HasDerivAt φ (w.ν (φ z, σ0))⁻¹ z ∧ φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := by
  have hT := w.T_pos
  have hσb : ((σ0 : ℝ) : ℂ) ∈ ball (0 : ℂ) w.T := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, (z, ((σ0 : ℝ) : ℂ)) ∈ Upoly w.T := fun z hz => ⟨hz, hσb⟩
  set ν0 : ℂ → ℂ := fun z => w.ν (z, σ0)
  have hν0 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt ν0 (pξ w.ν (z, σ0)) z := fun z hz =>
    hasDerivAt_slice_ξ w.aν (hmem z hz)
  have hν0d : DifferentiableOn ℂ ν0 (ball (0 : ℂ) 1) := fun z hz =>
    (hν0 z hz).differentiableAt.differentiableWithinAt
  -- the primitive `S`
  obtain ⟨S, hS0, hS⟩ := hν0d.isExactOn_ball.with_val_at (q : ℂ) 0
  have hqn : ‖(q : ℂ)‖ ≤ 1 / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hqb : (q : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; linarith
  set a := ν0 q
  have ha : 3 / 4 ≤ ‖a‖ := (w.nu_bounds (hmem q hqb)).1
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; norm_num at ha
  have hB : ∀ ξ ∈ closedBall (q : ℂ) (1 / 8), ‖ξ‖ < 1 / 2 := fun ξ hξ => by
    rw [mem_closedBall, dist_eq_norm] at hξ
    have : ‖ξ‖ ≤ ‖(q : ℂ)‖ + ‖ξ - q‖ := by
      calc ‖ξ‖ = ‖(q : ℂ) + (ξ - q)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hB1 : ∀ ξ ∈ closedBall (q : ℂ) (1 / 8), ξ ∈ ball (0 : ℂ) 1 := fun ξ hξ => by
    rw [mem_ball, dist_zero_right]; linarith [hB ξ hξ]
  -- `holo_branch` with `f(ξ, z) = S ξ - z`
  set f : ℂ → ℂ → ℂ := fun ξ z => S ξ - z
  have hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2)
      (closedBall (q : ℂ) (1 / 8) ×ˢ ball (0 : ℂ) (3 / 64)) := by
    intro p hp
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => S p.1) p :=
      (hS p.1 (hB1 p.1 hp.1)).differentiableAt.comp p differentiableAt_fst
    exact (h1.sub differentiableAt_snd).differentiableWithinAt
  have hlip : ∀ σ ∈ ball (0 : ℂ) (3 / 64), ∀ ξ ∈ closedBall (q : ℂ) (1 / 8),
      ∀ ξ' ∈ closedBall (q : ℂ) (1 / 8), ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖ := by
    intro σ _
    refine lip_of_deriv (f' := ν0) (fun ξ hξ => ((hS ξ (hB1 ξ hξ)).sub_const σ).hasDerivWithinAt)
      fun ξ hξ => ?_
    have hm := mvt_ball (c := 0) (R := 1 / 2) (x := (q : ℂ)) (y := ξ) (g := ν0)
      (g' := fun z => pξ w.ν (z, σ0))
      (fun z hz => hν0 z (ball_subset_ball (by norm_num) hz))
      (fun z hz => w.dnu_le (by rwa [mem_ball, dist_zero_right] at hz) hσb)
      (by rw [mem_ball, dist_zero_right]; linarith) (by rw [mem_ball, dist_zero_right]; exact hB ξ hξ)
    have hξq : ‖ξ - q‖ ≤ 1 / 8 := by rw [← dist_eq_norm]; exact hξ
    calc ‖ν0 ξ - a‖ ≤ 5 / 2 * ‖ξ - q‖ := hm
      _ ≤ ‖a‖ / 2 := by linarith
  have hqq : ∀ σ ∈ ball (0 : ℂ) (3 / 64), ‖f q σ‖ ≤ ‖a‖ * (1 / 8) / 2 := by
    intro σ hσ
    simp only [f, hS0, zero_sub, norm_neg]
    rw [mem_ball, dist_zero_right] at hσ
    linarith
  obtain ⟨φ, hφd, hbr⟩ := holo_branch (f := f) ha0 (by norm_num) hf hlip hqq
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (3 / 64) := mem_ball_self (by norm_num)
  -- `φ 0 = q`
  have hφ0 : φ 0 = q := by
    refine ((hbr 0 h0b).2.2 q (mem_closedBall_self (by norm_num)) ?_).symm
    simp only [f, hS0, sub_self]
  -- realness of `S` on the reals, hence reflection
  have hSreal : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (S x).im = 0 := by
    intro x hx
    have hxn : |x| < 1 := by rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hx
    have hsub : uIcc q x ⊆ {t : ℝ | |t| < 1} := fun t ht => by
      simp only [mem_setOf_eq]
      rcases le_total q x with h | h
      · rw [uIcc_of_le h] at ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2,
          abs_lt.1 hxn, (abs_le.1 hq)]
      · rw [uIcc_of_ge h] at ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, abs_lt.1 hxn,
          (abs_le.1 hq)]
    have hmb : ∀ t : ℝ, |t| < 1 → (t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht => by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
    have hd : ∀ t ∈ uIcc q x, HasDerivWithinAt (fun t : ℝ => (S t).im) ((ν0 t).im) (uIcc q x) t :=
      fun t ht => (hasDerivAt_im (hS _ (hmb t (hsub ht))).comp_ofReal).hasDerivWithinAt
    have hb : ∀ t ∈ uIcc q x, ‖(ν0 t).im‖ ≤ 0 := fun t ht => by
      rw [w.W1ν t σ0 (hmem _ (hmb t (hsub ht))), norm_zero]
    have := (convex_uIcc q x).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
      right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hS0, Complex.zero_im] at this
    exact this
  have hSrefl := reflect_of_real (c := 0) (R := 1) (by norm_num)
    (fun z hz => (hS z (by simpa using hz)).differentiableAt.differentiableWithinAt)
    (fun x hx => hSreal x (by simpa using hx))
  have hrefl : ∀ ξ ∈ closedBall (q : ℂ) (1 / 8), ∀ σ ∈ ball (0 : ℂ) (3 / 64),
      f (starRingEnd ℂ ξ) (starRingEnd ℂ σ) = starRingEnd ℂ (f ξ σ) := by
    intro ξ hξ σ _
    simp only [f, map_sub]
    rw [hSrefl ξ (by simpa using hB1 ξ hξ)]
  refine ⟨S, φ, hS, hS0, hφd, hφ0, fun z hz => ?_⟩
  obtain ⟨hm, hz0, -⟩ := hbr z hz
  refine ⟨hm, by simpa [f, sub_eq_zero] using hz0, ?_, ?_⟩
  · -- `φ' = 1/ν(φ, σ₀)` from `S ∘ φ = id`
    have hφz : HasDerivAt φ (deriv φ z) z :=
      (hφd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hcomp := (hS (φ z) (hB1 _ hm)).comp z hφz
    have hid : (S ∘ φ) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      have := (hbr u hu).2.1
      simp only [f, sub_eq_zero] at this
      simpa using this
    have h1 : ν0 (φ z) * deriv φ z = 1 := hcomp.unique ((hasDerivAt_id z).congr_of_eventuallyEq hid)
    have hν : ν0 (φ z) ≠ 0 := fun h => by
      have := (w.nu_bounds (hmem _ (hB1 _ hm))).1; simp only [ν0] at h; rw [h, norm_zero] at this
      norm_num at this
    have : deriv φ z = (ν0 (φ z))⁻¹ := by field_simp; linear_combination h1
    rw [this] at hφz; exact hφz
  · exact holo_branch_conj (Complex.ofReal_im q) (by simp) hrefl hbr hz

end NormWindow

end Untwisting
