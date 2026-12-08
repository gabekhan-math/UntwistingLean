import Mathlib
import UntwistingLean.ArgumentPrinciple

/-!
# The factorised form of a cluster (`lem:zeros`, third item)

* `cluster_factor`: if `ψ` has `k` zeros in `D̄(c, R)` (none on the circle) and at least one zero
  in each of `k` disjoint closed discs inside, then these are all its zeros, they are simple, and
  near every point of the disc `ψ = ∏_j (z - z_j) · φ` with `φ` analytic and zero-free. (Counting
  only: every zero lies in the finite set of `factor_disc`, whose multiplicities add up to `k`.)
* `logDeriv_bound`: if `|φ - a| ≤ |a|/10` on the circle `|z - p| = r`, then on the half disc
  `φ ≠ 0` and `|φ'/φ| ≤ 1/r` (maximum modulus, then the Cauchy estimate).
-/

open Complex Metric Set Filter Topology

namespace Untwisting

theorem cluster_factor {ψ : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : AnalyticOnNhd ℂ ψ (closedBall c R)) (hne : ∀ z ∈ sphere c R, ψ z ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (r : ι → ℝ)
    (hdisc : ∀ j, closedBall (w j) (r j) ⊆ ball c R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (w i) (r i)) (closedBall (w j) (r j)))
    (hone : ∀ j, zeroCount ψ (w j) (r j) ≠ 0) (htot : zeroCount ψ c R = Fintype.card ι) :
    ∃ z : ι → ℂ, (∀ j, z j ∈ closedBall (w j) (r j)) ∧ ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (closedBall c R) ∧ (∀ x ∈ closedBall c R, φ x ≠ 0) ∧
      ∀ x ∈ closedBall c R, ψ =ᶠ[𝓝 x] fun v => (∏ j, (v - z j)) * φ v := by
  obtain ⟨S, n, g, hS, hg, hg0, hfac, hcount⟩ := factor_disc hR hψ hne
  have hsub : ∀ j, closedBall (w j) (r j) ⊆ closedBall c R := fun j =>
    (hdisc j).trans ball_subset_closedBall
  choose z hz hz0 using fun j =>
    exists_zero_of_zeroCount_ne_zero (hψ.mono (hsub j)) (hone j)
  -- every zero is in `S`
  have hzS : ∀ j, z j ∈ S := by
    intro j
    have hx := hsub j (hz j)
    have h1 := (hfac (z j) hx).eq_of_nhds
    rw [hz0 j] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · obtain ⟨u, hu, hu0⟩ := Finset.prod_eq_zero_iff.1 h
      rw [sub_eq_zero.1 (pow_eq_zero_iff'.1 hu0).1]
      exact hu
    · exact absurd h (hg0 _ hx)
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne'
    exact Set.disjoint_left.1 (hdisj i j hne') (hz i) (hij ▸ hz j)
  set T := Finset.univ.image z
  have hT : T ⊆ S := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact hzS j
  have hTcard : T.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hsum : ∑ u ∈ S, n u = Fintype.card ι := by
    have := hcount.symm.trans htot
    exact_mod_cast this
  have hcardS : S.card ≤ ∑ u ∈ S, n u := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun u hu => (hS u hu).2
  have hST : T = S := Finset.eq_of_subset_of_card_le hT (by omega)
  have hn1 : ∀ u ∈ S, n u = 1 := by
    have h1 : ∑ u ∈ S, (n u - 1) = 0 := by
      have e : ∑ u ∈ S, n u = ∑ u ∈ S, (n u - 1) + S.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu => by have := (hS u hu).2; omega
      have hc : S.card = Fintype.card ι := by rw [← hST, hTcard]
      omega
    intro u hu
    have := (Finset.sum_eq_zero_iff.1 h1) u hu
    have := (hS u hu).2
    omega
  refine ⟨z, hz, g, hg, hg0, fun x hx => ?_⟩
  filter_upwards [hfac x hx] with v hv
  rw [hv]
  congr 1
  rw [← hST, Finset.prod_image fun i _ j _ h => hinj h]
  apply Finset.prod_congr rfl
  intro j _
  rw [hn1 (z j) (hzS j), pow_one]

/-- `|φ'/φ| ≤ 1/r` on the half disc when `|φ - a| ≤ |a|/10` on the circle. -/
theorem logDeriv_bound {g : ℂ → ℂ} {p a : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ≠ 0)
    (hg : AnalyticOnNhd ℂ g (closedBall p r)) (hbd : ∀ z ∈ sphere p r, ‖g z - a‖ ≤ ‖a‖ / 10) :
    ∀ x ∈ closedBall p (r / 2), g x ≠ 0 ∧ ‖deriv g x / g x‖ ≤ 1 / r := by
  have hdiff : DifferentiableOn ℂ (fun z => g z - a) (closedBall p r) := fun z hz =>
    ((hg z hz).differentiableAt.sub_const a).differentiableWithinAt
  have hmax : ∀ z ∈ closedBall p r, ‖g z - a‖ ≤ ‖a‖ / 10 := by
    intro z hz
    have hcl : closure (ball p r) = closedBall p r := closure_ball p hr.ne'
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => g z - a) (z := z)
      isBounded_ball
      (DifferentiableOn.diffContOnCl (by rw [hcl]; exact hdiff)) (fun w hw => ?_)
      (by rw [hcl]; exact hz)
    rw [frontier_ball p hr.ne'] at hw
    exact hbd w hw
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  intro x hx
  have hxr : x ∈ closedBall p r := closedBall_subset_closedBall (by linarith) hx
  have hgx : 0.9 * ‖a‖ ≤ ‖g x‖ := by
    have h1 := hmax x hxr
    have h2 : ‖a‖ ≤ ‖g x‖ + ‖g x - a‖ := by
      have := norm_sub_le (g x) (g x - a)
      simp only [sub_sub_cancel] at this
      linarith
    linarith
  have hgx0 : g x ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hgx0, ?_⟩
  -- the Cauchy estimate on the disc of radius `r/2` about `x`
  have hsub : closedBall x (r / 2) ⊆ closedBall p r := by
    intro z hz
    rw [mem_closedBall] at hz hx ⊢
    linarith [dist_triangle z x p]
  have hcl2 : closure (ball x (r / 2)) = closedBall x (r / 2) := closure_ball x (by linarith)
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : (0 : ℝ) < r / 2)
    (DifferentiableOn.diffContOnCl (by rw [hcl2]; exact hdiff.mono hsub))
    (fun z hz => hmax z (hsub (sphere_subset_closedBall hz)))
  have hd : deriv (fun z => g z - a) x = deriv g x := deriv_sub_const a
  rw [hd] at hC
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hgx0)]
  calc ‖deriv g x‖ ≤ ‖a‖ / 10 / (r / 2) := hC
    _ ≤ 1 / r * (0.9 * ‖a‖) := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
        have : 1 / r * (0.9 * ‖a‖) * r = 0.9 * ‖a‖ := by field_simp
        rw [this]; nlinarith
    _ ≤ 1 / r * ‖g x‖ := mul_le_mul_of_nonneg_left hgx (by positivity)

end Untwisting
