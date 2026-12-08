import UntwistingLean.TwoVar
import UntwistingLean.TimeDescent
import UntwistingLean.WindowBounds
import UntwistingLean.WindowForcing
import UntwistingLean.Hermite

/-!
# `lem:heatpoly` in a window, for `k ∈ {2, 3}`

At the central time `σ = 0` of a normalised window, `ν(·, 0) ≡ 1`, so (W3) reads
`∂_σ ψ = ψ_ξξ + V ψ` with `V = η(ψψ* + iϖ)`. For `k ≤ 3` the heat polynomial `H_k` has parabolic
degree `≤ 3`, so only one time derivative enters: `H_2 = z² + 2σ`, `H_3 = z³ + 6σz`. With
`a_m = ∂_ξ^m ψ(p, 0)` (`|p| ≤ 1/8`), the expansion
`ψ(p + z, σ) = ψ(p + z, 0) + σ ∂_σψ(p + z, 0) + O(σ²)` and the Taylor expansions of `ψ(·, 0)` and
`∂_σψ(·, 0)` about `p` give an explicit bound for `ψ(p + z, σ) - (a_k/k!) H_k(z, σ)` in terms of
the lower coefficients `a_m` (`m < k`), `|z|`, `|σ|` and the window time radius `T`.
-/

open Metric Set Filter Topology Nat

namespace Untwisting

/-- Taylor's remainder for a bounded holomorphic function: on `|z - c| ≤ R/2`,
`|f(z) - ∑_{n ≤ K} f^{(n)}(c)(z - c)^n/n!| ≤ 2B (|z - c|/R)^{K+1}`. -/
lemma taylor_rem {f : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ B) (K : ℕ) {z : ℂ} (hz : ‖z - c‖ ≤ R / 2) :
    ‖f z - ∑ n ∈ Finset.range (K + 1), (n ! : ℂ)⁻¹ * (z - c) ^ n * iteratedDeriv n f c‖
      ≤ 2 * B * (‖z - c‖ / R) ^ (K + 1) := by
  have hzb : z ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb c (mem_ball_self hR))
  have hT := Complex.hasSum_taylorSeries_on_ball hf hzb
  set a : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c
  set q := ‖z - c‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have ha : ∀ n, ‖a n‖ ≤ B * q ^ n := by
    intro n
    have hC := norm_iteratedDeriv_le_ball hR hf hb n
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    simp only [a, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
    have hRn : 0 < R ^ n := by positivity
    have e : B * q ^ n = (n ! : ℝ)⁻¹ * (‖z - c‖ ^ n * (n ! * B / R ^ n)) := by
      simp only [q, div_pow]; field_simp
    rw [e]
    gcongr
    rw [le_div_iff₀ hRn]; exact hC
  have hshift := (hasSum_nat_add_iff' (K + 1)).2 hT
  have hg : HasSum (fun n : ℕ => B * q ^ (K + 1) * q ^ n) (B * q ^ (K + 1) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hle := hshift.norm_le_of_bounded hg (fun n => by
    have := ha (n + (K + 1)); rw [pow_add] at this; linarith [show B * (q ^ n * q ^ (K + 1))
      = B * q ^ (K + 1) * q ^ n by ring])
  have e : ∑ n ∈ Finset.range (K + 1), (n ! : ℂ)⁻¹ * (z - c) ^ n * iteratedDeriv n f c
      = ∑ n ∈ Finset.range (K + 1), a n := by
    refine Finset.sum_congr rfl fun n _ => ?_; simp only [a, smul_eq_mul]; ring
  rw [e]
  refine hle.trans ?_
  have h2 : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : 0 ≤ B * q ^ (K + 1) := by positivity
  nlinarith

/-- Space slices: the `l`-th `ξ`-derivative of `ξ ↦ F(ξ, s)` is `∂_ξ^l F`. -/
lemma anξ_iter {U : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (l : ℕ) :
    AnalyticOnNhd ℂ (pξ^[l] F) U := by
  induction l with
  | zero => exact hF
  | succ l ih => rw [Function.iterate_succ_apply']; exact anξ ih

lemma slice_iter_ξ {U : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ} (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (l : ℕ) : ∀ z s, (z, s) ∈ U → iteratedDeriv l (fun r => F (r, s)) z = (pξ^[l] F) (z, s) := by
  induction l with
  | zero => intro z s _; simp
  | succ l ih =>
    intro z s hp
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hopen : IsOpen {r : ℂ | (r, s) ∈ U} := hU.preimage (by fun_prop)
    have heq : iteratedDeriv l (fun r => F (r, s)) =ᶠ[𝓝 z] fun r => (pξ^[l] F) (r, s) :=
      Filter.mem_of_superset (hopen.mem_nhds hp) fun r hr => ih r s hr
    rw [heq.deriv_eq]
    exact (hasDerivAt_slice_ξ' (anξ_iter hF l) hp).deriv

lemma heatPoly_two (z σ : ℂ) : heatPoly 2 z σ = z ^ 2 + 2 * σ := by
  simp [heatPoly, Finset.sum_range_succ]

lemma heatPoly_three (z σ : ℂ) : heatPoly 3 z σ = z ^ 3 + 6 * σ * z := by
  simp [heatPoly, Finset.sum_range_succ, Nat.factorial]

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `a_m = ∂_ξ^m ψ(p, 0)`. -/
noncomputable def ac (p : ℂ) (m : ℕ) : ℂ := iteratedDeriv m (fun ξ => w.ψ (ξ, 0)) p

/-- `∂_σ ψ(·, 0)`. -/
noncomputable def P1 (ξ : ℂ) : ℂ := pσ w.ψ (ξ, 0)

/-- The potential `V = η(ψψ* + iϖ)` at time `0`. -/
noncomputable def Vp (ξ : ℂ) : ℂ := (w.η : ℂ) * (w.ψ (ξ, 0) * w.ψs (ξ, 0) + Complex.I * w.ϖ (ξ, 0))

lemma mem0 {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : (ξ, (0 : ℂ)) ∈ Upoly w.T :=
  ⟨hξ, mem_ball_self w.T_pos⟩

omit w in
lemma ball_p {p : ℂ} (hp : ‖p‖ ≤ 1 / 8) : ball p (1 / 2) ⊆ ball (0 : ℂ) 1 := by
  intro ξ hξ
  rw [mem_ball, dist_eq_norm] at hξ
  rw [mem_ball, _root_.dist_zero_right]
  calc ‖ξ‖ = ‖(ξ - p) + p‖ := by ring_nf
    _ ≤ ‖ξ - p‖ + ‖p‖ := norm_add_le _ _
    _ < 1 := by linarith

lemma ac_eq {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) (m : ℕ) : w.ac p m = (pξ^[m] w.ψ) (p, 0) :=
  slice_iter_ξ (isOpen_Upoly w.T) w.aψ m p 0 (w.mem0 hp)

/-- The time remainder: `|ψ(ξ, σ) - ψ(ξ, 0) - σ ∂_σψ(ξ, 0)| ≤ 6 (|σ|/T)²`. -/
lemma time_rem {ξ σ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) (hσ : ‖σ‖ ≤ w.T / 2) :
    ‖w.ψ (ξ, σ) - w.ψ (ξ, 0) - σ * w.P1 ξ‖ ≤ 6 * (‖σ‖ / w.T) ^ 2 := by
  have hT := w.T_pos
  have hd : DifferentiableOn ℂ (fun s => w.ψ (ξ, s)) (ball 0 w.T) := fun s hs =>
    (hasDerivAt_slice_σ' w.aψ (⟨hξ, hs⟩ : (ξ, s) ∈ Upoly w.T)).differentiableAt.differentiableWithinAt
  have h := taylor_rem hT hd (fun s hs => w.W2ψ _ ⟨hξ, hs⟩) 1 (by rwa [sub_zero])
  have h1 : iteratedDeriv 1 (fun s => w.ψ (ξ, s)) 0 = w.P1 ξ := by
    rw [iteratedDeriv_one]; exact (hasDerivAt_slice_σ' w.aψ (w.mem0 hξ)).deriv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, sub_zero, h1] at h
  norm_num at h
  convert h using 2
  ring

/-- The space remainder at time `0` about `p`. -/
lemma space_rem {p z : ℂ} (hp : ‖p‖ ≤ 1 / 8) (hz : ‖z‖ ≤ 1 / 4) (K : ℕ) :
    ‖w.ψ (p + z, 0) - ∑ n ∈ Finset.range (K + 1), (n ! : ℂ)⁻¹ * z ^ n * w.ac p n‖
      ≤ 6 * (2 * ‖z‖) ^ (K + 1) := by
  have hd : DifferentiableOn ℂ (fun ξ => w.ψ (ξ, 0)) (ball p (1 / 2)) := fun ξ hξ =>
    (hasDerivAt_slice_ξ' w.aψ (w.mem0 (ball_p hp hξ))).differentiableAt.differentiableWithinAt
  have h := taylor_rem (by norm_num) hd (fun ξ hξ => w.W2ψ _ (w.mem0 (ball_p hp hξ))) K
    (z := p + z) (by rw [add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left, show ‖z‖ / (1 / 2) = 2 * ‖z‖ by ring] at h
  simp only [ac]
  linarith

lemma P1_le {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : ‖w.P1 ξ‖ ≤ 3 / w.T := by
  have hT := w.T_pos
  have hd : DifferentiableOn ℂ (fun s => w.ψ (ξ, s)) (ball 0 w.T) := fun s hs =>
    (hasDerivAt_slice_σ' w.aψ (⟨hξ, hs⟩ : (ξ, s) ∈ Upoly w.T)).differentiableAt.differentiableWithinAt
  have h := norm_iteratedDeriv_le_ball hT hd (fun s hs => w.W2ψ _ ⟨hξ, hs⟩) 1
  rw [iteratedDeriv_one, (hasDerivAt_slice_σ' w.aψ (w.mem0 hξ)).deriv] at h
  rw [le_div_iff₀ hT]; simpa [P1] using h

lemma dP1 : DifferentiableOn ℂ w.P1 (ball 0 1) := fun ξ hξ =>
  (hasDerivAt_slice_ξ' (anσ w.aψ) (w.mem0 hξ)).differentiableAt.differentiableWithinAt

/-- The remainder for `∂_σψ(·, 0)` about `p`. -/
lemma P1_rem {p z : ℂ} (hp : ‖p‖ ≤ 1 / 8) (hz : ‖z‖ ≤ 1 / 4) (K : ℕ) :
    ‖w.P1 (p + z) - ∑ n ∈ Finset.range (K + 1), (n ! : ℂ)⁻¹ * z ^ n * iteratedDeriv n w.P1 p‖
      ≤ 6 / w.T * (2 * ‖z‖) ^ (K + 1) := by
  have h := taylor_rem (by norm_num) (w.dP1.mono (ball_p hp))
    (fun ξ hξ => w.P1_le (ball_p hp hξ)) K (z := p + z) (by rw [add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left, show ‖z‖ / (1 / 2) = 2 * ‖z‖ by ring] at h
  have e : 2 * (3 / w.T) * (2 * ‖z‖) ^ (K + 1) = 6 / w.T * (2 * ‖z‖) ^ (K + 1) := by ring
  linarith

/-- `ν(·, 0) ≡ 1` gives `ν_ξ(·, 0) = 0`. -/
lemma pξν0 {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : pξ w.ν (ξ, 0) = 0 := by
  have heq : (fun r => w.ν (r, 0)) =ᶠ[𝓝 ξ] fun _ => (1 : ℂ) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hξ) fun r hr => w.W2ν r hr
  have h := hasDerivAt_slice_ξ' w.aν (w.mem0 hξ)
  exact h.unique ((hasDerivAt_const ξ (1 : ℂ)).congr_of_eventuallyEq heq)

/-- (W3) at time `0`: `∂_σψ = ψ_ξξ + Vψ`. -/
lemma P1_eq {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    w.P1 ξ = pξ (pξ w.ψ) (ξ, 0) + w.Vp ξ * w.ψ (ξ, 0) := by
  rw [P1, w.W3ψ _ (w.mem0 hξ), w.W2ν ξ hξ, w.pξν0 hξ, Vp]
  ring

lemma dVp : DifferentiableOn ℂ w.Vp (ball 0 1) := by
  intro ξ hξ
  have h1 := (hasDerivAt_slice_ξ' w.aψ (w.mem0 hξ)).differentiableAt
  have h2 := (hasDerivAt_slice_ξ' w.aψs (w.mem0 hξ)).differentiableAt
  have h3 := (hasDerivAt_slice_ξ' w.aϖ (w.mem0 hξ)).differentiableAt
  exact ((differentiableAt_const _).mul ((h1.mul h2).add
    ((differentiableAt_const _).mul h3))).differentiableWithinAt

lemma Vp_le {ξ : ℂ} (hξ : ‖ξ‖ < 1 / 2) : ‖w.Vp ξ‖ ≤ 18 := by
  have hT := w.T_pos
  have hξ1 : ξ ∈ ball (0 : ℂ) 1 := by rw [mem_ball, _root_.dist_zero_right]; linarith
  have h1 := w.W2ψ _ (w.mem0 hξ1)
  have h2 := w.W2ψs _ (w.mem0 hξ1)
  have h3 := w.varpi_le hξ (mem_ball_self hT)
  have hη : ‖(w.η : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w.hη0]; exact w.hη1
  rw [Vp, norm_mul]
  calc ‖(w.η : ℂ)‖ * ‖w.ψ (ξ, 0) * w.ψs (ξ, 0) + Complex.I * w.ϖ (ξ, 0)‖ ≤ 1 * (3 * 3 + 1 * 9) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I]
        gcongr
    _ = 18 := by norm_num

lemma dVp_le {p : ℂ} (hp : ‖p‖ ≤ 1 / 8) : ‖deriv w.Vp p‖ ≤ 72 := by
  have hsub : closedBall p (1 / 4) ⊆ ball (0 : ℂ) 1 := by
    intro ξ hξ; rw [mem_closedBall, dist_eq_norm] at hξ
    rw [mem_ball, _root_.dist_zero_right]
    calc ‖ξ‖ = ‖(ξ - p) + p‖ := by ring_nf
      _ ≤ ‖ξ - p‖ + ‖p‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hd : DiffContOnCl ℂ w.Vp (ball p (1 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact w.dVp.mono hsub
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hd
    (C := 18) (fun ξ hξ => by
      rw [mem_sphere, dist_eq_norm] at hξ
      apply w.Vp_le
      calc ‖ξ‖ = ‖(ξ - p) + p‖ := by ring_nf
        _ ≤ ‖ξ - p‖ + ‖p‖ := norm_add_le _ _
        _ < 1 / 2 := by linarith)
  linarith [show (18 : ℝ) / (1 / 4) = 72 by norm_num]

/-- `∂_σψ(p, 0) = a_2 + V(p) a_0`. -/
lemma P1_p {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) : w.P1 p = w.ac p 2 + w.Vp p * w.ac p 0 := by
  rw [w.P1_eq hp, w.ac_eq hp, w.ac_eq hp]; rfl

/-- `∂_ξ∂_σψ(p, 0) = a_3 + V'(p) a_0 + V(p) a_1`. -/
lemma dP1_p {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) :
    deriv w.P1 p = w.ac p 3 + deriv w.Vp p * w.ac p 0 + w.Vp p * w.ac p 1 := by
  have heq : w.P1 =ᶠ[𝓝 p] fun ξ => pξ (pξ w.ψ) (ξ, 0) + w.Vp ξ * w.ψ (ξ, 0) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) fun ξ hξ => w.P1_eq hξ
  have h1 := hasDerivAt_slice_ξ' (anξ (anξ w.aψ)) (w.mem0 hp)
  have h2 := (w.dVp p hp).differentiableAt (isOpen_ball.mem_nhds hp) |>.hasDerivAt
  have h3 := hasDerivAt_slice_ξ' w.aψ (w.mem0 hp)
  have h := (h1.add (h2.mul h3)).congr_of_eventuallyEq heq
  rw [h.deriv, w.ac_eq hp, w.ac_eq hp, w.ac_eq hp]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  ring

omit w in
lemma norm6 (a b c d e f : ℂ) : ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  calc ‖a + b + c + d + e + f‖ ≤ ‖a + b + c + d + e‖ + ‖f‖ := norm_add_le _ _
    _ ≤ ‖a + b + c + d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b + c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr; exact norm_add_le _ _

omit w in
lemma norm9 (a b c d e f g h i : ℂ) :
    ‖a + b + c + d + e + f + g + h + i‖
      ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ := by
  calc ‖a + b + c + d + e + f + g + h + i‖ ≤ ‖a + b + c + d + e + f + g + h‖ + ‖i‖ := norm_add_le _ _
    _ ≤ ‖a + b + c + d + e + f + g‖ + ‖h‖ + ‖i‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b + c + d + e + f‖ + ‖g‖ + ‖h‖ + ‖i‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr; exact norm6 _ _ _ _ _ _

lemma mem_pz {p z : ℂ} (hp : ‖p‖ ≤ 1 / 8) (hz : ‖z‖ ≤ 1 / 4) : p + z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, _root_.dist_zero_right]
  calc ‖p + z‖ ≤ ‖p‖ + ‖z‖ := norm_add_le _ _
    _ < 1 := by linarith

lemma mem_p {p : ℂ} (hp : ‖p‖ ≤ 1 / 8) : p ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, _root_.dist_zero_right]; linarith

/-- **lem:heatpoly**, `k = 2`. -/
theorem heatpoly2 {p z σ : ℂ} (hp : ‖p‖ ≤ 1 / 8) (hz : ‖z‖ ≤ 1 / 4) (hσ : ‖σ‖ ≤ w.T / 2) :
    ‖w.ψ (p + z, σ) - w.ac p 2 / 2 * heatPoly 2 z σ‖
      ≤ 6 * (‖σ‖ / w.T) ^ 2 + 6 * (2 * ‖z‖) ^ 3 + ‖σ‖ * (6 / w.T * (2 * ‖z‖))
        + ‖w.ac p 0‖ + ‖w.ac p 1‖ * ‖z‖ + ‖σ‖ * (18 * ‖w.ac p 0‖) := by
  have hp1 := mem_p hp
  have h1 := w.time_rem (mem_pz hp hz) hσ
  have h2 := w.space_rem hp hz 2
  have h3 := w.P1_rem hp hz 0
  have hV := w.Vp_le (by linarith : ‖p‖ < 1 / 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero] at h2 h3
  norm_num at h2 h3
  rw [heatPoly_two]
  have e : w.ψ (p + z, σ) - w.ac p 2 / 2 * (z ^ 2 + 2 * σ)
      = (w.ψ (p + z, σ) - w.ψ (p + z, 0) - σ * w.P1 (p + z))
        + (w.ψ (p + z, 0) - (w.ac p 0 + z * w.ac p 1 + 1 / 2 * z ^ 2 * w.ac p 2))
        + σ * (w.P1 (p + z) - w.P1 p) + w.ac p 0 + w.ac p 1 * z + σ * (w.Vp p * w.ac p 0) := by
    rw [w.P1_p hp1]; ring
  rw [e]
  refine (norm6 _ _ _ _ _ _).trans ?_
  simp only [norm_mul]
  have hσ0 := norm_nonneg σ
  gcongr <;> linarith

/-- **lem:heatpoly**, `k = 3`. -/
theorem heatpoly3 {p z σ : ℂ} (hp : ‖p‖ ≤ 1 / 8) (hz : ‖z‖ ≤ 1 / 4) (hσ : ‖σ‖ ≤ w.T / 2) :
    ‖w.ψ (p + z, σ) - w.ac p 3 / 6 * heatPoly 3 z σ‖
      ≤ 6 * (‖σ‖ / w.T) ^ 2 + 6 * (2 * ‖z‖) ^ 4 + ‖σ‖ * (6 / w.T * (2 * ‖z‖) ^ 2)
        + ‖w.ac p 0‖ + ‖w.ac p 1‖ * ‖z‖ + ‖w.ac p 2‖ * (‖z‖ ^ 2 / 2) + ‖σ‖ * ‖w.ac p 2‖
        + ‖σ‖ * (18 * ‖w.ac p 0‖)
        + ‖σ‖ * ((72 * ‖w.ac p 0‖ + 18 * ‖w.ac p 1‖) * ‖z‖) := by
  have hp1 := mem_p hp
  have h1 := w.time_rem (mem_pz hp hz) hσ
  have h2 := w.space_rem hp hz 3
  have h3 := w.P1_rem hp hz 1
  have hV := w.Vp_le (by linarith : ‖p‖ < 1 / 2)
  have hdV := w.dVp_le hp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one]
    at h2 h3
  norm_num at h2 h3
  rw [heatPoly_three]
  have e : w.ψ (p + z, σ) - w.ac p 3 / 6 * (z ^ 3 + 6 * σ * z)
      = (w.ψ (p + z, σ) - w.ψ (p + z, 0) - σ * w.P1 (p + z))
        + (w.ψ (p + z, 0) - (w.ac p 0 + z * w.ac p 1 + 1 / 2 * z ^ 2 * w.ac p 2
            + 1 / 6 * z ^ 3 * w.ac p 3))
        + σ * (w.P1 (p + z) - (w.P1 p + z * deriv w.P1 p))
        + w.ac p 0 + w.ac p 1 * z + w.ac p 2 * (z ^ 2 / 2) + σ * w.ac p 2
        + σ * (w.Vp p * w.ac p 0)
        + σ * ((deriv w.Vp p * w.ac p 0 + w.Vp p * w.ac p 1) * z) := by
    rw [w.P1_p hp1, w.dP1_p hp1]; ring
  rw [e]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  simp only [norm_mul, norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hσ0 := norm_nonneg σ
  have hz0 := norm_nonneg z
  have hV' : ‖deriv w.Vp p * w.ac p 0 + w.Vp p * w.ac p 1‖
      ≤ 72 * ‖w.ac p 0‖ + 18 * ‖w.ac p 1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  gcongr <;> linarith

end NormWindow

end Untwisting
