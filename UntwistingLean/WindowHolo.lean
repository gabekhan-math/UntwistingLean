import Mathlib
import UntwistingLean.WindowNoOpen
import UntwistingLean.Holo

/-!
# Holomorphic branches in a window (`lem:holo`)

With `F = ψψ*` (`= κ²` at real points) and `f = ∂_ξ F`, a minimum `q` of `κ(·, σ_c)` is a zero of
`f(·, σ_c)`, and `a = ∂_ξ f(q, σ_c)` is (up to `ν²`) `∂_s² κ²`. Iterated Cauchy bounds give
`|∂_ξ f| ≤ 288`, `|∂_ξ² f| ≤ 2304`, `|∂_σ f| ≤ 72/T̂`, `|∂_σ ∂_ξ f| ≤ 576/T̂` on the half window, so
with `M = 2304/T̂` the Newton construction (`holo_branch`) gives a holomorphic branch `ξ(σ)` of
zeros on `D(σ_c, r')`, unique in `D̄(q, r)`, with `r = |a|/(4M)`, `r' = min(|a|/(4M), |a|²/(8M²))`
(the paper's `r₁ = b²/pp`, `r₂ = r₁ b²/pp`). (W1) gives `F(p̄) = conj F(p)`, hence the same for
`f` (`pξ_conj`), so the branch is real at real times; and `G(σ) = F(ξ(σ), σ)` is holomorphic with
`|G| ≤ 9` (`NormWindow.holo`).
-/

open Set Metric Filter Topology

namespace Untwisting

lemma conj_mem_Upoly {T : ℝ} {p : ℂ × ℂ} (hp : p ∈ Upoly T) :
    (starRingEnd ℂ p.1, starRingEnd ℂ p.2) ∈ Upoly T := by
  refine ⟨?_, ?_⟩
  · have := hp.1; rw [mem_ball, dist_zero_right] at this ⊢; rwa [Complex.norm_conj]
  · have := hp.2; rw [mem_ball, dist_zero_right] at this ⊢; rwa [Complex.norm_conj]

/-- Reflection passes to `∂_ξ`. -/
lemma pξ_conj {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T))
    (hrefl : ∀ p ∈ Upoly T, F (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (F p))
    {p : ℂ × ℂ} (hp : p ∈ Upoly T) :
    pξ F (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (pξ F p) := by
  have hpc := conj_mem_Upoly hp
  have h1 : HasDerivAt (fun z => F (z, starRingEnd ℂ p.2))
      (pξ F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) (starRingEnd ℂ p.1) :=
    hasDerivAt_slice_ξ hF hpc
  have h2 : HasDerivAt (fun z => F (z, p.2)) (pξ F p) p.1 := hasDerivAt_slice_ξ hF hp
  have h3 := h2.conj_conj
  have heq : (fun z => F (z, starRingEnd ℂ p.2)) =ᶠ[𝓝 (starRingEnd ℂ p.1)]
      (starRingEnd ℂ ∘ (fun z => F (z, p.2)) ∘ starRingEnd ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hpc.1] with z hz
    have hz' : (starRingEnd ℂ z, p.2) ∈ Upoly T := by
      refine ⟨?_, hp.2⟩
      rw [mem_ball, dist_zero_right] at hz ⊢; rwa [Complex.norm_conj]
    have := hrefl _ hz'
    simp only [Complex.conj_conj] at this
    simp only [Function.comp_apply, this]
  exact h1.unique (h3.congr_of_eventuallyEq heq)

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `F = ψψ*`. -/
noncomputable def Fk (p : ℂ × ℂ) : ℂ := w.ψ p * w.ψs p

lemma aFk : AnalyticOnNhd ℂ w.Fk (Upoly w.T) := fun p hp => (w.aψ p hp).mul (w.aψs p hp)

lemma Fk_le {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : ‖w.Fk p‖ ≤ 9 := by
  unfold Fk; rw [norm_mul]
  have := w.W2ψ p hp; have := w.W2ψs p hp
  nlinarith [norm_nonneg (w.ψ p), norm_nonneg (w.ψs p)]

lemma Fk_conj {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.Fk (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.Fk p) := by
  have h1 := w.W1ψ p hp
  have h2 := w.W1ψ _ (conj_mem_Upoly hp)
  simp only [Complex.conj_conj] at h2
  unfold Fk
  rw [h2, h1, map_mul, Complex.conj_conj, mul_comm]

lemma Fk_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    w.Fk (x, t) = ((‖w.ψ (x, t)‖ ^ 2 : ℝ) : ℂ) := by
  unfold Fk; rw [w.psis_real hp, Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- iterated Cauchy bounds
lemma c1 {ξ σ : ℂ} (hξ : ‖ξ‖ < 3 / 4) (hσ : σ ∈ ball (0 : ℂ) w.T) : ‖pξ w.Fk (ξ, σ)‖ ≤ 36 := by
  have := norm_pξ_ball w.aFk (by norm_num : (0 : ℝ) < 1 - 3 / 4) le_rfl
    (fun z σ hz hσ => w.Fk_le ⟨by rwa [mem_ball, dist_zero_right], hσ⟩) hξ hσ
  norm_num at this; exact this

lemma c2 {ξ σ : ℂ} (hξ : ‖ξ‖ < 5 / 8) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ (pξ w.Fk) (ξ, σ)‖ ≤ 288 := by
  have := norm_pξ_ball (analyticOnNhd_pξ w.aFk) (by norm_num : (0 : ℝ) < 3 / 4 - 5 / 8)
    (by norm_num) (fun z σ hz hσ => w.c1 hz hσ) hξ hσ
  norm_num at this; exact this

lemma c3 {ξ σ : ℂ} (hξ : ‖ξ‖ < 1 / 2) (hσ : σ ∈ ball (0 : ℂ) w.T) :
    ‖pξ (pξ (pξ w.Fk)) (ξ, σ)‖ ≤ 2304 := by
  have := norm_pξ_ball (analyticOnNhd_pξ (analyticOnNhd_pξ w.aFk))
    (by norm_num : (0 : ℝ) < 5 / 8 - 1 / 2) (by norm_num) (fun z σ hz hσ => w.c2 hz hσ) hξ hσ
  norm_num at this; exact this

lemma sig_bound {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Upoly w.T)) {K : ℝ}
    {ξ σ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) (hσ : ‖σ‖ < w.T / 2)
    (hK : ∀ u ∈ ball (0 : ℂ) w.T, ‖G (ξ, u)‖ ≤ K) : ‖pσ G (ξ, σ)‖ ≤ 2 * K / w.T := by
  have hT := w.T_pos
  have hsub : closedBall σ (w.T / 2) ⊆ ball 0 w.T :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have := norm_pσ_le hG (by linarith) hsub hξ (M := K) fun z hz =>
    hK z (hsub (sphere_subset_closedBall hz))
  rwa [show K / (w.T / 2) = 2 * K / w.T by field_simp] at this

/-- The complex mean value inequality on a ball. -/
lemma mvt_ball {g g' : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hd : ∀ z ∈ ball c R, HasDerivAt g (g' z) z)
    (hb : ∀ z ∈ ball c R, ‖g' z‖ ≤ C) {x y : ℂ} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    ‖g y - g x‖ ≤ C * ‖y - x‖ :=
  (convex_ball c R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hb hx hy

/-- The frozen derivative `a = ∂_ξ f(q, σ_c)`. -/
noncomputable def holoA (q σc : ℝ) : ℂ := pξ (pξ w.Fk) ((q : ℂ), (σc : ℂ))

/-- `M = 2304/T̂`. -/
noncomputable def holoM : ℝ := 2304 / w.T

/-- The space radius `r = |a|/(4M)`. -/
noncomputable def holoR (q σc : ℝ) : ℝ := ‖w.holoA q σc‖ / (4 * w.holoM)

/-- The time radius `r' = min(|a|/(4M), |a|²/(8M²))`. -/
noncomputable def holoR' (q σc : ℝ) : ℝ :=
  min (‖w.holoA q σc‖ / (4 * w.holoM)) (‖w.holoA q σc‖ ^ 2 / (8 * w.holoM ^ 2))

set_option maxHeartbeats 8000000 in
/-- **`lem:holo` on a window.** -/
theorem holo {q σc : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4)
    (hcrit : pξ w.Fk ((q : ℂ), (σc : ℂ)) = 0) (ha : w.holoA q σc ≠ 0) :
    ∃ ξf : ℂ → ℂ, DifferentiableOn ℂ ξf (ball (σc : ℂ) (w.holoR' q σc)) ∧
      (∀ σ ∈ ball (σc : ℂ) (w.holoR' q σc), ξf σ ∈ closedBall (q : ℂ) (w.holoR q σc) ∧
        pξ w.Fk (ξf σ, σ) = 0 ∧
        ∀ ζ ∈ closedBall (q : ℂ) (w.holoR q σc), pξ w.Fk (ζ, σ) = 0 → ζ = ξf σ) ∧
      (∀ σ ∈ ball (σc : ℂ) (w.holoR' q σc), σ.im = 0 → (ξf σ).im = 0) ∧
      DifferentiableOn ℂ (fun σ => w.Fk (ξf σ, σ)) (ball (σc : ℂ) (w.holoR' q σc)) ∧
      ∀ σ ∈ ball (σc : ℂ) (w.holoR' q σc), ‖w.Fk (ξf σ, σ)‖ ≤ 9 := by
  have hT := w.T_pos
  have hT1 := w.hT1
  set a := w.holoA q σc
  set M := w.holoM
  set r := w.holoR q σc
  set r' := w.holoR' q σc
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hM : M = 2304 / w.T := rfl
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2304 : 2304 ≤ M := by rw [hM, le_div_iff₀ hT]; nlinarith
  have hMs : 576 / w.T ≤ M := by rw [hM]; gcongr; norm_num
  have hMs' : 2 * 36 / w.T ≤ M := by rw [hM]; gcongr; norm_num
  have hMs'' : 2 * 288 / w.T ≤ M := by rw [hM]; gcongr; norm_num
  have hqn : ‖(q : ℂ)‖ ≤ 1 / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hσn : ‖(σc : ℂ)‖ ≤ w.T / 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hσcb : (σc : ℂ) ∈ ball (0 : ℂ) w.T := by rw [mem_ball, dist_zero_right]; linarith
  have ha288 : ‖a‖ ≤ 288 := w.c2 (by linarith) hσcb
  have hr : r = ‖a‖ / (4 * M) := rfl
  have hr' : r' = min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2)) := rfl
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr32 : r ≤ 1 / 32 := by
    rw [hr, div_le_iff₀ (by positivity)]; nlinarith
  have hr'1 : r' ≤ ‖a‖ / (4 * M) := min_le_left _ _
  have hr'2 : r' ≤ ‖a‖ ^ 2 / (8 * M ^ 2) := min_le_right _ _
  have hr'T : r' ≤ w.T / 32 := by
    refine hr'1.trans ?_
    rw [hM, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  -- the working domain lies in the half window
  have hD1 : ∀ z ∈ closedBall (q : ℂ) r, ‖z‖ < 1 / 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z (q : ℂ)
    have : ‖z‖ ≤ ‖(q : ℂ)‖ + ‖z - q‖ := by
      calc ‖z‖ = ‖(q : ℂ) + (z - q)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hD2 : ∀ u ∈ ball (σc : ℂ) r', ‖u‖ < w.T / 2 := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have : ‖u‖ ≤ ‖(σc : ℂ)‖ + ‖u - σc‖ := by
      calc ‖u‖ = ‖(σc : ℂ) + (u - σc)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hball1 : ∀ z, ‖z‖ < 1 / 2 → z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball, dist_zero_right]; linarith
  have hballT : ∀ u, ‖u‖ < w.T / 2 → u ∈ ball (0 : ℂ) w.T := fun u hu => by
    rw [mem_ball, dist_zero_right]; linarith
  have hDU : ∀ z ∈ closedBall (q : ℂ) r, ∀ u ∈ ball (σc : ℂ) r', (z, u) ∈ Upoly w.T :=
    fun z hz u hu => ⟨hball1 z (hD1 z hz), hballT u (hD2 u hu)⟩
  have hσcr : (σc : ℂ) ∈ ball (σc : ℂ) (w.T / 2 - ‖(σc : ℂ)‖) := mem_ball_self (by linarith)
  -- Lipschitz bounds
  set fc : ℂ → ℂ → ℂ := fun z u => pξ w.Fk (z, u)
  set f' : ℂ → ℂ → ℂ := fun z u => pξ (pξ w.Fk) (z, u)
  have aF1 := analyticOnNhd_pξ w.aFk
  have aF2 := analyticOnNhd_pξ aF1
  -- in `ξ`: `|f'(z, u) - f'(q, u)| ≤ 2304 |z - q|`
  have lipξ : ∀ z ∈ closedBall (q : ℂ) r, ∀ u ∈ ball (σc : ℂ) r',
      ‖f' z u - f' q u‖ ≤ 2304 * ‖z - q‖ := by
    intro z hz u hu
    have hu' := hballT u (hD2 u hu)
    refine mvt_ball (c := 0) (R := 1 / 2) (g := fun z => f' z u)
      (g' := fun z => pξ (pξ (pξ w.Fk)) (z, u))
      (fun x hx => hasDerivAt_slice_ξ aF2 ⟨ball_subset_ball (by norm_num) hx, hu'⟩)
      (fun x hx => w.c3 (by rwa [mem_ball, dist_zero_right] at hx) hu')
      (by rw [mem_ball, dist_zero_right]; linarith) (by rw [mem_ball, dist_zero_right]; exact hD1 z hz)
  -- in `σ`: `|f'(q, u) - a| ≤ (576/T̂) |u - σ_c|` and `|f(q, u)| ≤ (72/T̂) |u - σ_c|`
  have hqb : (q : ℂ) ∈ ball (0 : ℂ) 1 := hball1 _ (by linarith)
  have lipσ' : ∀ u ∈ ball (σc : ℂ) r', ‖f' q u - a‖ ≤ 2 * 288 / w.T * ‖u - σc‖ := by
    intro u hu
    have := mvt_ball (c := 0) (R := w.T / 2) (x := (σc : ℂ)) (y := u) (g := fun u => f' q u)
      (g' := fun u => pσ (pξ (pξ w.Fk)) ((q : ℂ), u))
      (fun x hx => hasDerivAt_slice_σ aF2 ⟨hqb, hballT x (by rwa [mem_ball, dist_zero_right] at hx)⟩)
      (fun x hx => w.sig_bound aF2 hqb (by rwa [mem_ball, dist_zero_right] at hx)
        fun v hv => w.c2 (by linarith) hv)
      (by rw [mem_ball, dist_zero_right]; linarith) (by rw [mem_ball, dist_zero_right]; exact hD2 u hu)
    exact this
  have lipσ : ∀ u ∈ ball (σc : ℂ) r', ‖fc q u‖ ≤ 2 * 36 / w.T * ‖u - σc‖ := by
    intro u hu
    have := mvt_ball (c := 0) (R := w.T / 2) (x := (σc : ℂ)) (y := u) (g := fun u => fc q u)
      (g' := fun u => pσ (pξ w.Fk) ((q : ℂ), u))
      (fun x hx => hasDerivAt_slice_σ aF1 ⟨hqb, hballT x (by rwa [mem_ball, dist_zero_right] at hx)⟩)
      (fun x hx => w.sig_bound aF1 hqb (by rwa [mem_ball, dist_zero_right] at hx)
        fun v hv => w.c1 (by linarith) hv)
      (by rw [mem_ball, dist_zero_right]; linarith) (by rw [mem_ball, dist_zero_right]; exact hD2 u hu)
    simp only [fc] at this ⊢
    rwa [hcrit, sub_zero] at this
  -- the hypotheses of `holo_branch`
  have hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => fc p.1 p.2) (closedBall (q : ℂ) r ×ˢ ball (σc : ℂ) r') :=
    fun p hp => (aF1 p (hDU p.1 hp.1 p.2 hp.2)).differentiableAt.differentiableWithinAt
  have hlip : ∀ σ ∈ ball (σc : ℂ) r', ∀ ξ ∈ closedBall (q : ℂ) r, ∀ ξ' ∈ closedBall (q : ℂ) r,
      ‖fc ξ σ - fc ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖ := by
    intro σ hσ
    refine lip_of_deriv (f' := fun z => f' z σ)
      (fun z hz => (hasDerivAt_slice_ξ aF1 (hDU z hz σ hσ)).hasDerivWithinAt) fun z hz => ?_
    have h1 := lipξ z hz σ hσ
    have h2 := lipσ' σ hσ
    have hzq : ‖z - q‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    have hus : ‖σ - σc‖ ≤ r' := by rw [← dist_eq_norm]; exact (mem_ball.1 hσ).le
    have e1 : ‖f' z σ - a‖ ≤ ‖f' z σ - f' q σ‖ + ‖f' q σ - a‖ := by
      calc ‖f' z σ - a‖ = ‖(f' z σ - f' q σ) + (f' q σ - a)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have e2 : 2304 * ‖z - q‖ ≤ M * r := mul_le_mul hM2304 hzq (norm_nonneg _) hM0.le
    have e3 : 2 * 288 / w.T * ‖σ - σc‖ ≤ M * r' :=
      mul_le_mul hMs'' hus (norm_nonneg _) hM0.le
    have e4 : M * r = ‖a‖ / 4 := by rw [hr]; field_simp
    have e5 : M * r' ≤ ‖a‖ / 4 := by
      calc M * r' ≤ M * (‖a‖ / (4 * M)) := mul_le_mul_of_nonneg_left hr'1 hM0.le
        _ = ‖a‖ / 4 := by field_simp
    linarith
  have hqq : ∀ σ ∈ ball (σc : ℂ) r', ‖fc q σ‖ ≤ ‖a‖ * r / 2 := by
    intro σ hσ
    have hus : ‖σ - σc‖ ≤ r' := by rw [← dist_eq_norm]; exact (mem_ball.1 hσ).le
    calc ‖fc q σ‖ ≤ 2 * 36 / w.T * ‖σ - σc‖ := lipσ σ hσ
      _ ≤ M * r' := mul_le_mul hMs' hus (norm_nonneg _) hM0.le
      _ ≤ M * (‖a‖ ^ 2 / (8 * M ^ 2)) := mul_le_mul_of_nonneg_left hr'2 hM0.le
      _ = ‖a‖ * r / 2 := by rw [hr]; field_simp; ring
  obtain ⟨ξf, hξd, hbr⟩ := holo_branch (f := fc) ha hr0 hf hlip hqq
  -- realness
  have hrefl : ∀ z ∈ closedBall (q : ℂ) r, ∀ u ∈ ball (σc : ℂ) r',
      fc (starRingEnd ℂ z) (starRingEnd ℂ u) = starRingEnd ℂ (fc z u) := fun z hz u hu =>
    pξ_conj w.aFk (fun p hp => w.Fk_conj hp) (p := (z, u)) (hDU z hz u hu)
  have hreal : ∀ σ ∈ ball (σc : ℂ) r', σ.im = 0 → (ξf σ).im = 0 := fun σ hσ hσr =>
    holo_branch_real (Complex.ofReal_im q) (Complex.ofReal_im σc) hrefl hbr hσ hσr
  -- the squared gap
  obtain ⟨hGd, hGb⟩ := holo_gap (Φ := fun z u => w.Fk (z, u)) (𝓜 := 9)
    (fun p hp => (w.aFk p (hDU p.1 hp.1 p.2 hp.2)).differentiableAt.differentiableWithinAt)
    (fun z hz u hu => w.Fk_le (hDU z hz u hu)) hξd (fun σ hσ => (hbr σ hσ).1)
  exact ⟨ξf, hξd, hbr, hreal, hGd, hGb⟩

end NormWindow

end Untwisting
