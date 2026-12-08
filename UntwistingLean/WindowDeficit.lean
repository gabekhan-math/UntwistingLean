import Mathlib
import UntwistingLean.Recentre7

/-!
# Deficits are rare, on a window (`prop:deficit`): uniform branches

`NormWindow.holo_r` is `lem:holo` with any radii `r ≤ |a|/(4M)`, `r' ≤ min(r, |a| r/(2M))`, and it
also records the Morse bound `|∂_ξ f - a| ≤ |a|/2` along the working domain. With a uniform lower
bound on `|a|`, all branches live on discs of the same size, which makes branch agreement and the
counting of branches elementary.
-/

open Set Metric Filter Topology MeasureTheory

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

set_option maxHeartbeats 8000000 in
/-- `lem:holo` with prescribed radii. -/
theorem holo_r {q σc r r' : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4)
    (hcrit : pξ w.Fk ((q : ℂ), (σc : ℂ)) = 0) (ha : w.holoA q σc ≠ 0) (hr0 : 0 < r)
    (hr1 : r ≤ ‖w.holoA q σc‖ / (4 * w.holoM)) (hr'0 : 0 < r') (hr'r : r' ≤ r)
    (hr'2 : r' ≤ ‖w.holoA q σc‖ * r / (2 * w.holoM)) :
    ∃ ξf : ℂ → ℂ, DifferentiableOn ℂ ξf (ball (σc : ℂ) r') ∧
      (∀ σ ∈ ball (σc : ℂ) r', ξf σ ∈ closedBall (q : ℂ) r ∧
        pξ w.Fk (ξf σ, σ) = 0 ∧
        ∀ ζ ∈ closedBall (q : ℂ) r, pξ w.Fk (ζ, σ) = 0 → ζ = ξf σ) ∧
      (∀ σ ∈ ball (σc : ℂ) r', σ.im = 0 → (ξf σ).im = 0) ∧
      DifferentiableOn ℂ (fun σ => w.Fk (ξf σ, σ)) (ball (σc : ℂ) r') ∧
      (∀ σ ∈ ball (σc : ℂ) r', ‖w.Fk (ξf σ, σ)‖ ≤ 9) ∧
      ∀ z ∈ closedBall (q : ℂ) r, ∀ σ ∈ ball (σc : ℂ) r',
        ‖pξ (pξ w.Fk) (z, σ) - w.holoA q σc‖ ≤ ‖w.holoA q σc‖ / 2 := by
  have hT := w.T_pos
  have hT1 := w.hT1
  set a := w.holoA q σc
  set M := w.holoM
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
  have hr32 : r ≤ 1 / 32 := by
    refine hr1.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr'1 : r' ≤ ‖a‖ / (4 * M) := hr'r.trans hr1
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
  have hmorse : ∀ z ∈ closedBall (q : ℂ) r, ∀ σ ∈ ball (σc : ℂ) r', ‖f' z σ - a‖ ≤ ‖a‖ / 2 := by
    intro z hz σ hσ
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
    have e4 : M * r ≤ ‖a‖ / 4 := by
      calc M * r ≤ M * (‖a‖ / (4 * M)) := mul_le_mul_of_nonneg_left hr1 hM0.le
        _ = ‖a‖ / 4 := by field_simp
    have e5 : M * r' ≤ ‖a‖ / 4 := by
      calc M * r' ≤ M * (‖a‖ / (4 * M)) := mul_le_mul_of_nonneg_left hr'1 hM0.le
        _ = ‖a‖ / 4 := by field_simp
    linarith
  have hlip : ∀ σ ∈ ball (σc : ℂ) r', ∀ ξ ∈ closedBall (q : ℂ) r, ∀ ξ' ∈ closedBall (q : ℂ) r,
      ‖fc ξ σ - fc ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖ := by
    intro σ hσ
    exact lip_of_deriv (f' := fun z => f' z σ)
      (fun z hz => (hasDerivAt_slice_ξ aF1 (hDU z hz σ hσ)).hasDerivWithinAt)
      fun z hz => hmorse z hz σ hσ
  have hqq : ∀ σ ∈ ball (σc : ℂ) r', ‖fc q σ‖ ≤ ‖a‖ * r / 2 := by
    intro σ hσ
    have hus : ‖σ - σc‖ ≤ r' := by rw [← dist_eq_norm]; exact (mem_ball.1 hσ).le
    calc ‖fc q σ‖ ≤ 2 * 36 / w.T * ‖σ - σc‖ := lipσ σ hσ
      _ ≤ M * r' := mul_le_mul hMs' hus (norm_nonneg _) hM0.le
      _ ≤ M * (‖a‖ * r / (2 * M)) := mul_le_mul_of_nonneg_left hr'2 hM0.le
      _ = ‖a‖ * r / 2 := by field_simp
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
  exact ⟨ξf, hξd, hbr, hreal, hGd, hGb, hmorse⟩

/-- The uniform space radius `R = A₀/(4M)`. -/
noncomputable def Ru (A0 : ℝ) : ℝ := A0 / (4 * w.holoM)

/-- The uniform time radius `R' = min(R, A₀R/(2M))`. -/
noncomputable def Ru' (A0 : ℝ) : ℝ := min (w.Ru A0) (A0 * w.Ru A0 / (2 * w.holoM))

lemma holoM_pos : 0 < w.holoM := by have := w.T_pos; unfold holoM; positivity

lemma Ru_pos {A0 : ℝ} (hA0 : 0 < A0) : 0 < w.Ru A0 := by
  have := w.holoM_pos; unfold Ru; positivity

lemma Ru'_pos {A0 : ℝ} (hA0 : 0 < A0) : 0 < w.Ru' A0 := by
  have := w.holoM_pos; have := w.Ru_pos hA0; unfold Ru'; positivity

/-- A uniform branch at a real critical point with `|a| ≥ k A₀`, space radius `k R` (`k ≥ 1`). -/
theorem holo_unif {q σc A0 k : ℝ} (hq : |q| ≤ 1 / 4) (hσc : |σc| ≤ w.T / 4)
    (hcrit : pξ w.Fk ((q : ℂ), (σc : ℂ)) = 0) (hA0 : 0 < A0) (hk : 1 ≤ k)
    (ha : k * A0 ≤ ‖w.holoA q σc‖) :
    ∃ ξf : ℂ → ℂ, DifferentiableOn ℂ ξf (ball (σc : ℂ) (w.Ru' A0)) ∧
      (∀ σ ∈ ball (σc : ℂ) (w.Ru' A0), ξf σ ∈ closedBall (q : ℂ) (k * w.Ru A0) ∧
        pξ w.Fk (ξf σ, σ) = 0 ∧
        ∀ ζ ∈ closedBall (q : ℂ) (k * w.Ru A0), pξ w.Fk (ζ, σ) = 0 → ζ = ξf σ) ∧
      (∀ σ ∈ ball (σc : ℂ) (w.Ru' A0), σ.im = 0 → (ξf σ).im = 0) ∧
      DifferentiableOn ℂ (fun σ => w.Fk (ξf σ, σ)) (ball (σc : ℂ) (w.Ru' A0)) ∧
      (∀ σ ∈ ball (σc : ℂ) (w.Ru' A0), ‖w.Fk (ξf σ, σ)‖ ≤ 9) ∧
      ∀ z ∈ closedBall (q : ℂ) (k * w.Ru A0), ∀ σ ∈ ball (σc : ℂ) (w.Ru' A0),
        ‖pξ (pξ w.Fk) (z, σ) - w.holoA q σc‖ ≤ ‖w.holoA q σc‖ / 2 := by
  have hM := w.holoM_pos
  have hR := w.Ru_pos hA0
  have ha0 : w.holoA q σc ≠ 0 := fun h => by
    rw [h, norm_zero] at ha; nlinarith
  have hna := norm_nonneg (w.holoA q σc)
  have hA1 : A0 ≤ ‖w.holoA q σc‖ := by nlinarith
  refine w.holo_r hq hσc hcrit ha0 (mul_pos (by linarith) hR) ?_ (w.Ru'_pos hA0) ?_ ?_
  · unfold Ru
    rw [show k * (A0 / (4 * w.holoM)) = (k * A0) / (4 * w.holoM) by ring]
    exact div_le_div_of_nonneg_right ha (by positivity)
  · exact (min_le_left _ _).trans (by nlinarith)
  · refine (min_le_right _ _).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h2 : ‖w.holoA q σc‖ ≤ ‖w.holoA q σc‖ * k := by nlinarith
    nlinarith

/-- **Separation.** Two real critical points at one time with `|a| ≥ 2A₀` (at the first) are equal
or more than `2R` apart. -/
theorem zero_sep {q1 q2 c A0 : ℝ} (hq1 : |q1| ≤ 1 / 4) (hc : |c| ≤ w.T / 4) (hA0 : 0 < A0)
    (h1 : pξ w.Fk ((q1 : ℂ), (c : ℂ)) = 0) (h2 : pξ w.Fk ((q2 : ℂ), (c : ℂ)) = 0)
    (ha : 2 * A0 ≤ ‖w.holoA q1 c‖) (hd : |q1 - q2| ≤ 2 * w.Ru A0) : q1 = q2 := by
  obtain ⟨ξf, -, hbr, -⟩ := w.holo_unif hq1 hc h1 hA0 (by norm_num) ha
  have hcb : (c : ℂ) ∈ ball (c : ℂ) (w.Ru' A0) := mem_ball_self (w.Ru'_pos hA0)
  obtain ⟨-, -, huniq⟩ := hbr _ hcb
  have e1 := huniq (q1 : ℂ) (mem_closedBall_self (by have := w.Ru_pos hA0; positivity)) h1
  have e2 := huniq (q2 : ℂ) (by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]; exact hd) h2
  exact_mod_cast e1.trans e2.symm

set_option maxHeartbeats 4000000 in
/-- **Transfer to a centre.** A real critical point `(q, σ)` with `|a| ≥ 4A₀` continues to a real
critical point `q_c` at any real time `c` with `|σ - c| < R'`: `|q_c - q| ≤ R`, `|a(q_c, c)| ≥ 2A₀`. -/
theorem to_center {q σ c A0 : ℝ} (hq : |q| ≤ 1 / 4) (hσ : |σ| ≤ w.T / 4) (hA0 : 0 < A0)
    (hcrit : pξ w.Fk ((q : ℂ), (σ : ℂ)) = 0) (ha : 4 * A0 ≤ ‖w.holoA q σ‖)
    (hσc : |σ - c| < w.Ru' A0) :
    ∃ qc : ℝ, |qc - q| ≤ w.Ru A0 ∧ pξ w.Fk ((qc : ℂ), (c : ℂ)) = 0 ∧
      2 * A0 ≤ ‖w.holoA qc c‖ := by
  obtain ⟨ξ1, -, hbr, hreal, -, -, hmorse⟩ := w.holo_unif hq hσ hcrit hA0 (by norm_num : (1 : ℝ) ≤ 1)
    (by nlinarith [norm_nonneg (w.holoA q σ)])
  have hcb : (c : ℂ) ∈ ball (σ : ℂ) (w.Ru' A0) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]; exact hσc
  obtain ⟨hm, hz, -⟩ := hbr _ hcb
  have hre : ξ1 c = (((ξ1 c).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hreal _ hcb (Complex.ofReal_im c)])
  refine ⟨(ξ1 c).re, ?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, hre, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, one_mul] at hm
    exact hm
  · rw [← hre]; exact hz
  · have := hmorse _ hm _ hcb
    rw [hre] at this
    have h2 : ‖w.holoA q σ‖ ≤ ‖pξ (pξ w.Fk) ((((ξ1 c).re : ℝ) : ℂ), (c : ℂ))‖
        + ‖pξ (pξ w.Fk) ((((ξ1 c).re : ℝ) : ℂ), (c : ℂ)) - w.holoA q σ‖ := by
      calc ‖w.holoA q σ‖ = ‖pξ (pξ w.Fk) ((((ξ1 c).re : ℝ) : ℂ), (c : ℂ))
            - (pξ (pξ w.Fk) ((((ξ1 c).re : ℝ) : ℂ), (c : ℂ)) - w.holoA q σ)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    show 2 * A0 ≤ ‖pξ (pξ w.Fk) ((((ξ1 c).re : ℝ) : ℂ), (c : ℂ))‖
    linarith

set_option maxHeartbeats 8000000 in
/-- `branch_fastrare` for any branch staying in the window. -/
theorem branch_fastrare_gen {σc θ c r' : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) (hr' : 0 < r')
    (hcρ : c * Real.sqrt θ ≤ r' / 8)
    {ξf : ℂ → ℂ} (hξd : DifferentiableOn ℂ ξf (ball (σc : ℂ) r'))
    (hmem : ∀ σ ∈ ball (σc : ℂ) r', (ξf σ, σ) ∈ Upoly w.T)
    (hξr : ∀ σ ∈ ball (σc : ℂ) r', σ.im = 0 → (ξf σ).im = 0) :
    volume {σ ∈ Icc (σc - r' / 8) (σc + r' / 8) |
        ‖w.ψ (ξf σ, σ)‖ ≤ θ ∧ ∃ h ∈ Ioc 0 (c * Real.sqrt ‖w.ψ (ξf σ, σ)‖),
          2 * ‖w.ψ (ξf σ, σ)‖ < ‖w.ψ (ξf (σ + h : ℝ), (σ + h : ℝ))‖}
      ≤ ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (c * Real.sqrt θ)) := by
  set ρ := r' / 8
  have hρ : 0 < ρ := by positivity
  have h8 : 8 * ρ = r' := by simp only [ρ]; ring
  have hI : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), (x : ℂ) ∈ ball (σc : ℂ) r' := by
    intro x hx
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- the branch point at a real time is a real point of the window
  have hrealpt : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ),
      ξf x = (((ξf x).re : ℝ) : ℂ) ∧ ((((ξf x).re : ℝ) : ℂ), (x : ℂ)) ∈ Upoly w.T := by
    intro x hx
    have hreq : ξf x = (((ξf x).re : ℝ) : ℂ) :=
      (Complex.ext (by simp) (by simp [hξr _ (hI x hx) (Complex.ofReal_im x)])).trans rfl
    refine ⟨hreq, ?_⟩
    rw [← hreq]
    exact hmem _ (hI x hx)
  set g : ℝ → ℝ := fun σ => ‖w.ψ (ξf σ, σ)‖
  have hgpos : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), 0 < g x := by
    intro x hx
    obtain ⟨hreq, hm⟩ := hrealpt x hx
    simp only [g]; rw [hreq]
    exact norm_pos_iff.2 (w.W4 _ _ hm).1
  have hgc : ContinuousOn g (Icc (σc - ρ) (σc + ρ + ρ)) := by
    intro x hx
    have hxb := hI x hx
    have h1 : ContinuousAt (fun σ : ℝ => ξf σ) x :=
      ((hξd.differentiableAt (isOpen_ball.mem_nhds hxb)).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    have h2 : ContinuousAt w.ψ (ξf x, (x : ℂ)) :=
      (w.aψ _ (hmem _ hxb)).continuousAt
    have h3 : ContinuousAt (fun σ : ℝ => (ξf σ, (σ : ℂ))) x :=
      h1.prodMk Complex.continuous_ofReal.continuousAt
    exact (continuous_norm.continuousAt.comp
      (ContinuousAt.comp (g := w.ψ) (f := fun σ : ℝ => (ξf σ, (σ : ℂ))) h2 h3)).continuousWithinAt
  set G : ℂ → ℂ := fun σ => w.Fk (ξf σ, σ)
  have hsub := thickening_sub (σc := σc) hρ
  rw [h8] at hsub
  have hGd : DifferentiableOn ℂ G (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc (σc - ρ) (σc + ρ + ρ))) := by
    refine DifferentiableOn.mono ?_ hsub
    intro σ hσ
    have hp := hmem σ hσ
    have hF := (w.aFk _ hp).differentiableAt
    have hξ := (hξd.differentiableAt (isOpen_ball.mem_nhds hσ))
    have h3 : DifferentiableAt ℂ (fun σ => (ξf σ, σ)) σ := hξ.prodMk differentiableAt_id
    exact (DifferentiableAt.comp (g := w.Fk) (f := fun σ => (ξf σ, σ)) σ hF h3).differentiableWithinAt
  have hGg : ∀ x ∈ Icc (σc - ρ) (σc + ρ + ρ), G x = ((g x ^ 2 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hreq, hm⟩ := hrealpt x hx
    simp only [G, g]; rw [hreq]; exact w.Fk_real hm
  have hGM : ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc (σc - ρ) (σc + ρ + ρ)), ‖G z‖ ≤ 9 :=
    fun z hz => w.Fk_le (hmem z (hsub hz))
  have := fastrare_all (a := σc - ρ) (b := σc + ρ) hθ hθ1 hρ (by norm_num) (by linarith) hc hcρ
    hgpos hgc hGd hGg hGM
  exact this


/-- The real critical points at time `c` with `|q| ≤ 1/4` and `|a| ≥ 2A₀`: the centres of the
branches over one time interval. -/
def centers (c A0 : ℝ) : Set ℝ :=
  {qc : ℝ | |qc| ≤ 1 / 4 ∧ pξ w.Fk ((qc : ℂ), (c : ℂ)) = 0 ∧ 2 * A0 ≤ ‖w.holoA qc c‖}

/-- **Finitely many branches**: at most `1/(4R) + 1`. -/
theorem centers_finite {c A0 : ℝ} (hc : |c| ≤ w.T / 4) (hA0 : 0 < A0) :
    (w.centers c A0).Finite ∧ ((w.centers c A0).ncard : ℝ) ≤ 1 / (4 * w.Ru A0) + 1 := by
  have hR := w.Ru_pos hA0
  set b : ℝ → ℤ := fun q => ⌊(q + 1 / 4) / (2 * w.Ru A0)⌋
  set Nb : ℤ := ⌊1 / (4 * w.Ru A0)⌋
  have hmaps : ∀ q ∈ w.centers c A0, b q ∈ (Finset.Icc (0 : ℤ) Nb : Set ℤ) := by
    intro q hq
    have h1 := abs_le.1 hq.1
    simp only [Finset.coe_Icc, mem_Icc, b, Nb]
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg (by linarith) (by positivity))
    · apply Int.floor_le_floor
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hinj : InjOn b (w.centers c A0) := by
    intro q1 hq1 q2 hq2 hb
    have h := Int.abs_sub_lt_one_of_floor_eq_floor hb
    rw [← sub_div, show q1 + 1 / 4 - (q2 + 1 / 4) = q1 - q2 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * w.Ru A0), div_lt_one (by positivity)] at h
    exact w.zero_sep hq1.1 hc hA0 hq1.2.1 hq2.2.1 hq1.2.2 h.le
  have hfin : (w.centers c A0).Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet _).subset (by
      rintro _ ⟨q, hq, rfl⟩; exact hmaps q hq)) hinj
  refine ⟨hfin, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn b hmaps hinj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Int.card_Icc] at hle
  have hNb0 : 0 ≤ Nb := Int.floor_nonneg.2 (by positivity)
  have hNb : (Nb : ℝ) ≤ 1 / (4 * w.Ru A0) := Int.floor_le _
  have : ((Nb + 1 - 0).toNat : ℝ) = (Nb : ℝ) + 1 := by
    rw [sub_zero, show ((Nb + 1).toNat : ℝ) = (((Nb + 1).toNat : ℤ) : ℝ) by norm_cast,
      Int.toNat_of_nonneg (by linarith)]; push_cast; ring
  calc ((w.centers c A0).ncard : ℝ) ≤ ((Nb + 1 - 0).toNat : ℝ) := by exact_mod_cast hle
    _ ≤ _ := by rw [this]; linarith

lemma Ru_le {A0 : ℝ} (hA0 : 0 < A0) (hA : A0 ≤ 144) : w.Ru A0 ≤ 1 / 64 := by
  have hT := w.T_pos; have hT1 := w.hT1
  have hM : 2304 ≤ w.holoM := by unfold holoM; rw [le_div_iff₀ hT]; nlinarith
  unfold Ru; rw [div_le_iff₀ (by linarith)]; nlinarith

lemma Ru'_le {A0 : ℝ} (hA0 : 0 < A0) (hA : A0 ≤ 144) : w.Ru' A0 ≤ w.T / 8 := by
  have hT := w.T_pos
  have hR := w.Ru_le hA0 hA
  have hR0 := w.Ru_pos hA0
  refine (min_le_right _ _).trans ?_
  unfold holoM
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

set_option maxHeartbeats 16000000 in
/-- **`prop:deficit` on one time interval.** Let `|c| ≤ T̂/8 + R'/8`, `0 < A₀ ≤ 144`, `R = A₀/(4M)`,
`R' = min(R, A₀R/(2M))`, and let the horizon be `H(g) = κ√g` with `κ√θ ≤ R'/8`. The times
`σ ∈ [c - R'/8, c + R'/8]` carrying a *fast-opening near-miss* — a real critical point `q` with
`|q| ≤ 1/5`, `|a| ≥ 4A₀` and gap `κ(q, σ) ≤ θ`, followed within `H` by a critical point `y` with
`|y - q| ≤ R` and gap more than twice as large — have measure at most
`(1/(4R) + 1) (7 log₂(72/θ²) + 40) κ√θ`. (By `prop:noopen`, applied in the recentred window,
every deficit opens fast; that step is the remaining interface.) -/
theorem deficit_interval {c A0 θ κ : ℝ} (hc : |c| ≤ w.T / 8 + w.Ru' A0 / 8) (hA0 : 0 < A0)
    (hA : A0 ≤ 144)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hκ : 0 < κ) (hκρ : κ * Real.sqrt θ ≤ w.Ru' A0 / 8) :
    volume {σ ∈ Icc (c - w.Ru' A0 / 8) (c + w.Ru' A0 / 8) | ∃ q : ℝ, |q| ≤ 1 / 5 ∧
        pξ w.Fk ((q : ℂ), (σ : ℂ)) = 0 ∧ 4 * A0 ≤ ‖w.holoA q σ‖ ∧ ‖w.ψ (q, σ)‖ ≤ θ ∧
        ∃ h ∈ Ioc 0 (κ * Real.sqrt ‖w.ψ (q, σ)‖), ∃ y : ℝ, |y - q| ≤ w.Ru A0 ∧
          pξ w.Fk ((y : ℂ), ((σ + h : ℝ) : ℂ)) = 0 ∧ 2 * ‖w.ψ (q, σ)‖ < ‖w.ψ (y, (σ + h : ℝ))‖}
      ≤ ENNReal.ofReal (1 / (4 * w.Ru A0) + 1)
        * ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (κ * Real.sqrt θ)) := by
  have hT := w.T_pos
  have hR := w.Ru_pos hA0
  have hR' := w.Ru'_pos hA0
  have hR64 := w.Ru_le hA0 hA
  have hR'T := w.Ru'_le hA0 hA
  have hR'R : w.Ru' A0 ≤ w.Ru A0 := min_le_left _ _
  have hc4 : |c| ≤ w.T / 4 := by linarith
  obtain ⟨hfin, hcard⟩ := w.centers_finite hc4 hA0
  -- one uniform branch per centre
  have hbr : ∀ qc ∈ w.centers c A0, ∃ ξf : ℂ → ℂ,
      DifferentiableOn ℂ ξf (ball (c : ℂ) (w.Ru' A0)) ∧
      (∀ σ ∈ ball (c : ℂ) (w.Ru' A0), ξf σ ∈ closedBall (qc : ℂ) (2 * w.Ru A0) ∧
        pξ w.Fk (ξf σ, σ) = 0 ∧
        ∀ ζ ∈ closedBall (qc : ℂ) (2 * w.Ru A0), pξ w.Fk (ζ, σ) = 0 → ζ = ξf σ) ∧
      (∀ σ ∈ ball (c : ℂ) (w.Ru' A0), σ.im = 0 → (ξf σ).im = 0) := by
    intro qc hqc
    obtain ⟨ξf, h1, h2, h3, -⟩ := w.holo_unif hqc.1 hc4 hqc.2.1 hA0 (by norm_num) hqc.2.2
    exact ⟨ξf, h1, h2, h3⟩
  choose! br hbrd hbrb hbrr using hbr
  -- the branches stay in the window
  have hmem : ∀ qc ∈ w.centers c A0, ∀ σ ∈ ball (c : ℂ) (w.Ru' A0), (br qc σ, σ) ∈ Upoly w.T := by
    intro qc hqc σ hσ
    have hm := (hbrb qc hqc σ hσ).1
    rw [mem_closedBall, dist_eq_norm] at hm
    have hq := hqc.1
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      have : ‖br qc σ‖ ≤ ‖(qc : ℂ)‖ + ‖br qc σ - qc‖ := by
        calc ‖br qc σ‖ = ‖(qc : ℂ) + (br qc σ - qc)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
    · rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hσ
      have : ‖σ‖ ≤ ‖(c : ℂ)‖ + ‖σ - c‖ := by
        calc ‖σ‖ = ‖(c : ℂ) + (σ - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
  set S := hfin.toFinset
  set F : ℝ → Set ℝ := fun qc => {σ ∈ Icc (c - w.Ru' A0 / 8) (c + w.Ru' A0 / 8) |
      ‖w.ψ (br qc σ, σ)‖ ≤ θ ∧ ∃ h ∈ Ioc 0 (κ * Real.sqrt ‖w.ψ (br qc σ, σ)‖),
        2 * ‖w.ψ (br qc σ, σ)‖ < ‖w.ψ (br qc (σ + h : ℝ), (σ + h : ℝ))‖}
  -- every fast-opening time lies on a centre branch
  have hsub : {σ ∈ Icc (c - w.Ru' A0 / 8) (c + w.Ru' A0 / 8) | ∃ q : ℝ, |q| ≤ 1 / 5 ∧
        pξ w.Fk ((q : ℂ), (σ : ℂ)) = 0 ∧ 4 * A0 ≤ ‖w.holoA q σ‖ ∧ ‖w.ψ (q, σ)‖ ≤ θ ∧
        ∃ h ∈ Ioc 0 (κ * Real.sqrt ‖w.ψ (q, σ)‖), ∃ y : ℝ, |y - q| ≤ w.Ru A0 ∧
          pξ w.Fk ((y : ℂ), ((σ + h : ℝ) : ℂ)) = 0 ∧ 2 * ‖w.ψ (q, σ)‖ < ‖w.ψ (y, (σ + h : ℝ))‖}
      ⊆ ⋃ qc ∈ S, F qc := by
    rintro σ ⟨hσI, q, hq, hcrit, ha, hθq, h, hh, y, hyq, hycrit, hopen⟩
    have hσc : |σ - c| < w.Ru' A0 := by
      rw [abs_lt]; constructor <;> linarith [hσI.1, hσI.2]
    have hσ4 : |σ| ≤ w.T / 4 := by
      rw [abs_le] at hc ⊢; constructor <;> linarith [hσI.1, hσI.2, hc.1, hc.2]
    obtain ⟨qc, hqcq, hqccrit, hqca⟩ := w.to_center (by linarith) hσ4 hA0 hcrit ha hσc
    have hqcC : qc ∈ w.centers c A0 := by
      refine ⟨?_, hqccrit, hqca⟩
      have := abs_sub_abs_le_abs_sub qc q
      linarith
    have hσb : (σ : ℂ) ∈ ball (c : ℂ) (w.Ru' A0) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hσc
    have hhθ : h ≤ w.Ru' A0 / 8 := by
      refine hh.2.trans (le_trans ?_ hκρ)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθq) hκ.le
    have hσh : ((σ + h : ℝ) : ℂ) ∈ ball (c : ℂ) (w.Ru' A0) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      constructor <;> linarith [hσI.1, hσI.2, hh.1]
    -- identification of the branch values
    have e1 : br qc σ = (q : ℂ) := by
      refine ((hbrb qc hqcC σ hσb).2.2 (q : ℂ) ?_ hcrit).symm
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      linarith
    have e2 : br qc ((σ + h : ℝ) : ℂ) = (y : ℂ) := by
      refine ((hbrb qc hqcC _ hσh).2.2 (y : ℂ) ?_ hycrit).symm
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have := abs_sub_le y q qc
      rw [abs_sub_comm q qc] at this
      linarith
    refine mem_biUnion (x := qc) (by simpa [S] using hqcC) ⟨hσI, ?_, h, ?_, ?_⟩
    · rw [e1]; exact hθq
    · rw [e1]; exact hh
    · rw [e1, e2]; exact hopen
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S F).trans ?_)
  calc ∑ qc ∈ S, volume (F qc)
      ≤ ∑ _qc ∈ S, ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (κ * Real.sqrt θ)) := by
        refine Finset.sum_le_sum fun qc hqc => ?_
        have hqcC : qc ∈ w.centers c A0 := by simpa [S] using hqc
        exact w.branch_fastrare_gen hθ hθ1 hκ hR' hκρ (hbrd qc hqcC) (hmem qc hqcC) (hbrr qc hqcC)
    _ = (S.card : ENNReal) * ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40)
          * (κ * Real.sqrt θ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        have hS : (S.card : ℝ) ≤ 1 / (4 * w.Ru A0) + 1 := by
          rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
        have h0 : (0 : ℝ) ≤ 1 / (4 * w.Ru A0) + 1 := by positivity
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hS

/-- A fast-opening near-miss at the real time `σ` (the conclusion of `prop:noopen`'s
contrapositive at a deficit). -/
def FastNM (A0 θ κ σ : ℝ) : Prop :=
  ∃ q : ℝ, |q| ≤ 1 / 5 ∧ pξ w.Fk ((q : ℂ), (σ : ℂ)) = 0 ∧ 4 * A0 ≤ ‖w.holoA q σ‖ ∧
    ‖w.ψ (q, σ)‖ ≤ θ ∧ ∃ h ∈ Ioc 0 (κ * Real.sqrt ‖w.ψ (q, σ)‖), ∃ y : ℝ, |y - q| ≤ w.Ru A0 ∧
      pξ w.Fk ((y : ℂ), ((σ + h : ℝ) : ℂ)) = 0 ∧ 2 * ‖w.ψ (q, σ)‖ < ‖w.ψ (y, (σ + h : ℝ))‖

set_option maxHeartbeats 8000000 in
/-- **`prop:deficit` on a window**: the times in `[-T̂/8, T̂/8]` carrying a fast-opening near-miss
have measure at most `(T̂/R' + 2)(1/(4R) + 1)(7 log₂(72/θ²) + 40) κ√θ`. -/
theorem deficit_window {A0 θ κ : ℝ} (hA0 : 0 < A0) (hA : A0 ≤ 144) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hκ : 0 < κ) (hκρ : κ * Real.sqrt θ ≤ w.Ru' A0 / 8) :
    volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM A0 θ κ σ}
      ≤ ENNReal.ofReal (w.T / w.Ru' A0 + 2) * (ENNReal.ofReal (1 / (4 * w.Ru A0) + 1)
        * ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (κ * Real.sqrt θ))) := by
  have hT := w.T_pos
  have hR' := w.Ru'_pos hA0
  set s := w.Ru' A0 / 4
  have hs : 0 < s := by positivity
  set n := ⌈(w.T / 4) / s⌉₊
  set cc : ℕ → ℝ := fun k => -(w.T / 8) + k * s
  set K := (Finset.range (n + 1)).filter fun k => |cc k| ≤ w.T / 8 + w.Ru' A0 / 8
  set B := ENNReal.ofReal (1 / (4 * w.Ru A0) + 1)
    * ENNReal.ofReal ((7 * Real.logb 2 (8 * 9 / θ ^ 2) + 40) * (κ * Real.sqrt θ))
  have hcover : {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM A0 θ κ σ}
      ⊆ ⋃ k ∈ K, {σ ∈ Icc (cc k - w.Ru' A0 / 8) (cc k + w.Ru' A0 / 8) | w.FastNM A0 θ κ σ} := by
    rintro σ ⟨hσI, hF⟩
    have hsdef : s = w.Ru' A0 / 4 := rfl
    set x := (σ + w.T / 8) / s + 1 / 2 with hxdef
    have hq0 : 0 ≤ (σ + w.T / 8) / s := div_nonneg (by linarith [hσI.1]) hs.le
    have hx0 : 0 ≤ x := by rw [hxdef]; linarith
    set k := ⌊x⌋₊
    have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
    have hk2 : x < k + 1 := Nat.lt_floor_add_one x
    have e : (σ + w.T / 8) / s * s = σ + w.T / 8 := div_mul_cancel₀ _ hs.ne'
    have hxs : x * s = σ + w.T / 8 + s / 2 := by rw [hxdef, add_mul, e]; ring
    have h1 : (k : ℝ) * s ≤ x * s := mul_le_mul_of_nonneg_right hk1 hs.le
    have h2 : x * s < (k + 1) * s := mul_lt_mul_of_pos_right hk2 hs
    have hcc : cc k = -(w.T / 8) + k * s := rfl
    have hck1 : σ - w.Ru' A0 / 8 ≤ cc k := by rw [hcc]; nlinarith
    have hck2 : cc k ≤ σ + w.Ru' A0 / 8 := by rw [hcc]; nlinarith
    have hkK : k ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_range]
      constructor
      · have hn : (w.T / 4) / s ≤ n := Nat.le_ceil _
        have h3 : (σ + w.T / 8) / s ≤ (w.T / 4) / s :=
          div_le_div_of_nonneg_right (by linarith [hσI.2]) hs.le
        have : (k : ℝ) < n + 1 := by rw [hxdef] at hk1; linarith
        exact_mod_cast this
      · rw [abs_le]; constructor <;> linarith [hσI.1, hσI.2]
    exact mem_biUnion (Finset.mem_coe.2 hkK) ⟨⟨by linarith, by linarith⟩, hF⟩
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le K _).trans ?_)
  calc ∑ k ∈ K, volume {σ ∈ Icc (cc k - w.Ru' A0 / 8) (cc k + w.Ru' A0 / 8) | w.FastNM A0 θ κ σ}
      ≤ ∑ _k ∈ K, B := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [K, Finset.mem_filter] at hk
        exact w.deficit_interval hk.2 hA0 hA hθ hθ1 hκ hκρ
    _ = (K.card : ENNReal) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (w.T / w.Ru' A0 + 2) * B := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (K.card : ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (Finset.range (n + 1)) fun k => |cc k| ≤ w.T / 8 + w.Ru' A0 / 8
          rw [Finset.card_range] at this; exact_mod_cast this
        have h2 : (n : ℝ) < (w.T / 4) / s + 1 := Nat.ceil_lt_add_one (by positivity)
        have h3 : (w.T / 4) / s = w.T / w.Ru' A0 := by simp only [s]; field_simp
        linarith

end NormWindow

end Untwisting
