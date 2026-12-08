import Mathlib
import UntwistingLean.ClusterFactor
import UntwistingLean.CrossAxis
import UntwistingLean.ZeroCount

/-!
# The cluster theorem: the core of `thm:finite`

`cluster_contradiction`: a family `Ψ(σ, ·)`, `σ ∈ [-T, T]`, that is close to a multiple of the heat
polynomial `a H_k(z - p, σ)` (`k ≥ 2`, `p` real) on the circles below, has no real zeros, and has
positive twist `Im(Ψ'/Ψ) > 0` on the real segment at `σ = -T`, cannot exist.

The chain (as in the paper): at `σ = -T`, `k` zeros in the disc (`k_zeros`), one in each small
disc about `p + √(2T) h_j` (`one_zero_near`), hence `Ψ = ∏ (z - z_j) φ` (`cluster_factor`);
`φ ≈ a` on a middle circle (product perturbation), so `|φ'/φ| ≤ 1/r` (`logDeriv_bound`); then
`lem:horiz` puts every zero above the axis. At `σ = +T` one zero lies near `p + i√(2T) h₁`,
`h₁ ≤ -1`, below the axis (`one_zero_near` with `s = i√(2T)`). `zeros_cross` forbids this.

The hypotheses are the inputs of `lem:heatpoly` (closeness to `a H_k`) and the window properties
(W4) (no real zeros) and positive torsion, together with explicit conditions on the constants.
-/

open Complex Metric Set Filter Topology Polynomial

namespace Untwisting

/-- `|∏ u_i - 1| ≤ ∏ (1 + |u_i - 1|) - 1`. -/
lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖∏ i ∈ s, u i - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i - 1‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    set P := ∏ i ∈ s, u i
    set Q := ∏ i ∈ s, (1 + ‖u i - 1‖)
    have hP : ‖P‖ ≤ Q := by
      have := norm_le_norm_add_norm_sub' P 1
      rw [norm_one] at this
      linarith
    have e : u a * P - 1 = (u a - 1) * P + (P - 1) := by ring
    rw [e]
    calc ‖(u a - 1) * P + (P - 1)‖ ≤ ‖u a - 1‖ * ‖P‖ + ‖P - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖u a - 1‖ * Q + (Q - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) ih
      _ = (1 + ‖u a - 1‖) * Q - 1 := by ring

set_option maxHeartbeats 2000000 in
/-- The cluster theorem. -/
theorem cluster_contradiction {Ψ : ℝ → ℂ → ℂ} {k : ℕ} (hk : 2 ≤ k) {T ρ r η gs ε p : ℝ}
    {a : ℂ} (hT : 0 < T) (ha : a ≠ 0) (hη : 0 < η) (hη1 : η < 1) (hgs : 0 < gs)
    (hgap : ∀ h ∈ hroots k, ∀ h' ∈ hroots k, h ≠ h' → 2 * η + gs ≤ |h - h'|)
    (hgs' : ((k : ℝ) - 1) * η ^ 2 ≤ gs ^ 2 / 4)
    (hin : ∀ h ∈ hroots k, √(2 * T) * (|h| + η) ≤ r / 2)
    (hr4 : 4 * η * √(2 * T) ≤ r) (hrρ : r < ρ)
    (hε0 : 0 ≤ ε) (hε : (1 + 4 * η * √(2 * T) / r) ^ k * (1 + ε) ≤ 1.1)
    (hc : Continuous (Function.uncurry Ψ))
    (han : ∀ σ ∈ Icc (-T) T, AnalyticOnNhd ℂ (Ψ σ) (closedBall (p : ℂ) ρ))
    (hbig : ∀ σ ∈ Icc (-T) T, ∀ z ∈ sphere (p : ℂ) ρ,
      ‖Ψ σ z - a * heatPoly k (z - p) σ‖ < ‖a * heatPoly k (z - p) σ‖)
    (hreal : ∀ σ ∈ Icc (-T) T, ∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) ρ → Ψ σ x ≠ 0)
    (htw : ∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) ρ →
      0 < (deriv (Ψ (-T)) x / Ψ (-T) x).im)
    (hsm : ∀ h ∈ hroots k, ∀ z ∈ sphere ((p : ℂ) + √(2 * T) * h) (η * √(2 * T)),
      ‖Ψ (-T) z - a * heatPoly k (z - p) (-T)‖ < ‖a * heatPoly k (z - p) (-T)‖)
    (hmid : ∀ z ∈ sphere (p : ℂ) r,
      ‖Ψ (-T) z - a * heatPoly k (z - p) (-T)‖ ≤ ε * ‖a * heatPoly k (z - p) (-T)‖)
    (hsp : ∀ h ∈ hroots k, ∀ z ∈ sphere ((p : ℂ) + I * √(2 * T) * h) (η * √(2 * T)),
      ‖Ψ T z - a * heatPoly k (z - p) T‖ < ‖a * heatPoly k (z - p) T‖) : False := by
  classical
  set s := √(2 * T) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hIs : I * (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hsC
  have hIsn : ‖I * (s : ℂ)‖ = s := by rw [norm_mul, Complex.norm_I, one_mul, hsn]
  have hss : (s : ℂ) ^ 2 = 2 * T := by
    rw [← Complex.ofReal_pow, hs_def, Real.sq_sqrt (by linarith)]; push_cast; ring
  have em : -(T : ℂ) = -(s : ℂ) ^ 2 / 2 := by rw [hss]; ring
  have ep : (T : ℂ) = -(I * (s : ℂ)) ^ 2 / 2 := by rw [mul_pow, I_sq, hss]; ring
  have hTI : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hTI' : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hr : 0 < r := by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hη) hs]
  have hρ : 0 < ρ := by linarith
  set B := closedBall (p : ℂ) ρ
  set ψ := Ψ (-T)
  have hψ := han (-T) hTI
  have hψne : ∀ z ∈ sphere (p : ℂ) ρ, ψ z ≠ 0 := fun z hz h0 => by
    have := hbig (-T) hTI z hz
    simp only [ψ] at h0
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  -- the cluster points `w_h = p + s h`
  have hwB : ∀ h ∈ hroots k, ∀ z ∈ closedBall ((p : ℂ) + s * h) (η * s), dist z p ≤ r / 2 := by
    intro h hh z hz
    have h1 : dist ((p : ℂ) + s * h) p = s * |h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hsn, Complex.norm_real, Real.norm_eq_abs]
    have := dist_triangle z ((p : ℂ) + s * h) p
    have h2 := hin h hh
    rw [mem_closedBall] at hz
    nlinarith
  have hsepη : ∀ h ∈ hroots k, ∀ h' ∈ hroots k, h' ≠ h → η < |h' - h| := fun h hh h' hh' hne =>
    by linarith [hgap h' hh' h hh hne]
  -- Step 1: `k` zeros in `B` at `σ = -T`
  have hcount : zeroCount ψ p ρ = k := by
    refine k_zeros (s := (s : ℂ)) (a := a) (p := (p : ℂ)) (c := (p : ℂ)) hsC ha hρ (fun h hh => ?_) hψ (fun z hz => ?_)
    · rw [mem_ball]
      have := hwB h hh _ (mem_closedBall_self (by positivity))
      linarith
    · rw [← em]
      have := hbig (-T) hTI z hz
      push_cast at this
      exact this
  -- Step 2: one zero in each small disc
  have hone : ∀ h ∈ hroots k, zeroCount ψ ((p : ℂ) + s * h) (η * s) = 1 := by
    intro h hh
    have := one_zero_near (ψ := ψ) (k := k) (s := (s : ℂ)) (a := a) (p := (p : ℂ)) hsC ha hh hη
      (hsepη h hh)
    rw [hsn] at this
    refine this (hψ.mono fun z hz => ?_) fun z hz => ?_
    · rw [mem_closedBall]; linarith [hwB h hh z hz]
    · rw [← em]; exact hsm h hh z hz
  -- Step 3: the factorisation
  set ι := {h // h ∈ hroots k}
  have hcardι : Fintype.card ι = k := by rw [Fintype.card_coe, hroots_card]
  obtain ⟨z, hz, φ, hφ, hφ0, hfac⟩ := cluster_factor hρ hψ hψne
    (fun j : ι => (p : ℂ) + s * j.1) (fun _ => η * s)
    (fun j x hx => by rw [mem_ball]; linarith [hwB j.1 j.2 x hx])
    (fun i j hij => by
      apply closedBall_disjoint_closedBall
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have h1 := hgap i.1 i.2 j.1 j.2 hne
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hsn, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      nlinarith)
    (fun j => by rw [hone j.1 j.2]; norm_num) (by rw [hcount, hcardι])
  -- facts about the zeros `z_j`
  have hzw : ∀ j : ι, ‖z j - ((p : ℂ) + s * j.1)‖ ≤ η * s := fun j => by
    rw [← dist_eq_norm]; exact hz j
  have hzB : ∀ j : ι, z j ∈ B := fun j => by
    rw [mem_closedBall]; linarith [hwB j.1 j.2 (z j) (hz j)]
  have hzero : ∀ j : ι, ψ (z j) = 0 := fun j => by
    show Ψ (-T) (z j) = 0
    rw [(hfac (z j) (hzB j)).eq_of_nhds]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_mul]
  have hwim : ∀ j : ι, ((p : ℂ) + s * j.1).im = 0 := fun j => by simp
  have hwre : ∀ j : ι, ((p : ℂ) + s * j.1).re = p + s * j.1 := fun j => by simp
  -- Step 4: `φ ≈ a` on the circle `|z - p| = r`
  have hHf : ∀ w, heatPoly k (w - p) (-T) = ∏ j : ι, (w - ((p : ℂ) + s * j.1)) := by
    intro w
    rw [em, heatPoly_factor k hsC, ← Finset.prod_coe_sort (hroots k)]
    apply Finset.prod_congr rfl
    intro j _
    ring
  set q := 4 * η * s / r
  have hq : 0 ≤ q := by positivity
  have hφa : ∀ w ∈ sphere (p : ℂ) r, ‖φ w - a‖ ≤ ‖a‖ / 10 := by
    intro w hw
    have hwr : dist w p = r := hw
    have hwB' : w ∈ B := by rw [mem_closedBall]; linarith
    have hdw : ∀ j : ι, r / 2 ≤ ‖w - ((p : ℂ) + s * j.1)‖ := fun j => by
      have h1 : dist ((p : ℂ) + s * j.1) p ≤ r / 2 := hwB j.1 j.2 _ (mem_closedBall_self (by positivity))
      rw [← dist_eq_norm]
      linarith [dist_triangle w ((p : ℂ) + s * j.1) p]
    have hdz : ∀ j : ι, r / 4 ≤ ‖w - z j‖ := fun j => by
      have h1 := hdw j
      have h2 := hzw j
      have h3 : ‖w - ((p : ℂ) + s * j.1)‖ ≤ ‖w - z j‖ + ‖z j - ((p : ℂ) + s * j.1)‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
      nlinarith
    have hPi0 : ∀ j : ι, w - z j ≠ 0 := fun j h => by
      have := hdz j; rw [h, norm_zero] at this; linarith
    have hPi : ∏ j : ι, (w - z j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hPi0 j
    set u : ι → ℂ := fun j => (w - ((p : ℂ) + s * j.1)) / (w - z j)
    have hu : ∀ j : ι, ‖u j - 1‖ ≤ q := fun j => by
      have e : u j - 1 = (z j - ((p : ℂ) + s * j.1)) / (w - z j) := by
        simp only [u]; field_simp [hPi0 j]; ring
      rw [e, norm_div, div_le_iff₀ (by linarith [hdz j] : 0 < ‖w - z j‖)]
      have := hzw j
      have h4 := hdz j
      simp only [q]
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith [mul_le_mul_of_nonneg_right this hr.le,
        mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * η * s)]
    have hprod : ‖∏ j : ι, u j - 1‖ ≤ (1 + q) ^ k - 1 := by
      refine (norm_prod_sub_one_le _ u).trans ?_
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => 1 + ‖u j - 1‖)
        (g := fun _ => 1 + q) (fun j _ => by positivity) (fun j _ => by linarith [hu j])
      rw [Finset.prod_const, Finset.card_univ, hcardι] at this
      linarith
    have hHPi : heatPoly k (w - p) (-T) / ∏ j : ι, (w - z j) = ∏ j : ι, u j := by
      rw [hHf, ← Finset.prod_div_distrib]
    have hnormu : ‖∏ j : ι, u j‖ ≤ (1 + q) ^ k := by
      have := norm_le_norm_add_norm_sub' (∏ j : ι, u j) 1
      rw [norm_one] at this
      linarith
    have hψw : ψ w = (∏ j : ι, (w - z j)) * φ w := (hfac w hwB').eq_of_nhds
    have e : φ w - a = (ψ w - a * heatPoly k (w - p) (-T)) / ∏ j : ι, (w - z j)
        + a * (∏ j : ι, u j - 1) := by
      rw [← hHPi, hψw]; field_simp; ring
    have hm := hmid w hw
    rw [e]
    have h1 : ‖(ψ w - a * heatPoly k (w - p) (-T)) / ∏ j : ι, (w - z j)‖
        ≤ ε * (‖a‖ * (1 + q) ^ k) := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hPi)]
      calc ‖ψ w - a * heatPoly k (w - p) (-T)‖ ≤ ε * ‖a * heatPoly k (w - p) (-T)‖ := hm
        _ = ε * (‖a‖ * ‖∏ j : ι, u j‖) * ‖∏ j : ι, (w - z j)‖ := by
            rw [← hHPi, norm_mul, norm_div]; field_simp
        _ ≤ ε * (‖a‖ * (1 + q) ^ k) * ‖∏ j : ι, (w - z j)‖ := by gcongr
    have h2 : ‖a * (∏ j : ι, u j - 1)‖ ≤ ‖a‖ * ((1 + q) ^ k - 1) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hprod (norm_nonneg a)
    have h3 : ‖a‖ * ((1 + q) ^ k * (1 + ε)) ≤ ‖a‖ * 1.1 :=
      mul_le_mul_of_nonneg_left hε (norm_nonneg a)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ε * (‖a‖ * (1 + q) ^ k) + ‖a‖ * ((1 + q) ^ k - 1) := add_le_add h1 h2
      _ = ‖a‖ * ((1 + q) ^ k * (1 + ε)) - ‖a‖ := by ring
      _ ≤ ‖a‖ / 10 := by linarith
  -- Step 5: `|φ'/φ| ≤ 1/r` on the half disc
  have hφr : AnalyticOnNhd ℂ φ (closedBall (p : ℂ) r) :=
    hφ.mono (closedBall_subset_closedBall hrρ.le)
  have hlog := logDeriv_bound hr ha hφr hφa
  -- Step 6: `lem:horiz` puts every `z_j` above the axis
  have hzp : ∀ j : ι, dist ((z j).re : ℂ) p ≤ r / 2 := fun j => by
    have h1 := hwB j.1 j.2 (z j) (hz j)
    rw [dist_eq_norm] at h1 ⊢
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |(z j).re - p| = |(z j - p).re| := by simp
      _ ≤ ‖z j - p‖ := Complex.abs_re_le_norm _
      _ ≤ r / 2 := h1
  have hzpB : ∀ j : ι, ((z j).re : ℂ) ∈ B := fun j => by
    rw [mem_closedBall]; linarith [hzp j]
  have himz : ∀ j : ι, |(z j).im| ≤ η * s := fun j => by
    calc |(z j).im| = |(z j - ((p : ℂ) + s * j.1)).im| := by rw [Complex.sub_im, hwim j, sub_zero]
      _ ≤ ‖z j - ((p : ℂ) + s * j.1)‖ := Complex.abs_im_le_norm _
      _ ≤ η * s := hzw j
  have hrez : ∀ j : ι, |(z j).re - (p + s * j.1)| ≤ η * s := fun j => by
    calc |(z j).re - (p + s * j.1)| = |(z j - ((p : ℂ) + s * j.1)).re| := by
          rw [Complex.sub_re, hwre j]
      _ ≤ ‖z j - ((p : ℂ) + s * j.1)‖ := Complex.abs_re_le_norm _
      _ ≤ η * s := hzw j
  have hup : ∀ j ∈ (Finset.univ : Finset ι), 0 < (z j).im := by
    refine horiz Finset.univ z φ (g := s * gs) (yb := η * s) (hs := 1 / r) (by positivity)
      (fun i _ j _ hij => ?_) (fun i _ => himz i) ?_ ?_ (fun j _ => ?_) (fun j _ => ?_)
      (fun j _ => ?_)
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have h1 := hgap j.1 j.2 i.1 i.2 (Ne.symm hne)
      have h2 := hrez i
      have h3 := hrez j
      have h4 : s * (2 * η + gs) ≤ s * |j.1 - i.1| := mul_le_mul_of_nonneg_left h1 hs.le
      rw [abs_le] at h2 h3
      rcases le_total j.1 i.1 with hji | hji
      · rw [abs_of_nonpos (by linarith)] at h4
        rw [abs_of_nonpos (by nlinarith)]
        nlinarith
      · rw [abs_of_nonneg (by linarith)] at h4
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
    · rw [Finset.card_univ, hcardι]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hgs' (sq_nonneg s)]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
    · obtain ⟨h0, hb⟩ := hlog _ (by rw [mem_closedBall]; exact hzp j)
      refine ⟨(hφ _ (hzpB j)).differentiableAt, h0, ?_⟩
      exact (Complex.im_le_norm _).trans hb
    · intro h0
      apply hreal (-T) hTI (z j).re (hzpB j)
      have : ((z j).re : ℂ) = z j := Complex.ext (by simp) (by simp [h0])
      rw [this]
      exact hzero j
    · have hxB := hzpB j
      have heq : ψ =ᶠ[𝓝 (((z j).re : ℝ) : ℂ)] fun w => φ w * ∏ i : ι, (w - z i) :=
        (hfac _ hxB).mono fun v hv => by
          show Ψ (-T) v = φ v * ∏ i : ι, (v - z i)
          simp only [hv]; ring
      have := htw (z j).re hxB
      rwa [heq.deriv_eq, heq.eq_of_nhds] at this
  -- Step 7: every zero at `σ = -T` is above the axis
  have hstart : ∀ w ∈ B, Ψ (-T) w = 0 → 0 < w.im := by
    intro w hw h0
    have h1 : ψ w = (∏ j : ι, (w - z j)) * φ w := (hfac w hw).eq_of_nhds
    rw [show ψ w = 0 from h0] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h
      rw [sub_eq_zero.1 hj]
      exact hup j (Finset.mem_univ j)
    · exact absurd h (hφ0 w hw)
  -- Step 8: a zero below the axis at `σ = +T`
  obtain ⟨h₁, hh₁, hle⟩ := exists_hroot_le k hk
  have hc₁ : dist ((p : ℂ) + I * s * h₁) p = s * |h₁| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, one_mul, hsn,
      Complex.norm_real, Real.norm_eq_abs]
  have hsub₁ : closedBall ((p : ℂ) + I * s * h₁) (η * s) ⊆ B := fun w hw => by
    rw [mem_closedBall] at hw ⊢
    have := hin h₁ hh₁
    nlinarith [dist_triangle w ((p : ℂ) + I * s * h₁) p]
  have honeP := one_zero_near (ψ := Ψ T) (k := k) (s := I * (s : ℂ)) (a := a) (p := (p : ℂ))
    hIs ha hh₁ hη (hsepη h₁ hh₁)
  rw [hIsn] at honeP
  have honeP' := honeP ((han T hTI').mono hsub₁) fun w hw => by
    rw [← ep]; exact hsp h₁ hh₁ w hw
  obtain ⟨zp, hzp, hzp0⟩ := exists_zero_of_zeroCount_ne_zero ((han T hTI').mono hsub₁)
    (by rw [honeP']; norm_num)
  have hzpim : zp.im < 0 := by
    have h1 : |(zp - ((p : ℂ) + I * s * h₁)).im| ≤ η * s :=
      (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact hzp)
    have h2 : (zp - ((p : ℂ) + I * s * h₁)).im = zp.im - s * h₁ := by simp
    rw [h2, abs_le] at h1
    nlinarith
  -- Step 9: the zeros cannot cross the axis
  have hfin := zeros_cross (Ψ := Ψ) (p := (p : ℂ)) hρ (by linarith : -T ≤ T) hc han
    (fun σ hσ w hw h0 => by
      have := hbig σ hσ w hw
      rw [h0, zero_sub, norm_neg] at this
      exact lt_irrefl _ this)
    (fun σ hσ w hw him h0 => by
      have : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [him])
      apply hreal σ hσ w.re (by rw [this]; exact hw)
      rw [this]; exact h0)
    hstart zp (hsub₁ hzp) hzp0
  linarith

end Untwisting
