import Mathlib
import UntwistingLean.WindowBounds

/-!
# The small-forcing bound in a window (`lem:lin`, proof)

Centre the near-miss at `(0, 0)`: `ψ(0, 0) = -id`. At real points with `|y| < 1/2`, `0 ≤ r < T̂/2`,
and with `P = 6/T̂` (polynomially large, since `T̂ ≥ 1/(300 log Γ)`):
* `|ψ(y, r)| ≤ P (d + |y| + r)` (`psi_small`: `|ψ_ξ| ≤ 6`, `|ψ_σ| ≤ 6/T̂`);
* `|ϖ(y, r)| ≤ 6P |y| (d + |y| + r)` (`varpi_small`: `ϖ(0,·) = 0`, `|ϖ_ξ| ≤ 6|ψ|` at real points);
* `|ν - 1| ≤ 12 r` and `|ν_ξ| ≤ 48 r` (crude: Grönwall and a Cauchy estimate on `ν - 1`);
* `|𝒩(y, r)| ≤ 3000 r + P³(d+|y|+r)³ + 6P²|y|(d+|y|+r)²` (`forcing_small`).
The crude `ν` bounds suffice: they cost `pp h²` in the Duhamel error, within the horizon `h² ≤ dΓ^{-2C_*}`.
-/

open Set Metric Filter Topology

namespace Untwisting

/-- The one-variable Cauchy estimate for `∂_σ`. -/
lemma norm_pσ_le {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {ξ σ : ℂ}
    {r M : ℝ} (hr : 0 < r) (hsub : closedBall σ r ⊆ ball 0 T) (hξ : ξ ∈ ball (0 : ℂ) 1)
    (hM : ∀ z ∈ sphere σ r, ‖F (ξ, z)‖ ≤ M) : ‖pσ F (ξ, σ)‖ ≤ M / r := by
  have hd : DifferentiableOn ℂ (fun z => F (ξ, z)) (closedBall σ r) := fun z hz =>
    (hasDerivAt_slice_σ hF ⟨hξ, hsub hz⟩).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z => F (ξ, z)) (ball σ r) := by
    apply DifferentiableOn.diffContOnCl; rw [closure_ball σ hr.ne']; exact hd
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hM
  rwa [(hasDerivAt_slice_σ hF ⟨hξ, hsub (mem_closedBall_self hr.le)⟩).deriv] at this

/-- The Cauchy estimate for `∂_ξ` with an offset. -/
lemma norm_pξ_le_sub {F : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T)) {ξ σ c : ℂ}
    {r M : ℝ} (hr : 0 < r) (hsub : closedBall ξ r ⊆ ball 0 1) (hσ : σ ∈ ball (0 : ℂ) T)
    (hM : ∀ z ∈ sphere ξ r, ‖F (z, σ) - c‖ ≤ M) : ‖pξ F (ξ, σ)‖ ≤ M / r := by
  have hd : DifferentiableOn ℂ (fun z => F (z, σ) - c) (closedBall ξ r) := fun z hz =>
    ((hasDerivAt_slice_ξ hF ⟨hsub hz, hσ⟩).sub_const c).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z => F (z, σ) - c) (ball ξ r) := by
    apply DifferentiableOn.diffContOnCl; rw [closure_ball ξ hr.ne']; exact hd
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hM
  rwa [((hasDerivAt_slice_ξ hF ⟨hsub (mem_closedBall_self hr.le), hσ⟩).sub_const c).deriv] at this

lemma abs_le_of_mem_uIcc_zero {x y : ℝ} (hx : x ∈ uIcc 0 y) : |x| ≤ |y| := by
  rcases le_total 0 y with h | h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]

/-- The mean value inequality on a real segment. -/
lemma norm_sub_le_real {f f' : ℝ → ℂ} {a b C : ℝ} (hd : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc a b, ‖f' t‖ ≤ C) : ‖f b - f a‖ ≤ C * |b - a| := by
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rwa [Real.norm_eq_abs] at this

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma T_pos : 0 < w.T := by
  have hl : 0 < Real.log Γ := Real.log_pos (by linarith [w.hΓ])
  exact lt_of_lt_of_le (by positivity) w.hT0

/-- Real points of the half window. -/
lemma mem_real {y r : ℝ} (hy : |y| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ((y : ℂ), (r : ℂ)) ∈ Upoly w.T := by
  constructor
  · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    linarith [w.T_pos]

/-- `|ψ_σ| ≤ 6/T̂` on `|σ| < T̂/2`. -/
lemma psi_sigma_le {ξ σ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) (hσ : ‖σ‖ < w.T / 2) :
    ‖pσ w.ψ (ξ, σ)‖ ≤ 6 / w.T := by
  have hT := w.T_pos
  have hsub : closedBall σ (w.T / 2) ⊆ ball 0 w.T :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have := norm_pσ_le w.aψ (by linarith) hsub hξ (M := 3) fun z hz =>
    w.W2ψ _ ⟨hξ, hsub (sphere_subset_closedBall hz)⟩
  rwa [show (3 : ℝ) / (w.T / 2) = 6 / w.T by field_simp; ring] at this

/-- `ψ* = conj ψ` at real points, so `|ψ*| = |ψ|`. -/
lemma psis_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    w.ψs (x, t) = starRingEnd ℂ (w.ψ (x, t)) := by
  rw [w.W1ψ _ hp]; simp [Complex.conj_ofReal]

/-- `|ψ(y, r)| ≤ P (d + |y| + r)`. -/
theorem psi_small {d : ℝ} (hd : 0 ≤ d) (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) {y r : ℝ}
    (hy : |y| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ‖w.ψ (y, r)‖ ≤ 6 / w.T * (d + |y| + r) := by
  have hT := w.T_pos
  have hP : 6 ≤ 6 / w.T := by rw [le_div_iff₀ hT]; nlinarith [w.hT1]
  -- in `σ` along `0 → r` at `ξ = 0`
  have h1 : ‖w.ψ (0, r) - w.ψ (0, 0)‖ ≤ 6 / w.T * |r - 0| := by
    have := norm_sub_le_real (f := fun t : ℝ => w.ψ ((0 : ℝ), t)) (a := 0) (b := r)
      (f' := fun t => pσ w.ψ ((0 : ℝ), t)) (C := 6 / w.T)
      (fun t ht => by
        have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
        exact hasDerivAt_real_σ w.aψ (w.mem_real (by norm_num) ht'.1 (by linarith [ht'.2])))
      (fun t ht => by
        have ht' : t ∈ Icc 0 r := by rwa [uIcc_of_le hr0] at ht
        refine w.psi_sigma_le (w.mem_real (by norm_num) ht'.1 (by linarith [ht'.2])).1 ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; linarith [ht'.2])
    simpa using this
  -- in `ξ` along `0 → y` at `σ = r`
  have h2 : ‖w.ψ (y, r) - w.ψ (0, r)‖ ≤ 6 * |y - 0| := by
    have := norm_sub_le_real (f := fun x : ℝ => w.ψ (x, (r : ℂ))) (a := 0) (b := y)
      (f' := fun x => pξ w.ψ (x, (r : ℂ))) (C := 6)
      (fun x hx => by
        have hx' : |x| ≤ |y| := abs_le_of_mem_uIcc_zero hx
        exact hasDerivAt_real_ξ w.aψ (w.mem_real (hx'.trans_lt hy) hr0 hr))
      (fun x hx => by
        have hx' : |x| ≤ |y| := abs_le_of_mem_uIcc_zero hx
        refine w.dpsi_le ?_ (w.mem_real hy hr0 hr).2
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    simpa using this
  have h0 : ‖w.ψ (0, 0)‖ = d := by
    rw [hψ0, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hd]
  have hsplit : ‖w.ψ (y, r)‖ ≤ ‖w.ψ (y, r) - w.ψ (0, r)‖ + ‖w.ψ (0, r) - w.ψ (0, 0)‖
      + ‖w.ψ (0, 0)‖ := by
    calc ‖w.ψ (y, r)‖
        = ‖(w.ψ (y, r) - w.ψ (0, r)) + (w.ψ (0, r) - w.ψ (0, 0)) + w.ψ (0, 0)‖ := by
          congr 1; ring
      _ ≤ ‖(w.ψ (y, r) - w.ψ (0, r)) + (w.ψ (0, r) - w.ψ (0, 0))‖ + ‖w.ψ (0, 0)‖ :=
          norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  simp only [sub_zero] at h1 h2
  rw [abs_of_nonneg hr0] at h1
  have hy0 := abs_nonneg y
  nlinarith

/-- `|ϖ(y, r)| ≤ 6P|y|(d + |y| + r)`. -/
theorem varpi_small {d : ℝ} (hd : 0 ≤ d) (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) {y r : ℝ}
    (hy : |y| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ‖w.ϖ (y, r)‖ ≤ 6 * (6 / w.T) * |y| * (d + |y| + r) := by
  have hT := w.T_pos
  have hb : ∀ x ∈ uIcc 0 y, ‖pξ w.ϖ ((x : ℂ), (r : ℂ))‖ ≤ 6 * (6 / w.T) * (d + |y| + r) := by
    intro x hx
    have hx' : |x| ≤ |y| := abs_le_of_mem_uIcc_zero hx
    have hxy : |x| < 1 / 2 := hx'.trans_lt hy
    have hp := w.mem_real hxy hr0 hr
    have hξ : ‖(x : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [w.W3ϖ _ hp, norm_div, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num, w.psis_real hp]
    have e1 := w.psi_small hd hψ0 hxy hr0 hr
    have e3 := w.dpsi_le hξ hp.2
    have e4 := w.dpsis_le hξ hp.2
    have := norm_sub_le (starRingEnd ℂ (w.ψ (x, r)) * pξ w.ψ (x, r)) (w.ψ (x, r) * pξ w.ψs (x, r))
    rw [norm_mul, norm_mul, Complex.norm_conj] at this
    have h1 : ‖w.ψ (x, r)‖ * ‖pξ w.ψ (x, r)‖ ≤ (6 / w.T * (d + |y| + r)) * 6 :=
      mul_le_mul (e1.trans (by gcongr)) e3 (norm_nonneg _) (by positivity)
    have h2 : ‖w.ψ (x, r)‖ * ‖pξ w.ψs (x, r)‖ ≤ (6 / w.T * (d + |y| + r)) * 6 :=
      mul_le_mul (e1.trans (by gcongr)) e4 (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have := norm_sub_le_real (f := fun x : ℝ => w.ϖ (x, (r : ℂ))) (a := 0) (b := y)
    (f' := fun x => pξ w.ϖ (x, (r : ℂ)))
    (fun x hx => hasDerivAt_real_ξ w.aϖ
      (w.mem_real ((abs_le_of_mem_uIcc_zero hx).trans_lt hy) hr0 hr)) hb
  have h0 : w.ϖ (((0 : ℝ) : ℂ), (r : ℂ)) = 0 := by
    rw [Complex.ofReal_zero]; exact w.W2ϖ _ (w.mem_real (y := 0) (by norm_num) hr0 hr).2
  simp only [h0, sub_zero] at this
  linarith

lemma exp_fifth_lt : Real.exp (1 / 5) < 5 / 4 := by
  have he := Real.exp_one_lt_d9
  have e5 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hc
  push Not at hc
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hc 5
  rw [e5] at this
  norm_num at this
  linarith

/-- `|ν(z, r) - 1| ≤ 12 r` for real `r ≥ 0`. -/
lemma nu_small {z : ℂ} {r : ℝ} (hz : z ∈ ball (0 : ℂ) 1) (hr0 : 0 ≤ r) (hr : r < w.T) :
    ‖w.ν (z, r) - 1‖ ≤ 12 * r := by
  have hp : (z, (r : ℂ)) ∈ Upoly w.T := ⟨hz, by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr⟩
  have h := w.nu_sub_one_le hp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at h
  set x := 9 * w.η * r
  have hx0 : 0 ≤ x := by have := w.hη0; positivity
  have hx : x ≤ 1 / 5 := by
    have := w.hηT; have := w.hη0
    simp only [x]; nlinarith
  have hxr : x ≤ 9 * r := by
    simp only [x]; nlinarith [w.hη1]
  -- `e^x - 1 ≤ x e^x ≤ (5/4) x`
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have hex := Real.exp_pos x
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h2 : Real.exp x ≤ 5 / 4 := (Real.exp_le_exp.2 hx).trans exp_fifth_lt.le
  have : x * Real.exp x ≤ x * (5 / 4) := mul_le_mul_of_nonneg_left h2 hx0
  linarith

/-- `|ν_ξ(y, r)| ≤ 48 r` at real points of the half window. -/
lemma dnu_small {y r : ℝ} (hy : |y| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    ‖pξ w.ν ((y : ℂ), (r : ℂ))‖ ≤ 48 * r := by
  have hT := w.T_pos
  have hξ : ‖(y : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := norm_pξ_le_sub w.aν (c := 1) (by norm_num : (0 : ℝ) < 1 / 4)
    (closedBall_sub hξ (by norm_num)) (w.mem_real hy hr0 hr).2 (M := 12 * r) fun z hz =>
      w.nu_small (mem_sphere_ball hξ (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1) (by norm_num) hz)
        hr0 (by linarith)
  rw [show 12 * r / (1 / 4) = 48 * r by ring] at h
  exact h

/-- **The small-forcing bound** (`lem:lin`): with `P = 6/T̂` and `D = d + |y| + r`,
`|𝒩(y, r)| ≤ 3000 r + P³ D³ + 6 P² |y| D²`. -/
theorem forcing_small {d : ℝ} (hd : 0 ≤ d) (hψ0 : w.ψ (0, 0) = -((d : ℂ) * Complex.I)) {y r : ℝ}
    (hy : |y| < 1 / 2) (hr0 : 0 ≤ r) (hr : r < w.T / 2) :
    |w.forcing (y, r)| ≤ 3000 * r + (6 / w.T) ^ 3 * (d + |y| + r) ^ 3
      + 6 * (6 / w.T) ^ 2 * |y| * (d + |y| + r) ^ 2 := by
  have hT := w.T_pos
  set p : ℂ × ℂ := ((y : ℂ), (r : ℂ))
  have hp : p ∈ Upoly w.T := w.mem_real hy hr0 hr
  have hξ : ‖(y : ℂ)‖ < 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  set P := 6 / w.T
  set D := d + |y| + r
  have hP : 0 ≤ P := by positivity
  have hD : 0 ≤ D := by positivity
  obtain ⟨n1, n2⟩ := w.nu_bounds hp
  have hν0 : w.ν p ≠ 0 := by intro h; rw [h, norm_zero] at n1; norm_num at n1
  have hinv : ‖(w.ν p)⁻¹‖ ≤ 4 / 3 := by
    rw [norm_inv]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ ‖(w.ν p)⁻¹‖ := norm_nonneg _
  have hn1 : ‖w.ν p - 1‖ ≤ 12 * r := w.nu_small hp.1 hr0 (by linarith)
  have e1 := w.ddpsi_le hξ hp.2
  have e2 := w.dnu_small hy hr0 hr
  have e3 := w.dpsi_le hξ hp.2
  have e4 := w.psi_small hd hψ0 hy hr0 hr
  have e6 := w.varpi_small hd hψ0 hy hr0 hr
  have hη := w.hη0
  have hη1 := w.hη1
  -- `|ν⁻² - 1| ≤ 48 r`
  have t0 : ‖(w.ν p)⁻¹ ^ 2 - 1‖ ≤ 48 * r := by
    have e : (w.ν p)⁻¹ ^ 2 - 1 = (1 - w.ν p) * (1 + w.ν p) * (w.ν p)⁻¹ ^ 2 := by
      field_simp; ring
    rw [e, norm_mul, norm_mul, norm_pow]
    have a1 : ‖1 - w.ν p‖ ≤ 12 * r := by rw [norm_sub_rev]; exact hn1
    have a2 : ‖1 + w.ν p‖ ≤ 9 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have a3 : ‖(w.ν p)⁻¹‖ ^ 2 ≤ (4 / 3) ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
    have := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    have := mul_le_mul this a3 (by positivity) (by positivity)
    nlinarith
  have t1 : ‖((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p‖ ≤ 48 * r * 48 := by
    rw [norm_mul]; exact mul_le_mul t0 e1 (norm_nonneg _) (by positivity)
  have t2 : ‖(w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p‖ ≤ (4 / 3) ^ 3 * (48 * r) * 6 := by
    rw [norm_mul, norm_mul, norm_pow]
    have : ‖(w.ν p)⁻¹‖ ^ 3 ≤ (4 / 3) ^ 3 := pow_le_pow_left₀ hinv0 hinv 3
    have := mul_le_mul this e2 (norm_nonneg _) (by norm_num)
    exact mul_le_mul this e3 (norm_nonneg _) (by positivity)
  have t3 : ‖(w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p‖
      ≤ ((P * D) ^ 2 + 6 * P * |y| * D) * (P * D) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    have hs : ‖w.ψ p * w.ψs p + Complex.I * w.ϖ p‖ ≤ (P * D) ^ 2 + 6 * P * |y| * D := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, w.psis_real hp, Complex.norm_conj]
      have : ‖w.ψ p‖ * ‖w.ψ p‖ ≤ (P * D) * (P * D) :=
        mul_le_mul e4 e4 (norm_nonneg _) (by positivity)
      nlinarith
    have hs0 : 0 ≤ (P * D) ^ 2 + 6 * P * |y| * D := by positivity
    calc w.η * ‖w.ψ p * w.ψs p + Complex.I * w.ϖ p‖ * ‖w.ψ p‖
        ≤ 1 * ((P * D) ^ 2 + 6 * P * |y| * D) * (P * D) := by
          apply mul_le_mul _ e4 (norm_nonneg _) (by positivity)
          exact mul_le_mul hη1 hs (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have hs := norm_sub_le (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p)
    ((w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p)
  have ha := norm_add_le (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p
    - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p) ((w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p)
  have hi := Complex.abs_im_le_norm (((w.ν p)⁻¹ ^ 2 - 1) * pξ (pξ w.ψ) p
    - (w.ν p)⁻¹ ^ 3 * pξ w.ν p * pξ w.ψ p
    + (w.η : ℂ) * (w.ψ p * w.ψs p + Complex.I * w.ϖ p) * w.ψ p)
  unfold forcing
  have hr' : (48 * r * 48 : ℝ) + (4 / 3) ^ 3 * (48 * r) * 6 ≤ 3000 * r := by nlinarith
  have hexp : ((P * D) ^ 2 + 6 * P * |y| * D) * (P * D) = P ^ 3 * D ^ 3 + 6 * P ^ 2 * |y| * D ^ 2 := by
    ring
  linarith

end NormWindow

end Untwisting
