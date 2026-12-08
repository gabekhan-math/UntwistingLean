import UntwistingLean.HeatPolyWindow
import UntwistingLean.NoCluster

/-!
# `thm:finite` in a window

From `lem:heatpoly` (`heatpoly2`, `heatpoly3`) and the uniform cluster theorem
`no_twisted_cluster`: at the cluster scale `λ = √(2T_c)`, the window's `ψ` is `δ`-close to
`(a_k/k!) H_k` on `D̄(p, Lλ) × [-T_c, T_c]` as soon as the high-order terms (`≲ X^{k+1}/T²`,
`X = |z - p| + λ`) and the lower coefficients (`|a_m| λ^{m-k}`, `m < k`) are small compared with
`δ|a_k|/k!`. The exponent hierarchy makes both hold for `λ = Γ^{-P_k - 1}`.
-/

open Metric Set Filter Topology Nat

namespace Untwisting

/-- The arithmetic behind the closeness bound, `k = 2`. -/
lemma close_arith2 {s u X T a0 a1 Aa δ : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ X ^ 2 / 2) (hu : 0 ≤ u)
    (huX : u ≤ X) (hX0 : 0 < X) (hX1 : X ≤ 1) (hT0 : 0 < T) (hT1 : T ≤ 1) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (hhigh : X ≤ δ * Aa * T ^ 2 / 220) (hlow : 10 * a0 + a1 * X ≤ δ * Aa * X ^ 2 / 2) :
    6 * (s / T) ^ 2 + 6 * (2 * u) ^ 3 + s * (6 / T * (2 * u)) + a0 + a1 * u + s * (18 * a0)
      ≤ δ * Aa * X ^ 2 := by
  have hT2 : 0 < T ^ 2 := by positivity
  have hTT : T ^ 2 ≤ T := by nlinarith
  -- high-order terms: at most 56 X³/T²
  have e1 : 6 * (s / T) ^ 2 ≤ 2 * X ^ 3 / T ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hT2]
    have : s ^ 2 ≤ (X ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hs hs2 2
    nlinarith [pow_le_one₀ hX0.le hX1 (n := 1)]
  have e2 : 6 * (2 * u) ^ 3 ≤ 48 * X ^ 3 / T ^ 2 := by
    rw [le_div_iff₀ hT2]
    have : u ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hu huX 3
    have hX3 : 0 ≤ X ^ 3 := by positivity
    nlinarith
  have e3 : s * (6 / T * (2 * u)) ≤ 6 * X ^ 3 / T ^ 2 := by
    rw [le_div_iff₀ hT2]
    have h : s * (6 / T * (2 * u)) * T = 12 * s * u := by field_simp; ring
    have hsu : s * u ≤ X ^ 2 / 2 * X := mul_le_mul hs2 huX hu (by positivity)
    have hX3 : 0 ≤ X ^ 3 := by positivity
    calc s * (6 / T * (2 * u)) * T ^ 2 = (s * (6 / T * (2 * u)) * T) * T := by ring
      _ = 12 * s * u * T := by rw [h]
      _ ≤ 12 * (X ^ 2 / 2 * X) * 1 := by
          have : 0 ≤ 12 * s * u := by positivity
          nlinarith
      _ ≤ 6 * X ^ 3 := by ring_nf; nlinarith
  have hhi : 56 * X ^ 3 / T ^ 2 ≤ δ * Aa * X ^ 2 / 2 := by
    rw [div_le_div_iff₀ hT2 (by norm_num)]
    have hX2 : 0 ≤ X ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hhigh hX2
    nlinarith
  -- lower-order terms
  have e4 : a1 * u ≤ a1 * X := mul_le_mul_of_nonneg_left huX ha1
  have e5 : s * (18 * a0) ≤ 9 * a0 := by
    have : X ^ 2 ≤ 1 := pow_le_one₀ hX0.le hX1
    nlinarith
  have : 2 * X ^ 3 / T ^ 2 + 48 * X ^ 3 / T ^ 2 + 6 * X ^ 3 / T ^ 2 = 56 * X ^ 3 / T ^ 2 := by ring
  linarith

/-- The arithmetic behind the closeness bound, `k = 3`. -/
lemma close_arith3 {s u X T a0 a1 a2 Aa δ : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ X ^ 2 / 2) (hu : 0 ≤ u)
    (huX : u ≤ X) (hX0 : 0 < X) (hX1 : X ≤ 1) (hT0 : 0 < T) (hT1 : T ≤ 1) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hhigh : X ≤ δ * Aa * T ^ 2 / 220)
    (hlow : 46 * a0 + 10 * a1 * X + a2 * X ^ 2 ≤ δ * Aa * X ^ 3 / 2) :
    6 * (s / T) ^ 2 + 6 * (2 * u) ^ 4 + s * (6 / T * (2 * u) ^ 2) + a0 + a1 * u + a2 * (u ^ 2 / 2)
      + s * a2 + s * (18 * a0) + s * ((72 * a0 + 18 * a1) * u) ≤ δ * Aa * X ^ 3 := by
  have hT2 : 0 < T ^ 2 := by positivity
  have hTT : T ^ 2 ≤ T := by nlinarith
  have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0.le hX1
  have e1 : 6 * (s / T) ^ 2 ≤ 2 * X ^ 4 / T ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hT2]
    have : s ^ 2 ≤ (X ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hs hs2 2
    nlinarith
  have e2 : 6 * (2 * u) ^ 4 ≤ 96 * X ^ 4 / T ^ 2 := by
    rw [le_div_iff₀ hT2]
    have : u ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ hu huX 4
    have hX4 : 0 ≤ X ^ 4 := by positivity
    nlinarith
  have e3 : s * (6 / T * (2 * u) ^ 2) ≤ 12 * X ^ 4 / T ^ 2 := by
    rw [le_div_iff₀ hT2]
    have h : s * (6 / T * (2 * u) ^ 2) * T = 24 * s * u ^ 2 := by field_simp; ring
    have hu2 : u ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hu huX 2
    have hsu : s * u ^ 2 ≤ X ^ 2 / 2 * X ^ 2 := mul_le_mul hs2 hu2 (by positivity) (by positivity)
    have : 0 ≤ 24 * s * u ^ 2 := by positivity
    calc s * (6 / T * (2 * u) ^ 2) * T ^ 2 = (s * (6 / T * (2 * u) ^ 2) * T) * T := by ring
      _ = 24 * s * u ^ 2 * T := by rw [h]
      _ ≤ 24 * s * u ^ 2 * 1 := by nlinarith
      _ ≤ 12 * X ^ 4 := by nlinarith
  have hhi : 110 * X ^ 4 / T ^ 2 ≤ δ * Aa * X ^ 3 / 2 := by
    rw [div_le_div_iff₀ hT2 (by norm_num)]
    have hX3 : 0 ≤ X ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hhigh hX3
    nlinarith
  have e4 : a1 * u ≤ a1 * X := mul_le_mul_of_nonneg_left huX ha1
  have hu2 : u ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hu huX 2
  have e5 : a2 * (u ^ 2 / 2) + s * a2 ≤ a2 * X ^ 2 := by nlinarith
  have e6 : s * (18 * a0) ≤ 9 * a0 := by nlinarith
  have e7 : s * ((72 * a0 + 18 * a1) * u) ≤ 36 * a0 + 9 * a1 * X := by
    have hsu : s * u ≤ X ^ 2 / 2 * X := mul_le_mul hs2 huX hu (by positivity)
    have hX3 : X ^ 2 / 2 * X ≤ X / 2 := by nlinarith
    have : s * u ≤ 1 / 2 := by nlinarith
    have : s * u ≤ X / 2 := by linarith
    nlinarith
  have : 2 * X ^ 4 / T ^ 2 + 96 * X ^ 4 / T ^ 2 + 12 * X ^ 4 / T ^ 2 = 110 * X ^ 4 / T ^ 2 := by ring
  linarith

/-- The radial retraction of `ℂ` onto `D̄(0, r)`. -/
noncomputable def retr (r : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ r then z else ((r / ‖z‖ : ℝ) : ℂ) * z

lemma continuous_retr {r : ℝ} (hr : 0 < r) : Continuous (retr r) := by
  unfold retr
  refine continuous_if_le continuous_norm continuous_const continuous_id.continuousOn ?_ ?_
  · refine ContinuousOn.mul ?_ continuous_id.continuousOn
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.div continuous_norm.continuousOn fun z hz => ?_
    have h : r ≤ ‖z‖ := hz
    exact (lt_of_lt_of_le hr h).ne'
  · intro z hz
    have hz0 : ‖z‖ ≠ 0 := by rw [hz]; exact hr.ne'
    rw [hz, div_self hr.ne', Complex.ofReal_one, one_mul]

lemma norm_retr_le {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖retr r z‖ ≤ r := by
  unfold retr
  split_ifs with h
  · exact h
  · push_neg at h
    have hz : 0 < ‖z‖ := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hz.ne']

lemma retr_eq {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) : retr r z = z := by simp [retr, hz]

/-- Clamping a time to `[-T, T]`. -/
noncomputable def clampTime (T σ : ℝ) : ℝ := max (-T) (min T σ)

lemma clampTime_eq {T σ : ℝ} (hσ : σ ∈ Icc (-T) T) : clampTime T σ = σ := by
  simp only [clampTime]; rw [min_eq_right hσ.2, max_eq_right hσ.1]

lemma abs_clampTime_le {T σ : ℝ} (hT : 0 ≤ T) : |clampTime T σ| ≤ T := by
  simp only [clampTime, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- The family `Ψ(σ, z) = ψ(z, σ)` of `thm:finite`, extended continuously to all of `ℝ × ℂ`. -/
noncomputable def fam (Tc : ℝ) (σ : ℝ) (z : ℂ) : ℂ := w.ψ (retr (1 / 2) z, ((clampTime Tc σ : ℝ) : ℂ))

lemma fam_cont {Tc : ℝ} (hTc : 0 ≤ Tc) (hTcT : Tc < w.T) : Continuous (Function.uncurry (w.fam Tc)) := by
  have hm : ∀ q : ℝ × ℂ, (retr (1 / 2) q.2, ((clampTime Tc q.1 : ℝ) : ℂ)) ∈ Upoly w.T := fun q => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, _root_.dist_zero_right]
      linarith [norm_retr_le (by norm_num : (0 : ℝ) < 1 / 2) q.2]
    · rw [mem_ball, _root_.dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_clampTime_le (σ := q.1) hTc]
  have hc : Continuous fun q : ℝ × ℂ => (retr (1 / 2) q.2, ((clampTime Tc q.1 : ℝ) : ℂ)) := by
    refine ((continuous_retr (by norm_num)).comp continuous_snd).prodMk ?_
    refine Complex.continuous_ofReal.comp ?_
    unfold clampTime
    exact continuous_const.max (continuous_const.min continuous_fst)
  exact w.aψ.continuousOn.comp_continuous hc hm

lemma fam_eq {Tc σ : ℝ} (hσ : σ ∈ Icc (-Tc) Tc) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    w.fam Tc σ z = w.ψ (z, σ) := by
  simp only [fam, retr_eq hz, clampTime_eq hσ]

lemma fam_nhds {Tc σ : ℝ} (hσ : σ ∈ Icc (-Tc) Tc) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    w.fam Tc σ =ᶠ[𝓝 z] fun ζ => w.ψ (ζ, σ) := by
  have : IsOpen {ζ : ℂ | ‖ζ‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  exact Filter.mem_of_superset (this.mem_nhds hz) fun ζ hζ => w.fam_eq hσ (le_of_lt hζ)

lemma mem_U_real {Tc σ : ℝ} (hTcT : Tc < w.T) (hσ : σ ∈ Icc (-Tc) Tc) {z : ℂ} (hz : ‖z‖ < 1) :
    (z, (σ : ℂ)) ∈ Upoly w.T := by
  refine ⟨by rwa [mem_ball, _root_.dist_zero_right], ?_⟩
  rw [mem_ball, _root_.dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_le.2 ⟨hσ.1, hσ.2⟩).trans_lt hTcT

omit w in
lemma im_div_eq (a b : ℂ) : (a / b).im = (star b * a).im / Complex.normSq b := by
  rw [Complex.div_im]
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The conclusion of `no_twisted_cluster`, as a property of `(k, δ, L)`. -/
def ClusterProp (k : ℕ) (δ L : ℝ) : Prop :=
  ∀ (Ψ : ℝ → ℂ → ℂ) (T p : ℝ) (A : ℂ), 0 < T → A ≠ 0 →
    Continuous (Function.uncurry Ψ) →
    (∀ σ ∈ Icc (-T) T, AnalyticOnNhd ℂ (Ψ σ) (closedBall (p : ℂ) (L * √(2 * T)))) →
    (∀ σ ∈ Icc (-T) T, ∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) (L * √(2 * T)) → Ψ σ x ≠ 0) →
    (∀ x : ℝ, (x : ℂ) ∈ closedBall (p : ℂ) (L * √(2 * T)) →
      0 < (deriv (Ψ (-T)) x / Ψ (-T) x).im) →
    (∀ σ ∈ Icc (-T) T, ∀ z ∈ closedBall (p : ℂ) (L * √(2 * T)),
      ‖Ψ σ z - A * heatPoly k (z - p) σ‖ ≤ δ * ‖A‖ * (‖z - p‖ + √(2 * T)) ^ k) →
    False

/-- A cluster in a window that is `δ`-close to `A H_k` at the scale `λ` contradicts (W4). -/
theorem no_cluster_gen {k : ℕ} {δ L : ℝ} (H : ClusterProp k δ L) (hL : 0 < L) {p lam : ℝ}
    (hp : |p| ≤ 1 / 8) (hlam : 0 < lam) (h14 : (L + 1) * lam ≤ 1 / 4) (hT : lam ^ 2 < w.T)
    {A : ℂ} (hA : A ≠ 0)
    (hclose : ∀ σ : ℝ, σ ∈ Icc (-(lam ^ 2 / 2)) (lam ^ 2 / 2) → ∀ z ∈ closedBall (p : ℂ) (L * lam),
      ‖w.ψ (z, (σ : ℂ)) - A * heatPoly k (z - p) σ‖ ≤ δ * ‖A‖ * (‖z - p‖ + lam) ^ k) : False := by
  set Tc := lam ^ 2 / 2 with hTc
  have hTc0 : 0 < Tc := by positivity
  have hTcT : Tc < w.T := by have := sq_nonneg lam; linarith
  have hsq : √(2 * Tc) = lam := by rw [show 2 * Tc = lam ^ 2 by ring]; exact Real.sqrt_sq hlam.le
  have hzb : ∀ z ∈ closedBall (p : ℂ) (L * √(2 * Tc)), ‖z - p‖ ≤ L * lam ∧ ‖z‖ < 1 / 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, hsq] at hz
    refine ⟨hz, ?_⟩
    have hpn : ‖(p : ℂ)‖ ≤ 1 / 8 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ = ‖(z - p) + p‖ := by ring_nf
      _ ≤ ‖z - p‖ + ‖(p : ℂ)‖ := norm_add_le _ _
      _ < 1 / 2 := by nlinarith
  refine H (w.fam Tc) Tc p A hTc0 hA (w.fam_cont hTc0.le hTcT) ?_ ?_ ?_ ?_
  · intro σ hσ z hz
    have hz2 := (hzb z hz).2
    have hm := w.mem_U_real hTcT hσ (by linarith : ‖z‖ < 1)
    have ha : AnalyticAt ℂ (fun ζ => w.ψ (ζ, (σ : ℂ))) z :=
      (w.aψ _ hm).comp (f := fun ζ : ℂ => (ζ, (σ : ℂ))) (analyticAt_id.prod analyticAt_const)
    exact ha.congr (w.fam_nhds hσ hz2).symm
  · intro σ hσ x hx
    have hx2 := (hzb x hx).2
    rw [w.fam_eq hσ hx2.le]
    exact (w.W4 x σ (w.mem_U_real hTcT hσ (by linarith))).1
  · intro x hx
    have hx2 := (hzb x hx).2
    have hσ : -Tc ∈ Icc (-Tc) Tc := ⟨le_rfl, by linarith⟩
    have hm := w.mem_U_real hTcT hσ (by linarith : ‖(x : ℂ)‖ < 1)
    have hd := (hasDerivAt_slice_ξ' w.aψ hm).congr_of_eventuallyEq (w.fam_nhds hσ hx2)
    rw [hd.deriv, w.fam_eq hσ hx2.le, im_div_eq]
    obtain ⟨h1, h2⟩ := w.W4 x (-Tc) (by push_cast; exact hm)
    push_cast at h1 h2
    exact div_pos h2 (Complex.normSq_pos.2 h1)
  · intro σ hσ z hz
    have hz2 := (hzb z hz).2
    rw [w.fam_eq hσ hz2.le, hsq]
    exact hclose σ hσ z (by rw [mem_closedBall, dist_eq_norm]; exact (hzb z hz).1)

lemma close_setup {p lam L : ℝ} (hp : |p| ≤ 1 / 8) (hlam : 0 < lam) (h14 : (L + 1) * lam ≤ 1 / 4)
    (hT : lam ^ 2 < w.T) (hL : 0 < L) {σ : ℝ} (hσ : σ ∈ Icc (-(lam ^ 2 / 2)) (lam ^ 2 / 2))
    {z : ℂ} (hz : z ∈ closedBall (p : ℂ) (L * lam)) :
    ‖(p : ℂ)‖ ≤ 1 / 8 ∧ ‖z - p‖ ≤ 1 / 4 ∧ ‖(σ : ℂ)‖ ≤ w.T / 2 ∧ ‖(σ : ℂ)‖ ≤ (‖z - p‖ + lam) ^ 2 / 2
      ∧ ‖z - p‖ + lam ≤ (L + 1) * lam := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hs : ‖(σ : ℂ)‖ ≤ lam ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ⟨hσ.1, hσ.2⟩
  have hu := norm_nonneg (z - p)
  refine ⟨by rwa [Complex.norm_real, Real.norm_eq_abs], by nlinarith, by linarith, ?_, by linarith⟩
  have : lam ^ 2 ≤ (‖z - p‖ + lam) ^ 2 := pow_le_pow_left₀ hlam.le (by linarith) 2
  linarith

omit w in
/-- `thm:finite`, the case `k = 2`, in a window. -/
theorem no_cluster2 : ∃ δ > 0, ∃ L > 0, ∀ {Γ : ℝ} (w : NormWindow Γ) (p lam : ℝ), |p| ≤ 1 / 8 →
    0 < lam → (L + 1) * lam ≤ 1 / 4 → lam ^ 2 < w.T → w.ac p 2 ≠ 0 →
    (L + 1) * lam ≤ δ * (‖w.ac p 2‖ / 2) * w.T ^ 2 / 220 →
    10 * ‖w.ac p 0‖ ≤ δ * (‖w.ac p 2‖ / 2) * lam ^ 2 / 4 →
    ‖w.ac p 1‖ ≤ δ * (‖w.ac p 2‖ / 2) * lam / 4 → False := by
  obtain ⟨δ, hδ, L, hL, H⟩ := no_twisted_cluster 2 le_rfl
  refine ⟨δ, hδ, L, hL, fun w p lam hp hlam h14 hT hA hhigh hl0 hl1 => ?_⟩
  refine w.no_cluster_gen H hL hp hlam h14 hT (A := w.ac p 2 / 2) (div_ne_zero hA two_ne_zero) ?_
  intro σ hσ z hz
  obtain ⟨hpn, hz4, hσn, hs2, hX⟩ := w.close_setup hp hlam h14 hT hL hσ hz
  have hb := w.heatpoly2 hpn hz4 hσn
  rw [add_sub_cancel] at hb
  refine hb.trans ?_
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hu := norm_nonneg (z - p)
  have hX0 : 0 < ‖z - p‖ + lam := by linarith
  have hDA : 0 ≤ δ * (‖w.ac p 2‖ / 2) := by positivity
  apply close_arith2 (norm_nonneg _) hs2 hu (by linarith) hX0 (by linarith) w.T_pos w.hT1
    (norm_nonneg _) (norm_nonneg _) (by linarith)
  have t1 : δ * (‖w.ac p 2‖ / 2) * lam ^ 2 / 4 ≤ δ * (‖w.ac p 2‖ / 2) * (‖z - p‖ + lam) ^ 2 / 4 := by
    have : lam ^ 2 ≤ (‖z - p‖ + lam) ^ 2 := pow_le_pow_left₀ hlam.le (by linarith) 2
    gcongr
  have t2 : ‖w.ac p 1‖ * (‖z - p‖ + lam) ≤ δ * (‖w.ac p 2‖ / 2) * lam / 4 * (‖z - p‖ + lam) :=
    mul_le_mul_of_nonneg_right hl1 hX0.le
  have t3 : δ * (‖w.ac p 2‖ / 2) * lam / 4 * (‖z - p‖ + lam)
      ≤ δ * (‖w.ac p 2‖ / 2) * (‖z - p‖ + lam) ^ 2 / 4 := by
    have : lam * (‖z - p‖ + lam) ≤ (‖z - p‖ + lam) ^ 2 := by nlinarith
    calc δ * (‖w.ac p 2‖ / 2) * lam / 4 * (‖z - p‖ + lam)
        = δ * (‖w.ac p 2‖ / 2) * (lam * (‖z - p‖ + lam)) / 4 := by ring
      _ ≤ _ := by gcongr
  linarith

omit w in
/-- `thm:finite`, the case `k = 3`, in a window. -/
theorem no_cluster3 : ∃ δ > 0, ∃ L > 0, ∀ {Γ : ℝ} (w : NormWindow Γ) (p lam : ℝ), |p| ≤ 1 / 8 →
    0 < lam → (L + 1) * lam ≤ 1 / 4 → lam ^ 2 < w.T → w.ac p 3 ≠ 0 →
    (L + 1) * lam ≤ δ * (‖w.ac p 3‖ / 6) * w.T ^ 2 / 220 →
    46 * ‖w.ac p 0‖ ≤ δ * (‖w.ac p 3‖ / 6) * lam ^ 3 / 6 →
    10 * ‖w.ac p 1‖ ≤ δ * (‖w.ac p 3‖ / 6) * lam ^ 2 / 6 →
    ‖w.ac p 2‖ ≤ δ * (‖w.ac p 3‖ / 6) * lam / 6 → False := by
  obtain ⟨δ, hδ, L, hL, H⟩ := no_twisted_cluster 3 (by norm_num)
  refine ⟨δ, hδ, L, hL, fun w p lam hp hlam h14 hT hA hhigh hl0 hl1 hl2 => ?_⟩
  refine w.no_cluster_gen H hL hp hlam h14 hT (A := w.ac p 3 / 6)
    (div_ne_zero hA (by norm_num)) ?_
  intro σ hσ z hz
  obtain ⟨hpn, hz4, hσn, hs2, hX⟩ := w.close_setup hp hlam h14 hT hL hσ hz
  have hb := w.heatpoly3 hpn hz4 hσn
  rw [add_sub_cancel] at hb
  refine hb.trans ?_
  rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num]
  have hu := norm_nonneg (z - p)
  set X := ‖z - p‖ + lam with hXdef
  have hX0 : 0 < X := by linarith
  have hlX : lam ≤ X := by linarith
  have hDA : 0 ≤ δ * (‖w.ac p 3‖ / 6) := by positivity
  apply close_arith3 (norm_nonneg _) hs2 hu (by linarith) hX0 (by linarith) w.T_pos w.hT1
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by linarith)
  have p1 : lam ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hlam.le hlX 3
  have p2 : lam ^ 2 * X ≤ X ^ 3 := by
    have : lam ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hlam.le hlX 2
    nlinarith
  have p3 : lam * X ^ 2 ≤ X ^ 3 := by nlinarith
  have t1 : 46 * ‖w.ac p 0‖ ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by
    calc 46 * ‖w.ac p 0‖ ≤ δ * (‖w.ac p 3‖ / 6) * lam ^ 3 / 6 := hl0
      _ ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by gcongr
  have t2 : 10 * ‖w.ac p 1‖ * X ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by
    calc 10 * ‖w.ac p 1‖ * X ≤ δ * (‖w.ac p 3‖ / 6) * lam ^ 2 / 6 * X := mul_le_mul_of_nonneg_right hl1 hX0.le
      _ = δ * (‖w.ac p 3‖ / 6) * (lam ^ 2 * X) / 6 := by ring
      _ ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by gcongr
  have t3 : ‖w.ac p 2‖ * X ^ 2 ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by
    calc ‖w.ac p 2‖ * X ^ 2 ≤ δ * (‖w.ac p 3‖ / 6) * lam / 6 * X ^ 2 := mul_le_mul_of_nonneg_right hl2 (by positivity)
      _ = δ * (‖w.ac p 3‖ / 6) * (lam * X ^ 2) / 6 := by ring
      _ ≤ δ * (‖w.ac p 3‖ / 6) * X ^ 3 / 6 := by gcongr
  linarith

end NormWindow

section Arith

lemma rpow_split {G x : ℝ} (hG : 0 < G) (n : ℕ) : G ^ (-(x + n)) = G ^ (-x) / G ^ n := by
  rw [neg_add, Real.rpow_add hG, Real.rpow_neg hG.le (n : ℝ), Real.rpow_natCast, div_eq_mul_inv]

lemma rpow_anti {G : ℝ} (hG : 1 ≤ G) {a b : ℝ} (h : b ≤ a) : G ^ (-a) ≤ G ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hG (by linarith)

lemma rpow_sq_neg {G x : ℝ} (hG : 0 < G) (n : ℕ) : G ^ (-(n * x)) = (G ^ (-x)) ^ n := by
  rw [show -(n * x) = (-x) * n by ring, Real.rpow_mul hG.le, Real.rpow_natCast]

/-- `(log Γ)² ≤ 4Γ`. -/
lemma log_sq_le {G : ℝ} (hG : 1 ≤ G) : Real.log G ^ 2 ≤ 4 * G := by
  have h0 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hs : 0 < √G := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith)] at h1
  have h2 : Real.log G ≤ 2 * √G := by linarith
  calc Real.log G ^ 2 ≤ (2 * √G) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ = 4 * G := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- The time radius of a window satisfies `T² ≥ 1/(360000 Γ)`. -/
lemma T_sq_ge {G T : ℝ} (hG : 2 ≤ G) (hT : 1 / (300 * Real.log G) ≤ T) :
    1 / (360000 * G) ≤ T ^ 2 := by
  have hl : 0 < Real.log G := Real.log_pos (by linarith)
  have h1 : 1 / (300 * Real.log G) ^ 2 ≤ T ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hT 2
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := log_sq_le (by linarith : (1 : ℝ) ≤ G)
  nlinarith

lemma T_gt_sq {G T : ℝ} (hG : 301 ≤ G) (hT : 1 / (300 * Real.log G) ≤ T) : 1 / G ^ 2 < T := by
  have hl : 0 < Real.log G := Real.log_pos (by linarith)
  have hlG : Real.log G ≤ G := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < G); linarith
  refine lt_of_lt_of_le ?_ hT
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Arith

lemma c_one {L e G : ℝ} (hG1 : 1 ≤ G) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hL0 : 0 ≤ L + 1)
    (hL : 4 * (L + 1) ≤ G) : (L + 1) * (e / G ^ 3) ≤ 1 / 4 := by
  have hG3 : 0 < G ^ 3 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hG3]
  have : G ≤ G ^ 3 := le_self_pow₀ hG1 (by norm_num)
  nlinarith

lemma c_two {e G T : ℝ} (hG1 : 1 ≤ G) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hT : 1 / G ^ 2 < T) :
    (e / G ^ 3) ^ 2 < T := by
  refine lt_of_le_of_lt ?_ hT
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1
  have : G ^ 2 ≤ (G ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) (le_self_pow₀ hG1 (by norm_num)) 2
  nlinarith

lemma c_four {L e G δ c T : ℝ} (hG1 : 1 ≤ G) (he0 : 0 < e) (hc0 : 0 < c) (hδ : 0 < δ)
    (hL : 79200000 * c * (L + 1) ≤ δ * G) (hT : 1 / (360000 * G) ≤ T ^ 2) {A : ℝ} (hA : e ≤ A) :
    (L + 1) * (e / G ^ 3) ≤ δ * (A / c) * T ^ 2 / 220 := by
  have hG0 : 0 < G := by linarith
  have h1 : δ * (e / c) * (1 / (360000 * G)) / 220 ≤ δ * (A / c) * T ^ 2 / 220 := by
    have hA0 : 0 ≤ δ * (A / c) := by have := lt_of_lt_of_le he0 hA; positivity
    have h' : δ * (e / c) ≤ δ * (A / c) := by gcongr
    have := mul_le_mul h' hT (by positivity) hA0
    linarith
  refine le_trans ?_ h1
  have e1 : δ * (e / c) * (1 / (360000 * G)) / 220 = δ * e / (79200000 * c * G) := by
    field_simp; ring
  rw [e1, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 79200000 * c * (L + 1) * (e * G) ≤ δ * G * (e * G) :=
    mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : δ * G * (e * G) ≤ δ * e * G ^ 3 := by
    have : G * G ≤ G ^ 3 := by nlinarith
    have : 0 ≤ δ * e := by positivity
    nlinarith
  nlinarith

lemma c_low {x e G δ a b K A : ℝ} (n : ℕ) (hG : 0 < G) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (hK : 0 ≤ K) (hx : x < e ^ (n + 1) / G ^ (3 * n + 1)) (hc : a * b * K ≤ δ * G) (hA : e ≤ A)
    (hδ : 0 < δ) :
    K * x ≤ δ * (A / a) * (e / G ^ 3) ^ n / b := by
  have h1 : δ * (e / a) * (e / G ^ 3) ^ n / b ≤ δ * (A / a) * (e / G ^ 3) ^ n / b := by gcongr
  refine le_trans ?_ h1
  have e1 : δ * (e / a) * (e / G ^ 3) ^ n / b = δ * e ^ (n + 1) / (a * b * G ^ (3 * n)) := by
    rw [div_pow, ← pow_mul, pow_succ]; field_simp
  rw [e1]
  have hGn : 0 < G ^ (3 * n) := by positivity
  have hx' : K * x ≤ K * (e ^ (n + 1) / G ^ (3 * n + 1)) := mul_le_mul_of_nonneg_left hx.le hK
  refine hx'.trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ G (3 * n)]
  have hen : 0 < e ^ (n + 1) := by positivity
  have := mul_le_mul_of_nonneg_right hc (le_of_lt (mul_pos hen hGn))
  nlinarith

lemma rpow_bound {G P x : ℝ} (n : ℕ) (hG1 : 1 ≤ G) (hx : (n + 1) * P + (3 * n + 1) ≤ x) :
    G ^ (-x) ≤ (G ^ (-P)) ^ (n + 1) / G ^ (3 * n + 1) := by
  have hG0 : 0 < G := by linarith
  calc G ^ (-x) ≤ G ^ (-(((n + 1 : ℕ) : ℝ) * P + ((3 * n + 1 : ℕ) : ℝ))) :=
        rpow_anti hG1 (by push_cast; linarith)
    _ = _ := by rw [rpow_split hG0, rpow_sq_neg hG0]

/-- **thm:finite** in a window: with the hierarchy `P₂ ≥ 2P₃ + 10`, `P₁ ≥ 2P₂ + 10`,
`N₀' ≥ 4P₂ + 10` (`P₃ ≥ 0`) and `Γ ≥ Γ₀`, every real `p`, `|p| ≤ 1/8`, with
`κ(p, 0) < Γ^{-N₀'}` has `|a₁| ≥ Γ^{-P₁}`, or is flat: `|a_j| < Γ^{-P_j}` for `j = 1, 2, 3`. -/
theorem finite_window {P1 P2 P3 N0 : ℝ} (hP3 : 0 ≤ P3) (h23 : 2 * P3 + 10 ≤ P2)
    (h12 : 2 * P2 + 10 ≤ P1) (hN : 4 * P2 + 10 ≤ N0) :
    ∃ Γ0 : ℝ, ∀ {Γ : ℝ} (w : NormWindow Γ), Γ0 ≤ Γ → ∀ p : ℝ, |p| ≤ 1 / 8 →
      ‖w.ψ ((p : ℂ), 0)‖ < Γ ^ (-N0) →
      Γ ^ (-P1) ≤ ‖w.ac p 1‖ ∨
        (‖w.ac p 1‖ < Γ ^ (-P1) ∧ ‖w.ac p 2‖ < Γ ^ (-P2) ∧ ‖w.ac p 3‖ < Γ ^ (-P3)) := by
  obtain ⟨δ2, hδ2, L2, hL2, H2⟩ := NormWindow.no_cluster2
  obtain ⟨δ3, hδ3, L3, hL3, H3⟩ := NormWindow.no_cluster3
  refine ⟨max 301 (max (4 * (L2 + 1)) (max (4 * (L3 + 1)) (max (158400000 * (L2 + 1) / δ2)
    (max (475200000 * (L3 + 1) / δ3) (max (80 / δ2) (1656 / δ3)))))), ?_⟩
  intro Γ w hΓ p hp ha0
  simp only [max_le_iff] at hΓ
  obtain ⟨hG301, hGL2, hGL3, hGc2, hGc3, hGd2, hGd3⟩ := hΓ
  have hG0 : 0 < Γ := by linarith
  have hG1 : 1 ≤ Γ := by linarith
  have hT := w.hT0
  have hTsq := T_sq_ge (by linarith) hT
  have hTgt := T_gt_sq hG301 hT
  have hc2 := (div_le_iff₀ hδ2).1 hGc2
  have hc3 := (div_le_iff₀ hδ3).1 hGc3
  have hd2 := (div_le_iff₀ hδ2).1 hGd2
  have hd3 := (div_le_iff₀ hδ3).1 hGd3
  have ha0' : ‖w.ac p 0‖ < Γ ^ (-N0) := by
    simp only [NormWindow.ac, iteratedDeriv_zero]; exact ha0
  by_contra hcon
  push_neg at hcon
  obtain ⟨ha1, hrest⟩ := hcon
  have ha1' := hrest ha1
  by_cases hk2 : Γ ^ (-P2) ≤ ‖w.ac p 2‖
  · -- the case `k = 2`, `λ = Γ^{-P₂}/Γ³`
    have he0 : 0 < Γ ^ (-P2) := Real.rpow_pos_of_pos hG0 _
    have he1 : Γ ^ (-P2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hG1 (by linarith)
    have hb1 := lt_of_lt_of_le ha1 (rpow_bound (P := P2) 1 hG1 (by push_cast; linarith))
    have hb0 := lt_of_lt_of_le ha0' (rpow_bound (P := P2) 2 hG1 (by push_cast; linarith))
    refine H2 w p (Γ ^ (-P2) / Γ ^ 3) hp (by positivity)
      (c_one hG1 he0.le he1 (by linarith) hGL2) (c_two hG1 he0.le he1 hTgt)
      (norm_pos_iff.1 (lt_of_lt_of_le he0 hk2))
      (c_four hG1 he0 (by norm_num) hδ2 (by linarith) hTsq hk2) ?_ ?_
    · exact c_low 2 hG0 he0 (by norm_num) (by norm_num) (by norm_num) hb0 (by linarith) hk2 hδ2
    · have := c_low (K := 1) 1 hG0 he0 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
        (by norm_num) hb1 (by linarith) hk2 hδ2
      simpa using this
  · -- the case `k = 3`, `λ = Γ^{-P₃}/Γ³`
    push_neg at hk2
    have hk3 : Γ ^ (-P3) ≤ ‖w.ac p 3‖ := by
      by_contra h; push_neg at h; exact (not_lt.2 (ha1' hk2)) h
    have he0 : 0 < Γ ^ (-P3) := Real.rpow_pos_of_pos hG0 _
    have he1 : Γ ^ (-P3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hG1 (by linarith)
    have hb2 := lt_of_lt_of_le hk2 (rpow_bound (P := P3) 1 hG1 (by push_cast; linarith))
    have hb1 := lt_of_lt_of_le ha1 (rpow_bound (P := P3) 2 hG1 (by push_cast; linarith))
    have hb0 := lt_of_lt_of_le ha0' (rpow_bound (P := P3) 3 hG1 (by push_cast; linarith))
    refine H3 w p (Γ ^ (-P3) / Γ ^ 3) hp (by positivity)
      (c_one hG1 he0.le he1 (by linarith) hGL3) (c_two hG1 he0.le he1 hTgt)
      (norm_pos_iff.1 (lt_of_lt_of_le he0 hk3))
      (c_four hG1 he0 (by norm_num) hδ3 (by linarith) hTsq hk3) ?_ ?_ ?_
    · exact c_low 3 hG0 he0 (by norm_num) (by norm_num) (by norm_num) hb0 (by linarith) hk3 hδ3
    · exact c_low 2 hG0 he0 (by norm_num) (by norm_num) (by norm_num) hb1 (by linarith) hk3 hδ3
    · have := c_low (K := 1) 1 hG0 he0 (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6)
        (by norm_num) hb2 (by linarith) hk3 hδ3
      simpa using this

end Untwisting
