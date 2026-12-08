import Mathlib
import UntwistingLean.Jensen

/-!
# Fast openings are rare

`lem:fastrare` of `untwisting-v5.tex`. Fix `θ ∈ (0,1]`, the levels `λₖ = θ 2^{-k/2}`, and a
positive continuous `g` on `I⁺ = I + [0,ρ]` whose square extends to a holomorphic `G` with
`|G| ≤ 𝓜` on the `6ρ`-neighbourhood of `I⁺`. Then the set `Eₖ` of `σ ∈ I` with
`λ_{k+1} < g(σ) ≤ λₖ` and `g(σ+h) > 2g(σ)` for some `h ∈ (0, H(g σ)]` has measure at most
`(log₂(8𝓜/θ²) + k) H(λₖ)`.

The proof here is a streamlined version of the paper's, with the same constant. Every
`σ ∈ Eₖ` lies within `H(λₖ)` before a real zero of `G - mₖ` in `I⁺`, where `mₖ = (3/2)λₖ²` (by the
intermediate value theorem; no up-crossings are needed). Jensen's bound, centred at a point
`σ₀ ∈ Eₖ`, where `|G - mₖ| ≥ λₖ²/2`, bounds the number of such zeros.
-/

open Metric Set MeasureTheory Filter Topology

namespace Untwisting

/-- The levels `λₖ = θ / (√2)^k`. -/
noncomputable def lam (θ : ℝ) (k : ℕ) : ℝ := θ / Real.sqrt 2 ^ k

lemma lam_sq (θ : ℝ) (k : ℕ) : lam θ k ^ 2 = θ ^ 2 / 2 ^ k := by
  rw [lam, div_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma lam_succ (θ : ℝ) (k : ℕ) : lam θ (k + 1) = lam θ k / Real.sqrt 2 := by
  rw [lam, lam, pow_succ, div_div]

lemma lam_pos {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : 0 < lam θ k := by
  unfold lam; positivity

lemma lam_le {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : lam θ k ≤ θ := by
  unfold lam
  apply div_le_self hθ.le
  exact one_le_pow₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)

/-- On a closed disc where `f` is analytic and `f c ≠ 0`, every zero of `f` has divisor at
least `1`. -/
lemma one_le_divisor_of_zero {f : ℂ → ℂ} {c u : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hu1 : u ∈ closedBall c R) (hu0 : f u = 0) :
    1 ≤ MeromorphicOn.divisor f (closedBall c R) u := by
  have hc' : c ∈ closedBall c R := mem_closedBall_self hR
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu1]
  have htop : analyticOrderAt f u ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf (convex_closedBall c R).isPreconnected hc' hu1
      (by rw [(hf c hc').analyticOrderAt_eq_zero.mpr hc]; simp)
  have h0 : analyticOrderAt f u ≠ 0 := (hf u hu1).analyticOrderAt_ne_zero.mpr hu0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at h0 ⊢
  have : n ≠ 0 := by rintro rfl; exact h0 rfl
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  omega

/-- A finite set of zeros in the disc has at most as many elements as the zeros counted with
multiplicity. -/
lemma card_zeros_le_divisor {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (S : Finset ℂ)
    (hS : ∀ u ∈ S, u ∈ closedBall c R ∧ f u = 0) :
    (S.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor f (closedBall c R) u := by
  set D := MeromorphicOn.divisor f (closedBall c R)
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c R)
  have hge : ∀ u ∈ S, 1 ≤ D u := fun u hu =>
    one_le_divisor_of_zero hR hf hc (hS u hu).1 (hS u hu).2
  have hsub : S ⊆ hfin.toFinset := by
    intro u hu
    simp only [Finite.mem_toFinset, Function.mem_support]
    have := hge u hu
    omega
  rw [finsum_eq_sum_of_support_subset D (s := hfin.toFinset) (by simp)]
  calc (S.card : ℤ) = ∑ _u ∈ S, (1 : ℤ) := by simp
    _ ≤ ∑ u ∈ S, D u := Finset.sum_le_sum hge
    _ ≤ ∑ u ∈ hfin.toFinset, D u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun u _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u)

/-- `lem:fastrare`. -/
theorem fastrare {θ ρ 𝓜 a b : ℝ} (k : ℕ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 < ρ)
    (hM : 1 ≤ 𝓜) (hlen : b - a ≤ 2 * ρ)
    {H : ℝ → ℝ} (hHpos : ∀ x ∈ Ioc 0 θ, 0 < H x) (hHρ : ∀ x ∈ Ioc 0 θ, H x ≤ ρ)
    (hHmono : MonotoneOn H (Ioc 0 θ))
    {g : ℝ → ℝ} (hgpos : ∀ x ∈ Icc a (b + ρ), 0 < g x) (hgc : ContinuousOn g (Icc a (b + ρ)))
    {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ))))
    (hGg : ∀ x ∈ Icc a (b + ρ), G x = ((g x ^ 2 : ℝ) : ℂ))
    (hGM : ∀ z ∈ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ)), ‖G z‖ ≤ 𝓜) :
    volume {σ ∈ Icc a b | lam θ (k + 1) < g σ ∧ g σ ≤ lam θ k ∧
        ∃ h ∈ Ioc 0 (H (g σ)), 2 * g σ < g (σ + h)}
      ≤ ENNReal.ofReal ((Real.logb 2 (8 * 𝓜 / θ ^ 2) + k) * H (lam θ k)) := by
  set E := {σ ∈ Icc a b | lam θ (k + 1) < g σ ∧ g σ ≤ lam θ k ∧
        ∃ h ∈ Ioc 0 (H (g σ)), 2 * g σ < g (σ + h)}
  set lk := lam θ k
  have hlk : 0 < lk := lam_pos hθ k
  have hlkθ : lk ≤ θ := lam_le hθ k
  have hlk_mem : lk ∈ Ioc 0 θ := ⟨hlk, hlkθ⟩
  set Hk := H lk
  rcases E.eq_empty_or_nonempty with hE | ⟨σ₀, hσ₀⟩
  · rw [hE]; simp
  set m : ℝ := 3 / 2 * lk ^ 2
  have hIplus : Icc a b ⊆ Icc a (b + ρ) := Icc_subset_Icc le_rfl (by linarith)
  -- the real zeros of `g² - m` in `I⁺`
  set Z := {x ∈ Icc a (b + ρ) | g x ^ 2 = m}
  -- every point of `E` lies within `Hk` before a zero
  have hcover : E ⊆ ⋃ z ∈ Z, Icc (z - Hk) z := by
    intro σ hσ
    obtain ⟨hσI, hlow, hup, h, hh, hjump⟩ := hσ
    have hgσ : 0 < g σ := hgpos σ (hIplus hσI)
    have hgσmem : g σ ∈ Ioc 0 θ := ⟨hgσ, hup.trans hlkθ⟩
    have hHgσ : H (g σ) ≤ Hk := hHmono hgσmem hlk_mem hup
    have hhρ : h ≤ ρ := hh.2.trans (hHρ _ hgσmem)
    have hsub : Icc σ (σ + h) ⊆ Icc a (b + ρ) :=
      Icc_subset_Icc hσI.1 (by linarith [hσI.2])
    -- `g(σ)² < m < g(σ+h)²`
    have hσsq : g σ ^ 2 < m := by
      have : g σ ^ 2 ≤ lk ^ 2 := pow_le_pow_left₀ hgσ.le hup 2
      simp only [m]; nlinarith
    have hlow' : lk ^ 2 / 2 < g σ ^ 2 := by
      have h1 : lam θ (k + 1) ^ 2 = lk ^ 2 / 2 := by
        rw [lam_succ, div_pow, Real.sq_sqrt (by norm_num)]
      rw [← h1]
      exact pow_lt_pow_left₀ hlow (lam_pos hθ _).le (by norm_num)
    have hσhsq : m < g (σ + h) ^ 2 := by
      have : (2 * g σ) ^ 2 < g (σ + h) ^ 2 :=
        pow_lt_pow_left₀ hjump (by linarith) (by norm_num)
      simp only [m]; nlinarith
    -- intermediate value theorem for `g²` on `[σ, σ+h]`
    have hcont : ContinuousOn (fun x => g x ^ 2) (Icc σ (σ + h)) := (hgc.mono hsub).pow 2
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc (by linarith [hh.1]) hcont
      ⟨hσsq.le, hσhsq.le⟩
    simp only [mem_iUnion]
    exact ⟨z, ⟨hsub hz, hgz⟩, by linarith [hz.1, hz.2, hh.2], hz.1⟩
  -- set up Jensen at `σ₀`
  have hσ₀I : σ₀ ∈ Icc a (b + ρ) := hIplus hσ₀.1
  set c : ℂ := (σ₀ : ℂ)
  have hball : ball c (2 * (3 * ρ)) ⊆ thickening (6 * ρ) (((↑) : ℝ → ℂ) '' Icc a (b + ρ)) := by
    rw [show 2 * (3 * ρ) = 6 * ρ by ring]
    exact ball_subset_thickening (E := ((↑) : ℝ → ℂ) '' Icc a (b + ρ)) (mem_image_of_mem _ hσ₀I) _
  have hgσ₀ : 0 < g σ₀ := hgpos σ₀ hσ₀I
  have hσ₀sq : g σ₀ ^ 2 ≤ lk ^ 2 := pow_le_pow_left₀ hgσ₀.le hσ₀.2.2.1 2
  have hm_le : m ≤ 3 / 2 * 𝓜 := by
    have : lk ^ 2 ≤ 1 := by nlinarith
    simp only [m]; nlinarith
  have hJ := jensen_bound (G := G) (z₀ := c) (m := (m : ℂ)) (R := 3 * ρ)
    (𝓜 := 5 / 2 * 𝓜) (μ := lk ^ 2 / 2) (by linarith) (by positivity) (by linarith)
    (hG.mono hball)
    (fun z hz => by
      calc ‖G z - m‖ ≤ ‖G z‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
        _ ≤ 𝓜 + m := by
          gcongr
          · exact hGM z (hball hz)
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ 5 / 2 * 𝓜 := by linarith)
    (by
      rw [hGg σ₀ hσ₀I, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by simp only [m]; nlinarith)]
      simp only [m]; linarith)
  -- the zeros, counted without multiplicity, are at most the Jensen count
  set f : ℂ → ℂ := fun z => G z - m
  have hfa : AnalyticOnNhd ℂ f (closedBall c (3 * ρ)) :=
    ((hG.mono hball).sub_const _).analyticOnNhd isOpen_ball |>.mono
      (closedBall_subset_ball (by linarith))
  have hfc : f c ≠ 0 := by
    simp only [f, c]
    rw [hGg σ₀ hσ₀I, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    simp only [m]; nlinarith
  have hZball : ∀ x ∈ Z, ((x : ℂ)) ∈ closedBall c (3 * ρ) ∧ f x = 0 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1.1, hx.1.2, hσ₀I.1, hσ₀I.2]
    · simp only [f]
      rw [hGg x hx.1, hx.2, sub_self]
  -- `Z` is finite: its image lies in the support of the divisor
  have hZfin : Z.Finite := by
    have hsupp : (Function.support (MeromorphicOn.divisor f (closedBall c (3 * ρ)))).Finite :=
      (MeromorphicOn.divisor f (closedBall c (3 * ρ))).finiteSupport (isCompact_closedBall _ _)
    apply Finite.of_finite_image _ Complex.ofReal_injective.injOn
    apply hsupp.subset
    rintro _ ⟨x, hx, rfl⟩
    have := one_le_divisor_of_zero (by linarith) hfa hfc (hZball x hx).1 (hZball x hx).2
    simp only [Function.mem_support]
    omega
  set Zf := hZfin.toFinset
  -- the count
  have hcard : (Zf.card : ℝ) ≤ Real.logb 2 (8 * 𝓜 / θ ^ 2) + k := by
    have h1 := card_zeros_le_divisor (by linarith) hfa hfc (Zf.image ((↑) : ℝ → ℂ))
      (fun u hu => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        exact hZball x (by simpa [Zf] using hx))
    rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at h1
    have h2 : (Zf.card : ℝ) ≤ Real.log (5 / 2 * 𝓜 / (lk ^ 2 / 2)) / Real.log 2 :=
      (by exact_mod_cast h1 : ((Zf.card : ℤ) : ℝ) ≤ _).trans hJ
    have hlk2 : lk ^ 2 = θ ^ 2 / 2 ^ k := lam_sq θ k
    have h3 : 5 / 2 * 𝓜 / (lk ^ 2 / 2) = 5 * 𝓜 / θ ^ 2 * 2 ^ k := by
      rw [hlk2]; field_simp
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h3, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have e : (Real.log (5 * 𝓜 / θ ^ 2) + k * Real.log 2) / Real.log 2
        = Real.log (5 * 𝓜 / θ ^ 2) / Real.log 2 + k := by
      field_simp
    rw [e] at h2
    have h4 : Real.log (5 * 𝓜 / θ ^ 2) / Real.log 2 ≤ Real.logb 2 (8 * 𝓜 / θ ^ 2) := by
      rw [Real.logb]
      apply div_le_div_of_nonneg_right _ hlog2.le
      apply Real.log_le_log (by positivity)
      gcongr
      norm_num
    linarith
  -- the measure
  have hHk : 0 ≤ Hk := (hHpos lk hlk_mem).le
  calc volume E ≤ volume (⋃ z ∈ Zf, Icc (z - Hk) z) := by
        apply measure_mono
        intro σ hσ
        have := hcover hσ
        simp only [mem_iUnion] at this ⊢
        obtain ⟨z, hz, hσz⟩ := this
        exact ⟨z, by simpa [Zf] using hz, hσz⟩
    _ ≤ ∑ z ∈ Zf, volume (Icc (z - Hk) z) := measure_biUnion_finset_le _ _
    _ = Zf.card * ENNReal.ofReal Hk := by simp [Real.volume_Icc]
    _ = ENNReal.ofReal (Zf.card * Hk) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((Real.logb 2 (8 * 𝓜 / θ ^ 2) + k) * Hk) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hHk)

end Untwisting
