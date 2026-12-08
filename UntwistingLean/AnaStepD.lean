import Mathlib
import UntwistingLean.AnaSeries
import UntwistingLean.AnaTaylor
import UntwistingLean.AnalyticTools
import UntwistingLean.BernsteinComb

/-!
# Step D (the note's §5 lemma): a derivative array with factorial bounds extends holomorphically

`StepD d t' ρ σ K R Q`: `d a b ξ t` is "`∂_t^b ∂_ξ^a F(ξ,t)`" on `[-ρ,ρ] × [t'-σ, t'+σ]` (chains in `ξ`
at `b = 0`, in `t` for every `a, b`), with `|d a b| ≤ K m_a m_b R^a Q^b`. Then
`extG d t' R Q (z, w) = (dser c).sum (R z, Q (w - t'))`, `c_{ab} = d a b 0 t' / (a! b! R^a Q^b)`:
* `extG_analytic`: analytic on `D(0, 1/R) × D(t', 1/Q)`;
* `extG_real`: equals `d 0 0 ξ t` at real points with `|ξ| < ρ, |ξ| R < 1, |t-t'| < σ, |t-t'| Q < 1`;
* `extG_bound`, `extG_sub_bound`: `|G| ≤ K/(1-δ)²`, `|G - d 0 0 0 t'| ≤ K((1-δ)⁻² - 1)` where
  `|R z|, |Q(w - t')| ≤ δ < 1`;
* `extG_conj`: `G(conj p) = conj G(p)`.
-/

open Finset Metric Set Filter Topology
open scoped ComplexConjugate
open Untwisting.Bern

namespace Untwisting
namespace Ana

lemma mN_le_factorial (n : ℕ) : mN n ≤ (n.factorial : ℝ) := by
  unfold mN
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hf : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  nlinarith

/-- The value as a sum over `ℕ × ℕ`. -/
lemma dser_sum_prod {c : ℕ → ℕ → ℂ} {K : ℝ} (hc : ∀ a b, ‖c a b‖ ≤ K) {v : ℂ × ℂ}
    (hv : v ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    (dser c).sum v = ∑' p : ℕ × ℕ, c p.1 p.2 * (v.1 ^ p.1 * v.2 ^ p.2) := by
  rw [dser_sum hc hv]
  have h1 : ‖v.1‖ < 1 := by simpa using hv.1
  have h2 : ‖v.2‖ < 1 := by simpa using hv.2
  have hsum : Summable fun p : ℕ × ℕ => c p.1 p.2 * (v.1 ^ p.1 * v.2 ^ p.2) := by
    have hprod : Summable fun p : ℕ × ℕ => ‖v.1‖ ^ p.1 * ‖v.2‖ ^ p.2 :=
      (summable_geometric_of_lt_one (norm_nonneg _) h1).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) h2) (fun _ => pow_nonneg (norm_nonneg _) _)
        (fun _ => pow_nonneg (norm_nonneg _) _)
    refine Summable.of_norm_bounded (hprod.mul_left K) fun p => ?_
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc _ _) (by positivity)
  rw [hsum.tsum_prod']
  exact fun a => hsum.comp_injective (Prod.mk_right_injective a)

/-- The hypotheses of Step D. -/
structure StepD (d : ℕ → ℕ → ℝ → ℝ → ℝ) (t' ρ σ K R Q : ℝ) : Prop where
  hR : 0 < R
  hQ : 0 < Q
  hK : 0 ≤ K
  hx : ∀ a, ∀ ξ ∈ Icc (-ρ) ρ, ∀ t ∈ Icc (t' - σ) (t' + σ),
    HasDerivAt (fun ξ => d a 0 ξ t) (d (a + 1) 0 ξ t) ξ
  ht : ∀ a b, ∀ ξ ∈ Icc (-ρ) ρ, ∀ t ∈ Icc (t' - σ) (t' + σ),
    HasDerivAt (fun t => d a b ξ t) (d a (b + 1) ξ t) t
  hb : ∀ a b, ∀ ξ ∈ Icc (-ρ) ρ, ∀ t ∈ Icc (t' - σ) (t' + σ),
    |d a b ξ t| ≤ K * (mN a * mN b) * (R ^ a * Q ^ b)

/-- The rescaled coefficients. -/
noncomputable def coef (d : ℕ → ℕ → ℝ → ℝ → ℝ) (t' R Q : ℝ) (a b : ℕ) : ℂ :=
  ((d a b 0 t' / ((a.factorial : ℝ) * (b.factorial : ℝ) * R ^ a * Q ^ b) : ℝ) : ℂ)

/-- **The holomorphic extension.** -/
noncomputable def extG (d : ℕ → ℕ → ℝ → ℝ → ℝ) (t' R Q : ℝ) (p : ℂ × ℂ) : ℂ :=
  (dser (coef d t' R Q)).sum ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t'))

variable {d : ℕ → ℕ → ℝ → ℝ → ℝ} {t' ρ σ K R Q : ℝ} (H : StepD d t' ρ σ K R Q)
include H

lemma StepD.coef_bound (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (a b : ℕ) : ‖coef d t' R Q a b‖ ≤ K := by
  have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ⟩
  have h1 : t' ∈ Icc (t' - σ) (t' + σ) := ⟨by linarith, by linarith⟩
  have hb := H.hb a b 0 h0 t' h1
  unfold coef
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hpos : 0 < (a.factorial : ℝ) * (b.factorial : ℝ) * R ^ a * Q ^ b := by
    have := H.hR; have := H.hQ; positivity
  rw [abs_of_pos hpos, div_le_iff₀ hpos]
  have ha := mN_le_factorial a; have hb' := mN_le_factorial b
  have hRa := pow_pos H.hR a; have hQb := pow_pos H.hQ b
  have hma := (mN_pos a).le; have hmb := (mN_pos b).le
  calc |d a b 0 t'| ≤ K * (mN a * mN b) * (R ^ a * Q ^ b) := hb
    _ ≤ K * ((a.factorial : ℝ) * (b.factorial : ℝ)) * (R ^ a * Q ^ b) := by
        have := H.hK; gcongr
    _ = _ := by ring

lemma affine_mem {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q)) :
    ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t')) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
  have hR := H.hR; have hQ := H.hQ
  obtain ⟨h1, h2⟩ := hp
  rw [mem_ball_zero_iff] at h1
  rw [mem_ball, dist_eq_norm] at h2
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    rw [lt_div_iff₀ hR] at h1; linarith
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ]
    rw [lt_div_iff₀ hQ] at h2; linarith

lemma StepD.extG_analytic (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    AnalyticOnNhd ℂ (extG d t' R Q) (ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q)) := by
  intro p hp
  have hA : AnalyticAt ℂ (fun p : ℂ × ℂ => ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t'))) p :=
    (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul (analyticAt_snd.sub analyticAt_const))
  show AnalyticAt ℂ ((dser (coef d t' R Q)).sum ∘ fun p : ℂ × ℂ => ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t'))) p
  exact AnalyticAt.comp (f := fun p : ℂ × ℂ => ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t'))) (x := p)
    (dser_analytic (H.coef_bound hρ hσ) _ (affine_mem H hp)) hA

lemma StepD.expand_ξ {ξ t : ℝ} (hξ : |ξ| < ρ) (hξR : |ξ| * R < 1) (ht : t ∈ Icc (t' - σ) (t' + σ)) :
    HasSum (fun a => (ξ - 0) ^ a / (a.factorial : ℝ) * d a 0 0 t) (d 0 0 ξ t) := by
  have hsub : uIcc 0 ξ ⊆ Icc (-ρ) ρ := by
    intro y hy
    rcases le_total 0 ξ with h | h
    · rw [uIcc_of_le h] at hy; constructor <;> linarith [hy.1, hy.2, abs_of_nonneg h]
    · rw [uIcc_of_ge h] at hy; constructor <;> linarith [hy.1, hy.2, abs_of_nonpos h]
  refine taylor_chain (f := fun a ξ' => d a 0 ξ' t) H.hK H.hR.le
    (fun a y hy => H.hx a y (hsub hy) t ht) (fun a y hy => ?_) (by simpa using hξR)
  have := H.hb a 0 y (hsub hy) t ht
  simp only [mN, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_pow, div_one,
    mul_one, pow_zero] at this
  have hm := mN_le_factorial a
  unfold mN at hm
  calc |d a 0 y t| ≤ K * ((a.factorial : ℝ) / ((a : ℝ) + 1) ^ 2) * R ^ a := this
    _ ≤ K * (a.factorial : ℝ) * R ^ a := by
        have := H.hK; have := pow_pos H.hR a; gcongr

lemma StepD.expand_t (a : ℕ) {t : ℝ} (hρ : 0 ≤ ρ) (ht : |t - t'| < σ) (htQ : |t - t'| * Q < 1) :
    HasSum (fun b => (t - t') ^ b / (b.factorial : ℝ) * d a b 0 t') (d a 0 0 t) := by
  have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ⟩
  have hsub : uIcc t' t ⊆ Icc (t' - σ) (t' + σ) := by
    intro y hy
    rw [abs_lt] at ht
    rcases le_total t' t with h | h
    · rw [uIcc_of_le h] at hy; constructor <;> linarith [hy.1, hy.2]
    · rw [uIcc_of_ge h] at hy; constructor <;> linarith [hy.1, hy.2]
  have hKa : 0 ≤ K * mN a * R ^ a := by
    have := H.hK; have := (mN_pos a).le; have := pow_pos H.hR a; positivity
  refine taylor_chain (f := fun b t'' => d a b 0 t'') (K := K * mN a * R ^ a) hKa H.hQ.le
    (fun b y hy => H.ht a b 0 h0 y (hsub hy)) (fun b y hy => ?_) htQ
  have := H.hb a b 0 h0 y (hsub hy)
  have hm := mN_le_factorial b
  calc |d a b 0 y| ≤ K * (mN a * mN b) * (R ^ a * Q ^ b) := this
    _ = K * mN a * R ^ a * mN b * Q ^ b := by ring
    _ ≤ K * mN a * R ^ a * (b.factorial : ℝ) * Q ^ b := by
        have := pow_pos H.hQ b; gcongr

/-- **The extension agrees with the real function.** -/
lemma StepD.extG_real (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {ξ t : ℝ} (hξ : |ξ| < ρ) (hξR : |ξ| * R < 1)
    (ht : |t - t'| < σ) (htQ : |t - t'| * Q < 1) :
    extG d t' R Q ((ξ : ℂ), (t : ℂ)) = (d 0 0 ξ t : ℂ) := by
  have hR := H.hR; have hQ := H.hQ
  have htI : t ∈ Icc (t' - σ) (t' + σ) := by rw [abs_lt] at ht; constructor <;> linarith
  have n1 : ‖(R : ℂ) * (ξ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hR]; linarith
  have n2 : ‖(Q : ℂ) * ((t : ℂ) - t')‖ < 1 := by
    rw [norm_mul, Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hQ]; linarith
  have hmem : ((R : ℂ) * (ξ : ℂ), (Q : ℂ) * ((t : ℂ) - t')) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    ⟨mem_ball_zero_iff.2 n1, mem_ball_zero_iff.2 n2⟩
  unfold extG
  rw [dser_sum (H.coef_bound hρ hσ) hmem]
  have hterm : ∀ a b, coef d t' R Q a b * (((R : ℂ) * (ξ : ℂ)) ^ a * ((Q : ℂ) * ((t : ℂ) - t')) ^ b)
      = ((ξ ^ a / (a.factorial : ℝ) * ((t - t') ^ b / (b.factorial : ℝ) * d a b 0 t') : ℝ) : ℂ) := by
    intro a b
    unfold coef
    push_cast
    have := Nat.factorial_pos a; have := Nat.factorial_pos b
    have hRa : (R : ℂ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
    have hQb : (Q : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ.ne')
    rw [mul_pow, mul_pow]
    field_simp
  simp only [hterm]
  have e1 : ∀ a, ∑' b, ((ξ ^ a / (a.factorial : ℝ) * ((t - t') ^ b / (b.factorial : ℝ)
      * d a b 0 t') : ℝ) : ℂ) = ((ξ ^ a / (a.factorial : ℝ) * d a 0 0 t : ℝ) : ℂ) := by
    intro a
    rw [← Complex.ofReal_tsum, tsum_mul_left, (H.expand_t a hρ ht htQ).tsum_eq]
  simp only [e1]
  rw [← Complex.ofReal_tsum]
  congr 1
  have := (H.expand_ξ hξ hξR htI).tsum_eq
  simpa using this

omit H in
lemma geom2_summable {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    Summable fun q : ℕ × ℕ => δ ^ q.1 * δ ^ q.2 :=
  (summable_geometric_of_lt_one hδ0 hδ).mul_of_nonneg (summable_geometric_of_lt_one hδ0 hδ)
    (fun _ => pow_nonneg hδ0 _) (fun _ => pow_nonneg hδ0 _)

omit H in
lemma geom2_tsum {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∑' q : ℕ × ℕ, δ ^ q.1 * δ ^ q.2 = ((1 - δ)⁻¹) ^ 2 := by
  have h := summable_geometric_of_lt_one hδ0 hδ
  rw [← h.tsum_mul_tsum h (geom2_summable hδ0 hδ), tsum_geometric_of_lt_one hδ0 hδ, sq]

/-- The terms of the series, with a uniform geometric majorant. -/
lemma StepD.term_bound (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {p : ℂ × ℂ} {δ : ℝ}
    (h1 : ‖(R : ℂ) * p.1‖ ≤ δ) (h2 : ‖(Q : ℂ) * (p.2 - t')‖ ≤ δ) (q : ℕ × ℕ) :
    ‖coef d t' R Q q.1 q.2 * (((R : ℂ) * p.1) ^ q.1 * ((Q : ℂ) * (p.2 - t')) ^ q.2)‖
      ≤ K * (δ ^ q.1 * δ ^ q.2) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul (H.coef_bound hρ hσ _ _) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
    (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (le_trans (by positivity) (pow_le_pow_left₀
      (norm_nonneg _) h1 _))) (by positivity) H.hK

lemma StepD.extG_bound (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {p : ℂ × ℂ} {δ : ℝ} (hδ : δ < 1)
    (h1 : ‖(R : ℂ) * p.1‖ ≤ δ) (h2 : ‖(Q : ℂ) * (p.2 - t')‖ ≤ δ) :
    ‖extG d t' R Q p‖ ≤ K * ((1 - δ)⁻¹) ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  have hmem : ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t')) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt h1 hδ), mem_ball_zero_iff.2 (lt_of_le_of_lt h2 hδ)⟩
  unfold extG
  rw [dser_sum_prod (H.coef_bound hρ hσ) hmem]
  have hg := (geom2_summable hδ0 hδ).mul_left K
  have hn : Summable fun q : ℕ × ℕ => ‖coef d t' R Q q.1 q.2
      * (((R : ℂ) * p.1) ^ q.1 * ((Q : ℂ) * (p.2 - t')) ^ q.2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (H.term_bound hρ hσ h1 h2) hg
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  refine (hn.tsum_le_tsum (H.term_bound hρ hσ h1 h2) hg).trans (le_of_eq ?_)
  rw [tsum_mul_left, geom2_tsum hδ0 hδ]

lemma StepD.extG_sub_bound (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {p : ℂ × ℂ} {δ : ℝ} (hδ : δ < 1)
    (h1 : ‖(R : ℂ) * p.1‖ ≤ δ) (h2 : ‖(Q : ℂ) * (p.2 - t')‖ ≤ δ) :
    ‖extG d t' R Q p - (d 0 0 0 t' : ℂ)‖ ≤ K * (((1 - δ)⁻¹) ^ 2 - 1) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  have hmem : ((R : ℂ) * p.1, (Q : ℂ) * (p.2 - t')) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt h1 hδ), mem_ball_zero_iff.2 (lt_of_le_of_lt h2 hδ)⟩
  set f := fun q : ℕ × ℕ => coef d t' R Q q.1 q.2 * (((R : ℂ) * p.1) ^ q.1 * ((Q : ℂ) * (p.2 - t')) ^ q.2)
  have hg := (geom2_summable hδ0 hδ).mul_left K
  have hn : Summable fun q => ‖f q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (H.term_bound hρ hσ h1 h2) hg
  have hf : Summable f := hn.of_norm
  have hf0 : f (0, 0) = (d 0 0 0 t' : ℂ) := by simp [f, coef]
  unfold extG
  rw [dser_sum_prod (H.coef_bound hρ hσ) hmem]
  change ‖∑' q, f q - _‖ ≤ _
  rw [hf.tsum_eq_add_tsum_ite (0, 0), hf0, add_sub_cancel_left]
  set g := fun q : ℕ × ℕ => K * (δ ^ q.1 * δ ^ q.2)
  have hg' : Summable fun q : ℕ × ℕ => if q = (0, 0) then 0 else g q := by
    have hgn : ∀ q, 0 ≤ g q := fun q => mul_nonneg H.hK (by positivity)
    exact Summable.of_nonneg_of_le (fun q => by split_ifs; exacts [le_rfl, hgn q])
      (fun q => by split_ifs; exacts [hgn q, le_rfl]) hg
  have hb : ∀ q : ℕ × ℕ, ‖if q = (0, 0) then (0 : ℂ) else f q‖ ≤ if q = (0, 0) then 0 else g q := by
    intro q; split_ifs
    · simp
    · exact H.term_bound hρ hσ h1 h2 q
  have hn' : Summable fun q : ℕ × ℕ => ‖if q = (0, 0) then (0 : ℂ) else f q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg'
  refine (norm_tsum_le_tsum_norm hn').trans ((hn'.tsum_le_tsum hb hg').trans (le_of_eq ?_))
  have e := hg.tsum_eq_add_tsum_ite (0, 0)
  have hg0 : g (0, 0) = K := by simp [g]
  rw [hg0] at e
  have e2 : ∑' q, g q = K * ((1 - δ)⁻¹) ^ 2 := by simp only [g]; rw [tsum_mul_left, geom2_tsum hδ0 hδ]
  linarith

lemma StepD.extG_conj (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q)) :
    extG d t' R Q (conj p.1, conj p.2) = conj (extG d t' R Q p) := by
  have hp' : (conj p.1, conj p.2) ∈ ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q) := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hp.1
    · rw [mem_ball, dist_eq_norm, ← Complex.conj_ofReal t', ← map_sub, Complex.norm_conj]
      have := hp.2; rw [mem_ball, dist_eq_norm] at this; exact this
  unfold extG
  rw [dser_sum_prod (H.coef_bound hρ hσ) (affine_mem H hp'),
    dser_sum_prod (H.coef_bound hρ hσ) (affine_mem H hp), Complex.conj_tsum]
  refine tsum_congr fun q => ?_
  simp only [map_mul, map_pow, map_sub, Complex.conj_ofReal, coef]

/-- `∂_ξ` of the extension at real points. -/
lemma StepD.pξ_real (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {ξ t : ℝ} (hξ : |ξ| < ρ) (hξR : |ξ| * R < 1)
    (ht : |t - t'| < σ) (htQ : |t - t'| * Q < 1) :
    pξ (extG d t' R Q) ((ξ : ℂ), (t : ℂ)) = (d 1 0 ξ t : ℂ) := by
  have hR := H.hR; have hQ := H.hQ
  have hmemU : ((ξ : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q) := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hR]; exact hξR
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        lt_div_iff₀ hQ]; exact htQ
  have hD := (H.extG_analytic hρ hσ _ hmemU).differentiableAt
  have h1 := hasDerivAt_ξ hD
  have htI : t ∈ Icc (t' - σ) (t' + σ) := by rw [abs_lt] at ht; constructor <;> linarith
  have hξI : ξ ∈ Icc (-ρ) ρ := by rw [abs_lt] at hξ; constructor <;> linarith
  have h2 : HasDerivAt (fun s : ℝ => ((d 0 0 s t : ℝ) : ℂ)) ((d 1 0 ξ t : ℝ) : ℂ) ξ :=
    (H.hx 0 ξ hξI t htI).ofReal_comp
  have hev : (fun s : ℝ => extG d t' R Q ((s : ℂ), (t : ℂ))) =ᶠ[𝓝 ξ] fun s => ((d 0 0 s t : ℝ) : ℂ) := by
    have hopen : IsOpen {s : ℝ | |s| < ρ ∧ |s| * R < 1} :=
      (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt (continuous_abs.mul continuous_const) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hξ, hξR⟩] with s hs
    exact H.extG_real hρ hσ hs.1 hs.2 ht htQ
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- `∂_σ` of the extension at real points. -/
lemma StepD.pσ_real (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {ξ t : ℝ} (hξ : |ξ| < ρ) (hξR : |ξ| * R < 1)
    (ht : |t - t'| < σ) (htQ : |t - t'| * Q < 1) :
    pσ (extG d t' R Q) ((ξ : ℂ), (t : ℂ)) = (d 0 1 ξ t : ℂ) := by
  have hR := H.hR; have hQ := H.hQ
  have hmemU : ((ξ : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) (1 / R) ×ˢ ball (t' : ℂ) (1 / Q) := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hR]; exact hξR
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        lt_div_iff₀ hQ]; exact htQ
  have hD := (H.extG_analytic hρ hσ _ hmemU).differentiableAt
  have h1 := hasDerivAt_σ hD
  have htI : t ∈ Icc (t' - σ) (t' + σ) := by rw [abs_lt] at ht; constructor <;> linarith
  have hξI : ξ ∈ Icc (-ρ) ρ := by rw [abs_lt] at hξ; constructor <;> linarith
  have h2 : HasDerivAt (fun s : ℝ => ((d 0 0 ξ s : ℝ) : ℂ)) ((d 0 1 ξ t : ℝ) : ℂ) t :=
    (H.ht 0 0 ξ hξI t htI).ofReal_comp
  have hev : (fun s : ℝ => extG d t' R Q ((ξ : ℂ), (s : ℂ))) =ᶠ[𝓝 t] fun s => ((d 0 0 ξ s : ℝ) : ℂ) := by
    have hopen : IsOpen {s : ℝ | |s - t'| < σ ∧ |s - t'| * Q < 1} :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).inter
        (isOpen_lt ((continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const)
          continuous_const)
    filter_upwards [hopen.mem_nhds ⟨ht, htQ⟩] with s hs
    exact H.extG_real hρ hσ hξ hξR hs.1 hs.2
  exact h1.unique (h2.congr_of_eventuallyEq hev)

end Ana
end Untwisting
