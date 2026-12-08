import UntwistingLean.DeficitNM
import UntwistingLean.WindowNagumo
import UntwistingLean.DisjointArcs
import UntwistingLean.MonotoneArc

/-!
# `prop:deficit` on a window: the integral bound (`thm:windows` (c))

* `holoA_real`, `morse_bound`: at a real point `∂_ξ²(ψψ*) = 2(|ψ_ξ|² + Re(ψ̄ψ_ξξ))`, so at a
  critical point with gap `≤ b²/96` the Morse constant is `≥ b²`.
-/

open Set Metric Filter Topology Real MeasureTheory

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

lemma pξFk_eq {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ w.Fk p = pξ w.ψ p * w.ψs p + w.ψ p * pξ w.ψs p := by
  obtain ⟨z, s⟩ := p
  have h := (hasDerivAt_slice_ξ' w.aψ hp).mul (hasDerivAt_slice_ξ' w.aψs hp)
  exact (hasDerivAt_slice_ξ' w.aFk hp).unique h

/-- The Morse constant at a real point. -/
lemma holoA_real {x t : ℝ} (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T) :
    w.holoA x t = ((2 * (‖pξ w.ψ (x, t)‖ ^ 2 + (star (w.ψ (x, t)) * pξ (pξ w.ψ) (x, t)).re) : ℝ) : ℂ) := by
  have hU := isOpen_Upoly w.T
  have hcongr := pξ_congr hU (fun q hq => w.pξFk_eq hq) _ hp
  have aψ1 := anξ w.aψ
  have aψs1 := anξ w.aψs
  have h := (((hasDerivAt_slice_ξ' aψ1 hp).mul (hasDerivAt_slice_ξ' w.aψs hp)).add
    ((hasDerivAt_slice_ξ' w.aψ hp).mul (hasDerivAt_slice_ξ' aψs1 hp)))
  have han : AnalyticOnNhd ℂ (fun q => pξ w.ψ q * w.ψs q + w.ψ q * pξ w.ψs q) (Upoly w.T) :=
    fun q hq => ((aψ1 q hq).mul (w.aψs q hq)).add ((w.aψ q hq).mul (aψs1 q hq))
  have h2 := (hasDerivAt_slice_ξ' han hp).unique h
  unfold holoA
  rw [hcongr, h2]
  -- real relations
  have r1 := w.psis_real hp
  have r2 := w.pξ_psis_real hp
  have r3 : pξ (pξ w.ψs) ((x : ℂ), (t : ℂ)) = starRingEnd ℂ (pξ (pξ w.ψ) ((x : ℂ), (t : ℂ))) := by
    have := w.pξpξψ_bar hp
    simp only [Complex.conj_ofReal] at this
    rw [this, Complex.conj_conj]
  rw [r1, r2, r3]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply] <;> ring

/-- **The Morse bound**: `‖holoA‖ ≥ b²` at a real point with `|x| < 1/2` and gap `≤ b²/96`. -/
lemma morse_bound {x t : ℝ} (hx : |x| < 1 / 2) (hp : ((x : ℂ), (t : ℂ)) ∈ Upoly w.T)
    (hgap : ‖w.ψ (x, t)‖ ≤ ‖pξ w.ψ (x, t)‖ ^ 2 / 96) :
    ‖pξ w.ψ (x, t)‖ ^ 2 ≤ ‖w.holoA x t‖ := by
  rw [w.holoA_real hp, Complex.norm_real, Real.norm_eq_abs]
  have hB := w.ddpsi_le (ξ := (x : ℂ)) (σ := (t : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    hp.2
  have hre := Complex.abs_re_le_norm (star (w.ψ (x, t)) * pξ (pξ w.ψ) (x, t))
  rw [norm_mul, norm_star] at hre
  have hprod : ‖w.ψ (x, t)‖ * ‖pξ (pξ w.ψ) (x, t)‖ ≤ ‖w.ψ (x, t)‖ * 48 :=
    mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  rw [abs_le] at hre
  have : ‖pξ w.ψ (x, t)‖ ^ 2 ≤ 2 * (‖pξ w.ψ (x, t)‖ ^ 2 + (star (w.ψ (x, t)) * pξ (pξ w.ψ) (x, t)).re) := by
    nlinarith
  exact this.trans (le_abs_self _)

omit w in
lemma localMin_of_arcs {κ : ℝ → ℝ} {q ℓ : ℝ} (hℓ : 0 < ℓ) (hmono : StrictMonoOn κ (Icc q (q + ℓ)))
    (hanti : StrictAntiOn κ (Icc (q - ℓ) q)) : IsLocalMin κ q := by
  filter_upwards [Ioo_mem_nhds (show q - ℓ < q by linarith) (show q < q + ℓ by linarith)] with s hs
  rcases le_total q s with h | h
  · exact hmono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨h, hs.2.le⟩ h
  · exact hanti.antitoneOn ⟨hs.1.le, h⟩ ⟨by linarith, le_rfl⟩ h

/-- An admissible minimum at a real time has a monotone arc of radius `≥ b₀/192`. -/
lemma adm_arc {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) {b0 q : ℝ} (hb0 : 0 < b0) (hq : |q| ≤ 1 / 8)
    (hcq : (star (w.ψ ((q : ℂ), (t : ℂ))) * pξ w.ψ ((q : ℂ), (t : ℂ))).re = 0)
    (hbq : b0 ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖)
    (hgq : ‖w.ψ ((q : ℂ), (t : ℂ))‖ < ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ^ 2 / (32 * 48)) :
    ∃ ℓ, b0 / 192 ≤ ℓ ∧
      StrictMonoOn (fun s : ℝ => ‖w.ψ ((s : ℂ), (t : ℂ))‖) (Icc q (q + ℓ)) ∧
      StrictAntiOn (fun s : ℝ => ‖w.ψ ((s : ℂ), (t : ℂ))‖) (Icc (q - ℓ) q) := by
  have hmem : ∀ s ∈ Icc (q - 1 / 4) (q + 1 / 4), ((s : ℂ), (t : ℂ)) ∈ Upoly w.T := fun s hs => by
    refine ⟨?_, ht⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rw [abs_le] at hq; constructor <;> linarith [hs.1, hs.2]
  have hhalf : ∀ s ∈ Icc (q - 1 / 4) (q + 1 / 4), ‖(s : ℂ)‖ < 1 / 2 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rw [abs_le] at hq; constructor <;> linarith [hs.1, hs.2]
  have hq0 : q ∈ Icc (q - 1 / 4) (q + 1 / 4) := ⟨by linarith, by linarith⟩
  have h6 := w.dpsi_le (hhalf q hq0) ht
  obtain ⟨qs, -, -, -, -, huniq, hmono, hanti, -, -⟩ := monotone_arc (A := 48)
    (ψ := fun s : ℝ => w.ψ ((s : ℂ), (t : ℂ))) (ψ' := fun s : ℝ => pξ w.ψ ((s : ℂ), (t : ℂ)))
    (ψ'' := fun s : ℝ => pξ (pξ w.ψ) ((s : ℂ), (t : ℂ))) (x := q) (R := 1 / 4) (by norm_num)
    (fun s hs => hasDerivAt_real_ξ w.aψ (hmem s hs))
    (fun s hs => hasDerivAt_real_ξ (analyticOnNhd_pξ w.aψ) (hmem s hs))
    (fun s hs => w.ddpsi_le (hhalf s hs) ht) (lt_of_lt_of_le hb0 hbq) (by linarith) hgq
  have hqq : q = qs := huniq q (by simp; positivity) hcq
  subst hqq
  refine ⟨‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (4 * 48), by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith, hmono, hanti⟩

/-- **Admissible minima are separated** by `b₀/192`. -/
lemma adm_sep {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) {b0 q q' : ℝ} (hb0 : 0 < b0) (hne : q ≠ q')
    (hq : |q| ≤ 1 / 8) (hcq : (star (w.ψ ((q : ℂ), (t : ℂ))) * pξ w.ψ ((q : ℂ), (t : ℂ))).re = 0)
    (hbq : b0 ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖)
    (hgq : ‖w.ψ ((q : ℂ), (t : ℂ))‖ < ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ^ 2 / (32 * 48))
    (hq' : |q'| ≤ 1 / 8) (hcq' : (star (w.ψ ((q' : ℂ), (t : ℂ))) * pξ w.ψ ((q' : ℂ), (t : ℂ))).re = 0)
    (hbq' : b0 ≤ ‖pξ w.ψ ((q' : ℂ), (t : ℂ))‖)
    (hgq' : ‖w.ψ ((q' : ℂ), (t : ℂ))‖ < ‖pξ w.ψ ((q' : ℂ), (t : ℂ))‖ ^ 2 / (32 * 48)) :
    b0 / 192 ≤ |q - q'| := by
  obtain ⟨ℓ, hℓ, hm, ha⟩ := w.adm_arc ht hb0 hq hcq hbq hgq
  obtain ⟨ℓ', hℓ', hm', ha'⟩ := w.adm_arc ht hb0 hq' hcq' hbq' hgq'
  have hl0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hl0' : 0 < ℓ' := lt_of_lt_of_le (by positivity) hℓ'
  have := disjoint_arcs hne (localMin_of_arcs hl0 hm ha) (localMin_of_arcs hl0' hm' ha') hm ha hm' ha'
  exact hℓ.trans ((le_max_left _ _).trans this)

/-- The admissible minima at a real time. -/
def admSet (t b0 : ℝ) : Set ℝ :=
  {q | |q| ≤ 1 / 8 ∧ (star (w.ψ ((q : ℂ), (t : ℂ))) * pξ w.ψ ((q : ℂ), (t : ℂ))).re = 0 ∧
    b0 ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ∧
    ‖w.ψ ((q : ℂ), (t : ℂ))‖ < ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ^ 2 / (32 * 48)}

lemma admSet_card {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) {b0 : ℝ} (hb0 : 0 < b0)
    {S : Finset ℝ} (hS : ∀ q ∈ S, q ∈ w.admSet t b0) : (S.card : ℝ) ≤ 1 + 192 / b0 := by
  have := card_le_of_sep (c := -(1 / 8)) (δ := b0 / 192) (by positivity) (fun q hq => by
    have := (hS q hq).1; rw [abs_le] at this; exact ⟨this.1, by linarith [this.2]⟩)
    (fun q hq q' hq' hne => w.adm_sep ht hb0 hne (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2 (hS q' hq').1 (hS q' hq').2.1 (hS q' hq').2.2.1 (hS q' hq').2.2.2)
  rwa [one_div_div] at this

lemma admSet_finite {t : ℝ} (ht : (t : ℂ) ∈ ball (0 : ℂ) w.T) {b0 : ℝ} (hb0 : 0 < b0) :
    (w.admSet t b0).Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈1 + 192 / b0⌉₊ + 1)
  have := w.admSet_card ht hb0 (S := S) hS
  rw [hcard] at this
  push_cast at this
  linarith [Nat.le_ceil (1 + 192 / b0)]

/-- The normalising rotation `c₀ = -i d/ψ(q, t)`. -/
noncomputable def cn (t q : ℝ) : ℂ :=
  -Complex.I * (‖w.ψ ((q : ℂ), (t : ℂ))‖ : ℂ) / w.ψ ((q : ℂ), (t : ℂ))

lemma memQT {t q : ℝ} (h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4) : ((q : ℂ), (t : ℂ)) ∈ Upoly w.T := by
  have hT := w.T_pos
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [h.2]
  · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [h.1]

lemma cn_norm {t q : ℝ} (h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4) : ‖w.cn t q‖ = 1 := by
  have hψ0 := (w.W4 q t (w.memQT h)).1
  have hd : 0 < ‖w.ψ ((q : ℂ), (t : ℂ))‖ := norm_pos_iff.2 hψ0
  simp only [cn, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd, one_mul]
  exact div_self hd.ne'

/-- A chosen recentring at `(q, t)` with the normalising rotation. -/
noncomputable def recAt {t q : ℝ} (h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4) : RecData w :=
  Classical.choose (w.exists_recData h.1 h.2 (w.cn_norm h))

lemma recAt_spec {t q : ℝ} (h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4) :
    (w.recAt h).σ0 = t ∧ (w.recAt h).q = q ∧ (w.recAt h).c0 = w.cn t q :=
  Classical.choose_spec (w.exists_recData h.1 h.2 (w.cn_norm h))

/-- The arclength weighted dissipation of the near-miss at `(q, t)` (range threshold `θ`). -/
noncomputable def IIval (θ t q : ℝ) : ℝ :=
  if h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4 then
    ∫ s in (-(NormWindow.lamR * max (log (1 / (NormWindow.lamR
          * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖))
          * (NormWindow.lamR * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖)
          / (NormWindow.lamR ^ 2 * ‖pξ w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖
            / (w.ν (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))).re))
        (2 * (NormWindow.lamR * θ) / (NormWindow.lamR ^ 2
          * ‖pξ w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖
          / (w.ν (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))).re))))..(NormWindow.lamR * max
        (log (1 / (NormWindow.lamR * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖))
          * (NormWindow.lamR * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖)
          / (NormWindow.lamR ^ 2 * ‖pξ w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖
            / (w.ν (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))).re))
        (2 * (NormWindow.lamR * θ) / (NormWindow.lamR ^ 2
          * ‖pξ w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖
          / (w.ν (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))).re))),
      iiInt (w.recAt h).ψa (w.recAt h).ψa1 s
  else 0

/-- The arclength Dirichlet term of the near-miss at `(q, t)` (horizon exponent `C`). -/
noncomputable def Dval (C t q : ℝ) : ℝ :=
  if h : |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4 then
    ∫ s in (-(NormWindow.lamR * (exp 1 * √(√(NormWindow.lamR
          * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖) * Γ ^ (-C)))))..(NormWindow.lamR
        * (exp 1 * √(√(NormWindow.lamR * ‖w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖)
          * Γ ^ (-C)))), (w.recAt h).dirA s
  else 0

/-- **A deficit** at `(q, t)`: an admissible near-miss (`|t| ≤ T̂/8`, `|q| ≤ 1/8`, critical,
slope `≥ Γ^{-P}`, gap `< θ`) whose weighted dissipation exceeds its Dirichlet term by more than
the allowed loss `(8P + 4C + 9) b log Γ` (`b` the arclength slope). -/
def deficitAt (P C θ t q : ℝ) : Prop :=
  |t| ≤ w.T / 8 ∧ |q| ≤ 1 / 8 ∧
    (star (w.ψ ((q : ℂ), (t : ℂ))) * pξ w.ψ ((q : ℂ), (t : ℂ))).re = 0 ∧
    Γ ^ (-P) ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ∧ ‖w.ψ ((q : ℂ), (t : ℂ))‖ < θ ∧
    (8 * P + 4 * C + 9) * (‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (w.ν ((q : ℂ), (t : ℂ))).re) * log Γ
      < w.IIval θ t q - w.Dval C t q

lemma half_of_eighth {t q : ℝ} (ht : |t| ≤ w.T / 8) (hq : |q| ≤ 1 / 8) :
    |t| ≤ w.T / 4 ∧ |q| ≤ 1 / 4 := ⟨by linarith [w.T_pos], by linarith⟩

/-- `Γ` bookkeeping for a deficit. -/
lemma gamma_facts {P C N : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hΓ : 1e27 ≤ Γ) :
    Γ ^ (-N) ≤ Γ ^ (-(2 * P)) / 1536 ∧ 4 * Γ ^ (-C) ≤ Γ ^ (-(2 * P)) := by
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : 1 ≤ Γ := by linarith
  have hstep : ∀ x : ℝ, Γ ^ (-(x + 1)) ≤ Γ ^ (-x) / 1536 := fun x => by
    rw [← rp_mul hΓ0, rp_one hΓ0]
    have := Real.rpow_pos_of_pos hΓ0 (-x)
    rw [mul_one_div, div_le_div_iff₀ hΓ0 (by norm_num)]
    nlinarith
  refine ⟨(rp_anti hΓ1 (by linarith)).trans (hstep _), ?_⟩
  have := (rp_anti (x := 2 * P + 1) hΓ1 (by linarith : 2 * P + 1 ≤ C)).trans (hstep (2 * P))
  have := Real.rpow_pos_of_pos hΓ0 (-(2 * P))
  linarith

/-- A deficit with gap `≤ θk` opens fast at the gap level `θk`. -/
theorem deficit_fast_k {P C N θ θk t q : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C)
    (hN : 2 * C + 2 ≤ N) (hΓ : 1e27 ≤ Γ) (hθN : θ ≤ Γ ^ (-N)) (hdef : w.deficitAt P C θ t q)
    (hk : ‖w.ψ ((q : ℂ), (t : ℂ))‖ ≤ θk) (hθk : θk ≤ θ) :
    w.FastNM (Γ ^ (-C)) θk (Γ ^ (-C)) t := by
  obtain ⟨ht, hq, hcrit, hb, hgap, hX⟩ := hdef
  have h := w.half_of_eighth ht hq
  obtain ⟨h1, h2, h3⟩ := w.recAt_spec h
  have hΓ0 : 0 < Γ := by linarith
  obtain ⟨g1, g2⟩ := gamma_facts (Γ := Γ) (N := N) hP hC hN hΓ
  have hp := w.memQT h
  have hb2 : Γ ^ (-(2 * P)) ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ^ 2 := by
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hΓ0 _).le hb 2
    rwa [rp_pow hΓ0] at this
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hgap.le
  have hmorse := w.morse_bound (x := q) (t := t) (by linarith) hp (by
    have : ‖w.ψ ((q : ℂ), (t : ℂ))‖ ≤ Γ ^ (-N) := hgap.le.trans hθN
    linarith)
  have hres := (w.recAt h).deficit_NM (P := P) (C := C) (N := N) (A0 := Γ ^ (-C)) (θ := θk)
    (θr := θ) hP hC hN hΓ (by rw [h2]; linarith)
    (by rw [h1, h2]; exact (w.crit_iff hp).2 hcrit) le_rfl
    (by rw [h1, h2]; linarith) (by rw [h1, h2]; exact hb) (by rw [h1, h2]; exact hk)
    (hθk.trans hθN) hθ0 hθN (by rw [h3, h1, h2]; rfl)
    (by
      have e : (8 * P + 4 * C + 9) * (‖pξ w.ψ (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))‖
          / (w.ν (((w.recAt h).q : ℂ), ((w.recAt h).σ0 : ℂ))).re) * log Γ
          = (8 * P + 4 * C + 9) * (‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (w.ν ((q : ℂ), (t : ℂ))).re)
            * log Γ := by rw [h1, h2]
      rw [e]
      have := hX
      simp only [IIval, Dval, dif_pos h] at this
      exact this)
  rwa [h1] at hres

/-- The weighted dissipation of a deficit with gap in `(θk/2, θk]`. -/
theorem II_le_k {P C N θ θk t q : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C)
    (hN : 2 * C + 2 ≤ N) (hΓ : 1e27 ≤ Γ) (hθN : θ ≤ Γ ^ (-N)) (hdef : w.deficitAt P C θ t q)
    (hθk0 : 0 < θk) (hk : θk / 2 < ‖w.ψ ((q : ℂ), (t : ℂ))‖) :
    w.IIval θ t q ≤ 8 * (6 * log (2 / (NormWindow.lamR * θk)) + 6.75) := by
  obtain ⟨ht, hq, hcrit, hb, hgap, hX⟩ := hdef
  have h := w.half_of_eighth ht hq
  obtain ⟨h1, h2, h3⟩ := w.recAt_spec h
  have hp := w.memQT h
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hgap.le
  have hII := (w.recAt h).II_NM_le (P := P) (C := C) (N := N) (θ := θ) (θr := θ) hP hC hN hΓ
    (by rw [h2]; linarith) (by rw [h1, h2]; exact (w.crit_iff hp).2 hcrit)
    (by rw [h1, h2]; exact hb) (by rw [h1, h2]; exact hgap.le) hθN hθ0 hθN (by rw [h3, h1, h2]; rfl)
  rw [IIval, dif_pos h]
  refine hII.trans ?_
  rw [h1, h2]
  have hl := RecData.lamR_pos
  have hd0 : 0 < ‖w.ψ ((q : ℂ), (t : ℂ))‖ := norm_pos_iff.2 (w.W4 q t hp).1
  have hν34 : 3 / 4 < (w.ν ((q : ℂ), (t : ℂ))).re := by
    have h1' := w.nu_sub_one_lt (ξ := (q : ℂ)) (σ := (t : ℂ)) hp
    have h2' := Complex.abs_re_le_norm (w.ν ((q : ℂ), (t : ℂ)) - 1)
    rw [Complex.sub_re, Complex.one_re] at h2'
    rw [abs_le] at h2'; linarith [h2'.1]
  have hb6 : ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ≤ 6 :=
    w.dpsi_le (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith) hp.2
  have hr8 : ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (w.ν ((q : ℂ), (t : ℂ))).re ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr0 : 0 ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (w.ν ((q : ℂ), (t : ℂ))).re :=
    div_nonneg (norm_nonneg _) (by linarith)
  have hlog : log (1 / (NormWindow.lamR * ‖w.ψ ((q : ℂ), (t : ℂ))‖))
      ≤ log (2 / (NormWindow.lamR * θk)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlog0 : 0 ≤ log (1 / (NormWindow.lamR * ‖w.ψ ((q : ℂ), (t : ℂ))‖)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have : ‖w.ψ ((q : ℂ), (t : ℂ))‖ ≤ 1 := by
      have := w.W2ψ _ hp
      have : θ ≤ 1 := hθN.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
        have : 0 ≤ N := by linarith
        linarith))
      linarith
    have : NormWindow.lamR ≤ 1 := by rw [NormWindow.lamR]; norm_num
    nlinarith
  calc ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ / (w.ν ((q : ℂ), (t : ℂ))).re
        * (6 * log (1 / (NormWindow.lamR * ‖w.ψ ((q : ℂ), (t : ℂ))‖)) + 6.75)
      ≤ 8 * (6 * log (1 / (NormWindow.lamR * ‖w.ψ ((q : ℂ), (t : ℂ))‖)) + 6.75) :=
        mul_le_mul_of_nonneg_right hr8 (by positivity)
    _ ≤ 8 * (6 * log (2 / (NormWindow.lamR * θk)) + 6.75) := by gcongr

omit w in
/-- Every positive gap below `θ` lies in a dyadic level `(θ/2^{k+1}, θ/2^k]`. -/
lemma exists_level {θ d : ℝ} (hd : 0 < d) (hdθ : d < θ) :
    ∃ k : ℕ, θ / 2 ^ (k + 1) < d ∧ d ≤ θ / 2 ^ k := by
  classical
  have hθ : 0 < θ := hd.trans hdθ
  have hex : ∃ k : ℕ, θ / 2 ^ (k + 1) < d := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (θ / d) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; exact hdθ.le
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    push_neg at this
    rw [hj]; exact this

/-- The fast-opening sets at the dyadic gap levels. -/
def fastSet (C θ : ℝ) (k : ℕ) : Set ℝ :=
  {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM (Γ ^ (-C)) (θ / 2 ^ k) (Γ ^ (-C)) σ}

/-- **The measurable majorant of the deficits at one time**: `(1 + 192Γ^P) ∑_k V_k 1_{E_k}`,
`E_k` (a measurable hull of) the fast openings at gap level `θ/2^k`. -/
noncomputable def defMaj (P C θ t : ℝ) : ENNReal :=
  ENNReal.ofReal (1 + 192 * Γ ^ P) * ∑' k : ℕ,
    ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
      * (toMeasurable volume (w.fastSet C θ k)).indicator 1 t

lemma measurable_defMaj (P C θ : ℝ) : Measurable (w.defMaj P C θ) := by
  unfold defMaj
  refine Measurable.const_mul (Measurable.tsum fun k => ?_) _
  exact (measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul _

/-- **The deficits at one time are bounded by the majorant.** -/
lemma deficit_pointwise {P C N θ : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hθ0 : 0 < θ) (hθN : θ ≤ Γ ^ (-N)) (t : ℝ) :
    (∑' q : {q : ℝ // w.deficitAt P C θ t q}, ENNReal.ofReal (w.IIval θ t q)) ≤ w.defMaj P C θ t := by
  classical
  have hT := w.T_pos
  have hΓ0 : 0 < Γ := by linarith
  set V : ℕ → ENNReal := fun k =>
    ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75)) with hV
  set E : ℕ → Set ℝ := fun k => w.fastSet C θ k with hE
  set G : ℝ → ENNReal := fun t => ∑' k, V k * (toMeasurable volume (E k)).indicator 1 t with hG
  set K := ENNReal.ofReal (1 + 192 * Γ ^ P) with hK
  show _ ≤ K * G t
  obtain ⟨g1, -⟩ := gamma_facts (Γ := Γ) (N := N) hP hC hN hΓ
  have hgP : 0 < Γ ^ (-P) := Real.rpow_pos_of_pos hΓ0 _
  have hGP : Γ ^ (-P) * Γ ^ P = 1 := by rw [← Real.rpow_add hΓ0]; simp
  set S := {q : ℝ | w.deficitAt P C θ t q}
  rcases S.eq_empty_or_nonempty with hS | ⟨q0, hq0⟩
  · have : IsEmpty {q : ℝ // w.deficitAt P C θ t q} := ⟨fun q => by
      have : (q : ℝ) ∈ S := q.2
      rw [hS] at this; exact this⟩
    simp
  have ht : (t : ℂ) ∈ ball (0 : ℂ) w.T := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [hq0.1]
  have hsub : S ⊆ w.admSet t (Γ ^ (-P)) := fun q hq => by
    obtain ⟨-, hq, hcrit, hb, hgap, -⟩ := hq
    refine ⟨hq, hcrit, hb, ?_⟩
    have hb2 : Γ ^ (-(2 * P)) ≤ ‖pξ w.ψ ((q : ℂ), (t : ℂ))‖ ^ 2 := by
      have := pow_le_pow_left₀ hgP.le hb 2
      rwa [rp_pow hΓ0] at this
    have : ‖w.ψ ((q : ℂ), (t : ℂ))‖ < Γ ^ (-(2 * P)) / 1536 := lt_of_lt_of_le hgap (hθN.trans g1)
    linarith
  have hfin : S.Finite := (w.admSet_finite ht hgP).subset hsub
  haveI : Fintype {q : ℝ // w.deficitAt P C θ t q} := hfin.fintype
  -- each term is at most `G t`
  have hterm : ∀ q : {q : ℝ // w.deficitAt P C θ t q}, ENNReal.ofReal (w.IIval θ t q) ≤ G t := by
    intro q
    have hdq := q.2
    have hp := w.memQT (w.half_of_eighth hdq.1 hdq.2.1)
    have hd0 : 0 < ‖w.ψ (((q : ℝ) : ℂ), (t : ℂ))‖ := norm_pos_iff.2 (w.W4 q t hp).1
    obtain ⟨k, hk1, hk2⟩ := exists_level hd0 hdq.2.2.2.2.1
    have hθk : θ / 2 ^ k ≤ θ := div_le_self hθ0.le (one_le_pow₀ (by norm_num))
    have hII := w.II_le_k (θk := θ / 2 ^ k) hP hC hN hΓ hθN hdq (by positivity) (by
      rw [div_div, ← pow_succ]; exact hk1)
    have hF := w.deficit_fast_k hP hC hN hΓ hθN hdq hk2 hθk
    have hmem : t ∈ toMeasurable volume (E k) :=
      subset_toMeasurable _ _ ⟨⟨by linarith [(abs_le.1 hdq.1).1], (abs_le.1 hdq.1).2⟩, hF⟩
    calc ENNReal.ofReal (w.IIval θ t q) ≤ V k := ENNReal.ofReal_le_ofReal hII
      _ = V k * (toMeasurable volume (E k)).indicator 1 t := by
          rw [Set.indicator_of_mem hmem]; simp
      _ ≤ G t := le_tsum (f := fun k => V k * (toMeasurable volume (E k)).indicator 1 t) k
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => hterm q).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have hcard : (Fintype.card {q : ℝ // w.deficitAt P C θ t q} : ℝ) ≤ 1 + 192 * Γ ^ P := by
    have := w.admSet_card ht hgP (S := hfin.toFinset) (fun q hq => hsub (hfin.mem_toFinset.1 hq))
    rw [Set.Finite.card_toFinset] at this
    have e : 192 / Γ ^ (-P) = 192 * Γ ^ P := by
      rw [div_eq_iff hgP.ne', mul_assoc, mul_comm (Γ ^ P), hGP, mul_one]
    rw [e] at this
    have hc : Fintype.card {q : ℝ // w.deficitAt P C θ t q} = Fintype.card ↑S := rfl
    rwa [hc]
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

lemma defMaj_integral (P C θ : ℝ) :
    ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), w.defMaj P C θ t
      ≤ ENNReal.ofReal (1 + 192 * Γ ^ P) * ∑' k : ℕ,
          ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
          * volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM (Γ ^ (-C)) (θ / 2 ^ k) (Γ ^ (-C)) σ} := by
  set V : ℕ → ENNReal := fun k =>
    ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75)) with hV
  set E : ℕ → Set ℝ := fun k => w.fastSet C θ k with hE
  set K := ENNReal.ofReal (1 + 192 * Γ ^ P) with hK
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  show ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), K * ∑' k, V k * (toMeasurable volume (E k)).indicator 1 t
    ≤ K * ∑' k, V k * volume (E k)
  rw [lintegral_const_mul' _ _ hK]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_tsum (f := fun k t => V k * (toMeasurable volume (E k)).indicator 1 t)
    (fun k => ((measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul _).aemeasurable)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
    lintegral_indicator_one (measurableSet_toMeasurable _ _)]
  refine mul_le_mul' le_rfl ?_
  calc (volume.restrict (Icc (-(w.T / 8)) (w.T / 8))) (toMeasurable volume (E k))
      ≤ volume (toMeasurable volume (E k)) := Measure.restrict_le_self _
    _ = volume (E k) := measure_toMeasurable _

/-- **`prop:deficit` in integral form**, on a normalised window. The weighted dissipation of all
the deficits, integrated over `|σ| ≤ T̂/8`, is at most `(1 + 192 Γ^P)` (the number of admissible
minima) times `∑_k V_k · |{fast openings at gap level θ/2^k}|`, `V_k` the static bound at that
level. The measures are bounded by `deficit_window`. -/
theorem deficit_integral {P C N θ : ℝ} (hP : 0 ≤ P) (hC : 4 * P + 7 ≤ C) (hN : 2 * C + 2 ≤ N)
    (hΓ : 1e27 ≤ Γ) (hθ0 : 0 < θ) (hθN : θ ≤ Γ ^ (-N)) :
    ∫⁻ t in Icc (-(w.T / 8)) (w.T / 8), ∑' q : {q : ℝ // w.deficitAt P C θ t q},
        ENNReal.ofReal (w.IIval θ t q)
      ≤ ENNReal.ofReal (1 + 192 * Γ ^ P) * ∑' k : ℕ,
          ENNReal.ofReal (8 * (6 * log (2 / (NormWindow.lamR * (θ / 2 ^ k))) + 6.75))
          * volume {σ ∈ Icc (-(w.T / 8)) (w.T / 8) | w.FastNM (Γ ^ (-C)) (θ / 2 ^ k) (Γ ^ (-C)) σ} :=
  (lintegral_mono fun t => w.deficit_pointwise hP hC hN hΓ hθ0 hθN t).trans (w.defMaj_integral P C θ)

end NormWindow

end Untwisting
