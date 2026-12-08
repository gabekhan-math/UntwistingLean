import UntwistingLean.TwoVar

/-!
# `lem:scaling`: a patch of the flow normalises to a window

A `Patch` is the complexified intrinsic system of the flow (`lem:intrinsic`, with `η = 1`)
on a polydisc `D(x_c, w) × D(t_c, w² T̂)` around a real point, in a material coordinate that is
arclength at time `t_c` (`ν(·, t_c) = 1`) and the gauge `ϖ(x_c, ·) = 0`, with
`|ψ|, |ψ*| ≤ 3ε`. `Patch.window` is the normalisation of `lem:scaling`,
`ψ̂(ξ, σ) = ε⁻¹ ψ(x_c + wξ, t_c + w²σ)`, `ν̂ = ν(…)`, `ϖ̂ = ε⁻² ϖ(…)`: a normalised window with
`η = ε² w²`.
-/

open Metric Set Filter Topology

namespace Untwisting

/-- The polydisc `D(x_c, w) × D(t_c, w² T̂)`. -/
noncomputable def Ppoly (xc tc w T : ℝ) : Set (ℂ × ℂ) := ball (xc : ℂ) w ×ˢ ball (tc : ℂ) (w ^ 2 * T)

lemma isOpen_Ppoly (xc tc w T : ℝ) : IsOpen (Ppoly xc tc w T) := isOpen_ball.prod isOpen_ball

/-- An unnormalised complexified patch of the flow (the hypotheses of `lem:scaling`). -/
structure Patch (Γ : ℝ) where
  (xc tc ε w T : ℝ)
  (ψ ψs ν ϖ : ℂ × ℂ → ℂ)
  hε : 0 < ε
  hw : 0 < w
  hΓ : 2 ≤ Γ
  hη1 : ε ^ 2 * w ^ 2 ≤ 1
  hT0 : 1 / (300 * Real.log Γ) ≤ T
  hT1 : T ≤ 1
  hηT : ε ^ 2 * w ^ 2 * T ≤ 1 / 45
  aψ : AnalyticOnNhd ℂ ψ (Ppoly xc tc w T)
  aψs : AnalyticOnNhd ℂ ψs (Ppoly xc tc w T)
  aν : AnalyticOnNhd ℂ ν (Ppoly xc tc w T)
  aϖ : AnalyticOnNhd ℂ ϖ (Ppoly xc tc w T)
  W1ψ : ∀ p ∈ Ppoly xc tc w T, ψs p = starRingEnd ℂ (ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2))
  W1ν : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T → (ν (x, t)).im = 0
  W1ϖ : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T → (ϖ (x, t)).im = 0
  W2ψ : ∀ p ∈ Ppoly xc tc w T, ‖ψ p‖ ≤ 3 * ε
  W2ψs : ∀ p ∈ Ppoly xc tc w T, ‖ψs p‖ ≤ 3 * ε
  W2ν : ∀ x ∈ ball (xc : ℂ) w, ν (x, tc) = 1
  W2ϖ : ∀ t ∈ ball (tc : ℂ) (w ^ 2 * T), ϖ (xc, t) = 0
  W3ψ : ∀ p ∈ Ppoly xc tc w T, pσ ψ p = (ν p)⁻¹ ^ 2 * pξ (pξ ψ) p - (ν p)⁻¹ ^ 3 * pξ ν p * pξ ψ p
    + (ψ p * ψs p + Complex.I * ϖ p) * ψ p
  W3ν : ∀ p ∈ Ppoly xc tc w T, pσ ν p = -(ψ p * ψs p * ν p)
  W3ϖ : ∀ p ∈ Ppoly xc tc w T, pξ ϖ p = (ψs p * pξ ψ p - ψ p * pξ ψs p) / (2 * Complex.I)
  W4 : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Ppoly xc tc w T →
    ψ (x, t) ≠ 0 ∧ 0 < (star (ψ (x, t)) * pξ ψ (x, t)).im

namespace Patch
variable {Γ : ℝ} (P : Patch Γ)

/-- The polydisc of the patch. -/
noncomputable abbrev U : Set (ℂ × ℂ) := Ppoly P.xc P.tc P.w P.T

/-- The affine map `(ξ, σ) ↦ (x_c + wξ, t_c + w²σ)`. -/
noncomputable def A (p : ℂ × ℂ) : ℂ × ℂ := ((P.xc : ℂ) + P.w * p.1, (P.tc : ℂ) + (P.w : ℂ) ^ 2 * p.2)

lemma T_pos : 0 < P.T := by
  have h1 : 0 < Real.log Γ := Real.log_pos (by linarith [P.hΓ])
  exact lt_of_lt_of_le (by positivity) P.hT0

lemma A_mem {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) : P.A p ∈ P.U := by
  have hw := P.hw
  obtain ⟨h1, h2⟩ := hp
  rw [mem_ball, dist_zero_right] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, A, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw]
    nlinarith
  · rw [mem_ball, dist_eq_norm, A, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw]
    have : 0 < P.w ^ 2 := by positivity
    nlinarith

lemma analytic_A : AnalyticOnNhd ℂ P.A univ := by
  intro p _
  exact (analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).prod
    (analyticAt_const.add (analyticAt_const.mul analyticAt_snd))

lemma comp_an {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) (c : ℂ) :
    AnalyticOnNhd ℂ (fun q => c * G (P.A q)) (Upoly P.T) := fun q hq =>
  analyticAt_const.mul ((hG _ (P.A_mem hq)).comp (f := P.A) (P.analytic_A q (mem_univ q)))

/-- Chain rule in space: `∂_ξ (c G∘A) = c w ∂_x G ∘ A`. -/
lemma pξ_comp {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) (c : ℂ) {p : ℂ × ℂ}
    (hp : p ∈ Upoly P.T) : pξ (fun q => c * G (P.A q)) p = c * P.w * pξ G (P.A p) := by
  obtain ⟨ξ, σ⟩ := p
  have hA := P.A_mem hp
  have h1 := hasDerivAt_slice_ξ' hG (z := (P.A (ξ, σ)).1) (s := (P.A (ξ, σ)).2) hA
  have h2 : HasDerivAt (fun z : ℂ => (P.xc : ℂ) + P.w * z) (P.w : ℂ) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (P.w : ℂ)).const_add (P.xc : ℂ)
  have h3 := (h1.comp ξ h2).const_mul c
  have h4 := hasDerivAt_slice_ξ' (P.comp_an hG c) hp
  rw [h4.unique h3]
  simp only [A]; ring

/-- Chain rule in time: `∂_σ (c G∘A) = c w² ∂_t G ∘ A`. -/
lemma pσ_comp {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) (c : ℂ) {p : ℂ × ℂ}
    (hp : p ∈ Upoly P.T) : pσ (fun q => c * G (P.A q)) p = c * (P.w : ℂ) ^ 2 * pσ G (P.A p) := by
  obtain ⟨ξ, σ⟩ := p
  have hA := P.A_mem hp
  have h1 := hasDerivAt_slice_σ' hG (z := (P.A (ξ, σ)).1) (s := (P.A (ξ, σ)).2) hA
  have h2 : HasDerivAt (fun s : ℂ => (P.tc : ℂ) + (P.w : ℂ) ^ 2 * s) ((P.w : ℂ) ^ 2) σ := by
    simpa using ((hasDerivAt_id σ).const_mul ((P.w : ℂ) ^ 2)).const_add (P.tc : ℂ)
  have h3 := (h1.comp σ h2).const_mul c
  have h4 := hasDerivAt_slice_σ' (P.comp_an hG c) hp
  rw [h4.unique h3]
  simp only [A]; ring

lemma pξ_comp1 {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ (fun q => G (P.A q)) p = P.w * pξ G (P.A p) := by
  simpa using P.pξ_comp hG 1 hp

lemma pσ_comp1 {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pσ (fun q => G (P.A q)) p = (P.w : ℂ) ^ 2 * pσ G (P.A p) := by
  simpa using P.pσ_comp hG 1 hp

lemma comp_an1 {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) :
    AnalyticOnNhd ℂ (fun q => G (P.A q)) (Upoly P.T) := by
  simpa using P.comp_an hG 1

/-- The second space derivative through `A`. -/
lemma pξpξ_comp {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G P.U) (c : ℂ) {p : ℂ × ℂ}
    (hp : p ∈ Upoly P.T) :
    pξ (pξ (fun q => c * G (P.A q))) p = c * P.w * P.w * pξ (pξ G) (P.A p) := by
  rw [pξ_congr (isOpen_Upoly P.T) (G := fun q => (c * P.w) * pξ G (P.A q))
    (fun q hq => P.pξ_comp hG c hq) p hp]
  rw [P.pξ_comp (anξ hG) _ hp]

lemma conj_A (p : ℂ × ℂ) :
    (starRingEnd ℂ (P.A p).1, starRingEnd ℂ (P.A p).2) = P.A (starRingEnd ℂ p.1, starRingEnd ℂ p.2) := by
  simp [A, map_add, map_mul, Complex.conj_ofReal]

lemma A_real (x t : ℝ) :
    P.A ((x : ℂ), (t : ℂ)) = (((P.xc + P.w * x : ℝ) : ℂ), ((P.tc + P.w ^ 2 * t : ℝ) : ℂ)) := by
  simp [A]

/-- The normalised functions of `lem:scaling`. -/
noncomputable def ψh (q : ℂ × ℂ) : ℂ := (P.ε : ℂ)⁻¹ * P.ψ (P.A q)
noncomputable def ψsh (q : ℂ × ℂ) : ℂ := (P.ε : ℂ)⁻¹ * P.ψs (P.A q)
noncomputable def νh (q : ℂ × ℂ) : ℂ := P.ν (P.A q)
noncomputable def ϖh (q : ℂ × ℂ) : ℂ := ((P.ε : ℂ) ^ 2)⁻¹ * P.ϖ (P.A q)

lemma ε_ne : (P.ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.hε.ne'
lemma w_ne : (P.w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 P.hw.ne'

lemma pσψh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pσ P.ψh p = (P.ε : ℂ)⁻¹ * (P.w : ℂ) ^ 2 * pσ P.ψ (P.A p) := P.pσ_comp P.aψ _ hp
lemma pξψh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ P.ψh p = (P.ε : ℂ)⁻¹ * P.w * pξ P.ψ (P.A p) := P.pξ_comp P.aψ _ hp
lemma pξψsh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ P.ψsh p = (P.ε : ℂ)⁻¹ * P.w * pξ P.ψs (P.A p) := P.pξ_comp P.aψs _ hp
lemma pξpξψh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ (pξ P.ψh) p = (P.ε : ℂ)⁻¹ * P.w * P.w * pξ (pξ P.ψ) (P.A p) := P.pξpξ_comp P.aψ _ hp
lemma pξνh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ P.νh p = P.w * pξ P.ν (P.A p) := P.pξ_comp1 P.aν hp
lemma pσνh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pσ P.νh p = (P.w : ℂ) ^ 2 * pσ P.ν (P.A p) := P.pσ_comp1 P.aν hp
lemma pξϖh {p : ℂ × ℂ} (hp : p ∈ Upoly P.T) :
    pξ P.ϖh p = ((P.ε : ℂ) ^ 2)⁻¹ * P.w * pξ P.ϖ (P.A p) := P.pξ_comp P.aϖ _ hp

set_option maxHeartbeats 4000000 in
/-- **lem:scaling**: the normalisation of a patch is a normalised window with `η = ε² w²`. -/
noncomputable def window : NormWindow Γ where
  η := P.ε ^ 2 * P.w ^ 2
  T := P.T
  ψ := P.ψh
  ψs := P.ψsh
  ν := P.νh
  ϖ := P.ϖh
  hΓ := P.hΓ
  hη0 := by positivity
  hη1 := P.hη1
  hT0 := P.hT0
  hT1 := P.hT1
  hηT := P.hηT
  aψ := P.comp_an P.aψ _
  aψs := P.comp_an P.aψs _
  aν := P.comp_an1 P.aν
  aϖ := P.comp_an P.aϖ _
  W1ψ := fun p hp => by
    simp only [ψsh, ψh]
    rw [P.W1ψ _ (P.A_mem hp), P.conj_A, map_mul, map_inv₀, Complex.conj_ofReal]
  W1ν := fun x t hp => by
    simp only [νh]; rw [P.A_real]
    exact P.W1ν _ _ (by rw [← P.A_real]; exact P.A_mem hp)
  W1ϖ := fun x t hp => by
    simp only [ϖh]; rw [P.A_real]
    have h := P.W1ϖ _ _ (by rw [← P.A_real]; exact P.A_mem hp)
    rw [Complex.mul_im, h]
    norm_num [Complex.inv_im, pow_two]
  W2ψ := fun p hp => by
    simp only [ψh]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hε,
      inv_mul_le_iff₀ P.hε]
    have := P.W2ψ _ (P.A_mem hp); linarith
  W2ψs := fun p hp => by
    simp only [ψsh]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hε,
      inv_mul_le_iff₀ P.hε]
    have := P.W2ψs _ (P.A_mem hp); linarith
  W2ν := fun ξ hξ => by
    have hm := (P.A_mem (⟨hξ, mem_ball_self P.T_pos⟩ : (ξ, (0 : ℂ)) ∈ Upoly P.T)).1
    simp only [νh, A, mul_zero, add_zero] at hm ⊢
    exact P.W2ν _ hm
  W2ϖ := fun σ hσ => by
    have hm := (P.A_mem (⟨mem_ball_self one_pos, hσ⟩ : ((0 : ℂ), σ) ∈ Upoly P.T)).2
    simp only [ϖh, A, mul_zero, add_zero] at hm ⊢
    rw [P.W2ϖ _ hm, mul_zero]
  W3ψ := fun p hp => by
    have hA := P.A_mem hp
    simp only [ψh, ψsh, νh, ϖh]
    rw [P.pσψh hp, P.pξpξψh hp, P.pξψh hp, P.pξνh hp, P.W3ψ _ hA]
    have := P.ε_ne
    push_cast
    field_simp
  W3ν := fun p hp => by
    have hA := P.A_mem hp
    simp only [ψh, ψsh, νh]
    rw [P.pσνh hp, P.W3ν _ hA]
    have := P.ε_ne
    push_cast
    field_simp
  W3ϖ := fun p hp => by
    have hA := P.A_mem hp
    simp only [ψh, ψsh]
    rw [P.pξϖh hp, P.pξψh hp, P.pξψsh hp, P.W3ϖ _ hA]
    have := P.ε_ne
    field_simp
  W4 := fun x t hp => by
    have hA := P.A_mem hp
    have hreal : P.A ((x : ℂ), (t : ℂ)) ∈ P.U := hA
    rw [P.A_real] at hreal
    obtain ⟨h1, h2⟩ := P.W4 _ _ hreal
    rw [← P.A_real] at h1 h2
    refine ⟨?_, ?_⟩
    · simp only [ψh]; exact mul_ne_zero (inv_ne_zero P.ε_ne) h1
    · rw [P.pξψh hp]
      simp only [ψh]
      have e : star ((P.ε : ℂ)⁻¹ * P.ψ (P.A ((x : ℂ), (t : ℂ))))
            * ((P.ε : ℂ)⁻¹ * P.w * pξ P.ψ (P.A ((x : ℂ), (t : ℂ))))
          = (((P.ε ^ 2)⁻¹ * P.w : ℝ) : ℂ)
            * (star (P.ψ (P.A ((x : ℂ), (t : ℂ)))) * pξ P.ψ (P.A ((x : ℂ), (t : ℂ)))) := by
        simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [e, Complex.im_ofReal_mul]
      have := P.hw; have := P.hε
      positivity

end Patch

end Untwisting
