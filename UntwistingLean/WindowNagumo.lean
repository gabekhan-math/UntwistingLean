import UntwistingLean.TwoVar
import UntwistingLean.NagumoInduction
import UntwistingLean.WindowBounds
import UntwistingLean.WindowHolo
import UntwistingLean.Recentre

/-!
# `thm:nagumo` in a window: the recursions from (W3)

At the central time `σ = 0` of a normalised window, `ν(·, 0) = 1` and `ϖ(0, ·) = 0` (W2). The time
derivatives `Q_G(l, z) = ∂_σ^l G(z, ·)|_{σ=0}` of `ψ, ψ*, ρ = ν^{-2}, ϖ` satisfy the recursions of
`nagumo_induction`; hence the Nagumo bounds hold on any disc `D(0, w)` on which `|ψ|, |ψ*| ≤ ε` at
time `0`, with `εw ≤ 1/6`.

The calculus is done on time slices (`Qs`): derivative in `z` (`hasDerivAt_Qs`, via
`∂_ξ ∂_σ^l = ∂_σ^l ∂_ξ`), the successor step through an evolution equation (`Qs_succ`), sums,
constant multiples, and the two- and three-factor Leibniz rules (`Qs_mul`, `Qs_mul3`).
-/

open Metric Set Filter Topology Nat Finset

namespace Untwisting

/-- The `l`-th time derivative at `σ = 0` of the slice of `G` through `z`. -/
noncomputable def Qs (G : ℂ × ℂ → ℂ) (l : ℕ) (z : ℂ) : ℂ := iteratedDeriv l (fun s => G (z, s)) 0

section
variable {T : ℝ} {G H K : ℂ × ℂ → ℂ} {z : ℂ}

lemma mem_U0 (hT : 0 < T) (hz : z ∈ ball (0 : ℂ) 1) : (z, (0 : ℂ)) ∈ Upoly T :=
  ⟨hz, mem_ball_self hT⟩

lemma Qs_eq (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs G l z = (pσ^[l] G) (z, 0) :=
  slice_iter (isOpen_Upoly T) hG l z 0 (mem_U0 hT hz)

lemma hasDerivAt_Qs (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (l : ℕ)
    (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt (Qs G l) (Qs (pξ G) l z) z := by
  have heq : Qs G l =ᶠ[𝓝 z] fun r => (pσ^[l] G) (r, 0) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun r hr => Qs_eq hT hG l hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  rw [Qs_eq hT (anξ hG) l hz, ← pξ_iter_comm (isOpen_Upoly T) hG l _ (mem_U0 hT hz)]
  exact hasDerivAt_slice_ξ' (anσ_iter hG l) (mem_U0 hT hz)

lemma deriv_Qs (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (l : ℕ)
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (Qs G l) z = Qs (pξ G) l z :=
  (hasDerivAt_Qs hT hG l hz).deriv

lemma deriv2_Qs (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (l : ℕ)
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (deriv (Qs G l)) z = Qs (pξ (pξ G)) l z := by
  have heq : deriv (Qs G l) =ᶠ[𝓝 z] Qs (pξ G) l :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun r hr => deriv_Qs hT hG l hr
  rw [heq.deriv_eq]
  exact deriv_Qs hT (anξ hG) l hz

lemma differentiableOn_Qs (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (l : ℕ) {w : ℝ}
    (hw : w ≤ 1) : DifferentiableOn ℂ (Qs G l) (ball 0 w) := fun r hr =>
  (hasDerivAt_Qs hT hG l (ball_subset_ball hw hr)).differentiableAt.differentiableWithinAt

lemma Qs_congr (hT : 0 < T) (h : ∀ q ∈ Upoly T, G q = H q) (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs G l z = Qs H l z := by
  have heq : (fun s => G (z, s)) =ᶠ[𝓝 0] fun s => H (z, s) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hT)) fun s hs => h _ ⟨hz, hs⟩
  exact heq.iteratedDeriv_eq l

/-- The successor step: if `∂_σ G = H` on the polydisc, then `Q_G(l+1) = Q_H(l)`. -/
lemma Qs_succ (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (h : ∀ q ∈ Upoly T, pσ G q = H q)
    (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) : Qs G (l + 1) z = Qs H l z := by
  unfold Qs
  rw [iteratedDeriv_succ']
  have heq : deriv (fun s => G (z, s)) =ᶠ[𝓝 0] fun s => H (z, s) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hT)) fun s hs => by
      show deriv (fun r => G (z, r)) s = H (z, s)
      rw [(hasDerivAt_slice_σ' hG (⟨hz, hs⟩ : (z, s) ∈ Upoly T)).deriv]; exact h _ ⟨hz, hs⟩
  exact heq.iteratedDeriv_eq l

lemma contDiffAt_slice (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (hz : z ∈ ball (0 : ℂ) 1)
    (n : ℕ) : ContDiffAt ℂ n (fun s => G (z, s)) 0 :=
  (analyticAt_slice_σ hG (mem_U0 hT hz)).contDiffAt

lemma Qs_add (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (hH : AnalyticOnNhd ℂ H (Upoly T))
    (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs (fun q => G q + H q) l z = Qs G l z + Qs H l z :=
  iteratedDeriv_fun_add (contDiffAt_slice hT hG hz l) (contDiffAt_slice hT hH hz l)

lemma Qs_sub (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (hH : AnalyticOnNhd ℂ H (Upoly T))
    (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs (fun q => G q - H q) l z = Qs G l z - Qs H l z :=
  iteratedDeriv_fun_sub (contDiffAt_slice hT hG hz l) (contDiffAt_slice hT hH hz l)

lemma Qs_const_mul (c : ℂ) (l : ℕ) : Qs (fun q => c * G q) l z = c * Qs G l z :=
  iteratedDeriv_const_mul_field c _

lemma Qs_mul (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (hH : AnalyticOnNhd ℂ H (Upoly T))
    (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs (fun q => G q * H q) l z = ∑ i ∈ range (l + 1), (l.choose i : ℂ) * Qs G i z * Qs H (l - i) z :=
  iteratedDeriv_fun_mul (contDiffAt_slice hT hG hz l) (contDiffAt_slice hT hH hz l)

lemma mco_eq {l a b : ℕ} (ha : a ≤ l) (hb : b ≤ l - a) :
    mco l a b = (l.choose a : ℂ) * ((l - a).choose b : ℂ) := by
  rw [mco]
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have h2 := Nat.choose_mul_factorial_mul_factorial hb
  have hl : l - a - b = l - a - b := rfl
  have hf : ∀ n, ((n ! : ℕ) : ℝ) ≠ 0 := fun n => by exact_mod_cast (factorial_pos n).ne'
  have e : (l ! : ℝ) / (a ! * b ! * (l - a - b)!) = (l.choose a : ℝ) * ((l - a).choose b : ℝ) := by
    rw [div_eq_iff (by have := hf a; have := hf b; have := hf (l - a - b); positivity)]
    have h1' : (l.choose a : ℝ) * a ! * (l - a)! = l ! := by exact_mod_cast h1
    have h2' : ((l - a).choose b : ℝ) * b ! * (l - a - b)! = (l - a)! := by exact_mod_cast h2
    rw [← h1', ← h2']; ring
  rw [e]; push_cast; ring

lemma Qs_mul3 (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T)) (hH : AnalyticOnNhd ℂ H (Upoly T))
    (hK : AnalyticOnNhd ℂ K (Upoly T)) (l : ℕ) (hz : z ∈ ball (0 : ℂ) 1) :
    Qs (fun q => G q * (H q * K q)) l z = ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      mco l a b * (Qs G a z * Qs H b z * Qs K (l - a - b) z) := by
  have hHK : AnalyticOnNhd ℂ (fun q => H q * K q) (Upoly T) := fun q hq => (hH q hq).mul (hK q hq)
  rw [Qs_mul hT hG hHK l hz]
  refine sum_congr rfl fun a ha => ?_
  have hal : a ≤ l := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [Qs_mul hT hH hK (l - a) hz, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hbl : b ≤ l - a := Nat.lt_succ_iff.1 (mem_range.1 hb)
  rw [mco_eq hal hbl, show l - a - b = l - a - b from rfl]
  ring

end

/-- Two holomorphic functions on `D(0, R)` that agree at real points agree everywhere. -/
lemma eqOn_of_real {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (h : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → f x = g x) :
    ∀ z ∈ ball (0 : ℂ) R, f z = g z := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set δ := min ε R / 2
    have hδ : 0 < δ := by positivity
    have hδε : δ < ε := by have := min_le_left ε R; simp only [δ]; linarith
    have hδR : δ < R := by have := min_le_right ε R; simp only [δ]; linarith
    have hn : ‖((δ : ℝ) : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    refine ⟨((δ : ℝ) : ℂ), hεU ⟨?_, ?_⟩, h δ ?_⟩
    · rw [mem_ball, _root_.dist_zero_right, hn]; exact hδε
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]; exact hδ.ne'
    · rw [mem_ball, _root_.dist_zero_right, hn]; exact hδR
  intro z hz
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected
    (mem_ball_self hR) hfreq hz

lemma conj_mem_ball {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : starRingEnd ℂ z ∈ ball (0 : ℂ) R := by
  rw [mem_ball, _root_.dist_zero_right] at hz ⊢; rwa [Complex.norm_conj]

/-- `conj ∘ f ∘ conj` is holomorphic where `f` is. -/
lemma analyticOnNhd_conj {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (ball 0 R) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_ball
  have hd := (hf _ (conj_mem_ball hz)).differentiableAt.hasDerivAt.conj_conj
  rw [Complex.conj_conj] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- Two-variable reflection: an analytic function on the polydisc that is real at real points
satisfies `G(z̄, s̄) = conj G(z, s)`. -/
theorem refl2 {G : ℂ × ℂ → ℂ} {T : ℝ} (hT : 0 < T) (hG : AnalyticOnNhd ℂ G (Upoly T))
    (hreal : ∀ x t : ℝ, ((x : ℂ), (t : ℂ)) ∈ Upoly T → (G (x, t)).im = 0) :
    ∀ p ∈ Upoly T, G (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (G p) := by
  -- step 1: real times
  have h1 : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) T → ∀ z ∈ ball (0 : ℂ) 1,
      G (starRingEnd ℂ z, t) = starRingEnd ℂ (G (z, t)) := by
    intro t ht z hz
    have hd : DifferentiableOn ℂ (fun ξ => G (ξ, t)) (ball ((0 : ℝ) : ℂ) 1) := by
      rw [Complex.ofReal_zero]
      exact fun ξ hξ => (hasDerivAt_slice_ξ' hG (⟨hξ, ht⟩ : (ξ, (t : ℂ)) ∈ Upoly T))
        |>.differentiableAt.differentiableWithinAt
    have := reflect_of_real (c := 0) (R := 1) one_pos hd
      (fun x hx => hreal x t ⟨by rwa [Complex.ofReal_zero] at hx, ht⟩)
    exact this z (by rwa [Complex.ofReal_zero])
  -- step 2: fix the space variable and continue in time
  intro p hp
  have hz := hp.1
  have hfa : AnalyticOnNhd ℂ (fun s => G (p.1, s)) (ball 0 T) := fun s hs =>
    analyticAt_slice_σ hG (⟨hz, hs⟩ : (p.1, s) ∈ Upoly T)
  have hga0 : AnalyticOnNhd ℂ (fun s => G (starRingEnd ℂ p.1, s)) (ball 0 T) := fun s hs =>
    analyticAt_slice_σ hG (⟨conj_mem_ball hz, hs⟩ : (starRingEnd ℂ p.1, s) ∈ Upoly T)
  have hga := analyticOnNhd_conj hga0
  have heq := eqOn_of_real hT hfa hga (fun x hx => by
    simp only [Complex.conj_ofReal]
    rw [h1 x hx _ hz, Complex.conj_conj]) p.2 hp.2
  rw [heq, Complex.conj_conj]

/-- Conjugation passes to `∂_σ`: if `Fs(p) = conj F(p̄)` then `∂_σ Fs(p) = conj ∂_σ F(p̄)`. -/
lemma pσ_conj' {F Fs : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T))
    (hFs : AnalyticOnNhd ℂ Fs (Upoly T))
    (h : ∀ p ∈ Upoly T, Fs p = starRingEnd ℂ (F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)))
    {p : ℂ × ℂ} (hp : p ∈ Upoly T) :
    pσ Fs p = starRingEnd ℂ (pσ F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) := by
  have hpc := conj_mem_Upoly hp
  have h1 := (hasDerivAt_slice_σ' hF hpc).conj_conj
  rw [Complex.conj_conj] at h1
  have h2 := hasDerivAt_slice_σ' hFs (show (p.1, p.2) ∈ Upoly T from hp)
  have heq : (fun s => Fs (p.1, s)) =ᶠ[𝓝 p.2]
      (starRingEnd ℂ ∘ (fun s => F (starRingEnd ℂ p.1, s)) ∘ starRingEnd ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hp.2] with s hs
    exact h _ ⟨hp.1, hs⟩
  exact h2.unique (h1.congr_of_eventuallyEq heq)

/-- Conjugation passes to `∂_ξ`. -/
lemma pξ_conj' {F Fs : ℂ × ℂ → ℂ} {T : ℝ} (hF : AnalyticOnNhd ℂ F (Upoly T))
    (hFs : AnalyticOnNhd ℂ Fs (Upoly T))
    (h : ∀ p ∈ Upoly T, Fs p = starRingEnd ℂ (F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)))
    {p : ℂ × ℂ} (hp : p ∈ Upoly T) :
    pξ Fs p = starRingEnd ℂ (pξ F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) := by
  have hpc := conj_mem_Upoly hp
  have h1 := (hasDerivAt_slice_ξ' hF hpc).conj_conj
  rw [Complex.conj_conj] at h1
  have h2 := hasDerivAt_slice_ξ' hFs (show (p.1, p.2) ∈ Upoly T from hp)
  have heq : (fun r => Fs (r, p.2)) =ᶠ[𝓝 p.1]
      (starRingEnd ℂ ∘ (fun r => F (r, starRingEnd ℂ p.2)) ∘ starRingEnd ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hp.1] with r hr
    exact h _ ⟨hr, hp.2⟩
  exact h2.unique (h1.congr_of_eventuallyEq heq)

/-- A self-reflecting function (`F(p̄) = conj F(p)`) in the form used by `pσ_conj'`, `pξ_conj'`. -/
lemma self_conj {F : ℂ × ℂ → ℂ} {T : ℝ}
    (h : ∀ p ∈ Upoly T, F (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (F p)) :
    ∀ p ∈ Upoly T, F p = starRingEnd ℂ (F (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) := by
  intro p hp; rw [h p hp, Complex.conj_conj]

namespace NormWindow
variable {Γ : ℝ} (w : NormWindow Γ)

/-- `ρ = ν^{-2}`. -/
noncomputable def rho (p : ℂ × ℂ) : ℂ := (w.ν p)⁻¹ ^ 2

lemma nu_ne {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) : w.ν p ≠ 0 := by
  intro h; have := (w.nu_bounds hp).1; rw [h, norm_zero] at this; norm_num at this

lemma aRho : AnalyticOnNhd ℂ w.rho (Upoly w.T) := fun p hp =>
  ((w.aν p hp).inv (w.nu_ne hp)).pow 2

lemma pξ_rho {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ w.rho p = -2 * (w.ν p)⁻¹ ^ 3 * pξ w.ν p := by
  have hp' : (p.1, p.2) ∈ Upoly w.T := hp
  have h1 := hasDerivAt_slice_ξ' w.aν hp'
  have h2 := (h1.inv (w.nu_ne hp)).pow 2
  have h3 := hasDerivAt_slice_ξ' w.aRho hp'
  have := h3.unique h2
  simp only [Pi.inv_apply, Prod.mk.eta] at this
  rw [this]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

lemma pσ_rho {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ w.rho p = 2 * w.η * (w.ψ p * (w.ψs p * w.rho p)) := by
  have hp' : (p.1, p.2) ∈ Upoly w.T := hp
  have h1 := hasDerivAt_slice_σ' w.aν hp'
  have h2 := (h1.inv (w.nu_ne hp)).pow 2
  have h3 := hasDerivAt_slice_σ' w.aRho hp'
  have := h3.unique h2
  simp only [Pi.inv_apply, Prod.mk.eta] at this
  rw [this]
  have hn := w.nu_ne hp
  have hW := w.W3ν p hp
  rw [hW, rho]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  field_simp

/-- (W3) for `ψ` in terms of `ρ`. -/
lemma W3ψ' {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ w.ψ p = (w.rho p * pξ (pξ w.ψ) p + 1 / 2 * pξ w.rho p * pξ w.ψ p)
      + (w.η : ℂ) * (w.ψ p * (w.ψs p * w.ψ p)) + (Complex.I * w.η) * (w.ϖ p * w.ψ p) := by
  rw [w.W3ψ p hp, w.pξ_rho hp, rho]
  ring

lemma nu_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.ν (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.ν p) :=
  refl2 w.T_pos w.aν w.W1ν p hp

lemma varpi_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.ϖ (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.ϖ p) :=
  refl2 w.T_pos w.aϖ w.W1ϖ p hp

lemma rho_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.rho (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.rho p) := by
  simp only [rho, w.nu_bar hp, map_pow, map_inv₀]

lemma psi_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.ψs p) := by
  rw [w.W1ψ p hp, Complex.conj_conj]

lemma psis_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    w.ψs (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (w.ψ p) := by
  rw [w.W1ψ _ (conj_mem_Upoly hp)]; simp only [Complex.conj_conj]

lemma pξψs_eq {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ w.ψs p = starRingEnd ℂ (pξ w.ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) :=
  pξ_conj' w.aψ w.aψs w.W1ψ hp

lemma pξψ_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ w.ψ (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (pξ w.ψs p) := by
  rw [w.pξψs_eq hp, Complex.conj_conj]

lemma pξpξψ_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ (pξ w.ψ) (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (pξ (pξ w.ψs) p) := by
  rw [pξ_conj' (anξ w.aψ) (anξ w.aψs) (fun q hq => w.pξψs_eq hq) hp, Complex.conj_conj]

lemma pξrho_bar {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pξ w.rho (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = starRingEnd ℂ (pξ w.rho p) := by
  rw [pξ_conj' w.aRho w.aRho (self_conj fun q hq => w.rho_bar hq) hp, Complex.conj_conj]

/-- (W3) for `ψ*`, the conjugate equation. -/
lemma W3ψs {p : ℂ × ℂ} (hp : p ∈ Upoly w.T) :
    pσ w.ψs p = (w.rho p * pξ (pξ w.ψs) p + 1 / 2 * pξ w.rho p * pξ w.ψs p)
      + (w.η : ℂ) * (w.ψs p * (w.ψ p * w.ψs p)) + (-(Complex.I * w.η)) * (w.ϖ p * w.ψs p) := by
  have hpc := conj_mem_Upoly hp
  rw [pσ_conj' w.aψ w.aψs w.W1ψ hp, w.W3ψ' hpc, w.rho_bar hp, w.pξpξψ_bar hp, w.pξrho_bar hp,
    w.pξψ_bar hp, w.psi_bar hp, w.psis_bar hp, w.varpi_bar hp]
  simp only [map_add, map_mul, map_neg, Complex.conj_conj, Complex.conj_I, Complex.conj_ofReal,
    map_div₀, map_one, map_ofNat]
  ring

/-- The recursion for `ψ` (or `ψ*`): from `∂_σ F = ρF'' + ½ρ'F' + η F(GF) + c ϖF`. -/
lemma rec_F {F G : ℂ × ℂ → ℂ} {c : ℂ} (hF : AnalyticOnNhd ℂ F (Upoly w.T))
    (hG : AnalyticOnNhd ℂ G (Upoly w.T))
    (hW : ∀ p ∈ Upoly w.T, pσ F p = (w.rho p * pξ (pξ F) p + 1 / 2 * pξ w.rho p * pξ F p)
      + (w.η : ℂ) * (F p * (G p * F p)) + c * (w.ϖ p * F p))
    (l : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Qs F (l + 1) z =
      (∑ j ∈ range (l + 1), (l.choose j : ℂ) * (Qs w.rho j z * deriv (deriv (Qs F (l - j))) z
        + 1 / 2 * deriv (Qs w.rho j) z * deriv (Qs F (l - j)) z))
      + (w.η : ℂ) * (∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
          mco l a b * (Qs F a z * Qs G b z * Qs F (l - a - b) z))
      + c * ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (Qs w.ϖ j z * Qs F (l - j) z) := by
  have hT := w.T_pos
  have a1 : AnalyticOnNhd ℂ (fun q => w.rho q * pξ (pξ F) q) (Upoly w.T) := fun q hq =>
    (w.aRho q hq).mul (anξ (anξ hF) q hq)
  have a2' : AnalyticOnNhd ℂ (fun q => 1 / 2 * pξ w.rho q) (Upoly w.T) := fun q hq =>
    analyticAt_const.mul (anξ w.aRho q hq)
  have a2 : AnalyticOnNhd ℂ (fun q => 1 / 2 * pξ w.rho q * pξ F q) (Upoly w.T) := fun q hq =>
    (a2' q hq).mul (anξ hF q hq)
  have a12 : AnalyticOnNhd ℂ (fun q => w.rho q * pξ (pξ F) q + 1 / 2 * pξ w.rho q * pξ F q)
      (Upoly w.T) := fun q hq => (a1 q hq).add (a2 q hq)
  have aGF : AnalyticOnNhd ℂ (fun q => G q * F q) (Upoly w.T) := fun q hq => (hG q hq).mul (hF q hq)
  have a3 : AnalyticOnNhd ℂ (fun q => (w.η : ℂ) * (F q * (G q * F q))) (Upoly w.T) := fun q hq =>
    analyticAt_const.mul ((hF q hq).mul (aGF q hq))
  have a4 : AnalyticOnNhd ℂ (fun q => c * (w.ϖ q * F q)) (Upoly w.T) := fun q hq =>
    analyticAt_const.mul ((w.aϖ q hq).mul (hF q hq))
  have a123 : AnalyticOnNhd ℂ (fun q => (w.rho q * pξ (pξ F) q + 1 / 2 * pξ w.rho q * pξ F q)
      + (w.η : ℂ) * (F q * (G q * F q))) (Upoly w.T) := fun q hq => (a12 q hq).add (a3 q hq)
  rw [Qs_succ hT hF hW l hz, Qs_add hT a123 a4 l hz, Qs_add hT a12 a3 l hz, Qs_add hT a1 a2 l hz,
    Qs_const_mul, Qs_const_mul, Qs_mul hT w.aRho (anξ (anξ hF)) l hz, Qs_mul hT a2' (anξ hF) l hz,
    Qs_mul3 hT hF hG hF l hz, Qs_mul hT w.aϖ hF l hz]
  have e1 : (∑ j ∈ range (l + 1), (l.choose j : ℂ) * Qs w.rho j z * Qs (pξ (pξ F)) (l - j) z)
      + (∑ j ∈ range (l + 1), (l.choose j : ℂ) * Qs (fun q => 1 / 2 * pξ w.rho q) j z
          * Qs (pξ F) (l - j) z)
      = ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (Qs w.rho j z * deriv (deriv (Qs F (l - j))) z
        + 1 / 2 * deriv (Qs w.rho j) z * deriv (Qs F (l - j)) z) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [deriv2_Qs hT hF _ hz, deriv_Qs hT w.aRho _ hz, deriv_Qs hT hF _ hz, Qs_const_mul]
    ring
  have e3 : ∑ j ∈ range (l + 1), (l.choose j : ℂ) * Qs w.ϖ j z * Qs F (l - j) z
      = ∑ j ∈ range (l + 1), (l.choose j : ℂ) * (Qs w.ϖ j z * Qs F (l - j) z) :=
    sum_congr rfl fun _ _ => by ring
  rw [e1, e3]

/-- The recursion for `ρ`. -/
lemma rec_rho (l : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Qs w.rho (l + 1) z = 2 * w.η * ∑ a ∈ range (l + 1), ∑ b ∈ range (l - a + 1),
      mco l a b * (Qs w.ψ a z * Qs w.ψs b z * Qs w.rho (l - a - b) z) := by
  have hT := w.T_pos
  rw [Qs_succ hT w.aRho (fun p hp => w.pσ_rho hp) l hz, Qs_const_mul,
    Qs_mul3 hT w.aψ w.aψs w.aRho l hz]

/-- The derivative of the gauge coefficients. -/
lemma rec_varpi (l : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (Qs w.ϖ l) (1 / (2 * Complex.I) * ∑ j ∈ range (l + 1),
      (l.choose j : ℂ) * (Qs w.ψs j z * deriv (Qs w.ψ (l - j)) z
        - Qs w.ψ j z * deriv (Qs w.ψs (l - j)) z)) z := by
  have hT := w.T_pos
  have h := hasDerivAt_Qs hT w.aϖ l hz
  have a1 : AnalyticOnNhd ℂ (fun q => w.ψs q * pξ w.ψ q) (Upoly w.T) := fun q hq =>
    (w.aψs q hq).mul (anξ w.aψ q hq)
  have a2 : AnalyticOnNhd ℂ (fun q => w.ψ q * pξ w.ψs q) (Upoly w.T) := fun q hq =>
    (w.aψ q hq).mul (anξ w.aψs q hq)
  have hc : Qs (pξ w.ϖ) l z = Qs (fun q => 1 / (2 * Complex.I) *
      (w.ψs q * pξ w.ψ q - w.ψ q * pξ w.ψs q)) l z :=
    Qs_congr hT (fun q hq => by rw [w.W3ϖ q hq]; ring) l hz
  rw [hc, Qs_const_mul, Qs_sub hT a1 a2 l hz, Qs_mul hT w.aψs (anξ w.aψ) l hz,
    Qs_mul hT w.aψ (anξ w.aψs) l hz, ← sum_sub_distrib] at h
  convert h using 2
  refine sum_congr rfl fun j _ => ?_
  rw [deriv_Qs hT w.aψ _ hz, deriv_Qs hT w.aψs _ hz]
  ring

/-- **thm:nagumo** in a window, at the central time `σ = 0`: if `|ψ|, |ψ*| ≤ ε` on `D(0, r)`
(`r ≤ 1`) at time `0`, with `εr ≤ 1/6`, then for every `l` the time derivatives
`∂_σ^l ψ(z, 0) = Qs w.ψ l z` and `∂_σ^l ψ*(z, 0)` obey
`|∂_σ^l ψ(z, 0)| (r - |z|)^{2l} ≤ ε (e² + 1)^l (2l)!`. -/
theorem nagumo {ε r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) (hεr : ε * r ≤ 1 / 6)
    (hψ : ∀ z ∈ ball (0 : ℂ) r, ‖w.ψ (z, 0)‖ ≤ ε) (hψs : ∀ z ∈ ball (0 : ℂ) r, ‖w.ψs (z, 0)‖ ≤ ε)
    (l : ℕ) :
    (∀ z ∈ ball (0 : ℂ) r, ‖Qs w.ψ l z‖ * (r - ‖z‖) ^ (2 * l)
      ≤ ε * (Real.exp 1 ^ 2 + 1) ^ l * (2 * l)!)
    ∧ (∀ z ∈ ball (0 : ℂ) r, ‖Qs w.ψs l z‖ * (r - ‖z‖) ^ (2 * l)
      ≤ ε * (Real.exp 1 ^ 2 + 1) ^ l * (2 * l)!) := by
  have hT := w.T_pos
  have hsub : ∀ z ∈ ball (0 : ℂ) r, z ∈ ball (0 : ℂ) 1 := fun z hz => ball_subset_ball hr1 hz
  have hc1 : ‖Complex.I * (w.η : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg w.hη0]; exact w.hη1
  have hc2 : ‖-(Complex.I * (w.η : ℂ))‖ ≤ 1 := by rw [norm_neg]; exact hc1
  have H := nagumo_induction (x := 0) (w := r) (P := Qs w.ψ) (S := Qs w.ψs) (R := Qs w.rho)
    (V := Qs w.ϖ) (cP := Complex.I * w.η) (cS := -(Complex.I * w.η)) (A := Real.exp 1 ^ 2 + 1)
    hr hε hεr w.hη0 w.hη1 hc1 hc2 le_rfl
    (fun l => differentiableOn_Qs hT w.aψ l hr1) (fun l => differentiableOn_Qs hT w.aψs l hr1)
    (fun l => differentiableOn_Qs hT w.aRho l hr1)
    (fun z hz => by
      simp only [Qs, iteratedDeriv_zero, rho, w.W2ν z (hsub z hz), inv_one, one_pow])
    (fun l z hz => w.rec_F w.aψ w.aψs (fun p hp => w.W3ψ' hp) l (hsub z hz))
    (fun l z hz => w.rec_F w.aψs w.aψ (fun p hp => w.W3ψs hp) l (hsub z hz))
    (fun l z hz => w.rec_rho l (hsub z hz))
    (fun l z hz => w.rec_varpi l (hsub z hz))
    (fun l => by
      have heq : (fun s => w.ϖ (0, s)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hT)) fun s hs => w.W2ϖ s hs
      show iteratedDeriv l (fun s => w.ϖ (0, s)) 0 = 0
      rw [heq.iteratedDeriv_eq]; simp)
    (fun z hz => by simp only [Qs, iteratedDeriv_zero]; exact hψ z hz)
    (fun z hz => by simp only [Qs, iteratedDeriv_zero]; exact hψs z hz) l
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have := H.1 z hz; rwa [sub_zero] at this
  · have := H.2.1 z hz; rwa [sub_zero] at this

end NormWindow

end Untwisting
