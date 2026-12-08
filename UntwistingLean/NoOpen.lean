import Mathlib
import UntwistingLean.WindowLemma
import UntwistingLean.WindowII
import UntwistingLean.WindowFlanks
import UntwistingLean.Parity

/-!
# No fast opening means no deficit (`prop:noopen`)

At one time, in the normal form `ψ(0) = -id`, `ψ'(0) = b`, `|ψ''| ≤ A`, `|ψ'''| ≤ A₃` on
`|y| ≤ b/(4A)`. `lem:window` (here `window_lemma`, whose gap predictions from `lem:lin` are
hypotheses) gives `y''` in `[√h, e√h]` with `Q_e(y'') < 20d`. Parity (`parity_psi`,
`parity_cor`) turns this into `ζ(±y'') ≤ 41bd`. Then `flanks_window` (`lem:static` (ii))
bounds the flank Dirichlet term below, and `II_window_static` (`lem:static` (i)) bounds the
weighted dissipation above. With `√h ≥ c d^{1/4}` the result is eight against six:
`D - II ≥ 8b log(cb) - 2b log⁺ b - 8b log 83 - 9b/4`.
-/

open MeasureTheory Real Set

namespace Untwisting

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x := by
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv (by simp)

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x := by
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv (by simp)

/-- The even part `Q_e(y) = y (Y'(y) - Y'(-y))/2 - (Y(y) + Y(-y))/2` of `Q = yY' - Y`,
`Y = Im ψ`. -/
noncomputable def Qeψ (ψ ψ' : ℝ → ℂ) (y : ℝ) : ℝ :=
  y * (((ψ' y).im - (ψ' (-y)).im) / 2) - ((ψ y).im + (ψ (-y)).im) / 2

lemma Qeψ_neg (ψ ψ' : ℝ → ℂ) (y : ℝ) : Qeψ ψ ψ' (-y) = Qeψ ψ ψ' y := by
  unfold Qeψ; rw [neg_neg]; ring

lemma Qeψ_abs (ψ ψ' : ℝ → ℂ) (y : ℝ) : Qeψ ψ ψ' |y| = Qeψ ψ ψ' y := by
  rcases abs_choice y with h | h <;> rw [h]; exact Qeψ_neg ψ ψ' y

/-- `lem:parity` for `ψ`. -/
theorem parity_psi {ψ ψ' ψ'' ψ''' : ℝ → ℂ} {A A₃ ℓ b d : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hA₃ : 0 ≤ A₃) (hd : 0 ≤ d)
    (h1 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt ψ (ψ' t) t) (h2 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt ψ' (ψ'' t) t)
    (h3 : ∀ t ∈ Icc (-ℓ) ℓ, HasDerivAt ψ'' (ψ''' t) t)
    (hB : ∀ t ∈ Icc (-ℓ) ℓ, ‖ψ'' t‖ ≤ A) (hB₃ : ∀ t ∈ Icc (-ℓ) ℓ, ‖ψ''' t‖ ≤ A₃)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ)) {y : ℝ} (hy : y ∈ Icc (-ℓ) ℓ) :
    |(star (ψ y) * ψ' y).im + (star (ψ (-y)) * ψ' (-y)).im - 2 * (b * Qeψ ψ ψ' y)|
      ≤ d * A₃ * y ^ 2 + 5 / 3 * A * A₃ * y ^ 4 := by
  have key := parity (RX := fun t => (ψ t).re - b * t) (RX₁ := fun t => (ψ' t).re - b)
    (RX₂ := fun t => (ψ'' t).re) (RX₃ := fun t => (ψ''' t).re)
    (RY := fun t => (ψ t).im + d) (RY₁ := fun t => (ψ' t).im)
    (RY₂ := fun t => (ψ'' t).im) (RY₃ := fun t => (ψ''' t).im) (b := b) (d := d) hℓ hA hA₃ hd
    (fun t ht => by
      convert (hasDerivAt_re (h1 t ht)).sub ((hasDerivAt_id' t).const_mul b) using 1; ring)
    (fun t ht => (hasDerivAt_re (h2 t ht)).sub_const b)
    (fun t ht => hasDerivAt_re (h3 t ht))
    (fun t ht => (hasDerivAt_im (h1 t ht)).add_const d)
    (fun t ht => hasDerivAt_im (h2 t ht))
    (fun t ht => hasDerivAt_im (h3 t ht))
    (fun t ht => (Complex.abs_re_le_norm _).trans (hB t ht))
    (fun t ht => (Complex.abs_re_le_norm _).trans (hB₃ t ht))
    (fun t ht => (Complex.abs_im_le_norm _).trans (hB t ht))
    (fun t ht => (Complex.abs_im_le_norm _).trans (hB₃ t ht))
    (by simp [hψ0]) (by simp [hψ'0]) (by simp [hψ0]) (by simp [hψ'0]) hy
  convert key using 2
  simp only [Qeψ, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 4000000 in
/-- `prop:noopen`, at one time. The window `[√h, e√h]` lies in the flanks; the gap predictions of
`lem:lin` at `h` and `e²h` are the hypotheses `hi1`, `hi2`. -/
theorem no_fast_opening {ψ ψ' ψ'' ψ''' : ℝ → ℂ} {χ : ℝ → ℝ} {A A₃ b d h ℓ CQ R : ℝ}
    (hA : 0 < A) (hA₃ : 0 ≤ A₃) (hb : 0 < b) (hd : 0 < d) (hh : 0 < h) (hℓ : 0 < ℓ) (hCQ0 : 0 ≤ CQ)
    (h1 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ' (ψ'' y) y)
    (h3 : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), HasDerivAt ψ'' (ψ''' y) y)
    (hB : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ'' y‖ ≤ A)
    (hB₃ : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), ‖ψ''' y‖ ≤ A₃)
    (hψ0 : ψ 0 = -((d : ℂ) * Complex.I)) (hψ'0 : ψ' 0 = (b : ℂ))
    (hζ : ∀ y ∈ Icc (-(b / (4 * A))) (b / (4 * A)), 0 < (star (ψ y) * ψ' y).im)
    -- the cutoff of `lem:window`
    (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1) (hχin : ∀ s, |s| ≤ ℓ / 2 → χ s = 1)
    (hχout : ∀ s, ℓ < |s| → χ s = 0) (hℓA : ℓ / 2 ≤ b / (4 * A)) (hwin : exp 1 * √h ≤ ℓ / 2)
    (hQ : ∀ s, |s| ≤ ℓ → |Qeψ ψ ψ' s| + d ≤ CQ)
    (hW1 : Integrable (fun s => χ s * (Qeψ ψ ψ' s - d) / s ^ 2 * exp (-(1 / (4 * h)) * s ^ 2)))
    (hW2 : Integrable (fun s => χ s * (Qeψ ψ ψ' s - d) / s ^ 2
      * exp (-(1 / (4 * (exp 2 * h))) * s ^ 2)))
    (hi1 : d - ∫ s, χ s * (Qeψ ψ ψ' s - d) / s ^ 2 * Phi h s ≤ (2 + 1 / 10) * d)
    (hi2 : -(1 / 10) * d ≤ d - ∫ s, χ s * (Qeψ ψ ψ' s - d) / s ^ 2 * Phi (exp 2 * h) s)
    (hsmall : (1 / 2 * d * A₃ * √(π / (1 / (4 * (exp 2 * h))))
        + A * A₃ * (2 / (exp 1 * (1 / (4 * (exp 2 * h)))) * √(π / (1 / (4 * (exp 2 * h)) / 2)))) / b
        + 4 * CQ / ℓ ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (ℓ / 2) ^ 2) * (2 * ℓ)
        ≤ 1 / 10 * d * √(π / h))
    -- the flanks
    (hgap : d / b < √h) (hδ : A * (exp 1 * √h) / b ≤ 1 / 1000)
    (hΞ : log 83 ≤ 2 * log (√h / (d / b)))
    (hδΞ : A * (exp 1 * √h) / b * log (exp 1 * √h / (d / b)) ≤ 1 / 32)
    (hpar3 : d * A₃ * (exp 1 * √h) ^ 2 + 2 * A * A₃ * (exp 1 * √h) ^ 4 ≤ b * d)
    -- the weighted dissipation
    (hd1 : d ≤ 1) (hL96 : 96 ≤ log (1 / d)) (hε : A * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000)
    (hlb : max (log b) 0 ≤ log (1 / d)) (hWb : log (3.42 * (b + A / b)) ≤ log (1 / d))
    (haR : log (1 / d) * d / b ≤ R) (hRℓ : R ≤ b / (4 * A))
    (hR : 96 * log (1 / d) * A ^ 2 * R ^ 2 ≤ b ^ 2) :
    ∃ y'', √h ≤ y'' ∧ y'' ≤ exp 1 * √h ∧
      8 * b * log (√h / (d / b)) - 8 * b * log 83 - b / 4
          - (6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b)
        ≤ ((∫ x in (d / b)..y'', ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2)
            + ∫ x in (-y'')..(-(d / b)), ‖ψ x‖ * (tauW' ψ ψ' ψ'' x / tauW ψ ψ' x) ^ 2)
          - ∫ y in (-R)..R, (star (ψ y) * ψ' y).im ^ 2 / ‖ψ y‖ ^ 3
              * max (log ((star (ψ y) * ψ' y).im / ‖ψ y‖ ^ 4) - 2) 0 := by
  set ℓ₀ := b / (4 * A)
  have hmemI : ∀ y, |y| ≤ ℓ₀ → y ∈ Icc (-ℓ₀) ℓ₀ := fun y hy => abs_le.1 hy
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have he1 : 1 ≤ exp 1 := one_le_exp zero_le_one
  have hpp : ∀ y, |y| ≤ ℓ₀ → |(star (ψ y) * ψ' y).im + (star (ψ (-y)) * ψ' (-y)).im
      - 2 * (b * Qeψ ψ ψ' y)| ≤ d * A₃ * y ^ 2 + 5 / 3 * A * A₃ * y ^ 4 := fun y hy =>
    parity_psi (by positivity) hA.le hA₃ hd.le h1 h2 h3 hB hB₃ hψ0 hψ'0 (hmemI y hy)
  have hneg : ∀ y, |y| ≤ ℓ₀ → |-y| ≤ ℓ₀ := fun y hy => by rwa [abs_neg]
  -- the parity lower bound, input of `lem:window`
  have hpar : ∀ s, |s| ≤ ℓ / 2 → -(1 / 2 * d * A₃ * s ^ 2 + A * A₃ * s ^ 4) / b ≤ Qeψ ψ ψ' s := by
    intro s hs
    have hs' : |s| ≤ ℓ₀ := hs.trans hℓA
    obtain ⟨hc, -, -⟩ := parity_cor hA.le hA₃ (hζ s (hmemI s hs'))
      (hζ (-s) (hmemI (-s) (hneg s hs'))) (hpp s hs')
    rw [div_le_iff₀ hb]; linarith
  obtain ⟨s, hs1, hs2, hQs⟩ := window_lemma hd hh hb hA.le hA₃ hℓ hCQ0 hχ0 hχ1 hχin hχout hwin
    hpar hQ hW1 hW2 hi1 hi2 hsmall
  set y'' := |s|
  have hy''ℓ : y'' ≤ ℓ₀ := hs2.trans (hwin.trans hℓA)
  have hy0 : 0 ≤ y'' := abs_nonneg s
  rw [← Qeψ_abs] at hQs
  -- `ζ(±y'') ≤ 41 bd`
  obtain ⟨-, hzp, hzm⟩ := parity_cor hA.le hA₃ (hζ y'' (hmemI y'' (by rwa [abs_abs])))
    (hζ (-y'') (hmemI (-y'') (by rw [abs_neg, abs_abs]; exact hy''ℓ)))
    (hpp y'' (by rwa [abs_abs]))
  have hmono : d * A₃ * y'' ^ 2 + 2 * A * A₃ * y'' ^ 4
      ≤ d * A₃ * (exp 1 * √h) ^ 2 + 2 * A * A₃ * (exp 1 * √h) ^ 4 := by
    have e2 := pow_le_pow_left₀ hy0 hs2 2
    have e4 := pow_le_pow_left₀ hy0 hs2 4
    have : 0 ≤ d * A₃ := by positivity
    have : 0 ≤ 2 * A * A₃ := by positivity
    nlinarith
  have hbQ : b * Qeψ ψ ψ' y'' < b * (20 * d) := mul_lt_mul_of_pos_left hQs hb
  have hout : (star (ψ y'') * ψ' y'').im ≤ 41 * b * d := by nlinarith
  have hout' : (star (ψ (-y'')) * ψ' (-y'')).im ≤ 41 * b * d := by nlinarith
  -- `lem:static` (ii)
  have hy : d / b < y'' := hgap.trans_le hs1
  have hdb : 0 < d / b := by positivity
  have hlogy : log (√h / (d / b)) ≤ log (y'' / (d / b)) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right hs1 hdb.le)
  have hδy : A * y'' / b ≤ A * (exp 1 * √h) / b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hA.le) hb.le
  have hlog0 : 0 ≤ log (y'' / (d / b)) := log_nonneg (by rw [le_div_iff₀ hdb]; linarith)
  have hδΞy : A * y'' / b * log (y'' / (d / b)) ≤ 1 / 32 := by
    refine le_trans ?_ hδΞ
    refine mul_le_mul hδy (log_le_log (div_pos (hdb.trans hy) hdb) (div_le_div_of_nonneg_right hs2 hdb.le))
      hlog0 (by positivity)
  have hε' : A * d / b ^ 2 ≤ 1 / 1000 := by
    refine le_trans ?_ hε
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 1 ≤ log (1 / d) ^ 3 := one_le_pow₀ (by linarith)
    have : 0 < A * d := mul_pos hA hd
    nlinarith
  have hFl := flanks_window hA hb hd hy hy''ℓ (hδy.trans hδ) hε' h1 h2 hB
    (fun y hy => (h3 y hy).continuousAt.continuousWithinAt) hψ0 hψ'0
    (fun y _ hy2 => hζ y (hmemI y (hy2.trans hy''ℓ))) hout hout' (hΞ.trans (by linarith)) hδΞy
  -- `lem:static` (i)
  have hII := II_window_static hA hb hd hd1 hL96 hε hlb hWb haR hRℓ hR h1 h2 hB hψ0 hψ'0
    (fun y hy => hζ y ⟨by linarith [hy.1], hy.2.trans hRℓ⟩)
  refine ⟨y'', hs1, hs2, ?_⟩
  have : 8 * b * log (√h / (d / b)) ≤ 8 * b * log (y'' / (d / b)) :=
    mul_le_mul_of_nonneg_left hlogy (by positivity)
  linarith

/-- `prop:noopen` with the window at `√h ≥ c d^{1/4}`: eight against six. -/
theorem eight_against_six {b d c h : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hh : c * d ^ (1 / 4 : ℝ) ≤ √h) :
    log (c * b) + 3 / 4 * log (1 / d) ≤ log (√h / (d / b)) := by
  have hdb : 0 < d / b := by positivity
  have e : c * d ^ (1 / 4 : ℝ) / (d / b) = c * b * d ^ (-(3 / 4) : ℝ) := by
    have : d ^ (-(3 / 4) : ℝ) = d ^ (1 / 4 : ℝ) / d := by
      rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, rpow_sub hd, rpow_one]
    rw [this]; field_simp
  have hpos : 0 < c * d ^ (1 / 4 : ℝ) / (d / b) := by positivity
  calc log (c * b) + 3 / 4 * log (1 / d) = log (c * d ^ (1 / 4 : ℝ) / (d / b)) := by
        rw [e, log_mul (x := c * b) (y := d ^ (-(3 / 4) : ℝ)) (by positivity) (by positivity),
          log_mul hc.ne' hb.ne', log_rpow hd, one_div, log_inv]; ring
    _ ≤ log (√h / (d / b)) := log_le_log hpos (div_le_div_of_nonneg_right hh hdb.le)

/-- The bound of `no_fast_opening` at `√h ≥ c d^{1/4}`: the `6 b log(1/d)` terms cancel, so
`D - II ≥ 8b log(cb) - 2b log⁺ b - 8b log 83 - 9b/4`, which is `≥ -C₃ b log Γ` when
`c, b ≥ Γ^{-C}` (the paper's `c = e^{-1} Γ^{-C_*/2}`). -/
theorem noopen_bound {b d c h DmII : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hh : c * d ^ (1 / 4 : ℝ) ≤ √h)
    (hD : 8 * b * log (√h / (d / b)) - 8 * b * log 83 - b / 4
          - (6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b) ≤ DmII) :
    8 * b * log (c * b) - 2 * b * max (log b) 0 - 8 * b * log 83 - 9 / 4 * b ≤ DmII := by
  have := mul_le_mul_of_nonneg_left (eight_against_six hb hd hc hh) (by positivity : 0 ≤ 8 * b)
  linarith

end Untwisting
