import Mathlib
import UntwistingLean.Recentre8

/-!
# Deficits open fast (`prop:noopen` ⇒ the input of `prop:deficit`)

`NOStatic W` bundles the static hypotheses of `NormWindow.noopen` (normal form at the centre and the
"Γ large / d small" inequalities); `NOConcl` is its conclusion (the eight-against-six inequality).
A *deficit* at a near-miss `(q, σ₀)` is the failure of `NOConcl` in the window recentred there.
`RecData.deficit_fast`: a deficit is a fast-opening near-miss (`FastNM`) of the original window,
by the contrapositive of `noopen` and the pull-back (`RecData.pull_back`).
-/

open Set Metric Filter Topology Real

namespace Untwisting

namespace NormWindow
variable {Γ : ℝ}

/-- The conclusion of `noopen`. -/
def NOConcl (W : NormWindow Γ) (d b h R : ℝ) : Prop :=
  ∃ y'', √h ≤ y'' ∧ y'' ≤ exp 1 * √h ∧
      8 * b * log (√h / (d / b)) - 8 * b * log 83 - b / 4
          - (6 * b * log (1 / d) + 2 * b * max (log b) 0 + 2 * b)
        ≤ ((∫ x in (d / b)..y'', ‖W.ψ ((x : ℂ), ((0 : ℝ) : ℂ))‖
              * (tauW' (fun y : ℝ => W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ (pξ W.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))) x
                / tauW (fun y : ℝ => W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) x) ^ 2)
            + ∫ x in (-y'')..(-(d / b)), ‖W.ψ ((x : ℂ), ((0 : ℝ) : ℂ))‖
              * (tauW' (fun y : ℝ => W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ (pξ W.ψ) ((y : ℂ), ((0 : ℝ) : ℂ))) x
                / tauW (fun y : ℝ => W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                  (fun y : ℝ => pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))) x) ^ 2)
          - ∫ y in (-R)..R, (star (W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                * pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im ^ 2 / ‖W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 3
              * max (log ((star (W.ψ ((y : ℂ), ((0 : ℝ) : ℂ)))
                * pξ W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))).im / ‖W.ψ ((y : ℂ), ((0 : ℝ) : ℂ))‖ ^ 4) - 2) 0 

/-- The static hypotheses of `noopen`. -/
structure NOStatic (W : NormWindow Γ) where
  (d b h ℓ ρ lam C₁ C₂ R : ℝ)
  (χ χ' χ'' : ℝ → ℝ)
  hd : 0 < d
  hb : 0 < b
  hh : 0 < h
  hhT : exp 2 * h < W.T / 2
  hℓ : 0 < ℓ
  hℓ2 : ℓ < 1 / 2
  hρ : 0 < ρ
  hρ2 : ρ < 1 / 2
  hlam : 0 < lam
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hχ : ∀ y, HasDerivAt χ (χ' y) y
  hχ' : ∀ y, HasDerivAt χ' (χ'' y) y
  hcχ'' : Continuous χ''
  hχ0 : ∀ y, 0 ≤ χ y
  hχ1 : ∀ y, χ y ≤ 1
  hC₁b : ∀ y, |χ' y| ≤ C₁
  hC₂b : ∀ y, |χ'' y| ≤ C₂
  hχin : ∀ y, |y| < ℓ / 2 → χ' y = 0 ∧ χ'' y = 0
  hχone : ∀ y, |y| ≤ ℓ / 2 → χ y = 1
  hχout : ∀ y, ℓ < |y| → χ y = 0
  hψ0 : W.ψ (0, 0) = -((d : ℂ) * Complex.I)
  hψ'0 : pξ W.ψ (0, 0) = (b : ℂ)
  hs1 : 48 * ρ + 12 / W.T * (exp 2 * h) ≤ b / 2
  hs2 : 48 * (6 / W.T * (d + ρ + exp 2 * h)) ≤ b ^ 2 / 8
  hs3 : 12 * (6 / W.T) * (d + exp 2 * h) / b ≤ ρ
  hE1 : W.gapErr d b h ℓ ρ lam C₁ C₂ ≤ d / 10
  hE2 : W.gapErr d b (exp 2 * h) ℓ ρ lam C₁ C₂ ≤ d / 10
  hℓA : ℓ / 2 ≤ b / (4 * 48)
  hwin : exp 1 * √h ≤ ℓ / 2
  hsmall : (1 / 2 * d * 768 * √(π / (1 / (4 * (exp 2 * h))))
      + 48 * 768 * (2 / (exp 1 * (1 / (4 * (exp 2 * h)))) * √(π / (1 / (4 * (exp 2 * h)) / 2)))) / b
      + 4 * (6 * ℓ + 3 + d) / ℓ ^ 2 * exp (-(1 / (4 * (exp 2 * h))) * (ℓ / 2) ^ 2) * (2 * ℓ)
      ≤ 1 / 10 * d * √(π / h)
  hgap : d / b < √h
  hδ : 48 * (exp 1 * √h) / b ≤ 1 / 1000
  hΞ : log 83 ≤ 2 * log (√h / (d / b))
  hδΞ : 48 * (exp 1 * √h) / b * log (exp 1 * √h / (d / b)) ≤ 1 / 32
  hpar3 : d * 768 * (exp 1 * √h) ^ 2 + 2 * 48 * 768 * (exp 1 * √h) ^ 4 ≤ b * d
  hd1 : d ≤ 1
  hL96 : 96 ≤ log (1 / d)
  hε : 48 * log (1 / d) ^ 3 * d / b ^ 2 ≤ 1 / 1000
  hlb : max (log b) 0 ≤ log (1 / d)
  hWb : log (3.42 * (b + 48 / b)) ≤ log (1 / d)
  haR : log (1 / d) * d / b ≤ R
  hRℓ : R ≤ b / (4 * 48)
  hR : 96 * log (1 / d) * 48 ^ 2 * R ^ 2 ≤ b ^ 2

/-- `noopen` with bundled hypotheses. -/
theorem NOStatic.noopen {W : NormWindow Γ} (S : NOStatic W)
    (hdyn : ∀ t ∈ ({S.h, exp 2 * S.h} : Set ℝ), ∀ y : ℝ, |y| ≤ S.ρ →
      (star (W.ψ (y, t)) * pξ W.ψ (y, t)).re = 0 → ‖W.ψ (y, t)‖ ≤ 2 * S.d) :
    W.NOConcl S.d S.b S.h S.R :=
  W.noopen S.hd S.hb S.hh S.hhT S.hℓ S.hℓ2 S.hρ S.hρ2 S.hlam S.hC₁ S.hC₂ S.hχ S.hχ' S.hcχ''
    S.hχ0 S.hχ1 S.hC₁b S.hC₂b S.hχin S.hχone S.hχout S.hψ0 S.hψ'0 S.hs1 S.hs2 S.hs3 S.hE1 S.hE2
    hdyn S.hℓA S.hwin S.hsmall S.hgap S.hδ S.hΞ S.hδΞ S.hpar3 S.hd1 S.hL96 S.hε S.hlb S.hWb S.haR
    S.hRℓ S.hR

end NormWindow

namespace RecData
variable {Γ : ℝ} {w : NormWindow Γ} (D : RecData w)

set_option maxHeartbeats 4000000 in
/-- **A deficit opens fast.** If the eight-against-six conclusion fails in the window recentred at
the near-miss `(q, σ₀)` (a *deficit*), then `(q, σ₀)` is a fast-opening near-miss of the original
window, for the horizon `κ√g` with `λ²e²h ≤ κ√κ(q, σ₀)` and closeness `(4/3)λρ ≤ R`. -/
theorem deficit_fast (S : NormWindow.NOStatic D.window) {A0 θ κ : ℝ}
    (hnot : ¬ D.window.NOConcl S.d S.b S.h S.R) (hq : |D.q| ≤ 1 / 5)
    (hcrit : pξ w.Fk ((D.q : ℂ), (D.σ0 : ℂ)) = 0) (hA : 4 * A0 ≤ ‖w.holoA D.q D.σ0‖)
    (hθd : ‖w.ψ (D.q, D.σ0)‖ ≤ θ)
    (hhor : NormWindow.lamR ^ 2 * (exp 2 * S.h) ≤ κ * Real.sqrt ‖w.ψ (D.q, D.σ0)‖)
    (hclose : 4 / 3 * (1 / 32) * S.ρ ≤ w.Ru A0) :
    w.FastNM A0 θ κ D.σ0 := by
  have hT := w.T_pos
  have hdyn : ¬ ∀ t ∈ ({S.h, exp 2 * S.h} : Set ℝ), ∀ y : ℝ, |y| ≤ S.ρ →
      (star (D.window.ψ (y, t)) * pξ D.window.ψ (y, t)).re = 0 → ‖D.window.ψ (y, t)‖ ≤ 2 * S.d :=
    fun h => hnot (S.noopen h)
  push_neg at hdyn
  obtain ⟨t, ht, y, hy, hcr, hbig⟩ := hdyn
  have hhe : S.h ≤ exp 2 * S.h := by
    have := one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [S.hh]
  have ht0 : 0 < t := by
    have := S.hh
    rcases ht with rfl | rfl
    · exact this
    · exact mul_pos (exp_pos 2) this
  have hte : t ≤ exp 2 * S.h := by rcases ht with rfl | rfl <;> [exact hhe; exact le_rfl]
  have htT : t < w.T / 2 := lt_of_le_of_lt hte S.hhT
  have hp : ((y : ℂ), (t : ℂ)) ∈ Upoly w.T := w.mem_real (by linarith [S.hρ2]) ht0.le htT
  have hd00 : ‖D.ψ' (0, 0)‖ = S.d := by
    have := S.hψ0
    change D.ψ' (0, 0) = _ at this
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos S.hd]
  obtain ⟨hc1, hc2, hc3⟩ := D.pull_back hp hcr (by rw [hd00]; exact hbig)
  refine ⟨D.q, hq, hcrit, hA, hθd, NormWindow.lamR ^ 2 * t, ⟨?_, ?_⟩, (D.φ (lc * y)).re, ?_, ?_, ?_⟩
  · rw [NormWindow.lamR]; positivity
  · refine le_trans ?_ hhor
    exact mul_le_mul_of_nonneg_left hte (by positivity)
  · refine hc3.trans (le_trans ?_ hclose)
    exact mul_le_mul_of_nonneg_left hy (by norm_num)
  · exact hc1
  · exact hc2

end RecData

end Untwisting
