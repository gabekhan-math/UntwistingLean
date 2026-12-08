import Mathlib

/-!
# Lipschitz bounds in arclength

At a fixed time, in a material coordinate `x` with arclength `S` (`S' = ν > 0`) and `κ' = ν κ_s`:
if `|κ_s| ≤ C` between `x₀` and `y`, then `|κ(y) - κ(x₀)| ≤ C |S(y) - S(x₀)|`.
(The functions `C S ∓ κ` are monotone on the segment.)
-/

open Set

namespace Untwisting

lemma lipschitz_arclength {κ κs S ν : ℝ → ℝ} {C x₀ y : ℝ}
    (hκ : ∀ x, HasDerivAt κ (ν x * κs x) x) (hS : ∀ x, HasDerivAt S (ν x) x)
    (hν : ∀ x, 0 < ν x) (hC : ∀ x ∈ uIcc x₀ y, |κs x| ≤ C) :
    |κ y - κ x₀| ≤ C * |S y - S x₀| := by
  -- `C S - κ` and `C S + κ` are monotone on the segment
  have hmono : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → MonotoneOn (fun x => C * S x - σ * κ x) (uIcc x₀ y) := by
    intro σ hσ
    apply monotoneOn_of_deriv_nonneg (convex_uIcc x₀ y)
    · exact fun x _ => (((hS x).const_mul C).sub ((hκ x).const_mul σ)).continuousAt.continuousWithinAt
    · exact fun x _ => (((hS x).const_mul C).sub ((hκ x).const_mul σ)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun x => C * S x - σ * κ x) (C * ν x - σ * (ν x * κs x)) x :=
        ((hS x).const_mul C).sub ((hκ x).const_mul σ)
      rw [hd.deriv]
      have hb := abs_le.mp (hC x (interior_subset hx))
      have hνx := hν x
      rcases hσ with rfl | rfl <;> nlinarith [hb.1, hb.2]
  have hS_mono : StrictMono S := strictMono_of_deriv_pos (fun x => by rw [(hS x).deriv]; exact hν x)
  rcases le_total x₀ y with h | h
  · have h1 := hmono 1 (Or.inl rfl) left_mem_uIcc right_mem_uIcc h
    have h2 := hmono (-1) (Or.inr rfl) left_mem_uIcc right_mem_uIcc h
    rw [abs_of_nonneg (sub_nonneg.mpr (hS_mono.monotone h)), abs_le]
    constructor <;> linarith
  · have h1 := hmono 1 (Or.inl rfl) right_mem_uIcc left_mem_uIcc h
    have h2 := hmono (-1) (Or.inr rfl) right_mem_uIcc left_mem_uIcc h
    rw [abs_of_nonpos (sub_nonpos.mpr (hS_mono.monotone h)), abs_le]
    constructor <;> linarith

end Untwisting
