import Mathlib

/-!
# Disjoint monotone arcs (`lem:disjointarcs`)

At a fixed time, let `q ≠ q'` be local minima of `κ`, and suppose `κ` is strictly increasing in the
distance to `q` on `[q - ℓ, q + ℓ]`, and in the distance to `q'` on `[q' - ℓ', q' + ℓ']`. Then
`|q - q'| ≥ max ℓ ℓ'`. So the monotone arcs (and hence the cores and Dirichlet arcs inside them)
of distinct minima are disjoint, whatever their levels.
-/

open Set Filter Topology

namespace Untwisting

/-- One side: if `κ` is strictly increasing on `[q, q + ℓ]` and `q' > q` is a local minimum,
then `q + ℓ ≤ q'`. -/
lemma right_end_le {κ : ℝ → ℝ} {q q' ℓ : ℝ} (hqq : q < q') (hmono : StrictMonoOn κ (Icc q (q + ℓ)))
    (hmin : IsLocalMin κ q') : q + ℓ ≤ q' := by
  by_contra h
  push Not at h
  -- points just to the left of `q'` lie in `[q, q + ℓ]`, where `κ < κ(q')`
  have hev : ∀ᶠ y in 𝓝[<] q', κ y < κ q' := by
    filter_upwards [Ioo_mem_nhdsLT hqq] with y hy
    exact hmono ⟨hy.1.le, by linarith [hy.2]⟩ ⟨hqq.le, h.le⟩ hy.2
  have hmin' : ∀ᶠ y in 𝓝[<] q', κ q' ≤ κ y := nhdsWithin_le_nhds hmin
  obtain ⟨y, hy1, hy2⟩ := (hev.and hmin').exists
  linarith

/-- The mirror image: if `κ` is strictly decreasing on `[q' - ℓ', q']` and `q < q'` is a local
minimum, then `q ≤ q' - ℓ'`. -/
lemma left_end_ge {κ : ℝ → ℝ} {q q' ℓ' : ℝ} (hqq : q < q')
    (hanti : StrictAntiOn κ (Icc (q' - ℓ') q')) (hmin : IsLocalMin κ q) : q ≤ q' - ℓ' := by
  have hm : IsLocalMin κ (-(-q)) := by simpa using hmin
  have := right_end_le (κ := fun y => κ (-y)) (q := -q') (q' := -q) (ℓ := ℓ') (by linarith)
    (fun a ha b hb hab => hanti ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith))
    (hm.comp_continuous continuous_neg.continuousAt)
  linarith

/-- `lem:disjointarcs`. -/
theorem disjoint_arcs {κ : ℝ → ℝ} {q q' ℓ ℓ' : ℝ} (hne : q ≠ q')
    (hq : IsLocalMin κ q) (hq' : IsLocalMin κ q')
    (hmono : StrictMonoOn κ (Icc q (q + ℓ))) (hanti : StrictAntiOn κ (Icc (q - ℓ) q))
    (hmono' : StrictMonoOn κ (Icc q' (q' + ℓ'))) (hanti' : StrictAntiOn κ (Icc (q' - ℓ') q')) :
    max ℓ ℓ' ≤ |q - q'| := by
  rcases hne.lt_or_gt with h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h1 := right_end_le h hmono hq'
    have h2 := left_end_ge h hanti' hq
    exact max_le (by linarith) (by linarith)
  · rw [abs_of_pos (by linarith)]
    have h1 := right_end_le h hmono' hq
    have h2 := left_end_ge h hanti hq'
    exact max_le (by linarith) (by linarith)

end Untwisting
