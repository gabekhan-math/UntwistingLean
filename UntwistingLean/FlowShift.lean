import UntwistingLean.FlowLevels
import UntwistingLean.FlowRec

/-!
# Integer shifts of flow patches

The flow is `1`-periodic in the material coordinate, so translating the chart of a flow patch by an
integer `n` gives a flow patch centred at the translated point, with *the same* complexified system
(`shift`). Its window, descent chain and own level are those of the original (`window_shift`,
`chain_shift`, `ownLevel_shift`), and its material points are translated by `n` (`xr_shift`).
This makes all the level data of Step 3 `1`-periodic once patches are chosen on one period.
-/

open Set Metric Real

namespace Untwisting

namespace FlowPatch
variable {Φ : OmegaFlow} {Γ : ℝ} (P : FlowPatch Φ Γ)

/-- The patch with its chart translated by the integer `n`. -/
noncomputable def shift (n : ℤ) : FlowPatch Φ Γ where
  toPatch := P.toPatch
  y := fun ξ => P.y ξ + n
  hyd := fun ξ => by
    have h := (P.hyd ξ).add_const (n : ℝ)
    rwa [(Φ.hper (P.y ξ) P.tc P.tc_mem n).2.1.symm] at h
  htime := P.htime
  hκ := fun ξ t hp => by
    have ht : t ∈ Ico 0 Φ.ω := by
      have h := P.htime
      have hT : 0 ≤ P.w ^ 2 * P.T := by have := P.hw; have := P.T_pos; positivity
      have hm := hp.2
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
      obtain ⟨h1, h2⟩ := abs_lt.1 hm
      exact ⟨by linarith, by linarith⟩
    rw [(Φ.hper (P.y ξ) t ht n).1]; exact P.hκ ξ t hp
  hν := fun ξ t hp => by
    have ht : t ∈ Ico 0 Φ.ω := by
      have h := P.htime
      have hm := hp.2
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
      obtain ⟨h1, h2⟩ := abs_lt.1 hm
      exact ⟨by linarith, by linarith⟩
    rw [(Φ.hper (P.y ξ) t ht n).2.1, (Φ.hper (P.y ξ) P.tc P.tc_mem n).2.1]; exact P.hν ξ t hp
  hζ := fun ξ t hp => by
    have ht : t ∈ Ico 0 Φ.ω := by
      have h := P.htime
      have hm := hp.2
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
      obtain ⟨h1, h2⟩ := abs_lt.1 hm
      exact ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2, h3⟩ := Φ.hper (P.y ξ) t ht n
    rw [h1, h2, h3, (Φ.hper (P.y ξ) P.tc P.tc_mem n).2.1]; exact P.hζ ξ t hp

@[simp] lemma shift_toPatch (n : ℤ) : (P.shift n).toPatch = P.toPatch := rfl
@[simp] lemma shift_y (n : ℤ) (ξ : ℝ) : (P.shift n).y ξ = P.y ξ + n := rfl

lemma window_shift (n : ℤ) : (P.shift n).window = P.window := rfl

lemma xr_shift (n : ℤ) (D : RecData P.window) (s : ℝ) :
    (P.shift n).xr D s = P.xr D s + n := rfl

lemma tr_shift (n : ℤ) (D : RecData P.window) : (P.shift n).tr D = P.tr D := rfl

variable (E : Expo) (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ)

lemma isFlat_shift (n : ℤ) : IsFlat E (P.shift n) ↔ IsFlat E P := Iff.rfl

lemma descend_shift (n : ℤ) (hflat) :
    (P.shift n).descend hM hL hflat = (P.descend hM hL hflat).shift n := rfl

omit hM hL in
lemma descend_eq {Q Q' : FlowPatch Φ Γ} (h : Q = Q') (hM : 6 ≤ Γ) (hL : 15 ≤ Real.log Γ) (hf hf') :
    Q.descend hM hL hf = Q'.descend hM hL hf' := by subst h; rfl

lemma chain_shift (n : ℤ) (m : ℕ) : chain E hM hL (P.shift n) m = (chain E hM hL P m).shift n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [chain]
    split_ifs with h1 h2 h2
    · exact (descend_eq ih hM hL _ (flat_desc E _ (by linarith) h2)).trans rfl
    · rw [ih] at h1; exact absurd h1 h2
    · exact absurd (ih ▸ h2 : IsFlat E (chain E hM hL (P.shift n) m)) h1
    · exact ih

lemma ownLevel_shift (n : ℤ) : ownLevel E (P.shift n) hM hL = ownLevel E P hM hL := by
  classical
  have key : ∀ m, IsFlat E (chain E hM hL (P.shift n) m) ↔ IsFlat E (chain E hM hL P m) := fun m => by
    rw [chain_shift]; exact isFlat_shift _ E n
  unfold ownLevel
  refine le_antisymm (Nat.find_mono fun m h h' => h ((key m).1 h'))
    (Nat.find_mono fun m h h' => h ((key m).2 h'))

end FlowPatch

end Untwisting
