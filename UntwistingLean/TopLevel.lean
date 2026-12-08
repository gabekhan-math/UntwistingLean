import Mathlib
import UntwistingLean.Accounting
import UntwistingLean.EntropyDropAsymptotics

/-!
# The top-level argument

`Accounting` took the entropy drop `lem:closing` as a field. Here it is replaced by the data that
`lem:closing` is proved from, at each record time `t_j`, with `m_j = M̄_{t_j} = M j / 8`:
* the curve, parametrised by arclength on `[0, L_j]`, with `L_j ≤ L₀`;
* the plateau `A_j` of `lem:record` (`κ ≥ √m_j/2`, total curvature `≥ 1/84`);
* the total curvature bound `∫ κ ≤ K₀`;
* the crossing estimate `prop:crossing`, as `∫_{v ≥ V} κ log v ≤ X_j` with `X_j` at most the
  crossing error, for `V = m_j^{1/(336 K₀)}`;
* the entropy inequality `E ≥ E₀ + 𝒟 - II` of `lem:entropy`.

`FlowData.false` derives `lem:closing` from these data (by `entropy_drop_slice` and
`entropy_drop`), and then the contradiction (by `Accounting.false`).
-/

open MeasureTheory Set Real Filter Topology

namespace Untwisting

/-- The data at one record time, with `m = M̄_t`. -/
structure RecordSlice (K₀ Cx B ω L₀ E₀ m II D : ℝ) where
  (L : ℝ)
  (κ v : ℝ → ℝ)
  (A : Set ℝ)
  (X : ℝ)
  hL : 0 ≤ L
  hLL : L ≤ L₀
  hκ : ∀ x ∈ Icc 0 L, 0 < κ x
  hv : ∀ x ∈ Icc 0 L, 0 < v x
  hvm : Measurable v
  hA : A ⊆ Icc 0 L
  hAm : MeasurableSet A
  hplat : ∀ x ∈ A, Real.sqrt m / 2 ≤ κ x
  hAK : 1 / 84 ≤ ∫ x in A, κ x
  hK : ∫ x in Icc 0 L, κ x ≤ K₀
  hintv : IntegrableOn (fun x => κ x * log (v x)) (Icc 0 L)
  hintk : IntegrableOn (fun x => κ x * log (κ x)) (Icc 0 L)
  hintκ : IntegrableOn κ (Icc 0 L)
  hcross : ∫ x in Icc 0 L ∩ {x | m ^ (1 / (336 * K₀)) ≤ v x}, κ x * log (v x) ≤ X
  hX : X ≤ crossErr Cx (1 / (336 * K₀)) B ω m
  hent : E₀ + D - II ≤ (∫ x in Icc 0 L, κ x * log (v x)) - ∫ x in Icc 0 L, κ x * log (κ x)

/-- The data of the whole argument. -/
structure FlowData extends AccountingBase where
  /-- `Bt` bounds `L₀/√t` at late times -/
  (K₀ Cx Bt ω L₀ E₀ : ℝ)
  hK₀ : 0 < K₀
  hCx : 0 ≤ Cx
  hBt : 0 ≤ Bt
  hω : 0 < ω
  slice : ∀ j, 4 ≤ M j / 8 → RecordSlice K₀ Cx Bt ω L₀ E₀ (M j / 8) (II j) (D j)

/-- `lem:closing` from slices at a sequence of record times with `m_j → ∞`. -/
theorem closing_of_slices {K₀ Cx Bt ω L₀ E₀ : ℝ} (hK₀ : 0 < K₀) (hCx : 0 ≤ Cx) (hBt : 0 ≤ Bt)
    (hω : 0 < ω) {m II D : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (slice : ∀ j, 4 ≤ m j → RecordSlice K₀ Cx Bt ω L₀ E₀ (m j) (II j) (D j)) :
    ∀ᶠ j in atTop,
      Real.log (m j) / 336 - (Real.log 2 / 84 + L₀ * exp (-1) + 1 - E₀) ≤ II j - D j := by
  have hev := hm.eventually (entropy_drop (E₀ := E₀) (L₀ := L₀) hK₀ hCx hBt hω)
  filter_upwards [hev, hm.eventually_ge_atTop 4] with j hj h4
  obtain ⟨L, κ, v, A, X, hL, hLL, hκ, hv, hvm, hA, hAm, hplat, hAK, hK, hintv, hintk, hintκ,
    hcross, hX, hent⟩ := slice j h4
  have hV : 1 ≤ (m j) ^ (1 / (336 * K₀)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hslice := entropy_drop_slice hL h4 hV hκ hv hvm hA hAm hplat hAK hK hintv hintk hintκ
    hcross hent
  have := hj (II j) (D j) X L hLL hX hslice
  linarith

namespace FlowData

variable (F : FlowData)

/-- `lem:closing`, from the slice data. -/
theorem closing : ∃ C, ∀ᶠ j in atTop, Real.log (F.M j / 8) / 336 - C ≤ F.II j - F.D j :=
  ⟨_, closing_of_slices F.hK₀ F.hCx F.hBt F.hω (F.hM.atTop_div_const (by norm_num)) F.slice⟩

/-- The contradiction: a closed twisted flow cannot stay twisted up to its singular time, given
the estimates recorded in `FlowData`. -/
theorem false (F : FlowData) : False :=
  Accounting.false { F.toAccountingBase with closing := F.closing }

end FlowData

end Untwisting
