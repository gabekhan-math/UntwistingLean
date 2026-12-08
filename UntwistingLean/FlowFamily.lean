import UntwistingLean.FlowCells2

/-!
# Existence of a patch family (from `LevelZero`)

Where the curvature satisfies `κ² ≤ M` on `[t₀ - 2/M, t₁ + 1/M]`, `LevelZero` gives a level-0 patch
centred at every `(x₀, r)`, `r ∈ [t₀, t₁]`. Choosing one for `x₀ ∈ (0, 1]` and translating it by
integers gives a `1`-periodic patch choice at every time, with common scales: a `PatchFamily`.
-/

open Set Metric Real

namespace Untwisting

variable {Φ : OmegaFlow}

/-- **A patch family exists** on any time interval where `LevelZero`'s curvature hypothesis holds. -/
theorem exists_family (hLZ : LevelZero Φ) :
    ∃ c0 C0 M0 : ℝ, 0 < c0 ∧ 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M → ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      0 ≤ t₀ - 2 / M → t₁ + 1 / M < Φ.ω →
      (∀ x, ∀ r ∈ Icc (t₀ - 2 / M) (t₁ + 1 / M), Φ.κ x r ^ 2 ≤ M) →
      ∃ F : PatchFamily Φ M t₀ t₁, F.eps0 = max 1 (C0 / 3) * √M ∧ F.w0 = c0 / √M ∧ F.T0 = 1 := by
  obtain ⟨c0, C0, M0, hc0, hM0, hLZ⟩ := hLZ
  refine ⟨c0, C0, M0, hc0, hM0, fun M hM t₀ t₁ h01 h0 h1 hκ => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le hM0 hM
  -- a level-0 patch at every `(x₀, r)`
  have hex : ∀ r ∈ Icc t₀ t₁, ∀ x₀ : ℝ, ∃ P : FlowPatch Φ M, P.y P.xc = x₀ ∧ P.tc = r ∧
      P.ε = max 1 (C0 / 3) * √M ∧ P.w = c0 / √M ∧ P.T = 1 := fun r hr x₀ =>
    hLZ M hM x₀ r r (by linarith [hr.1]) (by linarith [hr.2])
      (fun x s hs => hκ x s ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩)
      (by rw [sub_self, abs_zero]; positivity)
  classical
  let base : (r : ℝ) → r ∈ Icc t₀ t₁ → ℝ → FlowPatch Φ M := fun r hr x₀ =>
    Classical.choose (hex r hr x₀)
  have hbase : ∀ r hr x₀, (base r hr x₀).y (base r hr x₀).xc = x₀ ∧ (base r hr x₀).tc = r ∧
      (base r hr x₀).ε = max 1 (C0 / 3) * √M ∧ (base r hr x₀).w = c0 / √M ∧ (base r hr x₀).T = 1 :=
    fun r hr x₀ => Classical.choose_spec (hex r hr x₀)
  let pc : (r : ℝ) → r ∈ Icc t₀ t₁ → PatchChoice Φ M r := fun r hr =>
    { pat := fun x => (base r hr (toIocMod one_pos 0 x)).shift (toIocDiv one_pos 0 x)
      centre := fun x => by
        refine ⟨?_, (hbase r hr _).2.1⟩
        show (base r hr (toIocMod one_pos 0 x)).y (base r hr (toIocMod one_pos 0 x)).xc
          + (toIocDiv one_pos 0 x : ℝ) = x
        rw [(hbase r hr _).1]
        have := toIocMod_add_toIocDiv_zsmul one_pos (0 : ℝ) x
        rwa [zsmul_one] at this
      per := fun x n => by
        have hm : toIocMod one_pos 0 (x + n) = toIocMod one_pos 0 x := by
          have := toIocMod_add_zsmul one_pos (0 : ℝ) x n
          rwa [zsmul_one] at this
        have hd : toIocDiv one_pos 0 (x + n) = toIocDiv one_pos 0 x + n := by
          have := toIocDiv_add_zsmul one_pos (0 : ℝ) x n
          rwa [zsmul_one] at this
        show (base r hr (toIocMod one_pos 0 (x + n))).shift (toIocDiv one_pos 0 (x + n))
          = ((base r hr (toIocMod one_pos 0 x)).shift (toIocDiv one_pos 0 x)).shift n
        rw [hm, hd, FlowPatch.shift_shift]
      eps0 := max 1 (C0 / 3) * √M
      w0 := c0 / √M
      T0 := 1
      heps := fun x => (hbase r hr _).2.2.1
      hw := fun x => (hbase r hr _).2.2.2.1
      hT := fun x => (hbase r hr _).2.2.2.2 }
  let F : PatchFamily Φ M t₀ t₁ :=
    { pc := pc
      eps0 := max 1 (C0 / 3) * √M
      w0 := c0 / √M
      T0 := 1
      heps := fun _ _ => rfl
      hw := fun _ _ => rfl
      hT := fun _ _ => rfl }
  exact ⟨F, rfl, rfl, rfl⟩

end Untwisting
