import Mathlib

/-!
# Holomorphic branches (`lem:holo`)

A quantitative holomorphic implicit function theorem, by Newton's iteration with a frozen
derivative. Let `f(ξ, σ)` be jointly holomorphic on `B̄(q, r) × B(σ_c, r')`, with
`‖f ξ σ - f ξ' σ - a (ξ - ξ')‖ ≤ (‖a‖/2) ‖ξ - ξ'‖` (a frozen-derivative bound) and
`‖f q σ‖ ≤ ‖a‖ r / 2`. Then `T_σ ξ = ξ - f ξ σ / a` is a `1/2`-contraction of `B̄(q, r)`, its
iterates from `q` are holomorphic in `σ` and converge uniformly, and the limit `ξ(σ)` is the
unique zero of `f(·, σ)` in `B̄(q, r)`, holomorphic in `σ`.

In `lem:holo`, `f = ∂_ξ(ψψ*)`, `a = ∂_ξ f(q, σ_c) ≥ b²/4`, and the two hypotheses follow from
the second-derivative bounds with `r₁ = b²/pp` and `r₂ = r₁ b²/pp`. Realness of the branch
(`holo_branch_real`) comes from uniqueness and the reflection symmetry (W1).
-/

open Metric Set Filter Topology

namespace Untwisting

/-- Newton's iteration with frozen derivative `a`, started at `q`. -/
noncomputable def newtonIter (f : ℂ → ℂ → ℂ) (a q : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => q
  | n + 1 => fun σ => newtonIter f a q n σ - f (newtonIter f a q n σ) σ / a

section
variable {f : ℂ → ℂ → ℂ} {a q σc : ℂ} {r r' : ℝ}

lemma newton_contract (ha : a ≠ 0) {σ : ℂ}
    (hlip : ∀ ξ ∈ closedBall q r, ∀ ξ' ∈ closedBall q r,
      ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖)
    {ξ ξ' : ℂ} (hξ : ξ ∈ closedBall q r) (hξ' : ξ' ∈ closedBall q r) :
    ‖(ξ - f ξ σ / a) - (ξ' - f ξ' σ / a)‖ ≤ 1 / 2 * ‖ξ - ξ'‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : (ξ - f ξ σ / a) - (ξ' - f ξ' σ / a) = -((f ξ σ - f ξ' σ - a * (ξ - ξ')) / a) := by
    field_simp; ring
  rw [e, norm_neg, norm_div, div_le_iff₀ ha']
  calc _ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖ := hlip ξ hξ ξ' hξ'
    _ = 1 / 2 * ‖ξ - ξ'‖ * ‖a‖ := by ring

/-- The iterates stay in the ball and their steps decay geometrically. -/
lemma newton_bounds (ha : a ≠ 0) (hr : 0 ≤ r) {σ : ℂ}
    (hlip : ∀ ξ ∈ closedBall q r, ∀ ξ' ∈ closedBall q r,
      ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖)
    (hq : ‖f q σ‖ ≤ ‖a‖ * r / 2) (n : ℕ) :
    ‖newtonIter f a q n σ - q‖ ≤ r * (1 - (1 / 2) ^ n) ∧
      ‖newtonIter f a q (n + 1) σ - newtonIter f a q n σ‖ ≤ r / 2 * (1 / 2) ^ n := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hTq : ‖(q - f q σ / a) - q‖ ≤ r / 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_div, div_le_iff₀ ha']; linarith
  have hmem : ∀ n, ‖newtonIter f a q n σ - q‖ ≤ r * (1 - (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero => simp [newtonIter]
    | succ n ih =>
      have hin : newtonIter f a q n σ ∈ closedBall q r := by
        rw [mem_closedBall, dist_eq_norm]
        refine ih.trans ?_
        have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
      have hc := newton_contract ha hlip hin (mem_closedBall_self hr)
      show ‖(newtonIter f a q n σ - f (newtonIter f a q n σ) σ / a) - q‖ ≤ _
      calc _ ≤ ‖(newtonIter f a q n σ - f (newtonIter f a q n σ) σ / a) - (q - f q σ / a)‖
            + ‖(q - f q σ / a) - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1 / 2 * (r * (1 - (1 / 2) ^ n)) + r / 2 := by
            gcongr
            exact hc.trans (by gcongr)
        _ = r * (1 - (1 / 2) ^ (n + 1)) := by ring
  refine ⟨hmem n, ?_⟩
  have hin : ∀ n, newtonIter f a q n σ ∈ closedBall q r := fun n => by
    rw [mem_closedBall, dist_eq_norm]
    refine (hmem n).trans ?_
    have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  induction n with
  | zero => simpa [newtonIter] using hTq
  | succ n ih =>
    have hc := newton_contract ha hlip (hin (n + 1)) (hin n)
    show ‖(newtonIter f a q (n + 1) σ - f (newtonIter f a q (n + 1) σ) σ / a)
      - (newtonIter f a q n σ - f (newtonIter f a q n σ) σ / a)‖ ≤ _
    calc _ ≤ 1 / 2 * ‖newtonIter f a q (n + 1) σ - newtonIter f a q n σ‖ := hc
      _ ≤ 1 / 2 * (r / 2 * (1 / 2) ^ n) := by gcongr
      _ = r / 2 * (1 / 2) ^ (n + 1) := by ring

lemma newton_mem (ha : a ≠ 0) (hr : 0 ≤ r) {σ : ℂ}
    (hlip : ∀ ξ ∈ closedBall q r, ∀ ξ' ∈ closedBall q r,
      ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖)
    (hq : ‖f q σ‖ ≤ ‖a‖ * r / 2) (n : ℕ) : newtonIter f a q n σ ∈ closedBall q r := by
  rw [mem_closedBall, dist_eq_norm]
  refine (newton_bounds ha hr hlip hq n).1.trans ?_
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

/-- `lem:holo`, the zero: a holomorphic branch of zeros, unique in the ball. -/
theorem holo_branch (ha : a ≠ 0) (hr : 0 < r)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) (closedBall q r ×ˢ ball σc r'))
    (hlip : ∀ σ ∈ ball σc r', ∀ ξ ∈ closedBall q r, ∀ ξ' ∈ closedBall q r,
      ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖)
    (hq : ∀ σ ∈ ball σc r', ‖f q σ‖ ≤ ‖a‖ * r / 2) :
    ∃ ξ : ℂ → ℂ, DifferentiableOn ℂ ξ (ball σc r') ∧ ∀ σ ∈ ball σc r',
      ξ σ ∈ closedBall q r ∧ f (ξ σ) σ = 0 ∧ ∀ ζ ∈ closedBall q r, f ζ σ = 0 → ζ = ξ σ := by
  set F : ℕ → ℂ → ℂ := fun n σ => newtonIter f a q (n + 1) σ - newtonIter f a q n σ
  set u : ℕ → ℝ := fun n => r / 2 * (1 / 2) ^ n
  have hu : Summable u := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hFle : ∀ n, ∀ σ ∈ ball σc r', ‖F n σ‖ ≤ u n := fun n σ hσ =>
    (newton_bounds ha hr.le (hlip σ hσ) (hq σ hσ) n).2
  -- each iterate is holomorphic
  have hdiff : ∀ n, DifferentiableOn ℂ (newtonIter f a q n) (ball σc r') := by
    intro n
    induction n with
    | zero => exact differentiableOn_const q
    | succ n ih =>
      have hcomp : DifferentiableOn ℂ (fun σ => f (newtonIter f a q n σ) σ) (ball σc r') := by
        have := hf.comp (ih.prodMk differentiableOn_id) (fun σ hσ =>
          ⟨newton_mem ha hr.le (hlip σ hσ) (hq σ hσ) n, hσ⟩)
        exact this
      exact ih.sub (hcomp.div_const a)
  set ξ : ℂ → ℂ := fun σ => q + ∑' n, F n σ
  have hξd : DifferentiableOn ℂ ξ (ball σc r') :=
    (differentiableOn_const q).add (Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n => (hdiff (n + 1)).sub (hdiff n)) isOpen_ball hFle)
  refine ⟨ξ, hξd, fun σ hσ => ?_⟩
  have hlipσ := hlip σ hσ
  have hmemσ := newton_mem ha hr.le hlipσ (hq σ hσ)
  -- the iterates converge to `ξ σ`
  have hsum : HasSum (fun n => F n σ) (ξ σ - q) := by
    have : Summable (fun n => F n σ) := Summable.of_norm_bounded hu (fun n => hFle n σ hσ)
    simpa [ξ] using this.hasSum
  have htend : Tendsto (fun n => newtonIter f a q n σ) atTop (𝓝 (ξ σ)) := by
    have h := hsum.tendsto_sum_nat
    have e : ∀ n, ∑ i ∈ Finset.range n, F i σ = newtonIter f a q n σ - q := fun n => by
      simp only [F]; rw [Finset.sum_range_sub (fun i => newtonIter f a q i σ)]; rfl
    simp only [e] at h
    simpa using h.add_const q
  have hξmem : ξ σ ∈ closedBall q r :=
    isClosed_closedBall.mem_of_tendsto htend (Eventually.of_forall hmemσ)
  -- `ξ σ` is a fixed point of `T_σ`
  set T : ℂ → ℂ := fun z => z - f z σ / a
  have hT1 : Tendsto (fun n => newtonIter f a q (n + 1) σ) atTop (𝓝 (T (ξ σ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => 1 / 2 * ‖newtonIter f a q n σ - ξ σ‖) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 htend).const_mul (1 / 2 : ℝ))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    exact newton_contract ha hlipσ (hmemσ n) hξmem
  have hT2 : Tendsto (fun n => newtonIter f a q (n + 1) σ) atTop (𝓝 (ξ σ)) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hfix : T (ξ σ) = ξ σ := tendsto_nhds_unique hT1 hT2
  have hzero : f (ξ σ) σ = 0 := by
    have : f (ξ σ) σ / a = 0 := by
      have := hfix; simp only [T] at this; linear_combination -this
    rwa [div_eq_zero_iff, or_iff_left ha] at this
  refine ⟨hξmem, hzero, fun ζ hζ hfζ => ?_⟩
  have hc := newton_contract ha hlipσ hζ hξmem
  rw [hfζ, hzero, zero_div, sub_zero, sub_zero] at hc
  have : ‖ζ - ξ σ‖ = 0 := by linarith [norm_nonneg (ζ - ξ σ)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end

section
variable {f : ℂ → ℂ → ℂ} {a q σc : ℂ} {r r' : ℝ}

/-- Realness (`lem:holo`, via (W1)): if `f(ξ̄, σ̄) = conj f(ξ, σ)`, `q` and `σ_c` are real, and the
zero is unique in the ball, then `ξ(σ̄) = conj ξ(σ)`; in particular `ξ` is real at real times. -/
theorem holo_branch_conj {ξ : ℂ → ℂ} (hq : q.im = 0) (hσc : σc.im = 0)
    (hrefl : ∀ z ∈ closedBall q r, ∀ w ∈ ball σc r',
      f (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (f z w))
    (hbr : ∀ σ ∈ ball σc r', ξ σ ∈ closedBall q r ∧ f (ξ σ) σ = 0 ∧
      ∀ ζ ∈ closedBall q r, f ζ σ = 0 → ζ = ξ σ)
    {σ : ℂ} (hσ : σ ∈ ball σc r') : ξ (starRingEnd ℂ σ) = starRingEnd ℂ (ξ σ) := by
  have hqc : starRingEnd ℂ q = q := Complex.conj_eq_iff_im.2 hq
  have hσcc : starRingEnd ℂ σc = σc := Complex.conj_eq_iff_im.2 hσc
  have hσ' : starRingEnd ℂ σ ∈ ball σc r' := by
    rw [mem_ball, dist_eq_norm, ← hσcc, ← map_sub, Complex.norm_conj, ← dist_eq_norm]; exact hσ
  obtain ⟨hm, hz, -⟩ := hbr σ hσ
  obtain ⟨-, -, huniq⟩ := hbr _ hσ'
  refine (huniq _ ?_ ?_).symm
  · rw [mem_closedBall, dist_eq_norm, ← hqc, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
    exact hm
  · rw [hrefl _ hm _ hσ, hz, map_zero]

theorem holo_branch_real {ξ : ℂ → ℂ} (hq : q.im = 0) (hσc : σc.im = 0)
    (hrefl : ∀ z ∈ closedBall q r, ∀ w ∈ ball σc r',
      f (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (f z w))
    (hbr : ∀ σ ∈ ball σc r', ξ σ ∈ closedBall q r ∧ f (ξ σ) σ = 0 ∧
      ∀ ζ ∈ closedBall q r, f ζ σ = 0 → ζ = ξ σ)
    {σ : ℂ} (hσ : σ ∈ ball σc r') (hσr : σ.im = 0) : (ξ σ).im = 0 := by
  have h := holo_branch_conj hq hσc hrefl hbr hσ
  rw [Complex.conj_eq_iff_im.2 hσr] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- The frozen-derivative bound from a bound on `∂_ξ f`. -/
lemma lip_of_deriv {σ : ℂ} {f' : ℂ → ℂ}
    (hd : ∀ ξ ∈ closedBall q r, HasDerivWithinAt (fun z => f z σ) (f' ξ) (closedBall q r) ξ)
    (hb : ∀ ξ ∈ closedBall q r, ‖f' ξ - a‖ ≤ ‖a‖ / 2) :
    ∀ ξ ∈ closedBall q r, ∀ ξ' ∈ closedBall q r,
      ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ ≤ ‖a‖ / 2 * ‖ξ - ξ'‖ := by
  intro ξ hξ ξ' hξ'
  have hg : ∀ z ∈ closedBall q r,
      HasDerivWithinAt (fun z => f z σ - a * z) (f' z - a) (closedBall q r) z := fun z hz => by
    have := (hd z hz).sub ((hasDerivWithinAt_id z (closedBall q r)).const_mul a)
    simp only [id, mul_one] at this
    exact this
  have := (convex_closedBall q r).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb hξ' hξ
  calc ‖f ξ σ - f ξ' σ - a * (ξ - ξ')‖ = ‖(f ξ σ - a * ξ) - (f ξ' σ - a * ξ')‖ := by ring_nf
    _ ≤ _ := this

/-- `lem:holo` with explicit radii: if `‖∂_ξ f(ξ,σ) - a‖ ≤ M(|ξ - q| + |σ - σ_c|)` and
`‖f(q,σ)‖ ≤ M|σ - σ_c|`, the branch exists with `r = ‖a‖/(4M)` and
`r' = min(‖a‖/(4M), ‖a‖²/(8M²))` (the paper's `r₁ = b²/pp`, `r₂ = r₁ b²/pp`). -/
theorem holo_branch_quant {M : ℝ} (ha : a ≠ 0) (hM : 0 < M) {f' : ℂ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2)
      (closedBall q (‖a‖ / (4 * M)) ×ˢ ball σc (min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2)))))
    (hd : ∀ σ ∈ ball σc (min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2))),
      ∀ ξ ∈ closedBall q (‖a‖ / (4 * M)),
      HasDerivWithinAt (fun z => f z σ) (f' ξ σ) (closedBall q (‖a‖ / (4 * M))) ξ)
    (hf' : ∀ ξ σ, ‖f' ξ σ - a‖ ≤ M * (‖ξ - q‖ + ‖σ - σc‖))
    (hfq : ∀ σ, ‖f q σ‖ ≤ M * ‖σ - σc‖) :
    ∃ ξ : ℂ → ℂ, DifferentiableOn ℂ ξ (ball σc (min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2)))) ∧
      ∀ σ ∈ ball σc (min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2))),
      ξ σ ∈ closedBall q (‖a‖ / (4 * M)) ∧ f (ξ σ) σ = 0 ∧
        ∀ ζ ∈ closedBall q (‖a‖ / (4 * M)), f ζ σ = 0 → ζ = ξ σ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  set r := ‖a‖ / (4 * M)
  set r' := min (‖a‖ / (4 * M)) (‖a‖ ^ 2 / (8 * M ^ 2))
  have hr : 0 < r := by positivity
  have hr'1 : r' ≤ ‖a‖ / (4 * M) := min_le_left _ _
  have hr'2 : r' ≤ ‖a‖ ^ 2 / (8 * M ^ 2) := min_le_right _ _
  refine holo_branch ha hr hf (fun σ hσ => lip_of_deriv (hd σ hσ) (fun ξ hξ => ?_))
    (fun σ hσ => ?_)
  · have h1 : ‖ξ - q‖ ≤ r := by rw [← dist_eq_norm]; exact hξ
    have h2 : ‖σ - σc‖ ≤ r' := by rw [← dist_eq_norm]; exact (mem_ball.1 hσ).le
    calc ‖f' ξ σ - a‖ ≤ M * (‖ξ - q‖ + ‖σ - σc‖) := hf' ξ σ
      _ ≤ M * (‖a‖ / (4 * M) + ‖a‖ / (4 * M)) := by gcongr; exact h2.trans hr'1
      _ = ‖a‖ / 2 := by field_simp; ring
  · have h2 : ‖σ - σc‖ ≤ r' := by rw [← dist_eq_norm]; exact (mem_ball.1 hσ).le
    calc ‖f q σ‖ ≤ M * ‖σ - σc‖ := hfq σ
      _ ≤ M * (‖a‖ ^ 2 / (8 * M ^ 2)) := by gcongr; exact h2.trans hr'2
      _ = ‖a‖ * r / 2 := by simp only [r]; field_simp; ring

/-- The squared gap `G(σ) = Φ(ξ(σ), σ)` of a branch is holomorphic, with `|G| ≤ sup |Φ|`. -/
theorem holo_gap {Φ : ℂ → ℂ → ℂ} {ξ : ℂ → ℂ} {𝓜 : ℝ}
    (hΦ : DifferentiableOn ℂ (fun p : ℂ × ℂ => Φ p.1 p.2) (closedBall q r ×ˢ ball σc r'))
    (hΦM : ∀ z ∈ closedBall q r, ∀ w ∈ ball σc r', ‖Φ z w‖ ≤ 𝓜)
    (hξ : DifferentiableOn ℂ ξ (ball σc r')) (hξm : ∀ σ ∈ ball σc r', ξ σ ∈ closedBall q r) :
    DifferentiableOn ℂ (fun σ => Φ (ξ σ) σ) (ball σc r') ∧
      ∀ σ ∈ ball σc r', ‖Φ (ξ σ) σ‖ ≤ 𝓜 :=
  ⟨hΦ.comp (hξ.prodMk differentiableOn_id) (fun σ hσ => ⟨hξm σ hσ, hσ⟩),
    fun σ hσ => hΦM _ (hξm σ hσ) σ hσ⟩

end

end Untwisting
