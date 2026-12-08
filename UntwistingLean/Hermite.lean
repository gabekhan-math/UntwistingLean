import Mathlib

/-!
# `lem:hermite`: heat polynomials in Hermite form

The heat polynomial of Rosenbloom–Widder is
`H_k(z, ς) = ∑_j k!/(j!(k-2j)!) ς^j z^{k-2j}`, and `He_k = Polynomial.hermite k` is the
probabilists' Hermite polynomial.

* `aeval_hermite_sum`: `He_k(x) = ∑_j (-1)^j (2j-1)‼ C(k,2j) x^{k-2j}` (from Mathlib's explicit
  coefficients, re-indexed over `i = k - 2j`);
* `heatPoly_eq_hermite`: `H_k(z, ς) = s^k He_k(z/s)` whenever `s² = -2ς`, `s ≠ 0`. With
  `s = √(2T)` and `s = i√(2T)` this is the pair of identities of `lem:hermite`
  (`heatPoly_neg`, `heatPoly_pos`).
* `hroots_card`: `He_n` has `n` distinct real zeros (Rolle for `He_n e^{-x²/2}`, whose derivative
  is `-He_{n+1} e^{-x²/2}`: a zero of `He_{n+1}` between consecutive zeros of `He_n`, by
  `Finset.card_le_sdiff_of_interleaved`, and one beyond each end, by Rolle on a ray, since the
  Gaussian factor tends to `0`). `aeval_hermite_eq_zero_iff`: every complex zero is real, so the
  zeros are real and simple.
* `exists_hroot_le`: for `n ≥ 2` there is a zero `≤ -1` (each step adds a zero below all earlier
  ones, and `He_2 = x² - 1`).
* `heatPoly_neg_eq_zero_iff`, `heatPoly_pos_eq_zero_iff`: at `ς = -T` the zeros of `H_k` are the
  real points `√(2T) h_j`, at `ς = +T` the imaginary points `i√(2T) h_j`.
-/

open Polynomial Finset Nat

namespace Untwisting

/-- The heat polynomial `H_k(z, ς)`. -/
noncomputable def heatPoly (k : ℕ) (z ς : ℂ) : ℂ :=
  ∑ j ∈ range (k / 2 + 1), (k ! : ℂ) / ((j ! : ℂ) * ((k - 2 * j) ! : ℂ)) * ς ^ j * z ^ (k - 2 * j)

/-- `(2j - 1)‼ 2^j j! = (2j)!`. -/
lemma doubleFactorial_odd_mul (j : ℕ) : (2 * j - 1)‼ * 2 ^ j * j ! = (2 * j)! := by
  cases j with
  | zero => simp
  | succ j =>
    have e : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e, e2, Nat.factorial_eq_mul_doubleFactorial (2 * j + 1), ← e2,
      Nat.doubleFactorial_two_mul]
    ring

/-- Re-indexing a sum over `range (k+1)` by `i = k - 2j` when the terms with `k + i` odd vanish. -/
lemma sum_range_parity {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M)
    (hf : ∀ i, Odd (k + i) → f i = 0) :
    ∑ i ∈ range (k + 1), f i = ∑ j ∈ range (k / 2 + 1), f (k - 2 * j) := by
  have hinj : Set.InjOn (fun j => k - 2 * j) (range (k / 2 + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    omega
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [mem_image, mem_range] at hi ⊢
    obtain ⟨j, _, rfl⟩ := hi
    omega
  · intro i hi hni
    apply hf
    rw [Nat.odd_iff]
    by_contra hodd
    apply hni
    simp only [mem_image, mem_range] at hi ⊢
    refine ⟨(k - i) / 2, by omega, by omega⟩

/-- `He_k` as an explicit sum. -/
lemma aeval_hermite_sum (k : ℕ) (x : ℂ) :
    aeval x (hermite k) = ∑ j ∈ range (k / 2 + 1),
      ((-1) ^ j * ((2 * j - 1)‼ : ℂ) * (k.choose (2 * j) : ℂ)) * x ^ (k - 2 * j) := by
  rw [aeval_eq_sum_range, natDegree_hermite]
  rw [sum_range_parity k _ (fun i hi => by rw [coeff_hermite_of_odd_add hi, zero_smul])]
  apply sum_congr rfl
  intro j hj
  have h2j : 2 * j ≤ k := by simp only [mem_range] at hj; omega
  have hev : Even (k + (k - 2 * j)) := ⟨k - j, by omega⟩
  rw [coeff_hermite_of_even_add hev, zsmul_eq_mul]
  have e1 : k - (k - 2 * j) = 2 * j := by omega
  rw [e1, Nat.mul_div_cancel_left _ (by norm_num), Nat.choose_symm h2j]
  push_cast
  ring

/-- `H_k(z, ς) = s^k He_k(z/s)` when `ς = -s²/2`. -/
theorem heatPoly_eq_hermite (k : ℕ) {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    heatPoly k z (-s ^ 2 / 2) = s ^ k * aeval (z / s) (hermite k) := by
  rw [aeval_hermite_sum, mul_sum]
  unfold heatPoly
  apply sum_congr rfl
  intro j hj
  have h2j : 2 * j ≤ k := by simp only [mem_range] at hj; omega
  -- the combinatorial identity `(2j-1)‼ 2^j j! C(k,2j) (k-2j)! = k!`
  have hn : (2 * j - 1)‼ * 2 ^ j * j ! * (k.choose (2 * j) * (k - 2 * j)!) = k ! := by
    rw [doubleFactorial_odd_mul, ← Nat.choose_mul_factorial_mul_factorial h2j]
    ring
  have hc : ((2 * j - 1)‼ : ℂ) * 2 ^ j * (j ! : ℂ) * ((k.choose (2 * j) : ℂ) * ((k - 2 * j)! : ℂ))
      = (k ! : ℂ) := by exact_mod_cast hn
  have hsk : s ^ k = s ^ (2 * j) * s ^ (k - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  have hj0 : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hk0 : ((k - 2 * j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [hsk, div_pow, div_pow z s, neg_pow, ← pow_mul, ← hc]
  field_simp

/-- `lem:hermite`, first identity: `H_k(z, -T) = (2T)^{k/2} He_k(z/√(2T))`. -/
theorem heatPoly_neg (k : ℕ) {T : ℝ} (hT : 0 < T) (z : ℂ) :
    heatPoly k z (-(T : ℂ)) = (√(2 * T) : ℂ) ^ k * aeval (z / (√(2 * T) : ℂ)) (hermite k) := by
  have hs : (√(2 * T) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  rw [← heatPoly_eq_hermite k hs z]
  congr 1
  have : ((√(2 * T) : ℝ) : ℂ) ^ 2 = ((2 * T : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  rw [this]
  push_cast
  ring

/-- `lem:hermite`, second identity: `H_k(z, T) = (2T)^{k/2} i^k He_k(z/(i√(2T)))`. -/
theorem heatPoly_pos (k : ℕ) {T : ℝ} (hT : 0 < T) (z : ℂ) :
    heatPoly k z (T : ℂ) = (√(2 * T) : ℂ) ^ k * Complex.I ^ k
      * aeval (z / (Complex.I * (√(2 * T) : ℂ))) (hermite k) := by
  have hs0 : (√(2 * T) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hs : Complex.I * (√(2 * T) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs0
  rw [mul_comm ((√(2 * T) : ℂ) ^ k), ← mul_pow, ← heatPoly_eq_hermite k hs z]
  congr 1
  have : ((√(2 * T) : ℝ) : ℂ) ^ 2 = ((2 * T : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  rw [mul_pow, this, Complex.I_sq]
  push_cast
  ring

/-! ## The zeros of `He_n` -/

section Zeros

open Real Filter Topology

/-- Rolle's theorem on a ray: `f(a) = 0` and `f → 0` at `+∞` give a critical point after `a`. -/
lemma rolle_Ioi {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (ha : f a = 0)
    (hlim : Tendsto f atTop (𝓝 0)) : ∃ c, a < c ∧ f' c = 0 := by
  have key : ∀ g g' : ℝ → ℝ, (∀ x, HasDerivAt g (g' x) x) → g a = 0 →
      Tendsto g atTop (𝓝 0) → ∀ y, a < y → 0 < g y → ∃ c, a < c ∧ g' c = 0 := by
    intro g g' hg hga hgl y hy hgy
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
    obtain ⟨b, hb1, hb2⟩ := ((hgl.eventually (gt_mem_nhds hgy)).and (eventually_gt_atTop y)).exists
    rcases le_or_gt 0 (g b) with h0 | h0
    · obtain ⟨a', ha', hga'⟩ := intermediate_value_Icc hy.le hgc.continuousOn
        (⟨by rw [hga]; exact h0, hb1.le⟩ : g b ∈ Set.Icc (g a) (g y))
      obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero (lt_of_le_of_lt ha'.2 hb2)
        hgc.continuousOn hga' (fun x _ => hg x)
      exact ⟨c, lt_of_le_of_lt ha'.1 hc.1, hc'⟩
    · obtain ⟨b', hb', hgb'⟩ := intermediate_value_Icc' hb2.le hgc.continuousOn
        (⟨h0.le, hgy.le⟩ : (0 : ℝ) ∈ Set.Icc (g b) (g y))
      obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero (lt_of_lt_of_le hy hb'.1)
        hgc.continuousOn (by rw [hga, hgb']) (fun x _ => hg x)
      exact ⟨c, hc.1, hc'⟩
  by_cases h : ∃ y, a < y ∧ f y ≠ 0
  · obtain ⟨y, hy, hfy⟩ := h
    rcases lt_or_gt_of_ne hfy with hneg | hpos
    · obtain ⟨c, hc, hc'⟩ := key (fun x => -f x) (fun x => -f' x) (fun x => (hf x).neg)
        (by simp [ha]) (by simpa using hlim.neg) y hy (by linarith)
      exact ⟨c, hc, by linarith⟩
    · exact key f f' hf ha hlim y hy hpos
  · push Not at h
    refine ⟨a + 1, by linarith, ?_⟩
    have hev : f =ᶠ[𝓝 (a + 1)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show a < a + 1 by linarith)] with x hx using h x hx
    exact (hf (a + 1)).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)

/-- Rolle's theorem on a ray to the left. -/
lemma rolle_Iio {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (ha : f a = 0)
    (hlim : Tendsto f atBot (𝓝 0)) : ∃ c, c < a ∧ f' c = 0 := by
  obtain ⟨c, hc, hc'⟩ := rolle_Ioi (f := fun x => f (-x)) (f' := fun x => -f' (-x)) (a := -a)
    (fun x => ((hf (-x)).comp x (hasDerivAt_neg' x)).congr_deriv (by ring))
    (by simpa using ha) (hlim.comp tendsto_neg_atTop_atBot)
  exact ⟨-c, by linarith, by linarith⟩

/-- A polynomial times the Gaussian tends to `0` at infinity. -/
lemma tendsto_aeval_mul_gauss (p : ℤ[X]) :
    Tendsto (fun x : ℝ => aeval x p * exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  have h : ∀ i : ℕ, Tendsto (fun x : ℝ => x ^ i * exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
    intro i
    have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) (i : ℝ)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine this.congr fun x => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      Real.rpow_natCast]
    ring_nf
  simp_rw [aeval_eq_sum_range, Finset.sum_mul]
  have h0 : (0 : ℝ) = ∑ i ∈ range (p.natDegree + 1), p.coeff i • (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp_rw [smul_mul_assoc]
  exact (h i).const_smul (p.coeff i)

/-- `He_n · e^{-x²/2}`. -/
noncomputable def hw (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n) * exp (-(x ^ 2 / 2))

lemma hasDerivAt_hw (n : ℕ) (x : ℝ) :
    HasDerivAt (hw n) (-(aeval x (hermite (n + 1)) * exp (-(x ^ 2 / 2)))) x := by
  have h1 := Polynomial.hasDerivAt_aeval (q := hermite n) x
  have h3 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    refine this.congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun x : ℝ => exp (-(x ^ 2 / 2))) (exp (-(x ^ 2 / 2)) * (-x)) x := h3.exp
  have h := h1.mul h2
  show HasDerivAt (fun y => aeval y (hermite n) * exp (-(y ^ 2 / 2))) _ x
  refine h.congr_deriv ?_
  rw [hermite_succ]
  simp only [map_sub, map_mul, aeval_X]
  ring

/-- The real Hermite polynomial. -/
noncomputable def hermR (n : ℕ) : ℝ[X] := (hermite n).map (algebraMap ℤ ℝ)

lemma hermR_monic (n : ℕ) : (hermR n).Monic := (hermite_monic n).map _

lemma hermR_natDegree (n : ℕ) : (hermR n).natDegree = n := by
  rw [hermR, (hermite_monic n).natDegree_map, natDegree_hermite]

/-- The real zeros of `He_n`. -/
noncomputable def hroots (n : ℕ) : Finset ℝ := (hermR n).roots.toFinset

lemma mem_hroots {n : ℕ} {x : ℝ} : x ∈ hroots n ↔ aeval x (hermite n) = 0 := by
  rw [hroots, Multiset.mem_toFinset, mem_roots (hermR_monic n).ne_zero, IsRoot, hermR,
    eval_map_algebraMap]

lemma hw_eq_zero {n : ℕ} {x : ℝ} (hx : x ∈ hroots n) : hw n x = 0 := by
  rw [hw, mem_hroots.1 hx, zero_mul]

lemma mem_hroots_of_deriv {n : ℕ} {c : ℝ}
    (h : -(aeval c (hermite (n + 1)) * exp (-(c ^ 2 / 2))) = 0) : c ∈ hroots (n + 1) := by
  rw [mem_hroots]
  rw [neg_eq_zero, _root_.mul_eq_zero] at h
  exact h.resolve_right (exp_pos _).ne'

lemma hroots_card_le (n : ℕ) : (hroots n).card ≤ n :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hermR_natDegree n).le)

/-- The inductive step: `He_{n+1}` has a zero between consecutive zeros of `He_n`, one before the
first and one after the last (Rolle for `He_n e^{-x²/2}`, whose derivative is
`-He_{n+1} e^{-x²/2}`). -/
lemma hroots_step (n : ℕ) (hne : (hroots n).Nonempty) :
    (hroots n).card + 1 ≤ (hroots (n + 1)).card ∧
      ∃ c ∈ hroots (n + 1), ∀ x ∈ hroots n, c < x := by
  set s := hroots n
  set t := hroots (n + 1)
  have hwc : Continuous (hw n) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_hw n x).continuousAt
  set m := s.min' hne
  set M := s.max' hne
  set u := t.filter (fun z => m < z ∧ z < M)
  have hinner : s.card ≤ (u \ s).card + 1 :=
    Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => by
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero hxy hwc.continuousOn
        (by rw [hw_eq_zero hx, hw_eq_zero hy]) (fun z _ => hasDerivAt_hw n z)
      exact ⟨z, mem_filter.2 ⟨mem_hroots_of_deriv hz',
        lt_of_le_of_lt (s.min'_le x hx) hz.1, lt_of_lt_of_le hz.2 (s.le_max' y hy)⟩, hz.1, hz.2⟩
  have hlim := tendsto_aeval_mul_gauss (hermite n)
  obtain ⟨c₀, hc₀, hc₀'⟩ := rolle_Iio (hasDerivAt_hw n) (hw_eq_zero (s.min'_mem hne))
    (hlim.mono_left atBot_le_cocompact)
  obtain ⟨c₁, hc₁, hc₁'⟩ := rolle_Ioi (hasDerivAt_hw n) (hw_eq_zero (s.max'_mem hne))
    (hlim.mono_left atTop_le_cocompact)
  have hmM : m ≤ M := s.min'_le _ (s.max'_mem hne)
  have hc₀t := mem_hroots_of_deriv hc₀'
  have hc₁t := mem_hroots_of_deriv hc₁'
  have hsub : insert c₀ (insert c₁ (u \ s)) ⊆ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, u] at hz
    rcases hz with rfl | rfl | ⟨⟨hz, -⟩, -⟩
    · exact hc₀t
    · exact hc₁t
    · exact hz
  have hc₁u : c₁ ∉ u \ s := by
    simp only [Finset.mem_sdiff, Finset.mem_filter, u, _root_.not_and]
    intro h; exfalso; linarith [h.2.2]
  have hc₀u : c₀ ∉ insert c₁ (u \ s) := by
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, u, not_or, _root_.not_and]
    refine ⟨by intro h; linarith, fun h => by linarith [h.2.1]⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hc₀u, card_insert_of_notMem hc₁u] at hcard
  exact ⟨by omega, c₀, hc₀t, fun x hx => lt_of_lt_of_le hc₀ (s.min'_le x hx)⟩

/-- `He_n` has `n` distinct real zeros. -/
theorem hroots_card (n : ℕ) : (hroots n).card = n := by
  refine le_antisymm (hroots_card_le n) ?_
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Finset.card_pos.2 ⟨0, mem_hroots.2 (by simp)⟩
    · have hne : (hroots k).Nonempty := Finset.card_pos.1 (by omega)
      have := (hroots_step k hne).1
      omega

/-- For `n ≥ 2`, `He_n` has a zero `≤ -1`. -/
theorem exists_hroot_le (n : ℕ) (hn : 2 ≤ n) : ∃ h ∈ hroots n, h ≤ -1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨-1, mem_hroots.2 ?_, le_rfl⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one]
    simp
  | succ n hn ih =>
    obtain ⟨h, hh, hle⟩ := ih
    obtain ⟨-, c, hc, hcx⟩ := hroots_step n ⟨h, hh⟩
    exact ⟨c, hc, by linarith [hcx h hh]⟩

/-- Every complex zero of `He_n` is one of its real zeros. -/
theorem aeval_hermite_eq_zero_iff {n : ℕ} {z : ℂ} :
    aeval z (hermite n) = 0 ↔ ∃ h ∈ hroots n, z = h := by
  have hcard : Multiset.card (hermR n).roots = (hermR n).natDegree := by
    refine le_antisymm (card_roots' _) ?_
    rw [hermR_natDegree]
    calc n = (hroots n).card := (hroots_card n).symm
      _ ≤ _ := Multiset.toFinset_card_le (hermR n).roots
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hermR_monic n) hcard
  have he : aeval z (hermite n)
      = (Multiset.map (fun a : ℝ => z - (a : ℂ)) (hermR n).roots).prod := by
    calc aeval z (hermite n) = aeval z (hermR n) := by rw [hermR, aeval_map_algebraMap]
      _ = aeval z (Multiset.map (fun a : ℝ => X - C a) (hermR n).roots).prod := by rw [hprod]
      _ = _ := by
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro a _
        simp
  rw [he, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, h0⟩
    exact ⟨a, Multiset.mem_toFinset.2 ha, (sub_eq_zero.1 h0)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Multiset.mem_toFinset.1 ha, sub_self _⟩

/-- `H_k(z, ς) = 0` iff `z = s h` for a zero `h` of `He_k`, when `ς = -s²/2`, `s ≠ 0`. -/
theorem heatPoly_eq_zero_iff (k : ℕ) {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    heatPoly k z (-s ^ 2 / 2) = 0 ↔ ∃ h ∈ hroots k, z = s * h := by
  rw [heatPoly_eq_hermite k hs, _root_.mul_eq_zero, aeval_hermite_eq_zero_iff]
  simp only [pow_eq_zero_iff', hs, false_and, false_or]
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨h, hh, by rw [← he]; field_simp⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, by field_simp⟩

/-- `lem:hermite`, zeros: at `ς = -T` the zeros of `H_k` are the real points `√(2T) h_j`. -/
theorem heatPoly_neg_eq_zero_iff (k : ℕ) {T : ℝ} (hT : 0 < T) (z : ℂ) :
    heatPoly k z (-(T : ℂ)) = 0 ↔ ∃ h ∈ hroots k, z = (√(2 * T) : ℂ) * h := by
  have hs : (√(2 * T) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have e : -(T : ℂ) = -((√(2 * T) : ℝ) : ℂ) ^ 2 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [e, heatPoly_eq_zero_iff k hs]

/-- `lem:hermite`, zeros: at `ς = +T` the zeros of `H_k` are the imaginary points `i√(2T) h_j`. -/
theorem heatPoly_pos_eq_zero_iff (k : ℕ) {T : ℝ} (hT : 0 < T) (z : ℂ) :
    heatPoly k z (T : ℂ) = 0 ↔ ∃ h ∈ hroots k, z = Complex.I * (√(2 * T) : ℂ) * h := by
  have hs0 : (√(2 * T) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hs : Complex.I * (√(2 * T) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs0
  have e : (T : ℂ) = -(Complex.I * ((√(2 * T) : ℝ) : ℂ)) ^ 2 / 2 := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.I_sq]; push_cast; ring
  rw [e, heatPoly_eq_zero_iff k hs]

/-- `He_n(z) = ∏_j (z - h_j)` over its real zeros. -/
theorem aeval_hermite_eq_prod (n : ℕ) (z : ℂ) :
    aeval z (hermite n) = ∏ h ∈ hroots n, (z - (h : ℂ)) := by
  have hcard : Multiset.card (hermR n).roots = (hermR n).natDegree := by
    refine le_antisymm (card_roots' _) ?_
    rw [hermR_natDegree]
    calc n = (hroots n).card := (hroots_card n).symm
      _ ≤ _ := Multiset.toFinset_card_le (hermR n).roots
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hermR_monic n) hcard
  have he : aeval z (hermite n)
      = (Multiset.map (fun a : ℝ => z - (a : ℂ)) (hermR n).roots).prod := by
    calc aeval z (hermite n) = aeval z (hermR n) := by rw [hermR, aeval_map_algebraMap]
      _ = aeval z (Multiset.map (fun a : ℝ => X - C a) (hermR n).roots).prod := by rw [hprod]
      _ = _ := by
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro a _
        simp
  have hdedup : (hermR n).roots.dedup = (hermR n).roots := by
    refine Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) ?_
    rw [← Multiset.card_toFinset, hcard, hermR_natDegree]
    exact (hroots_card n).ge
  rw [he, Finset.prod_eq_multiset_prod]
  simp only [hroots, Multiset.toFinset_val, hdedup]

end Zeros

end Untwisting
