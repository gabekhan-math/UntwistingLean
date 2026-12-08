import Mathlib
import UntwistingLean.BernAbs7

/-!
# Layer B, part 1: the raw data and the scalar `ℓ²` bounds (stage (c), part 10)

`RawData N` bundles, at one point, the norms that the geometry provides
(`z_{ab} = |Z_{ab}|`, `|∇Z_{ab}|`, `|C_{ab}|`, `|R_{ab}|`, `|D^b L'_a|`, the scalar coefficients) with
the inequalities of stage (b) (truncated at order `N`). Then:
* `nsq_rh_le`, `nsq_ze_le`: `‖ρ̂‖², ‖ζ̂'‖² ≤ c₂² Φ²`;
* `Sg_le`: `∑ ς̂_{m+1}² ≤ 64 c₁² c₂² r² (τΦ)²` (absorption, for `16 c₁² c₂² r² (τΦ)² ≤ 1/2`);
* `nsq_thh_le`, `D_le` (for `(∂_sς)^`), `nsq_dthh_le`.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- The raw data at one point. -/
structure RawData (N : ℕ) where
  (z nz c rr Lp rho zet : ℕ → ℕ → ℝ)
  (sg th dsg dth : ℕ → ℝ)
  z0 : ∀ a b, 0 ≤ z a b
  nz0 : ∀ a b, 0 ≤ nz a b
  c0 : ∀ a b, 0 ≤ c a b
  Lp0 : ∀ a b, 0 ≤ Lp a b
  rho0 : ∀ a b, 0 ≤ rho a b
  zet0 : ∀ a b, 0 ≤ zet a b
  sg0' : ∀ m, 0 ≤ sg m
  th0 : ∀ l, 0 ≤ th l
  dsg0' : ∀ m, 0 ≤ dsg m
  dth0 : ∀ l, 0 ≤ dth l
  hρ : ∀ i j, i + 2 * j ≤ N → rho i j ≤ ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1),
    (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ) * (z i₁ j₁ * z (i - i₁) (j - j₁))
  hζ : ∀ i j, i + 1 + 2 * j ≤ N → zet i j ≤ ∑ i₁ ∈ range (i + 1), ∑ j₁ ∈ range (j + 1),
    (i.choose i₁ : ℝ) * (j.choose j₁ : ℝ) * (z i₁ j₁ * z (i - i₁ + 1) (j - j₁))
  hsg0 : sg 0 = 1
  hsg : ∀ m, 2 * (m + 1) ≤ N → sg (m + 1)
    ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (rho 0 j * sg (m - j))
  hth : ∀ l, 1 + 2 * l ≤ N → th l ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (sg j * zet 0 (l - j))
  hdsg0 : dsg 0 = 0
  hdsg : ∀ m, 2 * (m + 1) ≤ N → dsg (m + 1) ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ)
    * ((∑ q ∈ range (j + 1), (j.choose q : ℝ) * (sg q * rho 1 (j - q))) * sg (m - j)
      + rho 0 j * dsg (m - j))
  hdth : ∀ l, 2 + 2 * l ≤ N → dth l ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ)
    * (dsg j * zet 0 (l - j) + sg j * ∑ q ∈ range (l - j + 1), ((l - j).choose q : ℝ)
        * (sg q * zet 1 (l - j - q)))
  hc : ∀ a b, a + 2 * b ≤ N + 1 → c a b
    ≤ ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (sg (m + 1) * z (a + 1) (b - (m + 1)))
      + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (th l * z a (b - 1 - l))
  hnz : ∀ a b, a + 2 * b ≤ N → z (a + 1) b ≤ nz a b + c a b
  hLp : ∀ a b, a + 2 * b ≤ N → Lp a b
    ≤ ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), (a.choose i : ℝ) * (b.choose j : ℝ)
        * (rho i j * z (a - i) (b - j))
      + ∑ i ∈ range a, ∑ j ∈ range (b + 1), (a.choose (i + 1) : ℝ) * (b.choose j : ℝ)
        * (rho i j * z (a - i) (b - j) + zet i j * z (a - 1 - i) (b - j))
  htrade : ∀ a b, a + 2 * (b + 1) ≤ N → z a (b + 1) ≤ z (a + 2) b + Lp a b
  hrr : ∀ a b, a + 2 * b ≤ N → rr a b ≤ Lp a b + c (a + 1) b
    + ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (dsg (m + 1) * z (a + 1) (b - (m + 1))
        + sg (m + 1) * (z (a + 2) (b - (m + 1)) + c (a + 1) (b - (m + 1))))
    + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (dth l * z a (b - 1 - l)
        + th l * (z (a + 1) (b - 1 - l) + c a (b - 1 - l)))

namespace RawData
variable {N : ℕ} (D : RawData N) {p r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s)
include hp hr hs

lemma conv2_nonneg' {u v : ℕ → ℕ → ℝ} (hu : ∀ a b, 0 ≤ u a b) (hv : ∀ a b, 0 ≤ v a b) (a b : ℕ) :
    0 ≤ conv2 u v a b := by
  unfold conv2; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
    (mul_nonneg (kern_nonneg _ _) (kern_nonneg _ _)) (hu _ _)) (hv _ _)

omit hp hr hs in
lemma nsq_le_of_le {K : ℕ} {f g : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) (h : ∀ a b, f a b ≤ g a b) :
    nsq K f ≤ nsq K g := by
  unfold nsq bsum
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => pow_le_pow_left₀ (hf a b) (h a b) 2

omit hp hr hs in
lemma nsq1_le_of_le {K : ℕ} {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (h : ∀ m, f m ≤ g m) :
    nsq1 K f ≤ nsq1 K g := by
  unfold nsq1
  exact sum_le_sum fun m _ => pow_le_pow_left₀ (hf m) (h m) 2

/-- `‖ρ̂‖² ≤ c₂² Φ²`. -/
lemma nsq_rh_le (K : ℕ) :
    nsq K (rh N p r s D.rho) ≤ c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2 := by
  have h := nsq_le_of_le (K := K) (rh_nonneg hp hr hs D.rho0) (rh_le hp hr hs D.z0 D.hρ)
  refine h.trans ((conv2_l2' _ _ K K le_rfl).trans (le_of_eq ?_))
  ring

/-- `‖ζ̂'‖² ≤ c₂² Φ²`. -/
lemma nsq_ze_le (K : ℕ) :
    nsq K (ze N p r s D.zet) ≤ c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2 := by
  have h := nsq_le_of_le (K := K) (ze_nonneg hp hr hs D.zet0) (ze_le hp hr hs D.z0 D.hζ)
  refine h.trans ((conv2_l2' _ _ K K le_rfl).trans (le_of_eq ?_))
  ring

omit hp hr hs in
/-- A row of a two-index array has at most the full norm. -/
lemma nsq1_row_le {K : ℕ} (f : ℕ → ℕ → ℝ) {a : ℕ} (ha : a < K) :
    nsq1 K (f a) ≤ nsq K f := by
  unfold nsq1 nsq bsum
  exact single_le_sum (f := fun a => ∑ b ∈ range K, f a b ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.2 ha)

/-- `∑_{m<K} ς̂_{m+1}²`. -/
noncomputable def Sg (K : ℕ) : ℝ := ∑ m ∈ range K, sgh N p r s D.sg (m + 1) ^ 2

/-- **The `ς̂` bound by absorption.** -/
lemma Sg_le {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hsτ : s ^ 2 = τ)
    (hsm : 32 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2 ≤ 1 / 2) :
    D.Sg (p := p) (r := r) (s := s) K
      ≤ 64 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2 := by
  set Φ := nsq K (xt N p r s D.z)
  have hA : 0 ≤ 4 * (r * s ^ 2) := by positivity
  have hrec := rec_l2 hA (sgh_nonneg hp hr hs D.sg0') (fun j => rh_nonneg hp hr hs D.rho0 0 j)
    (g := fun _ => 0) (fun _ => le_rfl) (fun m => by
      rw [add_zero]; exact sgh_succ_le hp hr hs D.rho0 D.sg0' D.hsg m) K
  have h0 : nsq1 K (fun _ => (0 : ℝ)) = 0 := by simp [nsq1]
  rw [h0, mul_zero, add_zero, sgh_zero hp hr hs D.hsg0] at hrec
  have hw : nsq1 K (fun j => rh N p r s D.rho 0 j) ≤ c2 ^ 2 * Φ ^ 2 :=
    (nsq1_row_le (rh N p r s D.rho) (by omega : 0 < K)).trans (D.nsq_rh_le hp hr hs K)
  set B := 2 * (4 * (r * s ^ 2)) ^ 2 * c1 ^ 2 * nsq1 K (fun j => rh N p r s D.rho 0 j)
  have hB : B ≤ 32 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * Φ) ^ 2 := by
    have e : 2 * (4 * (r * s ^ 2)) ^ 2 * c1 ^ 2 = 32 * c1 ^ 2 * r ^ 2 * τ ^ 2 := by
      rw [← hsτ]; ring
    simp only [B, e]
    have := mul_le_mul_of_nonneg_left hw (show 0 ≤ 32 * c1 ^ 2 * r ^ 2 * τ ^ 2 by positivity)
    nlinarith
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (nsq1_nonneg _ _)
  have hS0 : 0 ≤ D.Sg (p := p) (r := r) (s := s) K := sum_nonneg fun _ _ => sq_nonneg _
  have := absorb (G := 0) (by linarith) hB0 hS0 (by
    show D.Sg K ≤ B * (1 + D.Sg K) + 0
    simp only [Sg]; rw [add_zero]
    have e : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [e] at hrec; exact hrec)
  linarith

/-- `‖ς̂‖² ≤ 1 + ∑ ς̂_{m+1}²`. -/
lemma nsq1_sgh_le (K : ℕ) :
    nsq1 K (sgh N p r s D.sg) ≤ 1 + D.Sg (p := p) (r := r) (s := s) K := by
  unfold nsq1 Sg
  rcases K with _ | K
  · simp
  rw [sum_range_succ', sgh_zero hp hr hs D.hsg0, sum_range_succ (fun m => sgh N p r s D.sg (m + 1) ^ 2)]
  have := sq_nonneg (sgh N p r s D.sg (K + 1))
  linarith

/-- `‖θ̂‖² ≤ c₁² (1 + S) c₂² Φ²`. -/
lemma nsq1_thh_le {K : ℕ} (hK : 2 ≤ K) :
    nsq1 K (thh N p r s D.th)
      ≤ c1 ^ 2 * ((1 + D.Sg (p := p) (r := r) (s := s) K) * (c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2)) := by
  have h1 := nsq1_le_of_le (K := K) (thh_nonneg hp hr hs D.th0)
    (thh_le hp hr hs D.zet0 D.sg0' D.th0 D.hth)
  refine h1.trans ((conv1_l2 _ _ K).trans ?_)
  have h2 := D.nsq1_sgh_le hp hr hs K
  have h3 : nsq1 K (fun n => ze N p r s D.zet 1 n) ≤ c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2 :=
    (nsq1_row_le (ze N p r s D.zet) (by omega : 1 < K)).trans (D.nsq_ze_le hp hr hs K)
  exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (nsq1_nonneg _ _) (by
    have : 0 ≤ D.Sg (p := p) (r := r) (s := s) K := sum_nonneg fun _ _ => sq_nonneg _
    linarith)) (sq_nonneg _)

/-- `∑_{m<K} (∂_sς)^_{m+1}²`. -/
noncomputable def Dg (K : ℕ) : ℝ := ∑ m ∈ range K, dsgh N p r s D.dsg (m + 1) ^ 2

lemma dsgh_zero : dsgh N p r s D.dsg 0 = 0 := by
  unfold dsgh; rw [D.hdsg0]; simp

lemma nsq1_dsgh_le (K : ℕ) : nsq1 K (dsgh N p r s D.dsg) ≤ D.Dg (p := p) (r := r) (s := s) K := by
  unfold nsq1 Dg
  rcases K with _ | K
  · simp
  rw [sum_range_succ', D.dsgh_zero hp hr hs, sum_range_succ (fun m => dsgh N p r s D.dsg (m + 1) ^ 2)]
  have := sq_nonneg (dsgh N p r s D.dsg (K + 1))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  linarith

/-- **The `(∂_sς)^` bound by absorption**, given `S ≤ 1`. -/
lemma Dg_le {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hsτ : s ^ 2 = τ)
    (hsm : 32 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * nsq K (xt N p r s D.z)) ^ 2 ≤ 1 / 2)
    (hS : D.Sg (p := p) (r := r) (s := s) K ≤ 1) :
    D.Dg (p := p) (r := r) (s := s) K
      ≤ 256 * c1 ^ 4 * c2 ^ 2 * r ^ 2 * τ ^ 2 * nsq K (xt N p r s D.z) ^ 2 := by
  set Φ := nsq K (xt N p r s D.z)
  have hA : 0 ≤ 4 * (r * s ^ 2) := by positivity
  have hsgh := sgh_nonneg hp hr hs D.sg0' (N := N) (p := p) (r := r) (s := s)
  have hrh := rh_nonneg hp hr hs D.rho0 (N := N) (p := p) (r := r) (s := s)
  set X : ℕ → ℝ := fun m => 4 * (r * s ^ 2)
    * conv1 (conv1 (sgh N p r s D.sg) (fun n => rh N p r s D.rho 1 n)) (sgh N p r s D.sg) m
  have hX0 : ∀ m, 0 ≤ X m := fun m => mul_nonneg hA (conv1_nonneg (conv1_nonneg hsgh
    (fun n => hrh 1 n)) hsgh m)
  have hrec := rec_l2 hA (dsgh_nonneg hp hr hs D.dsg0') (fun j => hrh 0 j) hX0 (fun m => by
      have := dsgh_succ_le hp hr hs D.rho0 D.sg0' D.dsg0' D.hdsg m
      simp only [X]; linarith) K
  rw [D.dsgh_zero hp hr hs] at hrec
  have hw : nsq1 K (fun j => rh N p r s D.rho 0 j) ≤ c2 ^ 2 * Φ ^ 2 :=
    (nsq1_row_le (rh N p r s D.rho) (by omega : 0 < K)).trans (D.nsq_rh_le hp hr hs K)
  have hw1 : nsq1 K (fun j => rh N p r s D.rho 1 j) ≤ c2 ^ 2 * Φ ^ 2 :=
    (nsq1_row_le (rh N p r s D.rho) (by omega : 1 < K)).trans (D.nsq_rh_le hp hr hs K)
  set B := 2 * (4 * (r * s ^ 2)) ^ 2 * c1 ^ 2 * nsq1 K (fun j => rh N p r s D.rho 0 j)
  have hB : B ≤ 32 * c1 ^ 2 * c2 ^ 2 * r ^ 2 * (τ * Φ) ^ 2 := by
    have e : 2 * (4 * (r * s ^ 2)) ^ 2 * c1 ^ 2 = 32 * c1 ^ 2 * r ^ 2 * τ ^ 2 := by
      rw [← hsτ]; ring
    simp only [B, e]
    have := mul_le_mul_of_nonneg_left hw (show 0 ≤ 32 * c1 ^ 2 * r ^ 2 * τ ^ 2 by positivity)
    nlinarith
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (nsq1_nonneg _ _)
  have hD0 : 0 ≤ D.Dg (p := p) (r := r) (s := s) K := sum_nonneg fun _ _ => sq_nonneg _
  have habs := absorb (by linarith) hB0 hD0 (by
    show D.Dg K ≤ B * (0 ^ 2 + D.Dg K) + 2 * nsq1 K X
    simp only [Dg]; exact hrec)
  -- `‖X‖²`
  have hS1 := D.nsq1_sgh_le hp hr hs K
  have hX : nsq1 K X ≤ 16 * r ^ 2 * τ ^ 2 * (c1 ^ 4 * (4 * (c2 ^ 2 * Φ ^ 2))) := by
    have e : nsq1 K X = 16 * r ^ 2 * τ ^ 2 * nsq1 K (conv1 (conv1 (sgh N p r s D.sg)
        (fun n => rh N p r s D.rho 1 n)) (sgh N p r s D.sg)) := by
      simp only [nsq1, X, mul_pow, ← mul_sum]; rw [← hsτ]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := conv1_l2 (conv1 (sgh N p r s D.sg) (fun n => rh N p r s D.rho 1 n))
      (sgh N p r s D.sg) K
    have h2 := conv1_l2 (sgh N p r s D.sg) (fun n => rh N p r s D.rho 1 n) K
    have hs2 : nsq1 K (sgh N p r s D.sg) ≤ 2 := by linarith
    have hn0 := nsq1_nonneg K (sgh N p r s D.sg)
    have hn1 := nsq1_nonneg K (fun n => rh N p r s D.rho 1 n)
    have hc0 : 0 ≤ c1 ^ 2 := sq_nonneg _
    unfold nsq1 at h1 h2 hs2 hn0 hn1 hw1 ⊢
    have h3 : ∑ m ∈ range K, conv1 (sgh N p r s D.sg) (fun n => rh N p r s D.rho 1 n) m ^ 2
        ≤ c1 ^ 2 * (2 * (c2 ^ 2 * Φ ^ 2)) :=
      h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul hs2 hw1 hn1 (by norm_num)) hc0)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul h3 hs2 hn0 (by positivity)) hc0)
    nlinarith
  have : 2 * B * 0 ^ 2 = 0 := by ring
  nlinarith

/-- `‖(∂_sθ)^‖² ≤ 2 (16 c₁² D c₂² Φ² + c₁⁴ · 4 · c₂² Φ²)`, given `S ≤ 1`. -/
lemma nsq1_dthh_le {K : ℕ} (hK : 3 ≤ K) (hS : D.Sg (p := p) (r := r) (s := s) K ≤ 1) :
    nsq1 K (dthh N p r s D.dth)
      ≤ 2 * (16 * c1 ^ 2 * (D.Dg (p := p) (r := r) (s := s) K * (c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2))
        + c1 ^ 4 * (4 * (c2 ^ 2 * nsq K (xt N p r s D.z) ^ 2))) := by
  set Φ := nsq K (xt N p r s D.z)
  have hsgh := sgh_nonneg hp hr hs D.sg0' (N := N) (p := p) (r := r) (s := s)
  have hze := ze_nonneg hp hr hs D.zet0 (N := N) (p := p) (r := r) (s := s)
  have hds := dsgh_nonneg hp hr hs D.dsg0' (N := N) (p := p) (r := r) (s := s)
  have h1 := nsq1_le_of_le (K := K) (dthh_nonneg hp hr hs D.dth0)
    (dthh_le hp hr hs D.zet0 D.sg0' D.dsg0' D.dth0 D.hdth)
  refine h1.trans ?_
  have hsq : nsq1 K (fun l => 4 * conv1 (dsgh N p r s D.dsg) (fun n => ze N p r s D.zet 1 n) l
      + conv1 (sgh N p r s D.sg) (conv1 (sgh N p r s D.sg) (fun n => ze N p r s D.zet 2 n)) l)
      ≤ 2 * (16 * nsq1 K (conv1 (dsgh N p r s D.dsg) (fun n => ze N p r s D.zet 1 n)))
        + 2 * nsq1 K (conv1 (sgh N p r s D.sg) (conv1 (sgh N p r s D.sg)
          (fun n => ze N p r s D.zet 2 n))) := by
    unfold nsq1
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun l _ => by
      nlinarith [sq_nonneg (4 * conv1 (dsgh N p r s D.dsg) (fun n => ze N p r s D.zet 1 n) l
        - conv1 (sgh N p r s D.sg) (conv1 (sgh N p r s D.sg) (fun n => ze N p r s D.zet 2 n)) l)]
  refine hsq.trans ?_
  have hz1 : nsq1 K (fun n => ze N p r s D.zet 1 n) ≤ c2 ^ 2 * Φ ^ 2 :=
    (nsq1_row_le (ze N p r s D.zet) (by omega : 1 < K)).trans (D.nsq_ze_le hp hr hs K)
  have hz2 : nsq1 K (fun n => ze N p r s D.zet 2 n) ≤ c2 ^ 2 * Φ ^ 2 :=
    (nsq1_row_le (ze N p r s D.zet) (by omega : 2 < K)).trans (D.nsq_ze_le hp hr hs K)
  have hS1 := D.nsq1_sgh_le hp hr hs K
  have hs2 : nsq1 K (sgh N p r s D.sg) ≤ 2 := by linarith
  have hD := D.nsq1_dsgh_le hp hr hs K
  have hc0 : 0 ≤ c1 ^ 2 := sq_nonneg _
  have a1 := (conv1_l2 (dsgh N p r s D.dsg) (fun n => ze N p r s D.zet 1 n) K).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hD hz1 (nsq1_nonneg _ _)
      (sum_nonneg fun _ _ => sq_nonneg _)) hc0)
  have a2 := (conv1_l2 (sgh N p r s D.sg) (fun n => ze N p r s D.zet 2 n) K).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hs2 hz2 (nsq1_nonneg _ _) (by norm_num)) hc0)
  have a3 := (conv1_l2 (sgh N p r s D.sg) (conv1 (sgh N p r s D.sg)
    (fun n => ze N p r s D.zet 2 n)) K).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hs2 a2 (nsq1_nonneg _ _) (by norm_num)) hc0)
  unfold nsq1 at a1 a3 ⊢
  nlinarith

end RawData

end Bern
end Untwisting
