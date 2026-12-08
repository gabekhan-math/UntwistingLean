import Mathlib
import UntwistingLean.BernAbs10

/-!
# Layer B, part 4: `Ĉ` and `H` by row convolutions (stage (c), part 13)

* `Ch_le`: `Ĉ ≤ ς̂⁰ ⊛ x_{a+1} + 16 r s² (θ̂ ⊛ x_a)(b-1)`;
* `Hn_le`: `H ≤ Ĉ_{a+1} + 4 (∂_sς)^ ⊛ x_{a+1} + ς̂⁰ ⊛ x_{a+2} + ς̂⁰ ⊛ Ĉ_{a+1}
   + 16 r s² ((∂_sθ)^ ⊛ x_a + θ̂ ⊛ x_{a+1} + θ̂ ⊛ Ĉ_a)(b-1)`.
Here `ς̂⁰` is `ς̂` with its `m = 0` entry removed.
-/

open Finset Real

namespace Untwisting
namespace Bern

/-- Time-shifted row convolution: `(u ⊛ f_{a+e})_{b-1}` (zero at `b = 0`). -/
noncomputable def rconvS (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (e a b : ℕ) : ℝ :=
  if 1 ≤ b then conv1 u (f (a + e)) (b - 1) else 0

lemma rconv_nonneg {u : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hf : ∀ a b, 0 ≤ f a b)
    (e a b : ℕ) : 0 ≤ rconv u f e a b := conv1_nonneg hu (hf _) b

lemma rconvS_nonneg {u : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hf : ∀ a b, 0 ≤ f a b)
    (e a b : ℕ) : 0 ≤ rconvS u f e a b := by
  unfold rconvS; split_ifs
  · exact conv1_nonneg hu (hf _) _
  · exact le_rfl

/-- A sum with the shifted index `m + 1` is the convolution minus its `0` term. -/
lemma sum_succ_eq_conv1 (u v : ℕ → ℝ) (b : ℕ) :
    ∑ m ∈ range b, kern b (m + 1) * u (m + 1) * v (b - (m + 1))
      = conv1 u v b - kern b 0 * u 0 * v b := by
  unfold conv1
  rw [sum_range_succ']
  simp

/-- A sum over `l < b` against `k(b-1; l)` is the convolution at `b - 1`. -/
lemma sum_pred_eq_conv1 (u v : ℕ → ℝ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ l ∈ range b, kern (b - 1) l * u l * v (b - 1 - l) = conv1 u v (b - 1) := by
  unfold conv1
  rw [show b - 1 + 1 = b by omega]

namespace RawData
variable {N : ℕ} (D : RawData N) (p r s : ℝ)

noncomputable def sgh0 (m : ℕ) : ℝ := if m = 0 then 0 else sgh N p r s D.sg m

noncomputable def Cb (a b : ℕ) : ℝ :=
  rconv (D.sgh0 p r s) (xt N p r s D.z) 1 a b
    + 16 * (r * s ^ 2) * rconvS (thh N p r s D.th) (xt N p r s D.z) 0 a b

noncomputable def Hb (a b : ℕ) : ℝ :=
  D.Ch p r s (a + 1) b + 4 * rconv (dsgh N p r s D.dsg) (xt N p r s D.z) 1 a b
    + 4 * rconv (D.sgh0 p r s) (xt N p r s D.z) 2 a b + 4 * rconv (D.sgh0 p r s) (D.Ch p r s) 1 a b
    + 16 * (r * s ^ 2) * (rconvS (dthh N p r s D.dth) (xt N p r s D.z) 0 a b
      + rconvS (thh N p r s D.th) (xt N p r s D.z) 1 a b
      + rconvS (thh N p r s D.th) (D.Ch p r s) 0 a b)

variable {p r s}

lemma sgh0_nonneg (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (m : ℕ) : 0 ≤ D.sgh0 p r s m := by
  unfold sgh0; split_ifs
  · exact le_rfl
  · exact sgh_nonneg hp hr hs D.sg0' m

lemma sgh0_succ (m : ℕ) : D.sgh0 p r s (m + 1) = sgh N p r s D.sg (m + 1) := by
  unfold sgh0; simp

lemma Ch_nonneg (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℕ) : 0 ≤ D.Ch p r s a b := by
  unfold Ch; split_ifs
  · exact mul_nonneg (Wt_nonneg hp hr hs _ _) (D.c0 a b)
  · exact le_rfl

omit D in
lemma thh_eq' {th : ℕ → ℝ} {l : ℕ} (h : 1 + 2 * l ≤ N) :
    thh N p r s th l = Wt p r s 1 l * th l := by unfold thh; rw [if_pos h]

omit D in
lemma dthh_eq' {dth : ℕ → ℝ} {l : ℕ} (h : 2 + 2 * l ≤ N) :
    dthh N p r s dth l = Wt p r s 2 l * dth l := by unfold dthh; rw [if_pos h]

/-- The `σ`-type sum, normalised: `W_{A+e,b} ∑_{m<b} C(b,m+1) σ_{m+1} f_{b-m-1} = ∑ k σ̂ f̂`. -/
lemma sig_sum_eq {A : ℕ} {f g : ℕ → ℝ} {b : ℕ}
    (hf : ∀ m, m < b → Wt p r s A (b - (m + 1)) * f (b - (m + 1)) = g (b - (m + 1)))
    (hsg : ∀ m, m < b → Wt p r s 0 (m + 1) * D.sg (m + 1) = D.sgh0 p r s (m + 1)) :
    Wt p r s A b * ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (D.sg (m + 1) * f (b - (m + 1)))
      = ∑ m ∈ range b, kern b (m + 1) * D.sgh0 p r s (m + 1) * g (b - (m + 1)) := by
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmb : m < b := mem_range.1 hm
  have h := Wt_LS_F p r s 0 A (show m + 1 ≤ b by omega)
  rw [Nat.zero_add, Ff_zero_left, one_mul] at h
  rw [← hf m hmb, ← hsg m hmb]
  linear_combination (D.sg (m + 1) * f (b - (m + 1))) * h

lemma Ch_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℕ) : D.Ch p r s a b ≤ D.Cb p r s a b := by
  have hx0 := xt_nonneg hp hr hs D.z0 (N := N) (p := p) (r := r) (s := s)
  have hC0 : 0 ≤ D.Cb p r s a b := add_nonneg (rconv_nonneg (D.sgh0_nonneg hp hr hs) hx0 1 a b)
    (mul_nonneg (by positivity) (rconvS_nonneg (thh_nonneg hp hr hs D.th0) hx0 0 a b))
  unfold Ch
  split_ifs with hab
  swap
  · exact hC0
  obtain ⟨hab1, hb⟩ := hab
  have hW := Wt_nonneg hp hr hs (a + 1) b
  refine (mul_le_mul_of_nonneg_left (D.hc a b hab1) hW).trans ?_
  rw [mul_add]
  unfold Cb
  refine add_le_add ?_ ?_
  · -- the `σ` sum
    rw [D.sig_sum_eq (g := xt N p r s D.z (a + 1)) (fun m hm => by
        rw [D.xt_eq (show a + 1 + 2 * (b - (m + 1)) ≤ N by omega)])
      (fun m hm => by rw [D.sgh0_succ, sgh_eq (show 2 * (m + 1) ≤ N by omega)])]
    rw [sum_succ_eq_conv1]
    unfold rconv
    have : D.sgh0 p r s 0 = 0 := by unfold sgh0; simp
    rw [this]; simp
  · -- the `θ` sum
    rcases Nat.eq_zero_or_pos b with h0 | hb1
    · subst h0; simp [rconvS]
    unfold rconvS
    rw [if_pos (show 1 ≤ b by omega),
      ← sum_pred_eq_conv1 (thh N p r s D.th) (xt N p r s D.z (a + 0)) (show 1 ≤ b by omega),
      mul_sum, mul_sum]
    refine sum_le_sum fun l hl => ?_
    have hlb : l < b := mem_range.1 hl
    have h := Wt_shift_t hp hr hs 1 a hlb
    rw [show 1 + a = a + 1 by ring] at h
    have hF := Ff_le_four 1 a
    have hF0 := Ff_nonneg 1 a
    rw [thh_eq' (show 1 + 2 * l ≤ N by omega), D.xt_eq (show a + 0 + 2 * (b - 1 - l) ≤ N by omega)]
    simp only [Nat.add_zero]
    have hk := kern_nonneg (b - 1) l
    have hWW : 0 ≤ Wt p r s 1 l * Wt p r s a (b - 1 - l) :=
      mul_nonneg (Wt_nonneg hp hr hs _ _) (Wt_nonneg hp hr hs _ _)
    have hthz : 0 ≤ D.th l * D.z a (b - 1 - l) := mul_nonneg (D.th0 l) (D.z0 _ _)
    have h1 := mul_le_mul_of_nonneg_right h hthz
    have h2 : 4 * (r * s ^ 2) * Ff 1 a * kern (b - 1) l * (Wt p r s 1 l * Wt p r s a (b - 1 - l))
        * (D.th l * D.z a (b - 1 - l)) ≤ 16 * (r * s ^ 2) * kern (b - 1) l
          * (Wt p r s 1 l * Wt p r s a (b - 1 - l)) * (D.th l * D.z a (b - 1 - l)) := by
      have hrs : 0 ≤ r * s ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hF
        (mul_nonneg (mul_nonneg (mul_nonneg hrs hk) hWW) hthz)
      nlinarith
    calc Wt p r s (a + 1) b * ((b.choose (l + 1) : ℝ) * (D.th l * D.z a (b - 1 - l)))
        = Wt p r s (a + 1) b * (b.choose (l + 1) : ℝ) * (D.th l * D.z a (b - 1 - l)) := by ring
      _ ≤ _ := h1.trans h2
      _ = 16 * (r * s ^ 2) * (kern (b - 1) l * (Wt p r s 1 l * D.th l)
          * (Wt p r s a (b - 1 - l) * D.z a (b - 1 - l))) := by ring

omit D in
/-- **σ-type term**: `W_{a₁+A,b} ∑_{m<b} C(b,m+1) v_{m+1} f_{b-m-1} ≤ 4 (v̂ ⊛ ĝ)_b`. -/
lemma sig_term_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) {a₁ A b : ℕ} {v vh f g : ℕ → ℝ}
    (hv0 : ∀ m, 0 ≤ v m) (hf0 : ∀ m, 0 ≤ f m) (hvh0 : ∀ m, 0 ≤ vh m) (hg0 : ∀ m, 0 ≤ g m)
    (hv : ∀ m, m < b → Wt p r s a₁ (m + 1) * v (m + 1) = vh (m + 1))
    (hf : ∀ m, m < b → Wt p r s A (b - (m + 1)) * f (b - (m + 1)) = g (b - (m + 1))) :
    Wt p r s (a₁ + A) b * ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (v (m + 1) * f (b - (m + 1)))
      ≤ 4 * conv1 vh g b := by
  have hc := conv1_nonneg hvh0 hg0 b
  have h0 : 0 ≤ kern b 0 * vh 0 * g b := mul_nonneg (mul_nonneg (kern_nonneg _ _) (hvh0 0)) (hg0 b)
  have hsum : Wt p r s (a₁ + A) b * ∑ m ∈ range b, (b.choose (m + 1) : ℝ)
      * (v (m + 1) * f (b - (m + 1)))
      ≤ 4 * ∑ m ∈ range b, kern b (m + 1) * vh (m + 1) * g (b - (m + 1)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hmb : m < b := mem_range.1 hm
    have h := Wt_LS_F p r s a₁ A (show m + 1 ≤ b by omega)
    have hF := Ff_le_four a₁ A
    have hF0 := Ff_nonneg a₁ A
    have hvf : 0 ≤ v (m + 1) * f (b - (m + 1)) := mul_nonneg (hv0 _) (hf0 _)
    have e : Wt p r s (a₁ + A) b * ((b.choose (m + 1) : ℝ) * (v (m + 1) * f (b - (m + 1))))
        = Ff a₁ A * (kern b (m + 1) * vh (m + 1) * g (b - (m + 1))) := by
      rw [← hv m hmb, ← hf m hmb]
      linear_combination (v (m + 1) * f (b - (m + 1))) * h
    rw [e]
    have hX : 0 ≤ kern b (m + 1) * vh (m + 1) * g (b - (m + 1)) :=
      mul_nonneg (mul_nonneg (kern_nonneg _ _) (hvh0 _)) (hg0 _)
    nlinarith
  refine hsum.trans ?_
  rw [sum_succ_eq_conv1]
  linarith

omit D in
/-- **θ-type term** (time loss 1):
`W_{a₁+A,b} ∑_{l<b} C(b,l+1) u_l f_{b-1-l} ≤ 16 r s² (û ⊛ ĝ)_{b-1}`. -/
lemma theta_term_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) {a₁ A b : ℕ} (hb : 1 ≤ b)
    {u uh f g : ℕ → ℝ} (hu0 : ∀ l, 0 ≤ u l) (hf0 : ∀ m, 0 ≤ f m)
    (hu : ∀ l, l < b → Wt p r s a₁ l * u l = uh l)
    (hf : ∀ l, l < b → Wt p r s A (b - 1 - l) * f (b - 1 - l) = g (b - 1 - l)) :
    Wt p r s (a₁ + A) b * ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (u l * f (b - 1 - l))
      ≤ 16 * (r * s ^ 2) * conv1 uh g (b - 1) := by
  rw [← sum_pred_eq_conv1 uh g hb, mul_sum, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hlb : l < b := mem_range.1 hl
  have h := Wt_shift_t hp hr hs a₁ A hlb
  have hF := Ff_le_four a₁ A
  have hF0 := Ff_nonneg a₁ A
  have hk := kern_nonneg (b - 1) l
  have hWW : 0 ≤ Wt p r s a₁ l * Wt p r s A (b - 1 - l) :=
    mul_nonneg (Wt_nonneg hp hr hs _ _) (Wt_nonneg hp hr hs _ _)
  have huf : 0 ≤ u l * f (b - 1 - l) := mul_nonneg (hu0 l) (hf0 _)
  have hrs : 0 ≤ r * s ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right h huf
  have h2 := mul_le_mul_of_nonneg_right hF (mul_nonneg (mul_nonneg (mul_nonneg hrs hk) hWW) huf)
  rw [← hu l hlb, ← hf l hlb]
  nlinarith

lemma Hn_le (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) {a b : ℕ} (hab : a + 2 * b ≤ N) :
    D.Hn p r s a b ≤ D.Hb p r s a b := by
  have hx0 := xt_nonneg hp hr hs D.z0 (N := N) (p := p) (r := r) (s := s)
  have hCh0 := D.Ch_nonneg hp hr hs (p := p) (r := r) (s := s)
  have hs00 := D.sgh0_nonneg hp hr hs (p := p) (r := r) (s := s)
  have hds0 := dsgh_nonneg hp hr hs D.dsg0' (N := N) (p := p) (r := r) (s := s)
  have hth0 := thh_nonneg hp hr hs D.th0 (N := N) (p := p) (r := r) (s := s)
  have hdth0 := dthh_nonneg hp hr hs D.dth0 (N := N) (p := p) (r := r) (s := s)
  have hW := Wt_nonneg hp hr hs (a + 2) b
  unfold Hn NCraw Hb
  rw [mul_add, mul_add]
  -- the `c_{a+1,b}` term
  have t0 : Wt p r s (a + 2) b * D.c (a + 1) b = D.Ch p r s (a + 1) b := by
    unfold Ch; rw [if_pos ⟨by omega, by omega⟩]
  -- the `m` sum
  have t1 : Wt p r s (a + 2) b * ∑ m ∈ range b, (b.choose (m + 1) : ℝ)
      * (D.dsg (m + 1) * D.z (a + 1) (b - (m + 1))
        + D.sg (m + 1) * (D.z (a + 2) (b - (m + 1)) + D.c (a + 1) (b - (m + 1))))
      ≤ 4 * rconv (dsgh N p r s D.dsg) (xt N p r s D.z) 1 a b
        + 4 * rconv (D.sgh0 p r s) (xt N p r s D.z) 2 a b
        + 4 * rconv (D.sgh0 p r s) (D.Ch p r s) 1 a b := by
    have e : ∑ m ∈ range b, (b.choose (m + 1) : ℝ)
        * (D.dsg (m + 1) * D.z (a + 1) (b - (m + 1))
          + D.sg (m + 1) * (D.z (a + 2) (b - (m + 1)) + D.c (a + 1) (b - (m + 1))))
        = ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (D.dsg (m + 1) * D.z (a + 1) (b - (m + 1)))
          + ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (D.sg (m + 1) * D.z (a + 2) (b - (m + 1)))
          + ∑ m ∈ range b, (b.choose (m + 1) : ℝ) * (D.sg (m + 1) * D.c (a + 1) (b - (m + 1))) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    rw [e, mul_add, mul_add]
    have hA : a + 2 = 1 + (a + 1) := by ring
    have hB : a + 2 = 0 + (a + 2) := by ring
    have u1 := sig_term_le hp hr hs (a₁ := 1) (A := a + 1) (b := b) (v := D.dsg)
      (vh := dsgh N p r s D.dsg) (f := D.z (a + 1)) (g := xt N p r s D.z (a + 1))
      D.dsg0' (D.z0 _) hds0 (hx0 _) (fun m hm => (dsgh_eq (show 2 * (m + 1) ≤ N by omega)).symm)
      (fun m hm => (D.xt_eq (show a + 1 + 2 * (b - (m + 1)) ≤ N by omega)).symm)
    have u2 := sig_term_le hp hr hs (a₁ := 0) (A := a + 2) (b := b) (v := D.sg)
      (vh := D.sgh0 p r s) (f := D.z (a + 2)) (g := xt N p r s D.z (a + 2))
      D.sg0' (D.z0 _) hs00 (hx0 _) (fun m hm => by
        rw [D.sgh0_succ, sgh_eq (show 2 * (m + 1) ≤ N by omega)])
      (fun m hm => (D.xt_eq (show a + 2 + 2 * (b - (m + 1)) ≤ N by omega)).symm)
    have u3 := sig_term_le hp hr hs (a₁ := 0) (A := a + 2) (b := b) (v := D.sg)
      (vh := D.sgh0 p r s) (f := D.c (a + 1)) (g := D.Ch p r s (a + 1))
      D.sg0' (D.c0 _) hs00 (hCh0 _) (fun m hm => by
        rw [D.sgh0_succ, sgh_eq (show 2 * (m + 1) ≤ N by omega)])
      (fun m hm => by unfold Ch; rw [if_pos ⟨by omega, by omega⟩])
    rw [← hA] at u1
    rw [← hB] at u2 u3
    unfold rconv
    linarith
  -- the `l` sum
  have t2 : Wt p r s (a + 2) b * ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.dth l * D.z a (b - 1 - l)
        + D.th l * (D.z (a + 1) (b - 1 - l) + D.c a (b - 1 - l)))
      ≤ 16 * (r * s ^ 2) * (rconvS (dthh N p r s D.dth) (xt N p r s D.z) 0 a b
        + rconvS (thh N p r s D.th) (xt N p r s D.z) 1 a b
        + rconvS (thh N p r s D.th) (D.Ch p r s) 0 a b) := by
    rcases Nat.eq_zero_or_pos b with h0 | hb1
    · subst h0; simp [rconvS]
    have hb : 1 ≤ b := hb1
    have e : ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.dth l * D.z a (b - 1 - l)
        + D.th l * (D.z (a + 1) (b - 1 - l) + D.c a (b - 1 - l)))
        = ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.dth l * D.z a (b - 1 - l))
          + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.th l * D.z (a + 1) (b - 1 - l))
          + ∑ l ∈ range b, (b.choose (l + 1) : ℝ) * (D.th l * D.c a (b - 1 - l)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [e, mul_add, mul_add]
    have u1 := theta_term_le hp hr hs (a₁ := 2) (A := a) hb (u := D.dth) (uh := dthh N p r s D.dth)
      (f := D.z a) (g := xt N p r s D.z a) D.dth0 (D.z0 _)
      (fun l hl => (dthh_eq' (show 2 + 2 * l ≤ N by omega)).symm)
      (fun l hl => (D.xt_eq (show a + 2 * (b - 1 - l) ≤ N by omega)).symm)
    have u2 := theta_term_le hp hr hs (a₁ := 1) (A := a + 1) hb (u := D.th) (uh := thh N p r s D.th)
      (f := D.z (a + 1)) (g := xt N p r s D.z (a + 1)) D.th0 (D.z0 _)
      (fun l hl => (thh_eq' (show 1 + 2 * l ≤ N by omega)).symm)
      (fun l hl => (D.xt_eq (show a + 1 + 2 * (b - 1 - l) ≤ N by omega)).symm)
    have u3 := theta_term_le hp hr hs (a₁ := 1) (A := a + 1) hb (u := D.th) (uh := thh N p r s D.th)
      (f := D.c a) (g := D.Ch p r s a) D.th0 (D.c0 _)
      (fun l hl => (thh_eq' (show 1 + 2 * l ≤ N by omega)).symm)
      (fun l hl => by unfold Ch; rw [if_pos ⟨by omega, by omega⟩])
    rw [show 2 + a = a + 2 by ring] at u1
    rw [show 1 + (a + 1) = a + 2 by ring] at u2 u3
    unfold rconvS
    simp only [if_pos hb, Nat.add_zero]
    linarith
  linarith

end RawData

end Bern
end Untwisting
