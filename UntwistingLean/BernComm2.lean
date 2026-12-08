import Mathlib
import UntwistingLean.BernComm

/-!
# Closed-form commutators on the open window (stage (b), part 3)

`notes/thm-AN-bernstein.md` (7.2): with `E = ν∇` and `η = νζ`, the commutator `[D, E] = η J` is of
order zero (`nabt_E`), hence (`E_iter`)
`E D^b g = D^b E g - ∑_{l<b} C(b, l+1) (∂_t^l η) J D^{b-1-l} g`,
and dividing by `ν` (`nab_iter`, the note's (7.2)):
`∇ D^b g = ∑_m C(b,m) ς_m D^{b-m} ∇g - ∑_{l<b} C(b,l+1) θ_l J D^{b-1-l} g`,
with `ς_m = ν⁻¹ ∂_t^m ν`, `θ_l = ν⁻¹ ∂_t^l η`.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology Finset

namespace Untwisting
namespace Curve

/-- **Shifted Pascal**: `∑_{l ≤ b} C(b+1, l+1) f_{l, b-l}
= ∑_{l < b} C(b, l+1) (f_{l+1, b-1-l} + f_{l, b-l}) + f_{0, b}`. -/
lemma pascal_shift {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (b : ℕ) :
    ∑ l ∈ range (b + 1), (b + 1).choose (l + 1) • f l (b - l)
      = ∑ l ∈ range b, b.choose (l + 1) • (f (l + 1) (b - 1 - l) + f l (b - l)) + f 0 b := by
  have hsplit : ∀ l ∈ range (b + 1), (b + 1).choose (l + 1) • f l (b - l)
      = b.choose l • f l (b - l) + b.choose (l + 1) • f l (b - l) := fun l _ => by
    rw [Nat.choose_succ_succ', add_smul]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_range_succ (fun l => b.choose (l + 1) • f l (b - l)),
    Nat.choose_succ_self, zero_smul, add_zero, sum_range_succ']
  simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero]
  have e : ∀ l ∈ range b, b - (l + 1) = b - 1 - l := fun l _ => by omega
  rw [sum_congr rfl fun l hl => by rw [e l hl]]
  simp only [smul_add, sum_add_distrib]
  abel

namespace CurveFlow
variable (C : CurveFlow E3)

/-- The open window `ℝ × (a, b)`. -/
def Win : Set (ℝ × ℝ) := univ ×ˢ Ioo C.a C.b

lemma isOpen_Win : IsOpen C.Win := isOpen_univ.prod isOpen_Ioo

lemma Win_Icc {q : ℝ × ℝ} (hq : q ∈ C.Win) : q.2 ∈ Icc C.a C.b :=
  Ioo_subset_Icc_self (mem_prod.1 hq).2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Functions that agree on `Win` have the same derivatives on `Win`. -/
lemma dv_congr_Win {F G : ℝ × ℝ → V} (h : EqOn F G C.Win) {q : ℝ × ℝ} (hq : q ∈ C.Win)
    (v : ℝ × ℝ) : Dv v F q = Dv v G q := by
  unfold Dv
  rw [Filter.EventuallyEq.fderiv_eq (h.eventuallyEq_of_mem (C.isOpen_Win.mem_nhds hq))]

lemma nabt_congr_Win {F G : ℝ × ℝ → E3} (h : EqOn F G C.Win) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nabt C.γ F q = nabt C.γ G q := by
  unfold nabt nproj; rw [C.dv_congr_Win h hq]

lemma nab_congr_Win {F G : ℝ × ℝ → E3} (h : EqOn F G C.Win) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nab C.γ F q = nab C.γ G q := by
  unfold nab nproj Ds; rw [C.dv_congr_Win h hq]

lemma Ds_congr_Win {F G : ℝ × ℝ → ℝ} (h : EqOn F G C.Win) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Ds C.γ F q = Ds C.γ G q := by
  unfold Ds; rw [C.dv_congr_Win h hq]

lemma Pt_congr_Win {F G : ℝ × ℝ → ℝ} (h : EqOn F G C.Win) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    Pt F q = Pt G q := C.dv_congr_Win h hq _

/-- `D^b (J W) = J (D^b W)` on the window. -/
lemma iter_nabt_Jf {W : ℝ × ℝ → E3} (hW : Good C.γ W) (b : ℕ) :
    EqOn ((nabt C.γ)^[b] (Jf C.γ W)) (Jf C.γ ((nabt C.γ)^[b] W)) C.Win := by
  induction b with
  | zero => intro q _; rfl
  | succ b ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', C.nabt_congr_Win ih hq]
    obtain ⟨x, t⟩ := q
    have hG := good_iter_nabt C.hsm C.himm hW b
    exact C.nabt_Jf hG.1 hG.2 (C.Win_Icc hq)

/-- `η = νζ`. -/
noncomputable def eta (q : ℝ × ℝ) : ℝ := nu C.γ q * C.zeta q

/-- `E W = ν ∇W`. -/
noncomputable def Eop (W : ℝ × ℝ → E3) (q : ℝ × ℝ) : E3 := nu C.γ q • nab C.γ W q

lemma sm_zeta : Sm C.zeta := by
  have hsm := C.hsm; have him := C.himm
  exact (sm_Jf hsm him (sm_kc hsm him)).inner' (sm_nab hsm him (sm_kc hsm him))

lemma sm_eta : Sm C.eta := (sm_nu C.hsm C.himm).mul C.sm_zeta

lemma good_Eop {W : ℝ × ℝ → E3} (hW : Good C.γ W) : Good C.γ (C.Eop W) :=
  good_smul (sm_nu C.hsm C.himm) (good_nab C.hsm C.himm hW)

/-- **`[D, E] = η J`** on the window: `D(E W) = E(D W) + η JW`. -/
lemma nabt_E {W : ℝ × ℝ → E3} (hW : Good C.γ W) {q : ℝ × ℝ} (hq : q ∈ C.Win) :
    nabt C.γ (C.Eop W) q = C.Eop (nabt C.γ W) q + C.eta q • Jf C.γ W q := by
  have hsm := C.hsm; have him := C.himm
  obtain ⟨x, t⟩ := q
  have ht := C.Win_Icc hq
  unfold Eop
  rw [nabt_smul (sm_nu hsm him) (good_nab hsm him hW), C.nabt_nab_J hW.1 hW.2 ht]
  show Dv (0, 1) (nu C.γ) (x, t) • _ + _ = _
  rw [C.Dt_nu ht]
  unfold eta
  module

/-- **The iterated commutator** `E D^b g = D^b E g - ∑_{l<b} C(b,l+1) (∂_t^l η) J D^{b-1-l} g` on
the window. -/
lemma E_iter {g : ℝ × ℝ → E3} (hg : Good C.γ g) (b : ℕ) :
    EqOn (C.Eop ((nabt C.γ)^[b] g))
      (fun q => (nabt C.γ)^[b] (C.Eop g) q - ∑ l ∈ range b, b.choose (l + 1)
        • (Pt^[l] C.eta q • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) q)) C.Win := by
  have hsm := C.hsm; have him := C.himm
  have hG := good_iter_nabt hsm him hg
  have hη := sm_iter_Pt C.sm_eta
  induction b with
  | zero => intro q _; simp
  | succ b ih =>
    intro q hq
    have h1 := C.nabt_E (hG b) hq
    have e0 : (nabt C.γ)^[b + 1] g = nabt C.γ ((nabt C.γ)^[b] g) :=
      Function.iterate_succ_apply' _ _ _
    show C.Eop ((nabt C.γ)^[b + 1] g) q = (nabt C.γ)^[b + 1] (C.Eop g) q - _
    rw [e0, show C.Eop (nabt C.γ ((nabt C.γ)^[b] g)) q
        = nabt C.γ (C.Eop ((nabt C.γ)^[b] g)) q - C.eta q • Jf C.γ ((nabt C.γ)^[b] g) q by
      rw [h1]; abel]
    rw [C.nabt_congr_Win ih hq]
    -- differentiate the right side of `ih`
    have hE : Good C.γ ((nabt C.γ)^[b] (C.Eop g)) := good_iter_nabt hsm him (C.good_Eop hg) b
    have hterm : ∀ l ∈ range b, Good C.γ (fun p => b.choose (l + 1)
        • (Pt^[l] C.eta p • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p)) := fun l _ => by
      have e : (fun p => b.choose (l + 1) • (Pt^[l] C.eta p • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p))
          = fun p => ((b.choose (l + 1) : ℝ) * Pt^[l] C.eta p) • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p := by
        funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
      rw [e]; exact good_smul (contDiff_const.mul (hη l)) (good_Jf hsm him (hG _))
    have hsum := good_sum (range b) hterm
    rw [nabt_sub hE.1 hsum.1, nabt_sum _ fun l hl => (hterm l hl).1]
    have hstep : ∀ l ∈ range b, nabt C.γ (fun p => b.choose (l + 1)
        • (Pt^[l] C.eta p • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p)) q
        = b.choose (l + 1) • (Pt^[l + 1] C.eta q • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) q
          + Pt^[l] C.eta q • Jf C.γ ((nabt C.γ)^[b - l] g) q) := by
      intro l hl
      have hlb : l < b := mem_range.1 hl
      have e : (fun p => b.choose (l + 1) • (Pt^[l] C.eta p • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p))
          = fun p => ((b.choose (l + 1) : ℝ) * Pt^[l] C.eta p) • Jf C.γ ((nabt C.γ)^[b - 1 - l] g) p := by
        funext p; rw [← smul_smul, Nat.cast_smul_eq_nsmul]
      rw [e, nabt_smul (contDiff_const.mul (hη l)) (good_Jf hsm him (hG _))]
      have hd : Pt (fun p => (b.choose (l + 1) : ℝ) * Pt^[l] C.eta p) q
          = (b.choose (l + 1) : ℝ) * Pt^[l + 1] C.eta q := by
        show Dv (0, 1) (fun p => (b.choose (l + 1) : ℝ) * Pt^[l] C.eta p) q = _
        rw [dv_mul contDiff_const (hη l), dv_const, zero_mul, zero_add,
          Function.iterate_succ_apply']
      obtain ⟨x, t⟩ := q
      have hit : nabt C.γ ((nabt C.γ)^[b - 1 - l] g) = (nabt C.γ)^[b - l] g := by
        rw [← Function.iterate_succ_apply' (nabt C.γ)]; congr 1; omega
      rw [hd, C.nabt_Jf (hG _).1 (hG _).2 (C.Win_Icc hq : t ∈ Icc C.a C.b), hit, ← smul_smul,
        ← smul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_add]
    rw [sum_congr rfl hstep, Function.iterate_succ_apply']
    have hP := pascal_shift (fun i j => Pt^[i] C.eta q • Jf C.γ ((nabt C.γ)^[j] g) q) b
    simp only [Nat.add_sub_cancel] at hP ⊢
    rw [hP]
    simp only [Function.iterate_zero, id]
    abel

end CurveFlow
end Curve
end Untwisting
