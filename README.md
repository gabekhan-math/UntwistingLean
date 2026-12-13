# UntwistingLean

A Lean 4 formalisation of the main argument of

> Gabriel Khan, *Curve shortening flow untwists twisted curves* (`untwisting-v15.tex`).

A closed curve in ℝ³ is *twisted* if its curvature κ and torsion τ are both positive everywhere.
The paper proves that a closed twisted curve, evolving by curve shortening flow, forms an
inflection (κ = 0 somewhere) strictly before its singular time (`thm:main`). The heart of the
proof is that **a closed curve shortening flow cannot stay twisted on all of `[0, ω)`**, where `ω`
is the singular time. This repository proves that statement in Lean, from two explicitly stated
hypotheses about the flow, with no `sorry`. The quantitative space–time analyticity of the flow
(`thm:AN`, Appendix `sec:analytic`) is proved, not assumed.

* Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lean-toolchain` and `lake-manifest.json`).
* 215 Lean files, about 44,500 lines. About 9,200 of them prove `thm:AN`
  (`Bern*.lean`, `Ana*.lean`).
* Paper results are cited in the comments by their `\label`, e.g. `lem:recentre`,
  `prop:noopen`, `thm:AN`. Some comments name the earlier drafts (`untwisting-v5.tex`,
  `untwisting-v6.tex`) they were written against. The labels are the same in
  `untwisting-v15.tex`, except for the superseded route to `thm:AN` (see
  "Unused files" below) and three lemmas that v12 folds into proofs: `lem:taylor`,
  `lem:oneflank` and `lem:leveln` (see the tables below). Versions v13–v15 of the paper
  rewrite the exposition of Appendix C and Sections 8–9 and keep every label. Some comments also use terms the paper has since renamed (see
  "Notation" under "Differences from the paper"). The comments to the proof of `thm:AN` follow a working note,
  whose numbering is translated in the table "Appendix A" below.

## The main theorem

```lean
-- UntwistingLean/BernCore6.lean
theorem Untwisting.false_of_smoothRealisation (Φ : OmegaFlow) (hR : SmoothRealisation Φ) : False
```

Read: *no closed curve shortening flow in ℝ³ stays twisted up to its singular time.* `OmegaFlow`
records the curvature, torsion and speed of the flow together with their evolution equations; it
includes κ > 0 and τ > 0 on `[0, ω)` and the blow-up of κ at `ω`. `SmoothRealisation Φ` says that
on each compact time interval before `ω` these are the quantities of a smooth closed curve
shortening flow in ℝ³. So a term of type `OmegaFlow` satisfying `SmoothRealisation` is exactly a
counterexample to the paper's main step.

```
#print axioms Untwisting.false_of_smoothRealisation
'Untwisting.false_of_smoothRealisation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. No `sorry` and no other axiom is used.

The theorem is the composition of two results, each also checked with the standard axioms:

```lean
-- UntwistingLean/BernCore6.lean: thm:AN
theorem Untwisting.analyticCore_of_smoothRealisation {Φ : OmegaFlow} (hR : SmoothRealisation Φ) :
    AnalyticCore Φ
-- UntwistingLean/LevelZeroCore.lean: Steps 1–3 of the paper, given the statement of thm:AN
theorem Untwisting.false_of_AnalyticCore (Φ : OmegaFlow) (hC : AnalyticCore Φ) : False
```

**What this does and does not cover.** The theorem is the contradiction step of the proof of
`thm:main` (§`sec:proof`: "it suffices to show that the flow cannot stay twisted on `[0, ω)`").
The remaining step, that the first failure of twistedness is an inflection, is `lem:tau`.
Its analytic core, the minimum principle for `τ_t = a τ_xx + b τ_x + c τ` with `a ≥ 0` and
`c ≥ -C`, is proved as `Untwisting.torsion_positive` (`MinPrinciple.lean`), but it is not
connected to `OmegaFlow`: Lean does not derive that equation, or the supremum argument of
`thm:main`, from the flow.

## The two hypotheses

Everything used by the proof, other than these two hypotheses, is proved in Lean. Both are
standard properties of a smooth closed curve shortening flow with κ, τ > 0 on `[0, ω)`.

### 1. `OmegaFlow` (`UntwistingLean/OmegaFlowBase.lean`): the scalar quantities of the flow

A smooth closed curve shortening flow on `[0, ω)`, written in a *material* coordinate `x ∈ ℝ`
(points move normally) of period 1. Time derivatives are taken at fixed `x` on `(0, ω)`. The
fields are as follows.

| Field | Meaning |
|---|---|
| `ω`, `hω` | the singular time, `ω > 0` |
| `S x r` | signed arclength at time `r` from a fixed origin, so `S x r - S q r = ∫_q^x ν` |
| `St x r` | its time derivative |
| `ν x r` | the arclength density, `ds = ν dx` |
| `κ, κs, κss, κsss` | the curvature and its first three arclength derivatives |
| `τ, τs, τss` | the torsion and its first two arclength derivatives |
| `L r` | the length at time `r` |
| `hcS` … `hcτss` | each of these functions is jointly continuous on `ℝ × [0, ω)` |
| `hν, hκ, hτ` | `ν > 0` (immersed), `κ > 0` and `τ > 0` (twisted) on `ℝ × [0, ω)` |
| `hper, hpκs, hpτs` | `κ, ν, τ, κs, τs` are 1-periodic in `x` (the curve is closed) |
| `hSper` | `S(x + n) = S(x) + n L` for integers `n` |
| `hxS`, `htS` | `∂ₓS = ν`, and `∂ₜS = St` at interior times |
| `hxκ, hxκs, hxκss, hxτ, hxτs` | `∂ₓκ = ν κs`, `∂ₓκs = ν κss`, `∂ₓκss = ν κsss`, `∂ₓτ = ν τs`, `∂ₓτs = ν τss`, i.e. `κs = ∂ₛκ`, etc. |
| `hF1` | (F1): `∂ₜν = -κ²ν` |
| `hF2κ` | (F2) for κ: `∂ₜκ = κss + κ³ - κτ²` |
| `hκst` | the evolution of `∂ₛκ` (from (F2) and `[∂ₜ, ∂ₛ] = κ²∂ₛ`): `∂ₜκs = κsss + 4κ²κs - κs τ² - 2κτ τs` |
| `hF2τ` | (F2) for τ: `∂ₜτ = τss + 2A τs + 𝒱τ` with `A = κs/κ` and `𝒱 = 2κ² + 2∂ₛA = 2κ² + 2(κss/κ - (κs/κ)²)` |
| `Tg`, `Tgs`, `hTg`, `hTgx`, `hTgs`, `hcTgs` | the unit tangent `T` (`‖T‖ = 1`) and its `x`-derivative `T_x`, continuous in `x`, with `‖T_x‖ = νκ` |
| `hclosed` | the curve closes up: `∫₀¹ ν T dx = γ(x+1) - γ(x) = 0` |
| `hsing` | `ω` is singular: κ is unbounded on `ℝ × [0, ω)` |

The rest of `sec:prelim` is proved from these fields: (F3) and (F4) (`OmegaFlow.F3`,
`OmegaFlow.F4`), the evolution identities (F6) (`F7_rho`, `F7_P` in `ArcFlow.lean`; the names
predate a renumbering), the interior estimate on arcs `prop:arc` (`OmegaFlow.harc`), and the weak
Fenchel bound `K ≥ 1` (`OmegaFlow.Kt_ge_one`, which is all that is used of (F5)).

### 2. `SmoothRealisation` (`UntwistingLean/Realisation.lean`): the flow comes from a curve

`OmegaFlow` does not contain the curve itself, and the proof of `thm:AN` works on the curve. So
the second hypothesis is:

```lean
def SmoothRealisation (Φ : OmegaFlow) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < Φ.ω → ∃ C : Curve.CurveFlow E3, RealisesOn Φ a b C
```

Here `Curve.CurveFlow E3` (`CurveFlow.lean`) is a smooth map `γ : ℝ × ℝ → ℝ³`, periodic in
the first variable, immersed, with `γ_t = k` (the curvature vector) on the time interval
`[C.a, C.b]`. `RealisesOn Φ a b C` says that `C` lives on `[a, b]` with period 1, and that its
speed `ν`, curvature `|k|`, twist density `κ²τ = ⟨T × k, ∇k⟩` and unit tangent `T` equal those of
`Φ` there. A single smooth `γ` on `ℝ × [0, ω)` is not used, because the curvature blows up at `ω`.

The two hypotheses overlap but neither contains the other. On a window, the unit-tangent fields
and (F1) of `OmegaFlow` follow from a realisation (`RealisesOn.Tg_norm`, `RealisesOn.Tgs_norm`,
`RealisesOn.nu_deriv`); the other fields, such as (F2) and the closing condition, are not derived
from it.

### The statement of `thm:AN` as an interface: `AnalyticCore` (`UntwistingLean/LevelZeroCore.lean`)

Steps 1–3 of the paper use `thm:AN` only through the proposition `AnalyticCore Φ`, which is now
proved from `SmoothRealisation Φ`. It says that there are constants `c₀ ∈ (0, 1/2]`, `C₀` and
`M₀ > 0` with the following property. Let `M ≥ M₀`, let `x₀` be a material point, and let `t₁, t'`
be times with `[t₁ - 2/M, t₁ + 1/M] ⊂ [0, ω)`, `κ² ≤ M` on `ℝ × [t₁ - 2/M, t₁ + 1/M]` and
`|t' - t₁| ≤ 1/(2M)`. Let `ξ` be arclength at time `t'` measured from `x₀`
(`OmegaFlow.chart x₀ t' ξ` is the material point at arclength `ξ`), and let
`U = D(0, c₀M^{-1/2}) × D(t', c₀/M) ⊂ ℂ²`. Then there are functions `ψ, ψ*, ν̃, ϖ : ℂ × ℂ → ℂ`
such that:

1. **Holomorphy.** `ψ`, `ψ*`, `ν̃` and `ϖ` are holomorphic on `U`.
2. **Real structure and bounds on `U`.** `ψ*(ξ, t) = conj ψ(conj ξ, conj t)`,
   `|ψ|, |ψ*| ≤ C₀ M^{1/2}` and `|ν̃ - 1| ≤ 1/4`.
3. **Identification at real points.** At each real point `(s, t)` of `U`, with `x` the material
   point at arclength `s` at time `t'` and `N = ν(x, t)/ν(x, t')`:
   * `|ψ(s, t)| = κ(x, t)`;
   * `Im(ψ̄ ∂_ξψ)(s, t) = N κ²τ`: the phase of `ψ` turns at rate τ in arclength;
   * `ν̃(s, t) = N`, the speed ratio;
   * `ϖ(s, t) = Im(ψ̄ ∂_σψ)/κ² - (2τ κs/κ + τs)`, the gauge term of `lem:intrinsic`.
4. **Gauge.** `ϖ(0, t) = 0` for the real times of `U`.

Here `∂_ξ` and `∂_σ` (`pξ`, `pσ` in `Window.lean`) are the complex partial derivatives in space
and time. So `ψ` is the gauge-fixed Bishop-frame curvature of `lem:intrinsic`, written in
arclength at time `t'`. `thm:AN` also asserts the complexified intrinsic equation `eq:intrinsic`
on `U`; `AnalyticCore` does not include it, and Lean derives it (`levelZero_of_core`) from
`lem:intrinsic` at real points (`IntrinsicReal.lean`, from (F1), (F2) and the evolution of `κs`)
and the identity theorem on the polydisc (`AnalyticCore.lean`).

## Building

Install [elan](https://github.com/leanprover/elan), then, in this directory:

```bash
lake exe cache get
```

```bash
lake build
```

`lake exe cache get` downloads the compiled Mathlib (several GB); building Mathlib from source
instead takes hours. `lake build` then checks this project (tens of minutes on a laptop). To print
the axioms of the main theorem, put

```lean
import UntwistingLean
#print axioms Untwisting.false_of_smoothRealisation
```

in a file `Axioms.lean` and run `lake env lean Axioms.lean`. The workflow in
`.github/workflows/build.yml` does the same on every push.

## Where the paper's results are

All names are in the namespace `Untwisting`; files are in `UntwistingLean/`. Labels refer to
`untwisting-v15.tex`, and each is followed by the number it has in the printed paper. The Lean statements often use explicit constants where the paper writes
`pp`, `C` or "for `Γ` large"; differences that are more than that are in the notes column and in
"Differences from the paper".

### Main line

| Label | Result | Lean | File | Notes |
|---|---|---|---|---|
| `thm:main` (Theorem 1.1) | the flow forms an inflection before `ω` | `false_of_smoothRealisation` | `BernCore6.lean` | the contradiction step; see "What this does and does not cover" |
| `sec:proof` (§9.3) | proof of `thm:main` | `false_of_AnalyticCore`, `OmegaFlow.false_of_LevelZero`, `PatchFamily.record_g` | `LevelZeroCore.lean`, `FlowFinal.lean`, `FlowRecord.lean` | bookkeeping differs, see below |
| `lem:tau` (Lemma 2.1) | τ stays positive while κ > 0 | `torsion_positive` | `MinPrinciple.lean` | for an abstract linear parabolic equation; not connected to `OmegaFlow` |
| `thm:AN` (Theorem A.3) | quantitative analyticity | `analyticCore_of_smoothRealisation`; statement `AnalyticCore` | `BernCore6.lean`, `LevelZeroCore.lean` | see the table "Appendix A" |
| `lem:intrinsic` (Lemma 2.3) | intrinsic equation | `RealCore.W3ψ_real`, `RealCore.W3ν_real`, `RealCore.W3ϖ_real` | `IntrinsicReal.lean` | at real points, κ > 0 |

### Appendix A (`sec:analytic`): interior estimates and `thm:AN`

The proof of `thm:AN` follows Kotschwar's method of factorial Bernstein estimates, as in the
paper. The Lean comments number its steps as in a working note; the right-hand column of this
table gives that numbering.

| Label | Result | Lean | File | Note's numbering |
|---|---|---|---|---|
| `lem:evol` (Lemma A.1) | evolution of `∇ⁿk` | `Curve.CurveFlow.nabt_kc`, `Curve.CurveFlow.nabt_nab`, `Curve.CurveFlow.nabt_Dk`, `Curve.CurveFlow.nabt_nab_J` | `CurveFlow.lean`, `CurveEvol.lean`, `BernCross.lean` | |
| `thm:IE` (Theorem A.2) | interior estimates | `Curve.CurveFlow.interior_estimate`, `RealisesOn.interior_estimate`, `shi_estimate` | `CurveScale.lean`, `Realisation.lean`, `ShiEstimate.lean` | not used by the main theorem (`thm:mixed` replaces it) |
| `lem:comm` (Lemma A.4), `eq:Cab` (eq. A.5)–`eq:trade` (eq. A.9) | commutators in closed form | `Curve.CurveFlow.nab_iter`, `Curve.CurveFlow.nab_Zf`, `Curve.CurveFlow.nabt_E`, `Curve.CurveFlow.R_eq`, `Curve.CurveFlow.trade`, `Curve.CurveFlow.sig_succ`, `Curve.evol_normsq` | `BernComm2.lean` … `BernComm6.lean` | (7.2)–(7.5′) |
| `lem:conv` (Lemma A.5) | convolution inequality, row sums | `Bern.row_sum`, `Bern.conv1_l2`, `Bern.conv2_l2` | `BernsteinComb.lean` | Lemmas 4.0, 7.2 |
| `thm:mixed` (Theorem A.6) | mixed Bernstein estimate | `Curve.CurveFlow.bernstein` (maximum principle `bern_max`) | `BernGeo3.lean`, `BernMax.lean`, `BernAbs1.lean` … `BernAbs14.lean` | Theorem 7.1 |
| `lem:classN` (Lemma A.7) | the class `𝒩` | `Bern.InN`, `Bern.leibniz1`, `Bern.leibniz2`, `Curve.CurveFlow.XiHyp.bounds` | `BernsteinComb.lean`, `BernXi1.lean` … `BernXi6.lean` | §4.3 |
| proof of `thm:AN` (Theorem A.3), (a)–(d) | bounds in the coordinates `(ξ, t)` | `Curve.CurveFlow.XiHyp.bounds`, `Curve.CurveFlow.XiHyp.varpi_bound`, `Curve.CurveFlow.XiHyp.psi_bound`, `Curve.CurveFlow.xiHyp_of_bernstein` | `BernXi4.lean`, `BernXi6.lean`, `BernCore3.lean`, `BernFrame1.lean` … `BernFrame5.lean` | Lemmas 4.2–4.5 |
| proof of `thm:AN` (Theorem A.3), "Holomorphy" (`lem:taylor` before v12) | power series | `Ana.taylor_chain`, `Ana.StepD.extG_analytic`, `Ana.StepD.extG_real`, `Ana.dser` | `AnaTaylor.lean`, `AnaStepD.lean`, `AnaSeries.lean` | §5 |
| `thm:AN` (Theorem A.3) | quantitative analyticity | `analyticCore_of_smoothRealisation` | `BernCore1.lean` … `BernCore6.lean` | Theorem 4.6 |

### Preliminaries and Step 1 (the entropy drop)

| Label | Result | Lean | File | Notes |
|---|---|---|---|---|
| `F1`, `F2` | evolution of `ds`, κ, τ | `OmegaFlow.hF1`, `OmegaFlow.hF2κ`, `OmegaFlow.hF2τ` (fields) | `OmegaFlowBase.lean` | assumed |
| `F3`, `F4` | arclength distances shrink | `OmegaFlow.F3`, `OmegaFlow.F4` | `OmegaFlowBase.lean` | |
| `F5` | `K ≥ 2π` | `OmegaFlow.Kt_ge_one` | `OmegaFlow.lean` | Lean proves and uses `K ≥ 1` |
| `F6` | evolution of `κ²`, `|∇k|²` | `F7_rho`, `F7_P` | `ArcFlow.lean` | names refer to the old tag (F7) |
| `F7` | record times | `OmegaFlow.IsRecord`, `OmegaFlow.exists_records` | `OmegaFlow.lean` | |
| `prop:arc` (Proposition 3.1) | interior estimate on arcs | `OmegaFlow.harc`, `interior_estimate_arc` | `ArcFlow.lean`, `ArcEstimate.lean` | no length condition needed |
| `lem:entropy` (Lemma 2.4) | entropy identity | `IntervalFlowE.entropy_ineq`, `entropy_integrated` | `EntropyFlow.lean`, `EntropyDerivative.lean` | |
| `def:bump` (Definition 3.2), `lem:bumps` (Lemma 3.3) | point picking | `bumps` | `Bumps.lean` | |
| `eq:doubling` (eq. 3.1) | doubling time | `OmegaFlow.doubling` | `Doubling.lean` | in the form `κ² ≤ m` on `[0,t]` ⇒ `κ² ≤ 8m` on `[0, t + 1/(8m)]` |
| `lem:persist` (Lemma 3.4) | persistence of total curvature | `persist` | `Persist.lean` | |
| `cor:survive` (Corollary 3.5) | bumps survive | `survive`, `survive_const`, `leakage_const` | `Survive.lean`, `Constants.lean` | |
| `prop:crossing` (Proposition 3.6), `eq:band` (eq. 3.3) | the crossing estimate | `crossing`, `crossing_band` | `Crossing.lean`, `CrossingBand.lean` | τ > 0 not needed |
| `lem:record` (Lemma 3.7) | plateau at a record time | `record_plateau`, `plateau_const` | `RecordPlateau.lean`, `Constants.lean` | |
| `lem:closing` (Lemma 3.8) | entropy drop `II - 𝒟 ≥ (1/336) log m - C` | `OmegaFlow.entropy_drop` | `OmegaFlow.lean` | |

### Step 2 and the model near-miss (`sec:tour`)

| Label | Result | Lean | File | Notes |
|---|---|---|---|---|
| `def:superflat` (Definition 4.1), `lem:budget` (Lemma 4.2) | dissipation where κ is not super-flat | `OmegaFlow.budget`, `budget_little_o` | `FlowBudget.lean`, `Budget.lean` | |
| `prop:model` (Proposition 5.3) | the model near-miss | `model_kappa`, `model_tau`, `model_dirichlet` | `ModelNearMiss.lean` | |
| `thm:model` (Theorem 5.5) | the model theorem | `model_theorem`, `model_theorem_heat`, `model_theorem_b` | `ModelTheoremFull.lean`, `ModelTheoremHeat.lean`, `ModelTheorem.lean` | |
| `lem:CS` (Lemma 5.6) | Cauchy–Schwarz on an interval | `cauchySchwarz_interval` | `Flank.lean` | |
| `lem:corebound` (Lemma 5.7) | core bounds | `core_tau`, `core_dissipation`, `core_II` | `CoreBound.lean`, `CoreDissipation.lean`, `CoreII.lean` | |
| `lem:flank` (Lemma 5.8) | one side of the core | `model_flank` | `ModelFlanks.lean` | `τ(d) ≥ 1/(4d)` and `τ(ρ) ≤ 40d/ρ²` are hypotheses; `log 160 ≤ 2 log(ρ/d)` in place of `ρ ≥ 13d` |
| `prop:modelstatic` (Proposition 5.9) | no large rise, no deficit | `model_flanks`, `core_II` | `ModelFlanks.lean`, `CoreII.lean` | the end bounds `τ(±ρ) ≤ 40d/ρ²` are hypotheses, derived from `ζ_e(ρ) < 20d` inside `model_theorem_b`; `d ≤ 1/100` |
| `lem:futuregap` (Lemma 5.10) | future-gap formula | `futuregap` | `FutureGap.lean` | |
| `lem:norise` (Lemma 5.11) | no large rise | `modelwindow` | `ModelWindow.lean` | the case `δ = 0`, `E = 0` of `lem:modelwindow`, as used in `model_theorem_b` |
| `lem:jensen` (Lemma 5.12) | Jensen's bound | `jensen_bound` | `Jensen.lean` | closed disc, `1 ≤ 𝓜` |
| `lem:fastrare` (Lemma 5.13) | doublings are rare | `fastrare`, `fastrare_all` | `FastRare.lean`, `FastRareAll.lean` | time radius `ρ` (paper: `r_0`) |
| `cor:modelrare` (Corollary 5.14) | deficits are rare, in the model | — | — | not formalised as stated: `fastrare_all` bounds the measure of the doubling times over all levels, and the weighted integral is formalised only in the flow (`prop:deficit`) |

### Normalised windows and the Window Theorem (`sec:windows`, `app:windows`)

| Label | Result | Lean | File | Notes |
|---|---|---|---|---|
| `def:window` (Definition 7.1), (W1)–(W4) | normalised window | `NormWindow` | `Window.lean` | |
| `lem:scaling` (Lemma 7.2) | scaling | `Patch.window`, `FlowPatch.II_density` | `Scaling.lean`, `FlowScaling.lean` | |
| `thm:windows` (Theorem 7.4) (a), `lem:arc` (Lemma C.2) | monotone arcs | `monotone_arc`, `arcs_meet_endpoint` | `MonotoneArc.lean` | count `1 + 2Â₂/b₀` (paper: at most `4Â₂/b₀`) |
| `thm:windows` (Theorem 7.4) (b) | static bounds | `II_window_static`, `core_dissipation_window`, `NormWindow.centre_arc_dissipation` | `WindowII.lean`, `WindowCore.lean`, `CentreArc.lean` | |
| `thm:windows` (Theorem 7.4) (c) | deficits are rare | `NormWindow.deficit_window` | `WindowDeficit.lean` | |
| `thm:windows` (Theorem 7.4) (d) | trichotomy | `finite_window`, `trichotomy_all` | `FiniteWindow.lean`, `FlowCells2.lean` | |
| `lem:recentre` (Lemma C.3) | recentring at a near-miss | `RecData.window`, `NormWindow.exists_recData`, `NormWindow.normal_form`, `RecData.pull_back` | `Recentre.lean` … `Recentre8.lean` | `λ = 1/32` (paper: `μ = 1/4`) |
| `lem:lin` (Lemma C.4) | linearisation, (NM₀) | `NormWindow.lin`, `NormWindow.min_persist`, `NormWindow.gap_full` | `WindowLin.lean`, `WindowMin.lean`, `WindowGap.lean` | at the centre of a window |
| `lem:parity` (Lemma C.5) | parity | `parity` | `Parity.lean` | |
| `lem:modelwindow` (Lemma C.6) | no large rise, with errors | `modelwindow` | `ModelWindow.lean` | |
| `lem:window` (Lemma C.7) | a window of small `Q_e` | `window_lemma` | `WindowLemma.lean` | `Q_e < 20d` |
| proof of `lem:static` (Lemma C.8) (ii) (`lem:oneflank` before v12) | one side, with errors | `oneflank` | `Flank.lean` | |
| `lem:static` (Lemma C.8) | static bounds | `II_window_static`, `flanks_window`, `core_dissipation_window`, `arc_dissipation`, `staticHyp_of_NM` | `WindowII.lean`, `WindowFlanks.lean`, `WindowCore.lean`, `WindowArc.lean`, `StaticNM.lean` | `C₃ = 8P + 4C_* + 9` |
| `prop:noopen` (Proposition C.9) | no doubling | `NormWindow.noopen` | `WindowNoOpen.lean` | at the centre; general case through `lem:recentre` |
| `lem:holo` (Lemma C.10) | holomorphic branches | `holo_branch`, `NormWindow.holo` | `Holo.lean`, `WindowHolo.lean` | |
| `prop:deficit` (Proposition C.11) | deficits are rare | `NormWindow.deficit_window`, `NormWindow.deficit_integral`, `RecData.deficit_NM` | `WindowDeficit.lean`, `DeficitIntegral.lean`, `DeficitNM.lean` | |
| `lem:hermite` (Lemma C.12) | heat polynomials | `heatPoly_eq_hermite`, `heatPoly_neg_eq_zero_iff`, `heatPoly_pos_eq_zero_iff` | `Hermite.lean` | |
| `lem:heatpoly` (Lemma C.13) | heat-polynomial approximation | `NormWindow.heatpoly2`, `NormWindow.heatpoly3` | `HeatPolyWindow.lean` | `k ∈ {2, 3}` |
| `lem:zeros` (Lemma C.14) | zeros near a cluster | `k_zeros`, `one_zero_near'` | `ZeroCount.lean`, `HermiteZeros.lean` | |
| `lem:horiz` (Lemma C.15), `eq:twist` (eq. C.3) | zeros stay off the axis | `horiz` | `Horiz.lean` | |
| `thm:finite` (Theorem C.16) | twisted clusters cannot form | `no_twisted_cluster`, `finite_window` | `NoCluster.lean`, `FiniteWindow.lean` | fixed scale in place of `r_c` |

### The descent and the accounting (`sec:descent`, `sec:accounting`, `app:levels`, `app:nagumo`)

| Label | Result | Lean | File | Notes |
|---|---|---|---|---|
| `def:levels` (Definition 8.1), `lem:level0` (Lemma D.1), `sec:levels` (§8.2) (`lem:leveln` before v12) | level windows | `LevelZero`, `levelZero_of_core`, `exists_family` | `FlowPatch.lean`, `LevelZeroCore.lean`, `FlowFamily.lean` | |
| `cor:descend` (Lemma 8.2) | descent | `FlowPatch.descend`, `Patch.descend_bound` | `FlowPatch.lean`, `PatchDescent.lean` | a Lemma since v15 (label unchanged) |
| `lem:space` (Lemma D.3) | descent in space | `space_descent` | `SpaceDescent.lean` | |
| `lem:time` (Lemma D.4) | descent in time | `time_descent` | `TimeDescent.lean` | |
| `thm:nagumo` (Theorem B.2), `lem:comb` (Lemma B.1) | time derivatives | `NormWindow.nagumo`, `nagumo_induction`, `comb_i`, `comb_ii`, `comb_iii`, `comb_iv` | `WindowNagumo.lean`, `NagumoInduction.lean`, `Comb.lean` | `lem:comb` for all `l` |
| `def:types` (Definition 8.4), `lem:assign` (Lemma 8.5) | own level | `FlowPatch.trichotomy`, `FlowPatch.exists_not_flat` | `FlowLevels.lean` | |
| `lem:weight` (Lemma 8.3) | weight shift | `PatchFamily.weight_shift` | `FlowTime.lean` | `7n log Γ` |
| `lem:cells` (Lemma D.2) | cells | `deficit_transfer`, `PatchFamily.deficits_time`, `PatchFamily.Maj_integral` | `FlowCells.lean`, `FlowCells2.lean` | different cell sizes |
| `lem:disjointarcs` (Lemma 7.3) | disjoint arcs | `disjoint_arcs` | `DisjointArcs.lean` | stated in `sec:nmarcs` since v15 |
| `def:arcs` (Definition 9.1) | charging arcs, deficits | `ChargingSystem`, `FlowPatch.IsDeficit` | `Charging.lean`, `FlowCharged.lean` | |
| `prop:charged` (Proposition 9.2) | charged minima | `FlowPatch.one_min`, `PatchFamily.Maj_integral` | `FlowOneMin.lean`, `FlowCells2.lean` | |
| `lem:slopes` (Lemma 9.3) | total slope | `PatchChoice.slopes_time`, `PatchChoice.slopes_level` | `FlowSystem.lean` | (ii) with `192/λ³` in place of `2Â₂` |
| `lem:hyst` (Lemma 9.4) | leftover points are deep | `PatchChoice.hyst` | `FlowHyst.lean` | the bound on `κ`; `leftover_time` uses it directly instead of `m ≥ n_*` |
| `lem:leftover` (Lemma 9.5) | leftover points are cheap | `PatchChoice.leftover_time` | `FlowHyst.lean` | pointwise in time |

### Unused files

These files are proved (no `sorry`) and built, but the main theorem does not depend on them.

* `Accounting.lean`, `TopLevel.lean`: an earlier, abstract version of the final assembly
  (`Accounting.false`, `FlowData.false`), in which the estimates are hypotheses. Kept because
  it records the order of the constants in a readable form.
* `Interp.lean`, `Landau.lean`, `ParabolicHolder.lean`, `Schauder.lean`: the start of an earlier
  route to `thm:AN` through the Schauder theory of the parabolic Cauchy problem (`lem:interp`,
  `lem:linear` in earlier drafts). `Schauder.lean` only states Krylov's theorem as a `Prop`,
  `Parabolic.KrylovSchauder`, which is never assumed. The paper and the formalisation now use the
  Bernstein route instead.
* `thm:IE` (`Curve.CurveFlow.interior_estimate`, `shi_estimate`, `RealisesOn.interior_estimate`)
  and `torsion_positive` (see above).

## Differences from the paper

The formalisation was written against earlier drafts of the paper with the same mathematical
content, and was then checked against the current version. Beyond explicit constants, the
differences are:

* **Constants in Steps 1–3.** Recentring (`lem:recentre`) uses the factor `λ = 1/32`, because the Lean
  inverse of the arclength map is built by Newton's method on `D(0, 3/64)`; the paper uses the
  argument principle on `D(0, 3/8)` and the factor `μ = 1/4` (written `λ` before v14). Downstream constants change accordingly (slopes
  `λ²b`, the constant `192/λ³` in `lem:slopes` (ii)). The cells of `lem:cells` are time slabs of
  length `w²T̂/8` and arclength cells of length `w/8`. The final constants are
  `P₁ = 42`, `P₂ = 16`, `P₃ = 3`, `N₀' = 198`, `N = 2000`, `C_* = 179` (`FlowNumerics.lean`).
* **Final bookkeeping.** In place of letting `r_θ → ω`, the proof fixes one late time `T` after
  which the total curvature drops by less than a small constant; before `T` there are no
  super-flat points along the chosen record times. Charged minima count as deep from level `6` on (the paper uses level `3`).
  `thm:finite` uses a fixed scale instead of the cluster radius.
* **Weaker hypotheses.** `prop:arc` needs no length condition, `prop:crossing` does not use
  τ > 0, and (F5) is used only in the form `K ≥ 1`.
* **The proof of `thm:AN`.**
  * *Frame.* Lean builds `ψ = κ e^{iθ}` from the Frenet frame, rotated by an explicit angle `θ`
    and normalised so that it is smooth (`BernFrame1.lean`). This uses κ > 0, which holds for an
    `OmegaFlow`. The paper uses the Bishop frame and does not need κ > 0. The two give the same
    `ψ` in the gauge `ϖ(x₀, ·) = 0`.
  * *Recursions in place of closed formulas.* The coefficients `ς_m` come from the recursion
    `ς_{m+1} = -Σ C(m,j) ∂_t^j ρ ς_{m-j}` (`sig_succ`) instead of the Bell-polynomial formula
    `eq:varsigma`. In the proof of `thm:AN`, (a) uses a recursion in the spatial order instead of
    Faà di Bruno's formula, (b) uses `log N` with `∂_t log N = -ρ` instead of
    `lem:classN` (ii), and (d) uses a recursion for `∂_t^b ψ` instead of the factor `e^{iW}`.
  * *Constants.* `lem:conv` is proved with the constants `c₁²` and `c₂²` (by Cauchy–Schwarz with
    the full kernel). `thm:mixed` (`bernstein`) has `2√M` in place of `√(2M)` and holds for
    `0 < t - t₀ ≤ T` with `8 C_* M T ≤ 1` and `4 K_th M T ≤ 1`, where `C_* = Bern.Cstar` and
    `K_th = Bern.Kth` are explicit but far larger than the paper's `C_Φ`; so the time range is
    much shorter than `c_B/M`, and only its existence is used. `thm:AN` is proved with
    `c₀ = τ₀/(20·32768·64·c₁²)`, `τ₀ = 1/(8C_* + 4K_th + 2c₁⁴)`, `C₀ = 8(20/19)²` and `M₀ = 1`,
    in place of `c₀ = 2⁻¹⁵c_B` and `C₀ = 2`.
* **Step numbers.** Some comments refer to "Step n" of a proof (`prop:crossing`, `lem:closing`,
  `thm:finite`). They follow the step structure of an earlier draft; the paper now writes these
  proofs as prose, in the same order.
* **Notation.** A few comments use older names for symbols that the paper has since renamed:
  the horizon `H₂` (now `𝔥`), the recentring factor `λ` (now `μ`), the total slope `B_n` (now `S_n`), `Â` (now `Â₂`), the window
  kernel `k` and error `E` of `lem:modelwindow` (now `𝒦` and `ℰ`), and the time radius `ρ` of
  `lem:fastrare` (now `r_0`). They also use older terms: a "fast opening" is now a *doubling* of
  the gap, a "flank" is now a *side* of the core, and an "up-crossing" is an *upcrossing*.
  Declaration names (`oneflank`, `model_flanks`, `fastrare`, `NormWindow.noopen`) keep the old
  terms.

## Licence

Copyright 2026 Gabriel Khan.

Licensed under the Apache License, Version 2.0 (see `LICENSE`), the same licence as Mathlib.
