# Status

Paper: Gabriel Khan, *Curve shortening flow untwists twisted curves*, `untwisting-v15.tex`.
Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.

## Proved (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `Untwisting.false_of_smoothRealisation : ∀ Φ : OmegaFlow, SmoothRealisation Φ → False`: a
  closed curve shortening flow cannot stay twisted up to its singular time. This is the
  contradiction step of the proof of `thm:main` (§`sec:proof`). It is the composition of
  * `Untwisting.analyticCore_of_smoothRealisation`: `thm:AN`, the quantitative space–time
    analyticity of the flow, by the factorial Bernstein estimates of Appendix `sec:analytic`
    (`lem:comm`, `lem:conv`, `thm:mixed`, `lem:classN`, and the power series step of the
    proof of `thm:AN`);
  * `Untwisting.false_of_AnalyticCore`: Steps 1–3 of the paper, given the statement of `thm:AN`:
    the entropy drop (`lem:closing`), the reduction to super-flat points (`lem:budget`), the
    near-miss theory and the Window Theorem (`thm:windows`), the descent (`cor:descend`), the
    accounting (`prop:charged`, `lem:slopes`, `lem:hyst`, `lem:leftover`), and the choice of
    constants.
* Proved but not used by the main theorem: `thm:IE` (`Curve.CurveFlow.interior_estimate`),
  `lem:tau` for an abstract linear parabolic equation (`torsion_positive`), Landau's inequality
  and an interpolation lemma from an earlier route to `thm:AN` (`landau`, `interp_hy`), and an
  earlier abstract version of the final assembly (`Accounting.false`, `FlowData.false`).

## Assumed

* `OmegaFlow`: the standard evolution equations, regularity, closedness, twistedness and
  blow-up of a closed curve shortening flow on `[0, ω)`, in a material coordinate.
* `SmoothRealisation`: on each compact time interval in `[0, ω)`, the speed, curvature, twist
  density and unit tangent of the `OmegaFlow` are those of a smooth closed curve shortening flow
  in ℝ³ (`Curve.CurveFlow`).

Both are stated in full in `README.md`.

## Not formalised

* The derivation of the `OmegaFlow` fields from a smooth curve `γ : S¹ × [0, ω) → ℝ³`. Some
  fields (the unit tangent and (F1)) are derived from a realisation on each window; the others,
  such as (F2) and the closing condition, are not.
* The last step of `thm:main`: that the first failure of twistedness is an inflection
  (`lem:tau` applied to the flow, and the supremum argument).

## Checked against the paper

Every declaration in the tables of `README.md` was checked with `#check`, and its statement was
compared with `untwisting-v8.tex`. Between `untwisting-v8.tex` and `untwisting-v10.tex` the
statements changed only in titles and notation; the rows for the labels new in v9
(`lem:flank`, `prop:modelstatic`, `lem:norise`, `cor:modelrare`) were checked against
`untwisting-v10.tex`; `untwisting-v11.tex` reorders Section 5 but leaves every numbered statement
unchanged. `untwisting-v12.tex` shortens proofs and folds three lemmas into the proofs that
use them (`lem:taylor`, `lem:oneflank`, `lem:leveln`); the other statements are unchanged up to
notation, except that the doubled-core bound appears only in `lem:static` (iii).
`untwisting-v13.tex`–`untwisting-v15.tex` rewrite the exposition of Appendix C and
Sections 8–9 without changing any label. Every numbered statement that changed between v12 and
v15 was compared with its Lean version (December 2026); all are equivalent to, or weaker than,
what Lean proves:

* `def:levels` now defines the time radii directly, `T_n = T̂_n w_n²` with `T̂_0 = 1` and
  `T̂_n = 1/(100J log Γ)`; this is exactly `TL` in `FlowCells2.lean` (the minimum in the old
  definition was never active).
* `thm:finite` takes the hierarchy of `sec:windowthm` (`P₁ ≥ 2P₂ + C`, `P₂ ≥ 2P₃ + C`,
  `N₀' ≥ 4P₂ + C`) with `Γ₀` depending only on it: `finite_window`, with `C = 10`.
  The extra conditions of `sec:ownlevel`, `P₃ ≥ J` and `N₀' ≥ 4P₁ + C`, hold for the Lean
  constants `P₁ = 42`, `P₂ = 16`, `P₃ = 3`, `N₀' = 198`.
* `lem:arc` (d) now reads `|q - q'| ≥ ℓ_q + ℓ_{q'}`, which is `arcs_meet_endpoint`.
* `lem:lin` no longer defines the horizon exponent; `sec:nmarcs` sets `C_* = P + C₀`. Lean
  uses `C_* = 179 = P₁ + 137`.
* `lem:hyst` drops a middle claim that nothing cited; its first claim is `PatchChoice.hyst`.
  The consequence `m ≥ n_*` is not stated separately: `leftover_time` uses the bound on `κ`
  directly.
* `lem:recentre` writes `μ` for `λ` and `s⁻¹` for `Ξ`, and no longer records the derivative of
  the phase; `lem:static` drops a redundant "(NM), or more generally"; `lem:holo`,
  `lem:modelwindow`, `lem:zeros` and `lem:horiz` change only layout or notation; `lem:hermite`
  adds examples (`h₁ = -1, -√3`), which are illustrative and not formalised.
* `def:types` no longer defines "super-flat at level m" (it moved, unchanged, to
  `sec:arcs9`); `def:arcs` adds two explanatory sentences; `lem:disjointarcs` moved to
  `sec:nmarcs`; `cor:descend` is now called a Lemma. The formalisation was written against earlier drafts; the
differences (constants, bookkeeping of the final assembly, weaker hypotheses, and the
bookkeeping in the proof of `thm:AN`) are listed in `README.md` under "Differences from the
paper".
