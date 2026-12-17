# Status

Paper: Gabriel Khan, *Curve shortening flow untwists twisted curves*, preprint
(December 2026), [arXiv:2612.26293](https://arxiv.org/abs/2612.26293).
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

## Not formalized

* The derivation of the `OmegaFlow` fields from a smooth curve `γ : S¹ × [0, ω) → ℝ³`. Some
  fields (the unit tangent and (F1)) are derived from a realization on each window; the others,
  such as (F2) and the closing condition, are not.
* The last step of `thm:main`: that the first failure of twistedness is an inflection
  (`lem:tau` applied to the flow, and the supremum argument).

## Checked against the paper

Every declaration in the tables of `README.md` was checked with `#check`. The formalization was
written against earlier drafts of the paper; its statements were compared with each draft as the
paper changed, and finally with the paper itself (December 2026). Every result of the paper
listed in the tables is equivalent to, or weaker than, its Lean version, up to explicit
constants and the differences listed in `README.md` under "Differences from the paper". Where
the correspondence is not word for word:

* `def:levels` defines the time radii as `T_n = T̂_n w_n²`, with `T̂_0 = 1` and
  `T̂_n = 1/(100J log Γ)` for `n ≥ 1`; this is `TL` in `FlowCells2.lean`, with `J = 3`.
* `thm:finite` assumes the hierarchy of `sec:windowthm` (`P₁ ≥ 2P₂ + C`, `P₂ ≥ 2P₃ + C`,
  `N₀' ≥ 4P₂ + C`), with `Γ₀` depending only on it: `finite_window`, with `C = 10`. The extra
  conditions of `sec:ownlevel`, `P₃ ≥ J` and `N₀' ≥ 4P₁ + C`, hold for the Lean constants
  `P₁ = 42`, `P₂ = 16`, `P₃ = 3`, `N₀' = 198`.
* `lem:arc` (d), `|q - q'| ≥ ℓ_q + ℓ_{q'}`, is `arcs_meet_endpoint`.
* The horizon exponent is `C_* = P + C_𝔥` (`sec:nmarcs`); Lean uses `C_* = 179 = P₁ + 137`.
* `lem:hyst`: its first claim is `PatchChoice.hyst`. The consequence `m ≥ n_*` is not stated
  separately; `leftover_time` uses the bound on `κ` directly.
* The examples in `lem:hermite` (`h₁ = -1`, `-√3`) are illustrative and not formalized.
