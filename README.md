# Energy and comparison for contraction semigroups in Lean

A small extension to Scott Armstrong’s [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) library. It integrates the Hilbert-space energy along a time-scaled semigroup orbit and compares the endpoints of **two different** semigroups. It works directly with the upstream generator domains; there is no new semigroup type and no assumption that the two generators have the same domain.

For real Hilbert space `H`, let `S` be a strongly continuous contraction semigroup with generator `A`, take `x ∈ D(A)`, and fix a time scale `a > 0`. Write `u(r) = S(ar)x` and `e(r) = −a ⟨S(ar)Ax, u(r)⟩`. For `t ≥ 0` the library proves

    2 ∫₀ᵗ e(r) dr = ‖x‖² − ‖u(t)‖².

With a second semigroup `T` and `y ∈ D(generator T)`, the bridge `⟨S(a(t−r))x, T(ar)y⟩` gives an exact integrated derivative equal to the endpoint difference `⟨x,T(at)y⟩ − ⟨S(at)x,y⟩`. The estimates rely on a derivative in the open interval and continuity up to the endpoints, not on a two-sided derivative at time zero.

## Using the API

```lean
import SemigroupCalculus

#check SemigroupCalculus.Energy.energy_identity
#check SemigroupCalculus.Energy.bridge_identity
#check SemigroupCalculus.Energy.compare_integrated
```

The third theorem accepts an **input** bound on the bridge derivative by a constant and the two orbit energies. It returns an explicit bound in terms of time, initial norms, and the input constants. It does not manufacture a perturbation estimate for any pair of generators: the application must supply the pointwise bridge estimate. The definitions use positive time scale, real nonnegative horizon, and real inner products. No stochastic path or physical model is required.

## Reproduce

Use Lean 4.37.1. In a clean checkout, fetch the dependencies recorded in the lockfile, then run:

```sh
lake exe cache get
lake build SemigroupCalculus:elabArts
lake env lean Audit.lean
```

## Provenance

Maintainer: Bo Zhou. The orbit calculus and comparison implementation were extracted from S10TimeCalculus1230. Astra AI agents contributed substantially to derivation, Lean implementation and packaging. This is a formalization of energy and interpolation arguments, not a claim of novelty for the underlying analytic techniques.

This repository contains only our extension and its build, audit and documentation files, under Apache-2.0. The dependency [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess/tree/2486404169c10c774164626503aba4ed7c1f0da5), by Scott Armstrong (Apache-2.0), supplies the contraction-semigroup type, its generator and the orbit derivative. It is referenced, **not vendored**. The only upstream modules on our import path are `MarkovProcess.Semigroup.Basic`, `StrongOperatorLimit`, and `Generator`. We use [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) under Apache-2.0. The lockfile pins its transitive dependencies without redistributing them.

The selected MarkovProcess revision declares mathlib v4.35.0 upstream. This extension pins mathlib v4.37.1 at the root. Verification covers the three imported upstream modules at that combination, **not the entire upstream project**.
