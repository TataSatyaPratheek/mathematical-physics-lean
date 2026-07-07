# Mathematical Physics in Lean 4

**From Groups to Gravitational Waves — a from-scratch formalization of the mathematical
structures of physics in dependent type theory.**

![Lean](https://img.shields.io/badge/Lean-4.26.0-blue)
![Mathlib](https://img.shields.io/badge/dependencies-none%20(no%20Mathlib)-6f42c1)
![Files](https://img.shields.io/badge/modules-63-informational)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![CI](https://github.com/TataSatyaPratheek/mathematical-physics-lean/actions/workflows/lean_action_ci.yml/badge.svg)

A single machine-checked development that builds the core language of mathematical physics —
group, ring, module, Lie and Clifford algebra; topology, smooth manifolds, differential forms,
fibre bundles, de Rham and Chern–Weil theory; and then **general relativity** — entirely in **pure
Lean 4, with no Mathlib dependency**. Everything is **dimension-parametric**: Minkowski space,
Lorentz groups, curvature, and the Einstein equations are stated for general `n` and specialized to
4.

A **30-chapter companion book** ([`book/main.pdf`](./book/main.pdf)) is generated alongside the
formalization: *Mathematical Physics in Lean 4 — From Groups to Gravitational Waves*.

## Honesty note (please read)

This is a **formalization**, and it is explicit about its trust surface:

- **0 `sorry`** — nothing is left as an unfinished proof.
- **~366 `axiom`s** — foundational results (standard analysis/topology facts that Mathlib would
  otherwise supply, plus the physical field equations themselves) are stated as named axioms, and
  **everything else is derived from them with complete proofs**. Because the library deliberately
  takes **no Mathlib dependency**, the analytic scaffolding is axiomatized rather than re-proved.

So the claim is not "general relativity proved from the axioms of type theory." The claim is:
*a coherent, dimension-parametric, machine-checked framework in which the theorems of the subject
are stated precisely and their derivations are gap-free above a clearly labelled axiom base.* Each
module documents the axioms it introduces.

## The headline result: dimension and gravitational waves

The Einstein tensor behaves differently in different dimensions, and the library makes this precise
(`MathPhysics/Relativity/EinsteinN.lean`):

| Dimension | Statement | Consequence |
|:--|:--|:--|
| `n = 2` | Einstein tensor vanishes identically (`einstein_vanishes_2d_n`) | no gravitational dynamics |
| `n = 3` | vacuum ⇒ flat (`vacuum_3d_implies_flat`) | **no gravitational waves** (Weyl tensor vanishes) |
| `n ≥ 4` | vacuum admits non-flat solutions (`vacuum_nontrivial_4d`) | **gravitational waves exist** |

So **four spacetime dimensions is the minimum in which gravitational waves can propagate** — the
radiative degrees of freedom are carried by the Weyl tensor, which is identically zero below
`n = 4`. The Einstein equations `G + Λg = κT` are formalized for general `n` (`EinsteinEquationsN`),
with energy–momentum conservation obtained from the contracted Bianchi identity and the
vacuum-plus-Λ case reduced to `G = −Λg` (a fully proven theorem).

## What's inside

| Area | Modules (selected) |
|:--|:--|
| **Algebra** | groups, rings, modules, ordered fields, Lie algebras & groups, quadratic forms, Clifford & super-algebras, representations |
| **Topology & manifolds** | topological spaces, charts, tangent spaces, geometric structures |
| **Differential geometry** | differential forms, de Rham, fibre & principal bundles, Chern–Weil |
| **Algebraic topology / TDA** | homology, cohomology, simplicial complexes |
| **Relativity** | Minkowski (4 and `n`), Lorentz & Poincaré groups, pseudo-Riemannian geometry, Levi-Civita connection, curvature, geodesics, Einstein equations (4 and `n`), Schwarzschild, cosmology, causal structure, singularity theorems, ADM, black-hole thermodynamics, Cartan formulation, spinor bundles |
| **Foundations** | type theory, homotopy type theory (HoTT), category theory |

63 modules, ~1,370 declarations, ~21,400 lines of Lean.

## Build

```bash
lake build          # builds the whole MathPhysics library (no external dependencies)
lake exe mathphysics
```

Requires the Lean toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.26.0`). Because there is
no Mathlib dependency, a clean build is fast.

## Continuous integration

Every push and pull request runs [`leanprover/lean-action`](https://github.com/leanprover/lean-action)
on GitHub's `ubuntu-latest`, doing a full `lake build` — see
[`.github/workflows/lean_action_ci.yml`](./.github/workflows/lean_action_ci.yml). Green CI means the
entire library type-checks (0 `sorry`) against its axiom base.

## The book

`book/` contains the LaTeX source and the built PDF of the 30-chapter monograph that mirrors the
formalization, from Chapter 1 (groups) to Chapter 30 (advanced topics), with Chapter 18 (Einstein
equations) and **Chapter 19 (dimension)** covering the gravitational-wave threshold above.

## Author

**Satya Pratheek Tata** — [github.com/TataSatyaPratheek](https://github.com/TataSatyaPratheek)
· [LinkedIn](https://linkedin.com/in/satyapratheek-tata)

Personal research project.

## License

MIT © 2026 Satya Pratheek Tata.
