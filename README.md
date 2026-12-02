# Erdős Problem #993 — Lean 4 + Mathlib formalization (work in progress)

**Status: partial results only. This is NOT a solution to the problem.**

[Erdős problem #993](https://www.erdosproblems.com/993) asks: is the sequence
`i_0, i_1, i_2, ...` of independent-set counts of every **tree** unimodal?
(Here `i_k` = number of independent sets of size `k`.) The problem is **open**.

This repository contains an ongoing, machine-checked Lean 4 (Mathlib) effort,
plus the exhaustive search code used to hunt for counterexamples.
Everything listed under "Verified" below compiles with **zero `sorry`** and
`#print axioms` = `[propext, Classical.choice, Quot.sound]`.

## What is verified (compiler-checked)

- **Paths**: `indCount (pathGraph n) k = Nat.choose (n+1-k) k`, and the sequence is
  unimodal (`Erdos993/PathGraph.lean`, `Erdos993/Path.lean`). Erdős #993 for paths, end-to-end.
- **Stars**: the star sequence is unimodal (`Erdos993/Star.lean`, `Erdos993/StarGraph.lean`),
  and log-concave (`Erdos993/StarLogConcave.lean`).
- **Double stars** `DS(a,b)`: full count formula
  `i_{k+1} = C(a+b, k+1) + C(a, k) + C(b, k)` via two deletion–contraction
  applications (`Erdos993/DoubleStar.lean`). Unimodality of this family not yet proved.
- **Framework for general graphs**:
  - `indCount` / `indCountIn`: number of independent `k`-sets of a simple graph
    (in a vertex set) (`Erdos993/GraphPoly.lean`).
  - Product rule over disjoint unions (`indCount_sum`).
  - Deletion–contraction recurrence `i_{k+1}(G) = i_{k+1}(G-v) + i_k(G-N[v])`,
    at `univ` and in arbitrary vertex sets (`Erdos993/DelContract.lean`,
    `Erdos993/DelContractGen.lean`).
  - Invariance under graph isomorphism; counts for empty and complete graphs
    (`Erdos993/GraphIso.lean`).
  - Log-concavity implies unimodality (`Erdos993/LogConcave.lean`).

## What is NOT done

- Unimodality for all trees (the actual conjecture) — no proof here.
- Double-star unimodality (count formula done; peak argument pending).
- Hoggar's theorem (log-concavity of products of log-concave polynomials).
- The independence polynomial of a general tree / caterpillar.

## Search (no counterexample found)

`search/` holds the scripts used for the computational check: exhaustive over all
unlabeled trees up to 19 vertices plus ~500,000 randomly generated larger trees.
Every tree checked had a unimodal independence sequence (in fact log-concave
where tested). This is evidence, not proof.

## Build

```
elan toolchain install leanprover/lean4:v4.36.0
lake build
```

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.
