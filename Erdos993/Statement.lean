import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Common
import Erdos993.GraphPoly
import Erdos993.Star

/-!
# The Erdős #993 statement

Adapted from the Palomar project's `Statement.lean` (AI-generated, unrefereed), rechecked by
the Lean kernel on our toolchain (v4.36.0).  We use our own `indCount` (GraphPoly.lean) instead
of Mathlib's `indepSetFinset` (not present in this Mathlib version).

`FiniteForest`, `UnimodalUpTo`, `independenceCount`, `independenceNumber`,
`independenceSequenceUnimodal` and `Erdos993Statement` state the problem: forests are simple
graphs on `Fin n` satisfying `SimpleGraph.IsAcyclic`, and unimodality is weak unimodality up to
the independence number.

Erdős Problem #993 asks whether `Erdos993Statement` holds.
-/

namespace Erdos993

/-- A finite forest encoded as a simple graph on the vertex type `Fin n`. -/
structure FiniteForest where
  n : Nat
  graph : SimpleGraph (Fin n)
  isForest : graph.IsAcyclic

/-- `UnimodalUpTo N a` says that the finite sequence `a 0, a 1, ..., a N` has a peak: it is
nondecreasing before the peak and nonincreasing after it. -/
def UnimodalUpTo (N : Nat) (a : Nat → Nat) : Prop :=
  ∃ peak : Nat,
    peak ≤ N ∧
      (∀ k : Nat, k < peak → a k ≤ a (k + 1)) ∧
      (∀ k : Nat, peak ≤ k → k < N → a (k + 1) ≤ a k)

/-- The number of independent sets of cardinality `k` in a finite forest (our `indCount`,
classical decidability). -/
noncomputable def independenceCount (F : FiniteForest) (k : Nat) : Nat := by
  classical
  exact indCount F.graph k

/-- The maximum size of an independent set in the finite forest. -/
noncomputable def independenceNumber (F : FiniteForest) : Nat :=
  F.graph.indepNum

/-- The independence sequence of `F` is unimodal through its independence number. -/
noncomputable def independenceSequenceUnimodal (F : FiniteForest) : Prop :=
  UnimodalUpTo (independenceNumber F) (independenceCount F)

/-- **Erdős Problem #993** (open): every finite forest has a unimodal independence sequence. -/
noncomputable def Erdos993Statement : Prop :=
  ∀ forest : FiniteForest, independenceSequenceUnimodal forest

/-- A unimodal sequence is unimodal up to any `N`. -/
theorem unimodalUpTo_of_unimodal {N : ℕ} {a : ℕ → ℕ} (h : Unimodal a) : UnimodalUpTo N a := by
  obtain ⟨m, hup, hdown⟩ := h
  by_cases hmN : m ≤ N
  · refine ⟨m, hmN, ?_, ?_⟩
    · intro k hk
      exact hup k (k + 1) (by omega) (by omega)
    · intro k hk _
      exact hdown k (k + 1) hk (by omega)
  · refine ⟨N, le_rfl, ?_, ?_⟩
    · intro k hk
      exact hup k (k + 1) (by omega) (by omega)
    · intro k hk hk'
      omega

end Erdos993
