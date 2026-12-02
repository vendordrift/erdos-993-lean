/-
Erdős problem #993: independence-set counts of trees are unimodal.

Deletion–contraction identity for independence counts:
`i_k(G) = i_k(G - v) + i_{k-1}(G - N[v])`.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Erdos993.GraphPoly

open Finset

namespace Erdos993

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of independent sets of size `k` contained in a vertex set `s`. -/
def indCountIn (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (k : ℕ) : ℕ :=
  (s.powerset.filter fun t : Finset V => t.card = k ∧ G.IsIndepSet ↑t).card

theorem mem_indCountIn {G : SimpleGraph V} [DecidableRel G.Adj] {s t : Finset V} {k : ℕ} :
    t ∈ s.powerset.filter (fun t : Finset V => t.card = k ∧ G.IsIndepSet ↑t) ↔
      t ⊆ s ∧ t.card = k ∧ G.IsIndepSet ↑t := by
  rw [mem_filter, mem_powerset]

theorem indCount_eq_indCountIn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    indCount G k = indCountIn G univ k := by
  rw [indCount, indCountIn, powerset_univ]

/-- Independence is inherited by subsets. -/
theorem isIndepSet_of_subset {G : SimpleGraph V} {s u : Finset V}
    (h : G.IsIndepSet ↑s) (hu : u ⊆ s) : G.IsIndepSet ↑u :=
  fun a ha b hb hab => h (mem_coe.mpr (hu (mem_coe.mp ha))) (mem_coe.mpr (hu (mem_coe.mp hb))) hab

/-- The closed neighborhood of a vertex, as a finset. -/
def closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem mem_closedNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  rw [closedNeighborFinset, mem_insert, SimpleGraph.mem_neighborFinset]

theorem self_mem_closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNeighborFinset G v :=
  mem_insert_self v _

/-- An independent set containing `v` contains no neighbor of `v`. -/
theorem not_adj_of_mem_of_isIndepSet {G : SimpleGraph V} {t : Finset V} {v w : V}
    (h : G.IsIndepSet ↑t) (hv : v ∈ t) (hw : w ∈ t) (hvw : v ≠ w) : ¬ G.Adj v w :=
  h (mem_coe.mpr hv) (mem_coe.mpr hw) hvw

/-- Deletion–contraction: `indCountIn G univ (k+1)` splits into independent `(k+1)`-sets
    avoiding `v` and independent `k`-sets avoiding the closed neighborhood of `v`. -/
theorem indCountIn_succ_eq_add (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :
    indCountIn G univ (k + 1) =
      indCountIn G (univ.erase v) (k + 1) +
        indCountIn G (univ \ closedNeighborFinset G v) k := by
  have hmemF : ∀ {t : Finset V},
      t ∈ univ.filter (fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t) ↔
        t.card = k + 1 ∧ G.IsIndepSet ↑t := by
    intro t
    rw [mem_filter]
    exact and_iff_right (mem_univ t)
  rw [indCountIn, powerset_univ,
    ← card_filter_add_card_filter_not (s := univ.filter
      (fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t)) (fun t => v ∈ t)]
  have hA : ((univ.filter fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t).filter
        fun t => v ∉ t).card = indCountIn G (univ.erase v) (k + 1) := by
    rw [indCountIn]
    apply Finset.card_bij (fun t _ => t)
    · intro t ht
      rw [mem_filter, hmemF] at ht
      obtain ⟨⟨hc, hi⟩, hnv⟩ := ht
      rw [mem_indCountIn]
      exact ⟨subset_erase.mpr ⟨subset_univ t, hnv⟩, hc, hi⟩
    · intro a _ b _ h
      exact h
    · intro u hu
      rw [mem_indCountIn] at hu
      obtain ⟨hsub, hc, hi⟩ := hu
      have hnv : v ∉ u := (subset_erase.mp hsub).2
      exact ⟨u, by rw [mem_filter, hmemF]; exact ⟨⟨hc, hi⟩, hnv⟩, rfl⟩
  have hB : ((univ.filter fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t).filter
        fun t => v ∈ t).card =
      indCountIn G (univ \ closedNeighborFinset G v) k := by
    rw [indCountIn]
    apply Finset.card_bij (fun t _ => t.erase v)
    · intro t ht
      rw [mem_filter, hmemF] at ht
      obtain ⟨⟨hc, hi⟩, hvt⟩ := ht
      rw [mem_indCountIn]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [mem_erase] at hw
        obtain ⟨hwv, hwt⟩ := hw
        rw [mem_sdiff]
        refine ⟨mem_univ w, ?_⟩
        rw [mem_closedNeighborFinset]
        push Not
        exact ⟨hwv, not_adj_of_mem_of_isIndepSet hi hvt hwt (Ne.symm hwv)⟩
      · rw [card_erase_of_mem hvt, hc]
        omega
      · exact isIndepSet_of_subset hi (erase_subset v t)
    · intro a ha b hb h
      rw [mem_filter] at ha hb
      rw [← insert_erase ha.2, ← insert_erase hb.2, h]
    · intro u hu
      rw [mem_indCountIn] at hu
      obtain ⟨hsub, hc, hi⟩ := hu
      have hnv : v ∉ u := by
        intro hvu
        have := hsub hvu
        rw [mem_sdiff] at this
        exact this.2 (self_mem_closedNeighborFinset G v)
      refine ⟨insert v u, ?_, ?_⟩
      · rw [mem_filter, hmemF]
        refine ⟨⟨?_, ?_⟩, mem_insert_self v u⟩
        · rw [card_insert_of_notMem hnv, hc]
        · intro a ha b hb hab
          rw [mem_coe, mem_insert] at ha hb
          rcases ha with ha' | ha
          · rcases hb with hb' | hb
            · exact absurd (ha'.trans hb'.symm) hab
            · rw [ha']
              have hbC : b ∉ closedNeighborFinset G v := by
                have := hsub hb
                rw [mem_sdiff] at this
                exact this.2
              rw [mem_closedNeighborFinset] at hbC
              push Not at hbC
              exact hbC.2
          · rcases hb with hb' | hb
            · rw [hb']
              have haC : a ∉ closedNeighborFinset G v := by
                have := hsub ha
                rw [mem_sdiff] at this
                exact this.2
              rw [mem_closedNeighborFinset] at haC
              push Not at haC
              exact fun hadj => haC.2 hadj.symm
            · exact hi (mem_coe.mpr ha) (mem_coe.mpr hb) hab
      · rw [erase_insert hnv]
  rw [hA, hB, add_comm]

/-- Deletion–contraction for the graph-wide independence count:
    `i_{k+1}(G) = i_{k+1}(G - v) + i_k(G - N[v])`. -/
theorem indCount_succ_eq_add (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :
    indCount G (k + 1) =
      indCountIn G (univ.erase v) (k + 1) +
        indCountIn G (univ \ closedNeighborFinset G v) k := by
  rw [indCount_eq_indCountIn_univ]
  exact indCountIn_succ_eq_add G v k

end Erdos993
