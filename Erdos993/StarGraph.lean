/-
Erdős problem #993: independence-set counts of trees are unimodal.

The star graph: its independence counts are exactly `starSeq`, hence unimodal.
This grounds the abstract `Star.lean` sequence in actual graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Erdos993.GraphPoly
import Erdos993.Star

open Finset

namespace Erdos993

/-- The star graph on `a + 1` vertices: vertex `0` is adjacent to every other vertex. -/
def starGraph (a : ℕ) : SimpleGraph (Fin (a + 1)) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun i j h => match h with
    | Or.inl ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩
    | Or.inr ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩⟩
  loopless := ⟨fun i h => match h with
    | Or.inl ⟨h1, h2⟩ => h2 h1
    | Or.inr ⟨h1, h2⟩ => h2 h1⟩

instance starGraphDecidableRel (a : ℕ) : DecidableRel (starGraph a).Adj :=
  fun i j => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- A set of nonzero vertices is independent in the star graph. -/
theorem isIndepSet_starGraph_of_not_mem {a : ℕ} {t : Finset (Fin (a + 1))}
    (h0 : (0 : Fin (a + 1)) ∉ t) : (starGraph a).IsIndepSet ↑t := by
  intro x hx y hy _
  rw [mem_coe] at hx hy
  rintro (⟨hx0, -⟩ | ⟨hy0, -⟩)
  · exact h0 (hx0 ▸ hx)
  · exact h0 (hy0 ▸ hy)

/-- An independent set of the star graph containing the center is exactly `{0}`. -/
theorem eq_singleton_of_isIndepSet_starGraph {a : ℕ} {t : Finset (Fin (a + 1))}
    (hi : (starGraph a).IsIndepSet ↑t) (h0 : (0 : Fin (a + 1)) ∈ t) :
    t = {0} := by
  have hsub : t ⊆ {0} := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact mem_singleton_self 0
    · exact absurd (hi (mem_coe.mpr h0) (mem_coe.mpr hw) (Ne.symm hw0)
        (Or.inl ⟨rfl, hw0⟩)) (not_false)
  rcases subset_singleton_iff.mp hsub with h | h
  · rw [h] at h0; exact absurd h0 (notMem_empty 0)
  · exact h

/-- THEOREM: the independence counts of the star graph are `starSeq`. -/
theorem indCount_starGraph (a k : ℕ) :
    indCount (starGraph a) k = starSeq a k := by
  rw [indCount, ← card_filter_add_card_filter_not
    (s := univ.filter fun t : Finset (Fin (a + 1)) =>
      t.card = k ∧ (starGraph a).IsIndepSet ↑t) (fun t => (0 : Fin (a + 1)) ∈ t)]
  have hB : ((univ.filter fun t : Finset (Fin (a + 1)) =>
        t.card = k ∧ (starGraph a).IsIndepSet ↑t).filter
      fun t => (0 : Fin (a + 1)) ∈ t).card = if k = 1 then 1 else 0 := by
    have hset : (univ.filter fun t : Finset (Fin (a + 1)) =>
          t.card = k ∧ (starGraph a).IsIndepSet ↑t).filter
        (fun t => (0 : Fin (a + 1)) ∈ t) = if k = 1 then {({0} : Finset (Fin (a + 1)))} else ∅ := by
      ext t
      rw [mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨-, hc, hi⟩, h0⟩
        rw [eq_singleton_of_isIndepSet_starGraph hi h0] at hc ⊢
        rw [card_singleton] at hc
        rw [hc.symm]
        simp
      · intro ht
        split_ifs at ht with hk
        · rw [mem_singleton] at ht
          subst ht
          subst hk
          refine ⟨⟨mem_univ _, card_singleton 0, ?_⟩, mem_singleton_self 0⟩
          intro x hx y hy hxy
          rw [mem_coe, mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        · exact absurd ht (notMem_empty t)
    rw [hset]
    split_ifs <;> simp
  have hA : ((univ.filter fun t : Finset (Fin (a + 1)) =>
        t.card = k ∧ (starGraph a).IsIndepSet ↑t).filter
      fun t => (0 : Fin (a + 1)) ∉ t).card = Nat.choose a k := by
    have hset : (univ.filter fun t : Finset (Fin (a + 1)) =>
          t.card = k ∧ (starGraph a).IsIndepSet ↑t).filter
        (fun t => (0 : Fin (a + 1)) ∉ t) =
        (univ.erase 0).powerset.filter fun t : Finset (Fin (a + 1)) => t.card = k := by
      ext t
      rw [mem_filter, mem_filter, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨-, hc, -⟩, h0⟩
        exact ⟨subset_erase.mpr ⟨subset_univ t, h0⟩, hc⟩
      · rintro ⟨hsub, hc⟩
        have h0 : (0 : Fin (a + 1)) ∉ t := (subset_erase.mp hsub).2
        exact ⟨⟨mem_univ _, hc, isIndepSet_starGraph_of_not_mem h0⟩, h0⟩
    rw [hset, ← powersetCard_eq_filter, card_powersetCard,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [starSeq, hA, hB, add_comm]

end Erdos993
