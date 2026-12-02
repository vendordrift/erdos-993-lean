/-
Erdős problem #993: independence-set counts of trees are unimodal.

Deletion–contraction relative to a vertex set, and the count for
fully-independent vertex sets.
-/
import Erdos993.DelContract
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

open Finset

namespace Erdos993

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deletion–contraction inside an arbitrary vertex set `s` containing `v`. -/
theorem indCountIn_succ_eq_add_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} {v : V} (hv : v ∈ s) (k : ℕ) :
    indCountIn G s (k + 1) =
      indCountIn G (s.erase v) (k + 1) +
        indCountIn G (s \ closedNeighborFinset G v) k := by
  have hmemF : ∀ {t : Finset V},
      t ∈ s.powerset.filter (fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t) ↔
        t ⊆ s ∧ t.card = k + 1 ∧ G.IsIndepSet ↑t :=
    fun {t} => mem_indCountIn
  rw [indCountIn,
    ← card_filter_add_card_filter_not (s := s.powerset.filter
      (fun t : Finset V => t.card = k + 1 ∧ G.IsIndepSet ↑t)) (fun t => v ∈ t)]
  have hA : ((s.powerset.filter fun t : Finset V =>
        t.card = k + 1 ∧ G.IsIndepSet ↑t).filter
      fun t => v ∉ t).card = indCountIn G (s.erase v) (k + 1) := by
    rw [indCountIn]
    refine Finset.card_bij (fun t _ => t) (fun t ht => ?_)
      (fun a _ b _ h => h) ?_
    · rw [mem_filter, hmemF] at ht
      obtain ⟨⟨hsub, hc, hi⟩, hnv⟩ := ht
      rw [mem_indCountIn]
      exact ⟨subset_erase.mpr ⟨hsub, hnv⟩, hc, hi⟩
    · intro u hu
      rw [mem_indCountIn] at hu
      obtain ⟨hsub, hc, hi⟩ := hu
      have hnv : v ∉ u := (subset_erase.mp hsub).2
      exact ⟨u, by
        rw [mem_filter, hmemF]
        exact ⟨⟨(subset_erase.mp hsub).1, hc, hi⟩, hnv⟩, rfl⟩
  have hB : ((s.powerset.filter fun t : Finset V =>
        t.card = k + 1 ∧ G.IsIndepSet ↑t).filter
      fun t => v ∈ t).card =
      indCountIn G (s \ closedNeighborFinset G v) k := by
    rw [indCountIn]
    refine Finset.card_bij (fun t _ => t.erase v) (fun t ht => ?_)
      (fun a ha b hb h => by
        rw [mem_filter] at ha hb
        rw [← insert_erase ha.2, ← insert_erase hb.2, h]) ?_
    · rw [mem_filter, hmemF] at ht
      obtain ⟨⟨hsub, hc, hi⟩, hvt⟩ := ht
      rw [mem_indCountIn]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [mem_erase] at hw
        obtain ⟨hwv, hwt⟩ := hw
        rw [mem_sdiff]
        refine ⟨hsub hwt, ?_⟩
        rw [mem_closedNeighborFinset]
        push Not
        exact ⟨hwv, not_adj_of_mem_of_isIndepSet hi hvt hwt (Ne.symm hwv)⟩
      · rw [card_erase_of_mem hvt, hc]
        omega
      · exact isIndepSet_of_subset hi (erase_subset v t)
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
        have hvins : insert v u ⊆ s := by
          intro x hx
          rw [mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact (mem_sdiff.mp (hsub hx)).1
        refine ⟨⟨hvins, ?_, ?_⟩, mem_insert_self v u⟩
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

/-- If no two vertices of `s` are adjacent, every subset is independent,
    so `indCountIn G s k = Nat.choose s.card k`. -/
theorem indCountIn_eq_choose_of_no_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (k : ℕ) :
    indCountIn G s k = Nat.choose s.card k := by
  have hset : s.powerset.filter (fun t : Finset V => t.card = k ∧ G.IsIndepSet ↑t) =
      s.powerset.filter fun t : Finset V => t.card = k := by
    apply Finset.filter_congr
    intro t ht
    rw [mem_powerset] at ht
    exact and_iff_left (fun x hx y hy _ => h x (ht (mem_coe.mp hx)) y (ht (mem_coe.mp hy)))
  rw [indCountIn, hset, ← powersetCard_eq_filter, card_powersetCard]

end Erdos993
