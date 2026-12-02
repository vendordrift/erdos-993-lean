/-
Erdős problem #993: independence-set counts of trees are unimodal.

The path graph: `indCount (pathGraph n) k = Nat.choose (n + 1 - k) k = pathSeq n k`,
by deletion–contraction at vertex 0, relabeling bijections, and Pascal's rule.
-/
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Choose.Basic
import Erdos993.DelContract
import Erdos993.Path

open Finset

namespace Erdos993

instance pathGraphDecidableRel (n : ℕ) : DecidableRel (SimpleGraph.pathGraph n).Adj :=
  fun u v => decidable_of_iff' _ SimpleGraph.pathGraph_adj

theorem pathGraph_adj_succ {n : ℕ} {x y : Fin n} :
    (SimpleGraph.pathGraph (n + 1)).Adj (Fin.succ x) (Fin.succ y) ↔
      (SimpleGraph.pathGraph n).Adj x y := by
  rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  change (x.val + 1 + 1 = y.val + 1 ∨ y.val + 1 + 1 = x.val + 1) ↔
    (x.val + 1 = y.val ∨ y.val + 1 = x.val)
  omega

theorem pathGraph_adj_addNat {n : ℕ} {x y : Fin n} :
    (SimpleGraph.pathGraph (n + 2)).Adj ((Fin.addNatEmb 2) x) ((Fin.addNatEmb 2) y) ↔
      (SimpleGraph.pathGraph n).Adj x y := by
  rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.addNatEmb_apply,
    Fin.addNatEmb_apply, Fin.val_addNat, Fin.val_addNat]
  omega

/-- Relabeling: independent `k`-sets of `pathGraph n` correspond to independent
    `k`-sets of `pathGraph (n+1)` avoiding vertex `0`. -/
theorem indCount_pathGraph_eq_indCountIn_erase (n k : ℕ) :
    indCount (SimpleGraph.pathGraph n) k =
      indCountIn (SimpleGraph.pathGraph (n + 1)) (univ.erase 0) k := by
  rw [indCountIn, indCount]
  refine Finset.card_bij (fun t _ => t.map (Fin.succEmb n)) ?_
    (fun a _ b _ h => Finset.map_injective _ h) ?_
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨-, hc, hi⟩ := ht
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [mem_map] at hw
      obtain ⟨x, -, rfl⟩ := hw
      rw [mem_erase]
      exact ⟨Fin.succ_ne_zero x, mem_univ _⟩
    · rw [card_map, hc]
    · intro a ha b hb hab
      rw [mem_coe, mem_map] at ha hb
      obtain ⟨x, hxt, rfl⟩ := ha
      obtain ⟨y, hyt, rfl⟩ := hb
      have hne : x ≠ y := fun h => hab (by subst h; rfl)
      exact fun hh =>
        hi (mem_coe.mpr hxt) (mem_coe.mpr hyt) hne (pathGraph_adj_succ.mp hh)
  · intro u hu
    rw [mem_filter, mem_powerset] at hu
    obtain ⟨hsub, hc, hi⟩ := hu
    refine ⟨u.preimage (Fin.succEmb n) (Fin.succEmb n).injective.injOn, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [card_preimage, ← hc]
        congr 1
        rw [Finset.filter_eq_self]
        intro w hw
        have hw0 : w ≠ (0 : Fin (n + 1)) := fun h => (subset_erase.mp hsub).2 (h ▸ hw)
        have hv : w.val ≠ 0 := fun h0 => hw0 (Fin.ext (by rw [h0]; rfl))
        have hlt : w.val - 1 < n := by omega
        have hsucc : Fin.succ ⟨w.val - 1, hlt⟩ = w := by
          apply Fin.ext
          show w.val - 1 + 1 = w.val
          omega
        exact ⟨⟨w.val - 1, hlt⟩, hsucc⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_preimage] at ha hb
        exact fun hh =>
          hi (mem_coe.mpr ha) (mem_coe.mpr hb)
            (fun h => hab ((Fin.succEmb n).injective h))
            (pathGraph_adj_succ.mpr hh)
    · ext w
      rw [mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage] at hx
        exact hx
      · intro hw
        have hw0 : w ≠ (0 : Fin (n + 1)) := fun h => (subset_erase.mp hsub).2 (h ▸ hw)
        have hv : w.val ≠ 0 := fun h0 => hw0 (Fin.ext (by rw [h0]; rfl))
        have hlt : w.val - 1 < n := by omega
        have hsucc : Fin.succ ⟨w.val - 1, hlt⟩ = w := by
          apply Fin.ext
          show w.val - 1 + 1 = w.val
          omega
        refine ⟨⟨w.val - 1, hlt⟩, ?_, hsucc⟩
        · rw [mem_preimage]
          have hsw : (Fin.succEmb n) ⟨w.val - 1, hlt⟩ = w := hsucc
          rw [hsw]
          exact hw

/-- Relabeling: independent `k`-sets of `pathGraph n` correspond to independent
    `k`-sets of `pathGraph (n+2)` avoiding vertices `0` and `1`. -/
theorem indCount_pathGraph_eq_indCountIn_sdiff (n k : ℕ) :
    indCount (SimpleGraph.pathGraph n) k =
      indCountIn (SimpleGraph.pathGraph (n + 2)) (univ \ {0, 1}) k := by
  rw [indCountIn, indCount]
  refine Finset.card_bij (fun t _ => t.map (Fin.addNatEmb 2)) ?_
    (fun a _ b _ h => Finset.map_injective _ h) ?_
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨-, hc, hi⟩ := ht
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [mem_map] at hw
      obtain ⟨x, -, rfl⟩ := hw
      rw [mem_sdiff, mem_insert, mem_singleton]
      refine ⟨mem_univ _, ?_⟩
      push Not
      constructor
      · intro h0
        have := congrArg Fin.val h0
        rw [Fin.addNatEmb_apply, Fin.val_addNat] at this
        simp at this
      · intro h1
        have := congrArg Fin.val h1
        rw [Fin.addNatEmb_apply, Fin.val_addNat] at this
        simp at this
    · rw [card_map, hc]
    · intro a ha b hb hab
      rw [mem_coe, mem_map] at ha hb
      obtain ⟨x, hxt, rfl⟩ := ha
      obtain ⟨y, hyt, rfl⟩ := hb
      have hne : x ≠ y := fun h => hab (by subst h; rfl)
      exact fun hh =>
        hi (mem_coe.mpr hxt) (mem_coe.mpr hyt) hne (pathGraph_adj_addNat.mp hh)
  · intro u hu
    rw [mem_filter, mem_powerset] at hu
    obtain ⟨hsub, hc, hi⟩ := hu
    have hw2 : ∀ w ∈ u, 2 ≤ w.val := by
      intro w hw
      have hw' := hsub hw
      rw [mem_sdiff, mem_insert, mem_singleton] at hw'
      obtain ⟨-, hnot⟩ := hw'
      push Not at hnot
      obtain ⟨h0, h1⟩ := hnot
      have hv0 : w.val ≠ 0 := fun h => h0 (Fin.ext (by rw [h]; rfl))
      have hv1 : w.val ≠ 1 := fun h => h1 (Fin.ext (by rw [h]; rfl))
      omega
    refine ⟨u.preimage (Fin.addNatEmb 2) (Fin.addNatEmb 2).injective.injOn, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [card_preimage, ← hc]
        congr 1
        rw [Finset.filter_eq_self]
        intro w hw
        have hwv := hw2 w hw
        have hlt : w.val - 2 < n := by omega
        have heq : (Fin.addNatEmb 2) ⟨w.val - 2, hlt⟩ = w := by
          apply Fin.ext
          rw [Fin.addNatEmb_apply, Fin.val_addNat]
          show w.val - 2 + 2 = w.val
          omega
        exact ⟨⟨w.val - 2, hlt⟩, heq⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_preimage] at ha hb
        exact fun hh =>
          hi (mem_coe.mpr ha) (mem_coe.mpr hb)
            (fun h => hab ((Fin.addNatEmb 2).injective h))
            (pathGraph_adj_addNat.mpr hh)
    · ext w
      rw [mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage] at hx
        exact hx
      · intro hw
        have hwv := hw2 w hw
        have hlt : w.val - 2 < n := by omega
        have heq : (Fin.addNatEmb 2) ⟨w.val - 2, hlt⟩ = w := by
          apply Fin.ext
          rw [Fin.addNatEmb_apply, Fin.val_addNat]
          show w.val - 2 + 2 = w.val
          omega
        refine ⟨⟨w.val - 2, hlt⟩, ?_, heq⟩
        · rw [mem_preimage, heq]
          exact hw

/-- The closed neighborhood of vertex `0` in `pathGraph (n+2)` is `{0, 1}`. -/
theorem closedNeighborFinset_pathGraph_zero (n : ℕ) :
    closedNeighborFinset (SimpleGraph.pathGraph (n + 2)) 0 = {0, 1} := by
  ext w
  rw [mem_closedNeighborFinset, SimpleGraph.pathGraph_adj, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rcases h with h | h
      · exact Or.inr (Fin.ext (by rw [← h]; rfl))
      · simp at h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rw [h]
      exact Or.inr (Or.inl rfl)

/-- THEOREM: independence counts of the path graph. -/
theorem indCount_pathGraph (n k : ℕ) :
    indCount (SimpleGraph.pathGraph n) k = Nat.choose (n + 1 - k) k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rcases k with _ | k
    · rw [indCount_zero]
      exact (Nat.choose_zero_right _).symm
    · rw [indCount_eq_zero_of_card_lt _ (by rw [Fintype.card_fin]; omega)]
      have e : 0 + 1 - (k + 1) = 0 := by omega
      rw [e]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | one =>
    rcases k with _ | k
    · rw [indCount_zero]
      exact (Nat.choose_zero_right _).symm
    · rcases k with _ | k
      · rw [indCount_one, Fintype.card_fin]
        have e : 1 + 1 - 1 = 1 := by omega
        rw [e]
        exact (Nat.choose_one_right 1).symm
      · rw [indCount_eq_zero_of_card_lt _ (by rw [Fintype.card_fin]; omega)]
        have e : 1 + 1 - (k + 1 + 1) = 0 := by omega
        rw [e]
        exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | more n ih0 ih1 =>
    rcases k with _ | k
    · rw [indCount_zero]
      exact (Nat.choose_zero_right _).symm
    · rw [indCount_succ_eq_add (SimpleGraph.pathGraph (n + 2)) (0 : Fin (n + 2)) k,
        closedNeighborFinset_pathGraph_zero,
        ← indCount_pathGraph_eq_indCountIn_erase, ← indCount_pathGraph_eq_indCountIn_sdiff,
        ih1, ih0]
      have e1 : n + 1 + 1 - (k + 1) = n + 1 - k := Nat.succ_sub_succ_eq_sub _ _
      rw [e1]
      by_cases hk : k ≤ n + 1
      · have e2 : n + 2 + 1 - (k + 1) = n + 1 - k + 1 := by omega
        rw [e2, Nat.choose_succ_succ]
        exact Nat.add_comm _ _
      · push Not at hk
        have h1 : n + 1 - k = 0 := by omega
        have h2 : n + 2 + 1 - (k + 1) = 0 := by omega
        rw [h1, h2, Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : 0 < k)]

/-- The path graph's independence counts are `pathSeq`. -/
theorem indCount_pathGraph_eq_pathSeq (n k : ℕ) :
    indCount (SimpleGraph.pathGraph n) k = pathSeq n k := by
  rw [indCount_pathGraph]
  rfl

/-- The independence-set counts of path graphs are unimodal (Erdős #993 for paths). -/
theorem pathGraph_unimodal (n : ℕ) : Unimodal (indCount (SimpleGraph.pathGraph n)) := by
  obtain ⟨m, h1, h2⟩ := pathSeq_unimodal n
  refine ⟨m, fun i j hij hjm => ?_, fun i j hmi hij => ?_⟩
  · simp only [indCount_pathGraph_eq_pathSeq]
    exact h1 i j hij hjm
  · simp only [indCount_pathGraph_eq_pathSeq]
    exact h2 i j hmi hij

end Erdos993
