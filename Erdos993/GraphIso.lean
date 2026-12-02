/-
Erdős problem #993: independence-set counts of trees are unimodal.

Isomorphism invariance of independence counts, and the counts of the
edgeless and complete graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Erdos993.GraphPoly

open Finset

namespace Erdos993

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Independence counts are invariant under graph isomorphism. -/
theorem indCount_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    indCount G k = indCount H k := by
  rw [indCount, indCount]
  apply Finset.card_bij (fun t _ => t.map e.toEquiv.toEmbedding)
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨-, hc, hi⟩ := ht
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [card_map, hc]
    · intro a ha b hb hab
      rw [mem_coe, mem_map] at ha hb
      obtain ⟨x, hxt, rfl⟩ := ha
      obtain ⟨y, hyt, rfl⟩ := hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      exact fun hh =>
        hi (mem_coe.mpr hxt) (mem_coe.mpr hyt) hxy (e.map_rel_iff'.mp hh)
  · intro a _ b _ h
    exact Finset.map_injective _ h
  · intro u hu
    rw [mem_filter] at hu
    obtain ⟨-, hc, hi⟩ := hu
    refine ⟨u.map e.toEquiv.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [card_map, hc]
      · intro a ha b hb hab
        rw [mem_coe, mem_map] at ha hb
        obtain ⟨x, hxu, rfl⟩ := ha
        obtain ⟨y, hyu, rfl⟩ := hb
        have hne : x ≠ y := fun h => hab (by subst h; rfl)
        exact fun hh =>
          hi (mem_coe.mpr hxu) (mem_coe.mpr hyu) hne
            (by
              have := e.map_rel_iff' (a := e.toEquiv.symm x) (b := e.toEquiv.symm y)
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
              exact this.mpr hh)
    · ext x
      simp only [mem_map]
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨z, hzu, hzy⟩ := hy
        rw [← hyx, ← hzy]
        show e.toEquiv (e.toEquiv.symm z) ∈ u
        rw [Equiv.apply_symm_apply]
        exact hzu
      · intro hx
        exact ⟨e.toEquiv.symm x, ⟨x, hx, rfl⟩, Equiv.apply_symm_apply _ _⟩
  all_goals infer_instance

/-- Every set is independent in the edgeless graph. -/
theorem isIndepSet_bot (s : Finset V) : (⊥ : SimpleGraph V).IsIndepSet ↑s :=
  fun _ _ _ _ _ hh => absurd hh (by rw [SimpleGraph.bot_adj]; exact id)

/-- The edgeless graph on `n` vertices has `indCount = Nat.choose n k`. -/
theorem indCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (k : ℕ) :
    indCount (⊥ : SimpleGraph V) k = Nat.choose (Fintype.card V) k := by
  rw [indCount]
  have : (univ.filter fun t : Finset V => t.card = k ∧ (⊥ : SimpleGraph V).IsIndepSet ↑t) =
      univ.filter fun t : Finset V => t.card = k := by
    apply Finset.filter_congr
    intro t _
    exact and_iff_left (isIndepSet_bot t)
  rw [this, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ]

/-- The complete graph has no independent sets of size `k + 2`. -/
theorem indCount_top_add_two [DecidableRel (⊤ : SimpleGraph V).Adj] (k : ℕ) :
    indCount (⊤ : SimpleGraph V) (k + 2) = 0 := by
  rw [indCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _
  push Not
  intro hc hi
  have h2 : 1 < t.card := by omega
  rw [Finset.one_lt_card] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  exact hi (mem_coe.mpr ha) (mem_coe.mpr hb) hab ((SimpleGraph.top_adj a b).mpr hab)

/-- The complete graph on `n` vertices has `indCount = 1` at `k = 0`. -/
theorem indCount_top_zero [DecidableRel (⊤ : SimpleGraph V).Adj] :
    indCount (⊤ : SimpleGraph V) 0 = 1 :=
  indCount_zero _

/-- The complete graph on `n` vertices has `indCount = n` at `k = 1`. -/
theorem indCount_top_one [DecidableRel (⊤ : SimpleGraph V).Adj] :
    indCount (⊤ : SimpleGraph V) 1 = Fintype.card V :=
  indCount_one _

end Erdos993
