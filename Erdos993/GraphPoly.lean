import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Independence counts of a finite simple graph

`indCount G k` = number of independent sets of size `k` in `G`.
Main result: the disjoint-union (forest product) rule:
`indCount (G ⊕g H) k = ∑ i ∈ range (k+1), indCount G i * indCount H (k - i)`,
i.e. the independence sequence of a disjoint union is the convolution of the
independence sequences.
-/

open Finset

namespace Erdos993

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Number of independent sets of size `k` in a finite simple graph. -/
def indCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (univ.filter fun s : Finset V => s.card = k ∧ G.IsIndepSet s).card

/-- Adjacency in a disjoint union is decidable. -/
instance sumDecidableRel (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl _, .inl _ => decidable_of_iff' _ SimpleGraph.sum_adj_inl
  | .inl _, .inr _ => decidable_of_iff' False (by simp)
  | .inr _, .inl _ => decidable_of_iff' False (by simp)
  | .inr _, .inr _ => decidable_of_iff' _ SimpleGraph.sum_adj_inr

theorem indCount_zero (G : SimpleGraph V) [DecidableRel G.Adj] : indCount G 0 = 1 := by
  have h : (univ.filter fun s : Finset V => s.card = 0 ∧ G.IsIndepSet s) = {∅} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h0, -⟩
      exact card_eq_zero.mp h0
    · intro h
      subst h
      refine ⟨card_empty, ?_⟩
      intro x hx
      simp at hx
  rw [indCount, h, card_singleton]

theorem indCount_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    indCount G 1 = Fintype.card V := by
  have h1 : (univ.filter fun s : Finset V => s.card = 1 ∧ G.IsIndepSet s)
      = univ.filter (fun s : Finset V => s.card = 1) := by
    apply filter_congr
    intro s _
    simp only [and_iff_left_iff_imp]
    intro h
    obtain ⟨v, rfl⟩ := card_eq_one.mp h
    intro x hx y hy hne
    simp only [Finset.mem_coe, mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  have e : (univ.filter fun s : Finset V => s.card = 1) = univ.powersetCard 1 := by
    ext s
    simp [mem_powersetCard]
  rw [indCount, h1, e, card_powersetCard, card_univ, Nat.choose_one_right]

theorem indCount_eq_zero_of_card_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V < k) : indCount G k = 0 := by
  rw [indCount, card_eq_zero, filter_eq_empty_iff]
  intro s _ ⟨hsk, _⟩
  have hle := card_le_card (subset_univ s)
  rw [card_univ] at hle
  omega

/-- Vertices of a finset over a sum type coming from the left factor. -/
noncomputable def leftPart (s : Finset (V ⊕ W)) : Finset V :=
  s.preimage Sum.inl Sum.inl_injective.injOn

/-- Vertices of a finset over a sum type coming from the right factor. -/
noncomputable def rightPart (s : Finset (V ⊕ W)) : Finset W :=
  s.preimage Sum.inr Sum.inr_injective.injOn

theorem mem_leftPart {s : Finset (V ⊕ W)} {v : V} : v ∈ leftPart s ↔ Sum.inl v ∈ s := by
  rw [leftPart, mem_preimage]

theorem mem_rightPart {s : Finset (V ⊕ W)} {w : W} : w ∈ rightPart s ↔ Sum.inr w ∈ s := by
  rw [rightPart, mem_preimage]

/-- Every finset over a sum type splits into its two parts. -/
theorem map_inl_union_map_inr_eq_self (s : Finset (V ⊕ W)) :
    (leftPart s).map ⟨Sum.inl, Sum.inl_injective⟩
      ∪ (rightPart s).map ⟨Sum.inr, Sum.inr_injective⟩ = s := by
  ext x
  cases x <;> simp [mem_leftPart, mem_rightPart]

theorem card_leftPart_add_card_rightPart (s : Finset (V ⊕ W)) :
    (leftPart s).card + (rightPart s).card = s.card := by
  conv_rhs => rw [← map_inl_union_map_inr_eq_self s]
  rw [card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx1 hx2
  rw [mem_map] at hx1 hx2
  obtain ⟨a, -, rfl⟩ := hx1
  obtain ⟨b, -, h⟩ := hx2
  cases h

theorem card_leftPart_le (s : Finset (V ⊕ W)) : (leftPart s).card ≤ s.card :=
  (Nat.le_add_right _ _).trans_eq (card_leftPart_add_card_rightPart s)

/-- A set in a disjoint union is independent iff both parts are independent. -/
theorem isIndepSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset (V ⊕ W)) :
    (G ⊕g H).IsIndepSet s ↔ G.IsIndepSet (leftPart s) ∧ H.IsIndepSet (rightPart s) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv v' hv' hne hadj
      rw [Finset.mem_coe, mem_leftPart] at hv hv'
      exact h (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hv') (mt Sum.inl.inj hne)
        (by rwa [SimpleGraph.sum_adj_inl])
    · intro w hw w' hw' hne hadj
      rw [Finset.mem_coe, mem_rightPart] at hw hw'
      exact h (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hw') (mt Sum.inr.inj hne)
        (by rwa [SimpleGraph.sum_adj_inr])
  · rintro ⟨hl, hr⟩ x hx y hy hne hadj
    rw [mem_coe] at hx hy
    cases x with
    | inl v =>
      cases y with
      | inl v' =>
        rw [SimpleGraph.sum_adj_inl] at hadj
        exact hl (Finset.mem_coe.mpr (mem_leftPart.mpr hx)) (Finset.mem_coe.mpr (mem_leftPart.mpr hy))
          (fun e => hne (by rw [e])) hadj
      | inr w' => exact absurd hadj (by simp)
    | inr w =>
      cases y with
      | inl v' => exact absurd hadj (by simp)
      | inr w' =>
        rw [SimpleGraph.sum_adj_inr] at hadj
        exact hr (Finset.mem_coe.mpr (mem_rightPart.mpr hx)) (Finset.mem_coe.mpr (mem_rightPart.mpr hy))
          (fun e => hne (by rw [e])) hadj

theorem leftPart_map_union (s1 : Finset V) (s2 : Finset W) :
    leftPart (s1.map ⟨Sum.inl, Sum.inl_injective⟩
      ∪ s2.map ⟨Sum.inr, Sum.inr_injective⟩) = s1 := by
  ext v
  simp [mem_leftPart]

theorem rightPart_map_union (s1 : Finset V) (s2 : Finset W) :
    rightPart (s1.map ⟨Sum.inl, Sum.inl_injective⟩
      ∪ s2.map ⟨Sum.inr, Sum.inr_injective⟩) = s2 := by
  ext w
  simp [mem_rightPart]

theorem isIndepSet_map_inl_union_map_inr (G : SimpleGraph V) (H : SimpleGraph W)
    {s1 : Finset V} {s2 : Finset W} (h1 : G.IsIndepSet s1) (h2 : H.IsIndepSet s2) :
    (G ⊕g H).IsIndepSet
      ↑(s1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [isIndepSet_sum_iff, leftPart_map_union, rightPart_map_union]
  exact ⟨h1, h2⟩

theorem card_map_inl_union_map_inr (s1 : Finset V) (s2 : Finset W) :
    (s1.map ⟨Sum.inl, Sum.inl_injective⟩
      ∪ s2.map ⟨Sum.inr, Sum.inr_injective⟩).card = s1.card + s2.card := by
  rw [card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx1 hx2
  rw [mem_map] at hx1 hx2
  obtain ⟨a, -, rfl⟩ := hx1
  obtain ⟨b, -, h⟩ := hx2
  cases h

/-- **Product rule / forest rule**: the independence sequence of a disjoint
union is the convolution of the independence sequences. -/
theorem indCount_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    indCount (G ⊕g H) k = ∑ i ∈ range (k + 1), indCount G i * indCount H (k - i) := by
  unfold indCount
  rw [card_eq_sum_card_fiberwise (t := range (k + 1))
    (f := fun s : Finset (V ⊕ W) => (leftPart s).card) ?_]
  swap
  · intro s hs
    simp only [mem_coe, mem_range]
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hs
    exact Nat.lt_succ_of_le (le_trans (card_leftPart_le s) (le_of_eq hs.1))
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [← card_product]
  apply card_bij (fun s _ => (leftPart s, rightPart s))
  · intro s hs
    rw [mem_filter] at hs
    obtain ⟨hs1, hsi⟩ := hs
    rw [mem_filter] at hs1
    obtain ⟨-, hsk, hsi2⟩ := hs1
    simp only [mem_product, mem_filter, mem_univ, true_and]
    refine ⟨⟨hsi, ?_⟩, ?_, ?_⟩
    · exact ((isIndepSet_sum_iff G H s).mp hsi2).1
    · have e := card_leftPart_add_card_rightPart s
      rw [hsk, hsi] at e
      omega
    · exact ((isIndepSet_sum_iff G H s).mp hsi2).2
  · intro s hs t ht hst
    obtain ⟨h1, h2⟩ := Eq.mp (Prod.mk.injEq _ _ _ _) hst
    rw [← map_inl_union_map_inr_eq_self s, ← map_inl_union_map_inr_eq_self t, h1, h2]
  · rintro ⟨s1, s2⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨hs1c, hs1i⟩, hs2c, hs2i⟩ := hp
    refine ⟨s1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s2.map ⟨Sum.inr, Sum.inr_injective⟩,
      ?_, ?_⟩
    · rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [card_map_inl_union_map_inr, hs1c, hs2c]
        have hik : i ≤ k := Nat.le_of_lt_succ hi
        omega
      · exact isIndepSet_map_inl_union_map_inr G H hs1i hs2i
      · rw [leftPart_map_union]
        exact hs1c
    · rw [leftPart_map_union, rightPart_map_union]

end Erdos993
