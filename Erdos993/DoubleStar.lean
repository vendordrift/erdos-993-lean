/-
Erdős problem #993: independence-set counts of trees are unimodal.

Double stars (two star centers joined by an edge) — a caterpillar family.
Count formula: i_{k+1}(DS(a,b)) = C(a+b, k+1) + C(a, k) + C(b, k).
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Erdos993.DelContractGen
import Erdos993.Star

open Finset

namespace Erdos993

/-- The double star on `Fin (a+1) ⊕ Fin (b+1)`: the two centers (inl 0, inr 0) are
    adjacent, and each center is adjacent to its own leaves. -/
def doubleStar (a b : ℕ) : SimpleGraph (Fin (a + 1) ⊕ Fin (b + 1)) where
  Adj
    | .inl i, .inl j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
    | .inl i, .inr j => i = 0 ∧ j = 0
    | .inr i, .inl j => i = 0 ∧ j = 0
    | .inr i, .inr j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun
    | .inl i, .inl j, h => h.symm
    | .inl i, .inr j, h => ⟨h.2, h.1⟩
    | .inr i, .inl j, h => ⟨h.2, h.1⟩
    | .inr i, .inr j, h => h.symm⟩
  loopless := ⟨fun
    | .inl i, h => h.elim (fun c => c.2 c.1) (fun c => c.2 c.1)
    | .inr i, h => h.elim (fun c => c.2 c.1) (fun c => c.2 c.1)⟩

instance doubleStarDecidableRel (a b : ℕ) : DecidableRel (doubleStar a b).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- Adjacency from the left center to a left vertex. -/
theorem doubleStar_adj_A_left {a b : ℕ} {j : Fin (a + 1)} :
    (doubleStar a b).Adj (Sum.inl (0 : Fin (a + 1))) (Sum.inl j) ↔ j ≠ 0 := by
  change ((0 : Fin (a + 1)) = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ (0 : Fin (a + 1)) ≠ 0) ↔ j ≠ 0
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h2⟩)
    · exact h
    · exact absurd rfl h2
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- Adjacency from the left center to a right vertex. -/
theorem doubleStar_adj_A_right {a b : ℕ} {j : Fin (b + 1)} :
    (doubleStar a b).Adj (Sum.inl (0 : Fin (a + 1))) (Sum.inr j) ↔ j = 0 := by
  change ((0 : Fin (a + 1)) = 0 ∧ j = 0) ↔ j = 0
  exact and_iff_right rfl

/-- Adjacency from the right center to a left vertex. -/
theorem doubleStar_adj_B_left {a b : ℕ} {i : Fin (a + 1)} :
    (doubleStar a b).Adj (Sum.inr (0 : Fin (b + 1))) (Sum.inl i) ↔ i = 0 := by
  change ((0 : Fin (b + 1)) = 0 ∧ i = 0) ↔ i = 0
  exact and_iff_right rfl

/-- Adjacency from the right center to a right vertex. -/
theorem doubleStar_adj_B_right {a b : ℕ} {j : Fin (b + 1)} :
    (doubleStar a b).Adj (Sum.inr (0 : Fin (b + 1))) (Sum.inr j) ↔ j ≠ 0 := by
  change ((0 : Fin (b + 1)) = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ (0 : Fin (b + 1)) ≠ 0) ↔ j ≠ 0
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h2⟩)
    · exact h
    · exact absurd rfl h2
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- Left leaves are never adjacent to left vertices. -/
theorem doubleStar_not_adj_left_left {a b : ℕ} {i j : Fin (a + 1)} (hi : i ≠ 0)
    (hj : j ≠ 0) : ¬ (doubleStar a b).Adj (Sum.inl i) (Sum.inl j) := by
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hi h1
  · exact hj h1

theorem doubleStar_not_adj_left_right {a b : ℕ} {i : Fin (a + 1)} {j : Fin (b + 1)}
    (hi : i ≠ 0) : ¬ (doubleStar a b).Adj (Sum.inl i) (Sum.inr j) :=
  fun h => hi h.1

theorem doubleStar_not_adj_right_left {a b : ℕ} {i : Fin (b + 1)} {j : Fin (a + 1)}
    (hi : i ≠ 0) : ¬ (doubleStar a b).Adj (Sum.inr i) (Sum.inl j) :=
  fun h => hi h.1

theorem doubleStar_not_adj_right_right {a b : ℕ} {i j : Fin (b + 1)} (hi : i ≠ 0)
    (hj : j ≠ 0) : ¬ (doubleStar a b).Adj (Sum.inr i) (Sum.inr j) := by
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hi h1
  · exact hj h1

/-- The left-side embedding. -/
def inlEmb (a b : ℕ) : Fin (a + 1) ↪ Fin (a + 1) ⊕ Fin (b + 1) :=
  ⟨Sum.inl, fun _ _ => Sum.inl.inj⟩

/-- The right-side embedding. -/
def inrEmb (a b : ℕ) : Fin (b + 1) ↪ Fin (a + 1) ⊕ Fin (b + 1) :=
  ⟨Sum.inr, fun _ _ => Sum.inr.inj⟩

theorem mem_map_inlEmb {a b : ℕ} {i : Fin (a + 1)} {w : Fin (a + 1) ⊕ Fin (b + 1)} :
    w = Sum.inl i → (w ∈ (univ.erase 0).map (inlEmb a b) ↔ i ≠ 0) := by
  intro rfl
  rw [mem_map]
  constructor
  · intro h
    obtain ⟨x, hx, hxx⟩ := h
    rw [mem_erase] at hx
    have := Sum.inl.inj hxx
    rw [← this]
    exact hx.1
  · intro hi
    exact ⟨i, by rw [mem_erase]; exact ⟨hi, mem_univ _⟩, rfl⟩

theorem mem_map_inrEmb {a b : ℕ} {j : Fin (b + 1)} {w : Fin (a + 1) ⊕ Fin (b + 1)} :
    w = Sum.inr j → (w ∈ (univ.erase 0).map (inrEmb a b) ↔ j ≠ 0) := by
  intro rfl
  rw [mem_map]
  constructor
  · intro h
    obtain ⟨x, hx, hxx⟩ := h
    rw [mem_erase] at hx
    have := Sum.inr.inj hxx
    rw [← this]
    exact hx.1
  · intro hj
    exact ⟨j, by rw [mem_erase]; exact ⟨hj, mem_univ _⟩, rfl⟩

/-- After erasing the left center and removing the right center's closed neighborhood,
    exactly the left leaves remain. -/
theorem doubleStar_leavesA_set (a b : ℕ) :
    (univ.erase (Sum.inl (0 : Fin (a + 1)))) \
      closedNeighborFinset (doubleStar a b) (Sum.inr (0 : Fin (b + 1))) =
      (univ.erase 0).map (inlEmb a b) := by
  ext w
  rw [mem_sdiff, mem_erase, mem_closedNeighborFinset]
  rcases w with i | j
  · rw [mem_map_inlEmb rfl, doubleStar_adj_B_left]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      push Not at h2
      exact h2.2
    · intro hi
      refine ⟨⟨fun hh => hi (Sum.inl.inj hh), mem_univ _⟩, ?_⟩
      push Not
      exact ⟨(fun h => by cases h), fun hc => hi hc⟩
  · rw [doubleStar_adj_B_right]
    constructor
    · rintro ⟨-, h2⟩
      push Not at h2
      obtain ⟨h1, h2⟩ := h2
      exact absurd (show Sum.inr j = Sum.inr 0 from by rw [h2]) h1
    · intro h
      obtain ⟨x, -, hx⟩ := (mem_map).mp h
      have hx' : Sum.inl x = Sum.inr j := hx
      cases hx'

/-- The complement of the left center's closed neighborhood is exactly the right leaves. -/
theorem doubleStar_leavesB_set (a b : ℕ) :
    (univ : Finset (Fin (a + 1) ⊕ Fin (b + 1))) \
      closedNeighborFinset (doubleStar a b) (Sum.inl (0 : Fin (a + 1))) =
      (univ.erase 0).map (inrEmb a b) := by
  ext w
  rw [mem_sdiff, mem_closedNeighborFinset]
  rcases w with i | j
  · rw [doubleStar_adj_A_left]
    constructor
    · rintro ⟨-, h2⟩
      push Not at h2
      obtain ⟨h1, h2⟩ := h2
      exact absurd (show Sum.inl i = Sum.inl 0 from by rw [h2]) h1
    · intro h
      obtain ⟨x, -, hx⟩ := (mem_map).mp h
      have hx' : Sum.inr x = Sum.inl i := hx
      cases hx'
  · rw [mem_map_inrEmb rfl, doubleStar_adj_A_right]
    constructor
    · rintro ⟨-, h2⟩
      push Not at h2
      exact h2.2
    · intro hj
      refine ⟨mem_univ _, ?_⟩
      push Not
      exact ⟨(fun h => by cases h), fun hc => hj hc⟩

/-- Erasing both centers leaves exactly the leaves. -/
theorem doubleStar_leaves_set (a b : ℕ) :
    ((univ : Finset (Fin (a + 1) ⊕ Fin (b + 1))).erase (Sum.inl (0 : Fin (a + 1)))).erase
      (Sum.inr (0 : Fin (b + 1))) =
      (univ.erase 0).map (inlEmb a b) ∪ (univ.erase 0).map (inrEmb a b) := by
  ext w
  rw [mem_erase, mem_erase, mem_union]
  rcases w with i | j
  · rw [mem_map_inlEmb rfl]
    constructor
    · rintro ⟨h0, h1, -⟩
      apply Or.inl
      exact fun hh => h1 (congrArg Sum.inl hh)
    · rintro (h | h)
      · exact ⟨(fun hh => by cases hh), fun hh => h (Sum.inl.inj hh), mem_univ _⟩
      · obtain ⟨x, -, hx⟩ := (mem_map).mp h
        have hx' : Sum.inr x = Sum.inl i := hx
        cases hx'
  · rw [mem_map_inrEmb rfl]
    constructor
    · rintro ⟨h0, -, -⟩
      apply Or.inr
      exact fun hh => h0 (congrArg Sum.inr hh)
    · rintro (h | h)
      · obtain ⟨x, -, hx⟩ := (mem_map).mp h
        have hx' : Sum.inl x = Sum.inr j := hx
        cases hx'
      · exact ⟨fun hh => h (Sum.inr.inj hh), (fun hh => by cases hh), mem_univ _⟩

/-- No two vertices of the leaf set are adjacent. -/
theorem doubleStar_leaves_not_adj {a b : ℕ} {x y : Fin (a + 1) ⊕ Fin (b + 1)}
    (hx : x ∈ (univ.erase 0).map (inlEmb a b) ∪ (univ.erase 0).map (inrEmb a b))
    (hy : y ∈ (univ.erase 0).map (inlEmb a b) ∪ (univ.erase 0).map (inrEmb a b)) :
    ¬ (doubleStar a b).Adj x y := by
  rw [mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨i, hi, hxi⟩ := (mem_map).mp hx
    obtain ⟨j, hj, hyj⟩ := (mem_map).mp hy
    rw [mem_erase] at hi hj
    have hxi' : x = Sum.inl i := hxi.symm
    have hyj' : y = Sum.inl j := hyj.symm
    subst hxi'
    subst hyj'
    exact doubleStar_not_adj_left_left hi.1 hj.1
  · obtain ⟨i, hi, hxi⟩ := (mem_map).mp hx
    obtain ⟨j, -, hyj⟩ := (mem_map).mp hy
    rw [mem_erase] at hi
    have hxi' : x = Sum.inl i := hxi.symm
    have hyj' : y = Sum.inr j := hyj.symm
    subst hxi'
    subst hyj'
    exact doubleStar_not_adj_left_right hi.1
  · obtain ⟨i, hi, hxi⟩ := (mem_map).mp hx
    obtain ⟨j, hj, hyj⟩ := (mem_map).mp hy
    rw [mem_erase] at hi
    have hxi' : x = Sum.inr i := hxi.symm
    have hyj' : y = Sum.inl j := hyj.symm
    subst hxi'
    subst hyj'
    exact doubleStar_not_adj_right_left hi.1
  · obtain ⟨i, hi, hxi⟩ := (mem_map).mp hx
    obtain ⟨j, hj, hyj⟩ := (mem_map).mp hy
    rw [mem_erase] at hi hj
    have hxi' : x = Sum.inr i := hxi.symm
    have hyj' : y = Sum.inr j := hyj.symm
    subst hxi'
    subst hyj'
    exact doubleStar_not_adj_right_right hi.1 hj.1

/-- The two leaf sets are disjoint. -/
theorem doubleStar_leaves_disjoint (a b : ℕ) :
    Disjoint ((univ.erase 0).map (inlEmb a b)) ((univ.erase 0).map (inrEmb a b)) := by
  rw [Finset.disjoint_left]
  intro w hw hwt
  obtain ⟨x, -, hx⟩ := (mem_map).mp hw
  obtain ⟨y, -, hy⟩ := (mem_map).mp hwt
  have hx' : w = Sum.inl x := hx.symm
  have hy' : w = Sum.inr y := hy.symm
  rw [hx'] at hy'
  cases hy'

/-- Count over both leaf sets: `C(a+b, k)`. -/
theorem indCountIn_doubleStar_leaves (a b k : ℕ) :
    indCountIn (doubleStar a b)
      ((univ.erase 0).map (inlEmb a b) ∪ (univ.erase 0).map (inrEmb a b)) k =
      Nat.choose (a + b) k := by
  rw [indCountIn_eq_choose_of_no_adj _ (fun _ hx _ hy =>
    doubleStar_leaves_not_adj hx hy)]
  congr 1
  rw [card_union_of_disjoint (doubleStar_leaves_disjoint a b), card_map, card_map,
    card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Count over the right leaves: `C(b, k)`. -/
theorem indCountIn_doubleStar_leavesB (a b k : ℕ) :
    indCountIn (doubleStar a b) ((univ.erase 0).map (inrEmb a b)) k =
      Nat.choose b k := by
  rw [indCountIn_eq_choose_of_no_adj _ (fun _ hx _ hy =>
    doubleStar_leaves_not_adj (mem_union_right _ hx) (mem_union_right _ hy))]
  congr 1
  rw [card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- Count over the left leaves: `C(a, k)`. -/
theorem indCountIn_doubleStar_leavesA (a b k : ℕ) :
    indCountIn (doubleStar a b) ((univ.erase 0).map (inlEmb a b)) k =
      Nat.choose a k := by
  rw [indCountIn_eq_choose_of_no_adj _ (fun _ hx _ hy =>
    doubleStar_leaves_not_adj (mem_union_left _ hx) (mem_union_left _ hy))]
  congr 1
  rw [card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- THEOREM: independence counts of the double star. -/
theorem indCount_doubleStar (a b k : ℕ) :
    indCount (doubleStar a b) (k + 1) =
      Nat.choose (a + b) (k + 1) + Nat.choose a k + Nat.choose b k := by
  rw [indCount_eq_indCountIn_univ,
    indCountIn_succ_eq_add_of_mem _ (mem_univ (Sum.inl (0 : Fin (a + 1)))) k,
    indCountIn_succ_eq_add_of_mem _
      (s := univ.erase (Sum.inl (0 : Fin (a + 1)))) (v := Sum.inr (0 : Fin (b + 1)))
      (by rw [mem_erase]; exact ⟨fun h => by simp at h, mem_univ _⟩) k,
    doubleStar_leaves_set, doubleStar_leavesA_set, doubleStar_leavesB_set,
    indCountIn_doubleStar_leaves, indCountIn_doubleStar_leavesA,
    indCountIn_doubleStar_leavesB]

end Erdos993
