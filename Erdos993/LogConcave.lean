import Erdos993.Star

/-!
# Log-concave sequences

A sequence `f : ℕ → ℕ` is log-concave if `f k * f (k+2) ≤ f (k+1)^2`.
A log-concave sequence with finite support and no internal zeros is unimodal.
This is the framework for Hoggar's product argument.
-/

/-- Log-concavity of a sequence of naturals. -/
def LogConcave (f : ℕ → ℕ) : Prop := ∀ k, f k * f (k + 2) ≤ f (k + 1) * f (k + 1)

/-- A log-concave sequence whose zeros form a final segment and which is
eventually zero is unimodal. -/
theorem unimodal_of_logConcave (f : ℕ → ℕ) (hlc : LogConcave f)
    (hz : ∀ k, f k = 0 → ∀ j, k ≤ j → f j = 0)
    (hfin : ∃ N, ∀ j, N ≤ j → f j = 0) :
    Unimodal f := by
  classical
  -- the decrease predicate is upward closed
  have hdec : ∀ k, f (k + 1) ≤ f k → f (k + 2) ≤ f (k + 1) := by
    intro k hk
    by_cases h0 : f (k + 1) = 0
    · rw [hz (k + 1) h0 (k + 2) (by omega)]
      exact Nat.zero_le _
    · have hp1 : 0 < f (k + 1) := Nat.pos_of_ne_zero h0
      have hp0 : 0 < f k := lt_of_lt_of_le hp1 hk
      have h1 : f k * f (k + 2) ≤ f k * f (k + 1) :=
        (hlc k).trans (Nat.mul_le_mul hk (Nat.le_refl _))
      exact Nat.le_of_mul_le_mul_left h1 hp0
  -- if the sequence never decreases it is identically zero
  by_cases hex : ∃ k, f (k + 1) ≤ f k
  · set m := Nat.find hex with hmdef
    have hm : f (m + 1) ≤ f m := Nat.find_spec hex
    have hmin : ∀ j, j < m → ¬ f (j + 1) ≤ f j := fun j hj => Nat.find_min hex hj
    have hup : ∀ k, k ≤ m → ∀ i, i ≤ k → f i ≤ f k := by
      intro k hk
      induction k with
      | zero =>
        intro i hi
        have e : i = 0 := Nat.le_zero.mp hi
        subst e
        exact le_rfl
      | succ k ih =>
        intro i hi
        by_cases hik : i ≤ k
        · have hstep : f k < f (k + 1) := Nat.not_le.mp (hmin k (by omega))
          exact (ih (by omega) i hik).trans (le_of_lt hstep)
        · have e : i = k + 1 := by omega
          subst e
          exact le_rfl
    have hdall : ∀ j, m ≤ j → f (j + 1) ≤ f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hm
      | succ j hj ih => exact hdec j ih
    have hdown : ∀ j, m ≤ j → ∀ i, m ≤ i → i ≤ j → f j ≤ f i := by
      intro j hjM
      induction j with
      | zero =>
        intro i hi hij
        have e : i = 0 := by omega
        subst e
        exact le_rfl
      | succ j ih =>
        intro i hiM hij
        rcases Nat.eq_or_lt_of_le hij with h | h
        · subst h
          exact le_rfl
        · have hstep : f (j + 1) ≤ f j := hdall j (by omega)
          exact hstep.trans (ih (by omega) i hiM (by omega))
    exact ⟨m,
      fun i j hij hjm => hup j hjm i hij,
      fun i j hmi hij => hdown j (le_trans hmi hij) i hmi hij⟩
  · -- never decreases: strictly increasing everywhere, hence identically zero
    push Not at hex
    have hinc : ∀ k, f k < f (k + 1) := hex
    have hmono : ∀ i j, i ≤ j → f i ≤ f j := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ih.trans (le_of_lt (hinc j))
    obtain ⟨N, hN⟩ := hfin
    have h0 : ∀ j, f j = 0 := by
      intro j
      have h1 : f j ≤ f (j + N) := hmono j (j + N) (by omega)
      rw [hN (j + N) (by omega)] at h1
      exact Nat.le_zero.mp h1
    refine ⟨0, ?_, ?_⟩
    · intro i j hij hj0
      rw [h0 i, h0 j]
    · intro i j hi hij
      rw [h0 i, h0 j]
