import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases

/-- Independent-set counts of the star with `a` leaves: 1, a+1, C(a,2), C(a,3), ... -/
def starSeq (a k : ℕ) : ℕ := Nat.choose a k + (if k = 1 then 1 else 0)

/-- Unimodal: nondecreasing up to some m, nonincreasing from m on. -/
def Unimodal (f : ℕ → ℕ) : Prop :=
  ∃ m, (∀ i j, i ≤ j → j ≤ m → f i ≤ f j) ∧ (∀ i j, m ≤ i → i ≤ j → f j ≤ f i)

theorem choose_up (a : ℕ) : ∀ i j, i ≤ j → j ≤ a / 2 → Nat.choose a i ≤ Nat.choose a j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_mono (a i j : ℕ) (h : i ≤ j) (hs : i + j ≤ a) :
    Nat.choose a i ≤ Nat.choose a j := by
  by_cases hj : j ≤ a / 2
  · exact choose_up a i j h hj
  · have h1 : a - j ≤ a / 2 := by omega
    have h2 : i ≤ a - j := by omega
    have := choose_up a i (a - j) h2 h1
    rwa [Nat.choose_symm (by omega : j ≤ a)] at this

theorem choose_anti (a i j : ℕ) (h : i ≤ j) (hs : a ≤ i + j) :
    Nat.choose a j ≤ Nat.choose a i := by
  by_cases hja : j ≤ a
  · have := choose_mono a (a - j) (a - i) (by omega) (by omega)
    rwa [Nat.choose_symm hja, Nat.choose_symm (by omega : i ≤ a)] at this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem choose_two_ge (a : ℕ) (ha : 4 ≤ a) : a + 1 ≤ Nat.choose a 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 4 := ⟨a - 4, by omega⟩
  have e : b + 4 - 1 = b + 3 := by omega
  rw [e]
  nlinarith

theorem star_unimodal (a : ℕ) : Unimodal (starSeq a) := by
  by_cases ha : 4 ≤ a
  · refine ⟨a / 2, ?_, ?_⟩
    · intro i j hij hj
      unfold starSeq
      have hja : j ≤ a := by omega
      have hpos : 0 < Nat.choose a j := Nat.choose_pos hja
      have h0 : Nat.choose a 0 = 1 := Nat.choose_zero_right a
      have h1 : Nat.choose a 1 = a := Nat.choose_one_right a
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj1 : j = 1
        · subst hj1; simp
        · simp [hj1]; omega
      · by_cases hi1 : i = 1
        · subst hi1
          by_cases hj1 : j = 1
          · subst hj1; exact le_rfl
          · have c2 := choose_two_ge a ha
            have c3 := choose_mono a 2 j (by omega) (by omega)
            split_ifs <;> omega
        · have c := choose_mono a i j hij (by omega)
          split_ifs <;> omega
    · intro i j hi hij
      unfold starSeq
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h; exact le_rfl
      · have c := choose_anti a i j hij (by omega)
        split_ifs <;> omega
  · refine ⟨1, ?_, ?_⟩
    · intro i j hij hj
      unfold starSeq
      have h0 : Nat.choose a 0 = 1 := Nat.choose_zero_right a
      have h1 : Nat.choose a 1 = a := Nat.choose_one_right a
      have hi : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
    · intro i j hi hij
      unfold starSeq
      have h1 : Nat.choose a 1 = a := Nat.choose_one_right a
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst h
        by_cases hj1 : j = 1
        · subst hj1; exact le_rfl
        · have c := choose_anti a 2 j (by omega) (by omega)
          have c2 : Nat.choose a 2 ≤ a + 1 := by
            interval_cases a <;> decide
          split_ifs <;> omega
      · have c := choose_anti a i j hij (by omega)
        split_ifs <;> omega
