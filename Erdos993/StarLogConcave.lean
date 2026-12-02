import Erdos993.Path

/-!
# Log-concavity of binomial rows and of the star sequence
-/

/-- Binomial rows are log-concave: `C(a,k)·C(a,k+2) ≤ C(a,k+1)²`. -/
theorem choose_logConcave (a k : ℕ) :
    Nat.choose a k * Nat.choose a (k + 2) ≤ Nat.choose a (k + 1) * Nat.choose a (k + 1) := by
  by_cases h : k + 1 ≤ a
  · have r1 := Nat.choose_succ_right_eq a k
    have r2 := Nat.choose_succ_right_eq a (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl] at r2
    -- r1 : C(a,k+1)*(k+1) = C(a,k)*(a-k) ; r2 : C(a,k+2)*(k+2) = C(a,k+1)*(a-(k+1))
    have hcmp : (a - (k + 1)) * (k + 1) ≤ (a - k) * (k + 2) := by
      have hid : (a - k) * (k + 2) = (a - (k + 1)) * (k + 1) + (a + 1) := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : k + 1 + c - k = c + 1 := by omega
        have e2 : k + 1 + c - (k + 1) = c := by omega
        rw [e1, e2]
        ring
      omega
    have key : (Nat.choose a k * Nat.choose a (k + 2)) * ((k + 1) * (k + 2)) ≤
        (Nat.choose a (k + 1) * Nat.choose a (k + 1)) * ((k + 1) * (k + 2)) := by
      calc (Nat.choose a k * Nat.choose a (k + 2)) * ((k + 1) * (k + 2))
          = (Nat.choose a k * Nat.choose a (k + 1)) * ((a - (k + 1)) * (k + 1)) := by
            rw [show (Nat.choose a k * Nat.choose a (k + 2)) * ((k + 1) * (k + 2))
                = (Nat.choose a k * (Nat.choose a (k + 2) * (k + 2))) * (k + 1) from by ring, r2]
            ring
        _ ≤ (Nat.choose a k * Nat.choose a (k + 1)) * ((a - k) * (k + 2)) :=
            Nat.mul_le_mul (Nat.le_refl _) hcmp
        _ = (Nat.choose a (k + 1) * Nat.choose a (k + 1)) * ((k + 1) * (k + 2)) := by
            rw [show (Nat.choose a k * Nat.choose a (k + 1)) * ((a - k) * (k + 2))
                = (Nat.choose a k * (a - k)) * (Nat.choose a (k + 1) * (k + 2)) from by ring, ← r1]
            ring
    exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  · push Not at h
    rw [Nat.choose_eq_zero_of_lt (by omega : a < k + 2), Nat.mul_zero]
    exact Nat.zero_le _

/-- The star independence sequence is log-concave. -/
theorem starSeq_logConcave (a : ℕ) : LogConcave (starSeq a) := by
  intro k
  rcases k with _ | _ | k
  · show starSeq a 0 * starSeq a 2 ≤ starSeq a 1 * starSeq a 1
    have h0 : starSeq a 0 = 1 := by simp [starSeq, Nat.choose_zero_right]
    have h1 : starSeq a 1 = a + 1 := by simp [starSeq, Nat.choose_one_right]
    have h2 : starSeq a 2 = Nat.choose a 2 := by simp [starSeq]
    rw [h0, h1, h2, Nat.one_mul]
    rw [Nat.choose_two_right]
    calc a * (a - 1) / 2 ≤ a * (a - 1) := Nat.div_le_self _ _
      _ ≤ a * a := Nat.mul_le_mul (Nat.le_refl _) (Nat.sub_le _ _)
      _ ≤ (a + 1) * (a + 1) := Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)
  · show starSeq a 1 * starSeq a 3 ≤ starSeq a 2 * starSeq a 2
    have h1 : starSeq a 1 = a + 1 := by simp [starSeq, Nat.choose_one_right]
    have h2 : starSeq a 2 = Nat.choose a 2 := by simp [starSeq]
    have h3 : starSeq a 3 = Nat.choose a 3 := by simp [starSeq]
    rw [h1, h2, h3]
    have r2 := Nat.choose_succ_right_eq a 1
    have r3 := Nat.choose_succ_right_eq a 2
    rw [Nat.choose_one_right] at r2
    -- r2 : C(a,2)*2 = a*(a-1) ; r3 : C(a,3)*3 = C(a,2)*(a-2)
    by_cases ha : a ≤ 2
    · interval_cases a <;> decide
    · have key : ((a + 1) * Nat.choose a 3) * 6 ≤ (Nat.choose a 2 * Nat.choose a 2) * 6 := by
        calc ((a + 1) * Nat.choose a 3) * 6
            = Nat.choose a 2 * ((a + 1) * (a - 2) * 2) := by
              rw [show ((a + 1) * Nat.choose a 3) * 6 = (a + 1) * (Nat.choose a 3 * 3) * 2
                from by ring, r3]
              ring
          _ ≤ Nat.choose a 2 * (a * (a - 1) * 3) := by
              apply Nat.mul_le_mul (Nat.le_refl _)
              zify [show 2 ≤ a from by omega, show 1 ≤ a from by omega]
              nlinarith [sq_nonneg ((a : ℤ) - 1)]
          _ = (Nat.choose a 2 * Nat.choose a 2) * 6 := by
              rw [show (Nat.choose a 2 * Nat.choose a 2) * 6
                  = Nat.choose a 2 * ((Nat.choose a 2 * 2) * 3) from by ring, r2]
      exact Nat.le_of_mul_le_mul_right key (by norm_num)
  · have e1 : starSeq a (k + 2) = Nat.choose a (k + 2) := by
      simp [starSeq, show ¬(k + 2 = 1) from by omega]
    have e2 : starSeq a (k + 2 + 1) = Nat.choose a (k + 2 + 1) := by
      simp [starSeq]
    have e3 : starSeq a (k + 2 + 2) = Nat.choose a (k + 2 + 2) := by
      simp [starSeq, show ¬(k + 2 + 2 = 1) from by omega]
    rw [e1, e2, e3]
    exact choose_logConcave a (k + 2)

/-- Star unimodality, recovered from log-concavity. -/
theorem starSeq_unimodal' (a : ℕ) : Unimodal (starSeq a) := by
  apply unimodal_of_logConcave _ (starSeq_logConcave a)
  · intro k hk j hkj
    have hk1 : k ≠ 1 := by
      intro e
      rw [e] at hk
      simp [starSeq, Nat.choose_one_right] at hk
    have hak : a < k := by
      by_contra hc
      push Not at hc
      have hpos : 0 < Nat.choose a k := Nat.choose_pos hc
      unfold starSeq at hk
      split_ifs at hk <;> omega
    unfold starSeq
    rw [Nat.choose_eq_zero_of_lt (by omega : a < j), if_neg (by omega : j ≠ 1), add_zero]
  · exact ⟨a + 2, fun j hj => by
      unfold starSeq
      rw [Nat.choose_eq_zero_of_lt (by omega : a < j), if_neg (by omega : j ≠ 1), add_zero]⟩
