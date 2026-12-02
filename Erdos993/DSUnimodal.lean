/-
Erdos993: unimodality of the double-star independence sequence, via
`I_DS = P_a * P_b - x^2` with `P_m = (1+x)^m + x` and Hoggar's theorem
(HoggarConv.lean). Only the window at the decremented coefficient needs a
manual inequality.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Common
import Erdos993.DoubleStarLC
import Erdos993.DoubleStar
import Erdos993.HoggarConv
import Erdos993.StarLogConcave

namespace Erdos993

/-- Coefficients of `(1+x)^m + x`: `C(m,k)` with the `k = 1` coefficient bumped by 1. -/
def pSeq (m : ℕ) : ℕ → ℕ := fun k => m.choose k + (if k = 1 then 1 else 0)

theorem pSeq_one (m : ℕ) : pSeq m 1 = m + 1 := by
  show Nat.choose m 1 + (if 1 = 1 then 1 else 0) = m + 1
  rw [if_pos rfl, Nat.choose_one_right]

theorem pSeq_ss (m k : ℕ) : pSeq m (k + 2) = Nat.choose m (k + 2) := by
  show Nat.choose m (k + 2) + (if k + 2 = 1 then 1 else 0) = _
  rw [if_neg (show ¬(k + 2 = 1) by omega), add_zero]

/-- `pSeq` is log-concave. -/
theorem pSeq_lc (m : ℕ) : LogConcave (pSeq m) := by
  intro k
  match k with
  | 0 =>
    have h2 := choose2_mul2 m
    by_cases hm : m = 0
    · subst hm; decide
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h2' : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
        have : (d + 1) - 1 = d := by omega
        rw [this] at h2
        exact h2
      have hle : 2 * Nat.choose (d + 1) 2 ≤ 2 * ((d + 2) * (d + 2)) := by
        nlinarith [h2']
      have hmul := Nat.le_of_mul_le_mul_left hle (show (0:ℕ) < 2 by norm_num)
      have e0 : pSeq (d + 1) 0 = 1 := rfl
      show pSeq (d + 1) 0 * pSeq (d + 1) 2 ≤ pSeq (d + 1) 1 * pSeq (d + 1) 1
      rw [e0, pSeq_ss, pSeq_one, one_mul]
      show Nat.choose (d + 1) 2 ≤ (d + 2) * (d + 2)
      exact hmul
  | 1 =>
    by_cases hm : m ≤ 2
    · have h3 : Nat.choose m 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      show pSeq m 1 * pSeq m 3 ≤ pSeq m 2 * pSeq m 2
      rw [pSeq_one, pSeq_ss m 1, pSeq_ss m 0, h3, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
      have e2 := choose2_mul2 (d + 3)
      have e3 := Nat.choose_succ_right_eq (d + 3) 2
      have s1 : (d + 3) - 1 = d + 2 := by omega
      have s2 : (d + 3) - 2 = d + 1 := by omega
      rw [s1] at e2
      rw [s2] at e3
      have h1 : 6 * Nat.choose (d + 3) 3 = ((d + 3) * (d + 2)) * (d + 1) := by
        have t1 : 6 * Nat.choose (d + 3) 3 = (2 * Nat.choose (d + 3) 2) * (d + 1) := by
          have h6 : (6 : ℕ) * Nat.choose (d + 3) 3 = 2 * (Nat.choose (d + 3) 3 * 3) := by ring
          rw [h6, e3]; ring
        rw [e2] at t1
        exact t1
      have hpos : 2 * ((d + 4) * (d + 1)) ≤ 3 * ((d + 3) * (d + 2)) := by
        nlinarith [sq_nonneg d]
      have step : 6 * ((d + 4) * (((d + 3) * (d + 2)) * (d + 1))) ≤
          9 * (((d + 3) * (d + 2)) * ((d + 3) * (d + 2))) := by
        have r1 : 6 * ((d + 4) * (((d + 3) * (d + 2)) * (d + 1))) =
            (3 * ((d + 3) * (d + 2))) * (2 * ((d + 4) * (d + 1))) := by ring
        have r2 : 9 * (((d + 3) * (d + 2)) * ((d + 3) * (d + 2))) =
            (3 * ((d + 3) * (d + 2))) * (3 * ((d + 3) * (d + 2))) := by ring
        rw [r1, r2]
        exact Nat.mul_le_mul_left _ hpos
      have hL : 36 * ((d + 4) * Nat.choose (d + 3) 3) =
          6 * ((d + 4) * (((d + 3) * (d + 2)) * (d + 1))) := by
        have t1 : 36 * ((d + 4) * Nat.choose (d + 3) 3) =
            6 * ((d + 4) * (6 * Nat.choose (d + 3) 3)) := by ring
        rw [t1, h1]
      have hR : 36 * (Nat.choose (d + 3) 2 * Nat.choose (d + 3) 2) =
          9 * (((d + 3) * (d + 2)) * ((d + 3) * (d + 2))) := by
        have t1 : 36 * (Nat.choose (d + 3) 2 * Nat.choose (d + 3) 2) =
            9 * ((2 * Nat.choose (d + 3) 2) * (2 * Nat.choose (d + 3) 2)) := by ring
        rw [t1, e2]
      have fin : (d + 4) * Nat.choose (d + 3) 3 ≤
          Nat.choose (d + 3) 2 * Nat.choose (d + 3) 2 := by
        have h36 : 36 * ((d + 4) * Nat.choose (d + 3) 3) ≤
            36 * (Nat.choose (d + 3) 2 * Nat.choose (d + 3) 2) := by
          rw [hL, hR]
          exact step
        exact Nat.le_of_mul_le_mul_left h36 (by norm_num)
      show pSeq (d + 3) 1 * pSeq (d + 3) 3 ≤ pSeq (d + 3) 2 * pSeq (d + 3) 2
      rw [pSeq_one, pSeq_ss, pSeq_ss]
      show (d + 3 + 1) * Nat.choose (d + 3) 3 ≤ Nat.choose (d + 3) 2 * Nat.choose (d + 3) 2
      exact fin
  | k + 2 =>
    show pSeq m (k + 2) * pSeq m (k + 2 + 2) ≤ pSeq m (k + 1 + 2) * pSeq m (k + 1 + 2)
    rw [pSeq_ss m k, pSeq_ss m (k + 2), pSeq_ss m (k + 1)]
    exact choose_logConcave m (k + 2)

theorem pSeq_zero (m : ℕ) : pSeq m 0 = 1 := by
  show Nat.choose m 0 + (if 0 = 1 then 1 else 0) = 1
  rw [if_neg (show ¬((0:ℕ) = 1) by omega), Nat.choose_zero_right, add_zero]

theorem pSeq_niz (m : ℕ) : NoInternalZeros (pSeq m) := by
  intro k hk j hkj
  have hk1 : Nat.choose m k = 0 := (Nat.add_eq_zero_iff.mp hk).1
  have hk2 : (if k = 1 then 1 else 0) = 0 := (Nat.add_eq_zero_iff.mp hk).2
  have kne1 : k ≠ 1 := by
    intro h
    rw [h, if_pos rfl] at hk2
    exact Nat.one_ne_zero hk2
  have hmk : m < k := Nat.choose_eq_zero_iff.mp hk1
  have hje1 : j ≠ 1 := by
    intro h
    have hle : k ≤ 1 := by rw [h] at hkj; exact hkj
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, pSeq_zero] at hk
      exact Nat.one_ne_zero hk
    · exact kne1 h1
  show Nat.choose m j + (if j = 1 then 1 else 0) = 0
  rw [if_neg hje1, add_zero]
  exact Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hmk hkj)

theorem pSeq_fin (m : ℕ) : FinitelySupported (pSeq m) := by
  refine ⟨m + 2, fun j hj => ?_⟩
  show Nat.choose m j + (if j = 1 then 1 else 0) = 0
  rw [if_neg (show ¬(j = 1) by omega), add_zero]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Coefficients of `P_a * P_b` where `P_m = (1+x)^m + x`. -/
def hSeq (a b : ℕ) : ℕ → ℕ := conv (pSeq a) (pSeq b)

/-- Hoggar: `hSeq` is log-concave. -/
theorem hSeq_lc (a b : ℕ) : LogConcave (hSeq a b) :=
  logConcave_conv (pSeq_lc a) (pSeq_lc b) (pSeq_niz a) (pSeq_niz b)
    (pSeq_fin a) (pSeq_fin b)

/-- Vandermonde in range form. -/
theorem vandermonde_range (a b k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), Nat.choose a i * Nat.choose b (k - i)) =
      Nat.choose (a + b) k := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (f := fun ij : ℕ × ℕ => Nat.choose a ij.1 * Nat.choose b ij.2)]

/-- Delta on the right factor picks out `choose c (k-1)`. -/
theorem sum_choose_delta (c k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), Nat.choose c i * (if k - i = 1 then 1 else 0)) =
      if 1 ≤ k then Nat.choose c (k - 1) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Finset.sum_range_one]
    show Nat.choose c 0 * (if (0:ℕ) - 0 = 1 then 1 else 0) = _
    rw [if_neg (show ¬((0:ℕ) - 0 = 1) by omega), mul_zero,
      if_neg (show ¬1 ≤ (0:ℕ) by omega)]
  · have hk : 1 ≤ k := by omega
    have term : ∀ i ∈ Finset.range (k + 1),
        Nat.choose c i * (if k - i = 1 then 1 else 0) =
          (if i = k - 1 then Nat.choose c i else 0) := by
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases h : k - i = 1
      · have h' : i = k - 1 := by omega
        rw [if_pos h, if_pos h', mul_one]
      · have h' : i ≠ k - 1 := by
          intro hcon
          apply h
          omega
        rw [if_neg h, if_neg h', mul_zero]
    rw [Finset.sum_congr rfl term, Finset.sum_ite_eq',
      if_pos (show k - 1 ∈ Finset.range (k + 1) by rw [Finset.mem_range]; omega),
      if_pos hk]

/-- Delta on the left factor picks out `choose c (k-1)`. -/
theorem sum_delta_choose (c k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (if i = 1 then 1 else 0) * Nat.choose c (k - i)) =
      if 1 ≤ k then Nat.choose c (k - 1) else 0 := by
  have term : ∀ i ∈ Finset.range (k + 1),
      (if i = 1 then 1 else 0) * Nat.choose c (k - i) =
        (if i = 1 then Nat.choose c (k - i) else 0) := by
    intro i _
    by_cases h : i = 1
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [Finset.sum_congr rfl term, Finset.sum_ite_eq']
  by_cases hk : 1 ≤ k
  · rw [if_pos (show (1:ℕ) ∈ Finset.range (k + 1) by rw [Finset.mem_range]; omega),
      if_pos hk]
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [if_neg (by rw [Finset.mem_range]; omega), if_neg (by omega)]

/-- The two deltas meet only at `k = 2`. -/
theorem sum_delta_delta (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (if i = 1 then 1 else 0) * (if k - i = 1 then 1 else 0)) =
      if k = 2 then 1 else 0 := by
  by_cases hk2 : k = 2
  · subst hk2
    rw [if_pos rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · rw [if_neg hk2]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases hi1 : i = 1
    · rw [if_pos hi1, if_neg (show ¬(k - i = 1) by omega), mul_zero]
    · rw [if_neg hi1, zero_mul]

/-- Pointwise value of `hSeq`: `C(a+b,k) + C(a,k-1) + C(b,k-1) + [k=2]`. -/
theorem hSeq_val (a b k : ℕ) :
    hSeq a b k = Nat.choose (a + b) k + (if 1 ≤ k then Nat.choose a (k - 1) else 0) +
      (if 1 ≤ k then Nat.choose b (k - 1) else 0) + (if k = 2 then 1 else 0) := by
  have expand : ∀ i ∈ Finset.range (k + 1),
      pSeq a i * pSeq b (k - i) =
        Nat.choose a i * Nat.choose b (k - i) +
          (Nat.choose a i * (if k - i = 1 then 1 else 0) +
            ((if i = 1 then 1 else 0) * Nat.choose b (k - i) +
              (if i = 1 then 1 else 0) * (if k - i = 1 then 1 else 0))) := by
    intro i _
    show (Nat.choose a i + (if i = 1 then 1 else 0)) *
        (Nat.choose b (k - i) + (if k - i = 1 then 1 else 0)) = _
    ring
  show (∑ i ∈ Finset.range (k + 1), pSeq a i * pSeq b (k - i)) = _
  rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, vandermonde_range, sum_choose_delta, sum_delta_choose,
    sum_delta_delta]
  omega

/-- Decreasing the `k = 2` coefficient by 1 preserves log-concavity if the
`k = 1` window still holds. -/
theorem logConcave_sub_two {f : ℕ → ℕ} (hf : LogConcave f)
    (hkey : f 1 * f 3 ≤ (f 2 - 1) * (f 2 - 1)) :
    LogConcave (fun k => f k - (if k = 2 then 1 else 0)) := by
  intro k
  match k with
  | 0 =>
    show (f 0 - (if 0 = 2 then 1 else 0)) * (f 2 - (if 2 = 2 then 1 else 0)) ≤
      (f 1 - (if 1 = 2 then 1 else 0)) * (f 1 - (if 1 = 2 then 1 else 0))
    rw [if_neg (by omega : ¬(0:ℕ) = 2), if_pos rfl, if_neg (by omega : ¬(1:ℕ) = 2),
      Nat.sub_zero, Nat.sub_zero]
    calc f 0 * (f 2 - 1) ≤ f 0 * f 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ f 1 * f 1 := hf 0
  | 1 =>
    show (f 1 - (if 1 = 2 then 1 else 0)) * (f 3 - (if 3 = 2 then 1 else 0)) ≤
      (f 2 - (if 2 = 2 then 1 else 0)) * (f 2 - (if 2 = 2 then 1 else 0))
    rw [if_neg (by omega : ¬(1:ℕ) = 2), if_neg (by omega : ¬(3:ℕ) = 2), if_pos rfl,
      Nat.sub_zero, Nat.sub_zero]
    exact hkey
  | 2 =>
    show (f 2 - (if 2 = 2 then 1 else 0)) * (f 4 - (if 4 = 2 then 1 else 0)) ≤
      (f 3 - (if 3 = 2 then 1 else 0)) * (f 3 - (if 3 = 2 then 1 else 0))
    rw [if_pos rfl, if_neg (by omega : ¬(4:ℕ) = 2), if_neg (by omega : ¬(3:ℕ) = 2),
      Nat.sub_zero, Nat.sub_zero]
    calc (f 2 - 1) * f 4 ≤ f 2 * f 4 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ f 3 * f 3 := hf 2
  | k + 3 =>
    show (f (k + 3) - (if k + 3 = 2 then 1 else 0)) *
        (f (k + 3 + 2) - (if k + 3 + 2 = 2 then 1 else 0)) ≤
      (f (k + 3 + 1) - (if k + 3 + 1 = 2 then 1 else 0)) *
        (f (k + 3 + 1) - (if k + 3 + 1 = 2 then 1 else 0))
    rw [if_neg (by omega : ¬(k + 3:ℕ) = 2), if_neg (by omega : ¬(k + 3 + 2:ℕ) = 2),
      if_neg (by omega : ¬(k + 3 + 1:ℕ) = 2), Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
    exact hf (k + 3)

theorem hSeq_one (a b : ℕ) : hSeq a b 1 = a + b + 2 := by
  rw [hSeq_val, if_pos (le_refl 1), if_neg (by omega : ¬(1:ℕ) = 2),
    show (1:ℕ) - 1 = 0 from rfl, Nat.choose_zero_right, Nat.choose_zero_right,
    Nat.choose_one_right, if_pos (le_refl 1)]

theorem hSeq_two (a b : ℕ) : hSeq a b 2 = Nat.choose (a + b) 2 + a + b + 1 := by
  rw [hSeq_val, if_pos (by omega : 1 ≤ 2), if_pos (by omega : 1 ≤ (2:ℕ)), if_pos rfl,
    show (2:ℕ) - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_one_right]

theorem hSeq_three (a b : ℕ) :
    hSeq a b 3 = Nat.choose (a + b) 3 + Nat.choose a 2 + Nat.choose b 2 := by
  rw [hSeq_val, if_pos (by omega : 1 ≤ 3), if_pos (by omega : 1 ≤ (3:ℕ)),
    if_neg (by omega : ¬(3:ℕ) = 2), show (3:ℕ) - 1 = 2 from rfl]
  omega

/-- The key window: `(h_2 - 1)^2 ≥ h_1 * h_3`. -/
theorem hSeq_hkey (a b : ℕ) :
    hSeq a b 1 * hSeq a b 3 ≤ (hSeq a b 2 - 1) * (hSeq a b 2 - 1) := by
  rw [hSeq_one, hSeq_two, hSeq_three]
  have hsub : Nat.choose (a + b) 2 + a + b + 1 - 1 = Nat.choose (a + b) 2 + (a + b) := by
    omega
  rw [hsub]
  have hab : Nat.choose a 2 + Nat.choose b 2 ≤ Nat.choose (a + b) 2 := by
    have h2a := choose2_mul2 a
    have h2b := choose2_mul2 b
    have h2n := choose2_mul2 (a + b)
    suffices h : 2 * (Nat.choose a 2 + Nat.choose b 2) ≤ 2 * Nat.choose (a + b) 2 from
      Nat.le_of_mul_le_mul_left h (by norm_num)
    rw [Nat.mul_add, h2a, h2b, h2n]
    by_cases ha : a = 0
    · subst ha; simp
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      by_cases hb : b = 0
      · subst hb; simp
      · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [show (a' + 1) - 1 = a' from by omega,
          show (b' + 1) - 1 = b' from by omega,
          show (a' + 1 + (b' + 1)) - 1 = a' + b' + 1 from by omega]
        nlinarith [Nat.zero_le (a' * b'), Nat.zero_le a', Nat.zero_le b']
  have step1 : (a + b + 2) * (Nat.choose (a + b) 3 + Nat.choose a 2 + Nat.choose b 2) ≤
      (a + b + 2) * (Nat.choose (a + b) 3 + Nat.choose (a + b) 2) := by
    have hrw : Nat.choose (a + b) 3 + Nat.choose a 2 + Nat.choose b 2 =
        Nat.choose (a + b) 3 + (Nat.choose a 2 + Nat.choose b 2) := by omega
    rw [hrw]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hab _)
  refine step1.trans ?_
  rcases (by omega : a + b = 0 ∨ a + b = 1 ∨ a + b = 2 ∨ 3 ≤ a + b) with h|h|h|h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h
    rw [hd]
    have e2 := choose2_mul2 (d + 3)
    have e3 := Nat.choose_succ_right_eq (d + 3) 2
    rw [show (d + 3) - 1 = d + 2 from by omega] at e2
    rw [show (d + 3) - 2 = d + 1 from by omega] at e3
    have h6C3 : 6 * Nat.choose (d + 3) 3 = ((d + 3) * (d + 2)) * (d + 1) := by
      have t1 : 6 * Nat.choose (d + 3) 3 = (2 * Nat.choose (d + 3) 2) * (d + 1) := by
        have hh : (6:ℕ) * Nat.choose (d + 3) 3 = 2 * (Nat.choose (d + 3) 3 * 3) := by ring
        rw [hh, e3]; ring
      rw [e2] at t1
      exact t1
    have expandL :
        6 * ((d + 3 + 2) * (Nat.choose (d + 3) 3 + Nat.choose (d + 3) 2)) =
          (d + 5) * (6 * Nat.choose (d + 3) 3) + (d + 5) * (6 * Nat.choose (d + 3) 2) := by
      ring
    suffices h6 : 6 * ((d + 3 + 2) * (Nat.choose (d + 3) 3 + Nat.choose (d + 3) 2)) ≤
        6 * ((Nat.choose (d + 3) 2 + (d + 3)) * (Nat.choose (d + 3) 2 + (d + 3))) from
      Nat.le_of_mul_le_mul_left h6 (by norm_num)
    rw [expandL, h6C3]
    nlinarith [e2, sq_nonneg d]

/-- `dsSeq` is `hSeq` with the `k = 2` coefficient lowered by 1. -/
theorem dsSeq_eq (a b : ℕ) :
    dsSeq a b = fun k => hSeq a b k - (if k = 2 then 1 else 0) := by
  funext k
  show dsSeq a b k = hSeq a b k - (if k = 2 then 1 else 0)
  rw [hSeq_val]
  match k with
  | 0 =>
    show (1:ℕ) = Nat.choose (a + b) 0 + (if 1 ≤ (0:ℕ) then Nat.choose a (0 - 1) else 0) +
      (if 1 ≤ (0:ℕ) then Nat.choose b (0 - 1) else 0) + (if 0 = 2 then 1 else 0) -
      (if 0 = 2 then 1 else 0)
    rw [if_neg (by omega : ¬1 ≤ (0:ℕ)), if_neg (by omega : ¬1 ≤ (0:ℕ)),
      if_neg (by omega : ¬(0:ℕ) = 2), Nat.choose_zero_right]
  | 1 =>
    show (Nat.choose (a + b) 1 + Nat.choose a 0 + Nat.choose b 0) =
      Nat.choose (a + b) 1 + (if 1 ≤ (1:ℕ) then Nat.choose a (1 - 1) else 0) +
      (if 1 ≤ (1:ℕ) then Nat.choose b (1 - 1) else 0) + (if 1 = 2 then 1 else 0) -
      (if 1 = 2 then 1 else 0)
    rw [if_pos (le_refl 1), if_pos (le_refl 1), if_neg (by omega : ¬(1:ℕ) = 2),
      show (1:ℕ) - 1 = 0 from rfl, Nat.choose_zero_right, Nat.choose_zero_right]
    omega
  | 2 =>
    show (Nat.choose (a + b) 2 + Nat.choose a 1 + Nat.choose b 1) =
      Nat.choose (a + b) 2 + (if 1 ≤ (2:ℕ) then Nat.choose a (2 - 1) else 0) +
      (if 1 ≤ (2:ℕ) then Nat.choose b (2 - 1) else 0) + (if 2 = 2 then 1 else 0) -
      (if 2 = 2 then 1 else 0)
    rw [if_pos (by omega : 1 ≤ 2), if_pos (by omega : 1 ≤ 2), if_pos rfl,
      show (2:ℕ) - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_one_right]
    omega
  | k + 3 =>
    show (Nat.choose (a + b) (k + 3) + Nat.choose a (k + 2) + Nat.choose b (k + 2)) =
      Nat.choose (a + b) (k + 3) +
      (if 1 ≤ k + 3 then Nat.choose a (k + 3 - 1) else 0) +
      (if 1 ≤ k + 3 then Nat.choose b (k + 3 - 1) else 0) +
      (if k + 3 = 2 then 1 else 0) - (if k + 3 = 2 then 1 else 0)
    rw [if_pos (by omega : 1 ≤ k + 3), if_pos (by omega : 1 ≤ k + 3),
      if_neg (by omega : ¬(k + 3:ℕ) = 2), show k + 3 - 1 = k + 2 from by omega]
    omega

/-- The double-star sequence is log-concave. -/
theorem dsSeq_logConcave (a b : ℕ) : LogConcave (dsSeq a b) := by
  rw [dsSeq_eq]
  exact logConcave_sub_two (hSeq_lc a b) (hSeq_hkey a b)

/-- Zeros of `dsSeq` are upward-closed. -/
theorem dsSeq_zeros (a b : ℕ) :
    ∀ k, dsSeq a b k = 0 → ∀ j, k ≤ j → dsSeq a b j = 0 := by
  intro k hk j hkj
  match k with
  | 0 => exact (Nat.one_ne_zero hk).elim
  | 1 =>
    have hk' : Nat.choose (a + b) 1 + Nat.choose a 0 + Nat.choose b 0 = 0 := hk
    simp [Nat.choose_zero_right] at hk'
  | k + 2 =>
    have hk' : Nat.choose (a + b) (k + 2) + Nat.choose a (k + 1) +
        Nat.choose b (k + 1) = 0 := hk
    have hcb : Nat.choose b (k + 1) = 0 := (Nat.add_eq_zero_iff.mp hk').2
    have hca : Nat.choose a (k + 1) = 0 := (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hk').1).2
    have hcn : Nat.choose (a + b) (k + 2) = 0 := (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hk').1).1
    have hn : a + b < k + 2 := Nat.choose_eq_zero_iff.mp hcn
    have ha : a < k + 1 := Nat.choose_eq_zero_iff.mp hca
    have hb : b < k + 1 := Nat.choose_eq_zero_iff.mp hcb
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    show Nat.choose (a + b) (j' + 2) + Nat.choose a (j' + 1) +
      Nat.choose b (j' + 1) = 0
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]

/-- `dsSeq` is eventually zero. -/
theorem dsSeq_fin (a b : ℕ) : ∃ N, ∀ j, N ≤ j → dsSeq a b j = 0 := by
  refine ⟨a + b + 2, fun j hj => ?_⟩
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
  show Nat.choose (a + b) (j' + 2) + Nat.choose a (j' + 1) +
    Nat.choose b (j' + 1) = 0
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)]

/-- The double-star independence sequence is unimodal. -/
theorem dsSeq_unimodal (a b : ℕ) : Unimodal (dsSeq a b) :=
  unimodal_of_logConcave (dsSeq a b) (dsSeq_logConcave a b) (dsSeq_zeros a b)
    (dsSeq_fin a b)

/-- THEOREM: independence-set counts of every double star are unimodal. -/
theorem doubleStar_unimodal (a b : ℕ) :
    Unimodal (fun k => indCount (doubleStar a b) k) := by
  have hfun : (fun k => indCount (doubleStar a b) k) = dsSeq a b := by
    funext k
    match k with
    | 0 => exact indCount_zero _
    | k + 1 => exact indCount_doubleStar a b k
  rw [hfun]
  exact dsSeq_unimodal a b
