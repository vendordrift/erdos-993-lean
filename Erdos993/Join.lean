import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Common
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Erdos993.HardCore

/-!
# The join: B2, B7, B8, and the window from R221A

Ported from the Palomar project's `Ceiling/Join.lean` (AI-generated, unrefereed), rechecked by
the Lean kernel on our toolchain (v4.36.0).

Proved here:
* **B2** (`Join.hardCoreMean_mul_le`, `Join.hardCoreMean_one_third_le`): `μ_F(t)(1 + t) ≤ n t`
  for every activity `t ≥ 0`, hence `μ_F(1/3) ≤ n/4`.  Local LYM for the down-closed family of
  independent sets (Mathlib's `Finset.card_mul_le_card_shadow_mul`).
* **B7** (`Join.hB_le`): the first mode of `B_F = (1 + 2x)^ν (1 + x)^(n − 2ν)` is at most
  `⌈(3n − 2ν)/6⌉`, via the Euler identity and induction (`Join.bc_succ_le`).
* **B8** (`Join.exists_activity_near`): every rank `k` with `⌈n/4⌉ ≤ k ≤ h_B` lies within
  distance less than 1 of `μ_F(t)` for some `t ∈ [1/3, 7/3]`, given the occupation bound B5.

Result: `ceiling_of_R221A : R221A → OccupationAt73 → CeilingStatement 8400000`.  With B5
formalized, the ceiling in Lean would rest on R221A alone.
-/

namespace Erdos993

open Finset Polynomial

namespace Join

/-- Coefficients of `(1 + 2x)^ν (1 + x)^m`. -/
noncomputable def bc (ν m k : ℕ) : ℕ := (((1 + 2 * X : ℕ[X]) ^ ν) * (1 + X) ^ m).coeff k

/-- The Euler-operator identity `(ν + m) f = x f' + ν f_A + m f_B`. -/
theorem euler_identity (ν m : ℕ) :
    ((ν + m : ℕ) : ℕ[X]) * ((1 + 2 * X) ^ ν * (1 + X) ^ m) =
      X * derivative ((1 + 2 * X : ℕ[X]) ^ ν * (1 + X) ^ m) +
        (ν : ℕ[X]) * ((1 + 2 * X) ^ (ν - 1) * (1 + X) ^ m) +
        (m : ℕ[X]) * ((1 + 2 * X) ^ ν * (1 + X) ^ (m - 1)) := by
  rw [derivative_mul, derivative_pow, derivative_pow]
  have h1 : derivative (1 + 2 * X : ℕ[X]) = 2 := by
    rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_X]
    simp
  have h2 : derivative (1 + X : ℕ[X]) = 1 := by
    rw [derivative_add, derivative_one, zero_add, derivative_X]
  rw [h1, h2]
  rcases ν with _ | ν <;> rcases m with _ | m
  · simp
  · simp only [Nat.cast_zero, map_zero, zero_mul, pow_zero, one_mul, zero_add, Nat.add_sub_cancel,
      pow_succ, map_natCast]
    push_cast
    ring
  · simp only [Nat.cast_zero, map_zero, zero_mul, pow_zero, mul_one, add_zero, Nat.add_sub_cancel,
      pow_succ, map_natCast]
    push_cast
    ring
  · simp only [Nat.add_sub_cancel, pow_succ, map_natCast]
    push_cast
    ring

theorem coeff_natCast_mul' (n : ℕ) (p : ℕ[X]) (k : ℕ) : ((n : ℕ[X]) * p).coeff k = n * p.coeff k := by
  rw [← map_natCast (C : ℕ →+* ℕ[X]) n, coeff_C_mul]
  simp

theorem coeff_X_mul_derivative (p : ℕ[X]) (k : ℕ) : (X * derivative p).coeff k = k * p.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    simp only [Nat.cast_id]
    ring

/-- The coefficient form: `(ν + m) b_k = k b_k + ν b^A_k + m b^B_k`. -/
theorem bc_euler (ν m k : ℕ) :
    (ν + m) * bc ν m k = k * bc ν m k + ν * bc (ν - 1) m k + m * bc ν (m - 1) k := by
  have h := congrArg (fun p : ℕ[X] => p.coeff k) (euler_identity ν m)
  simp only [coeff_add, coeff_natCast_mul', coeff_X_mul_derivative] at h
  unfold bc
  exact h

theorem coeff_one_add_two_X_mul (p : ℕ[X]) (k : ℕ) :
    ((1 + 2 * X) * p).coeff (k + 1) = p.coeff (k + 1) + 2 * p.coeff k := by
  have h : (1 + 2 * X : ℕ[X]) * p = p + ((2 : ℕ) : ℕ[X]) * (X * p) := by push_cast; ring
  rw [h, coeff_add, coeff_natCast_mul', coeff_X_mul]

theorem coeff_one_add_X_mul (p : ℕ[X]) (k : ℕ) :
    ((1 + X) * p).coeff (k + 1) = p.coeff (k + 1) + p.coeff k := by
  have h : (1 + X : ℕ[X]) * p = p + X * p := by ring
  rw [h, coeff_add, coeff_X_mul]

theorem bc_succ_left (ν m k : ℕ) : bc (ν + 1) m (k + 1) = bc ν m (k + 1) + 2 * bc ν m k := by
  unfold bc
  rw [pow_succ', mul_assoc, coeff_one_add_two_X_mul]

theorem bc_succ_right (ν m k : ℕ) : bc ν (m + 1) (k + 1) = bc ν m (k + 1) + bc ν m k := by
  unfold bc
  have h : ((1 + 2 * X : ℕ[X]) ^ ν) * (1 + X) ^ (m + 1) =
      (1 + X) * ((1 + 2 * X) ^ ν * (1 + X) ^ m) := by
    ring
  rw [h, coeff_one_add_X_mul]

theorem bc_zero_zero (k : ℕ) : bc 0 0 (k + 1) = 0 := by
  unfold bc
  simp [Polynomial.coeff_one]

/-- **Mean–mode bound for `B_F` (lemma B7, integer form).** -/
theorem bc_succ_le (ν m k : ℕ) (hk : 4 * ν + 3 * m ≤ 6 * k) : bc ν m (k + 1) ≤ bc ν m k := by
  induction h : ν + m using Nat.strong_induction_on generalizing ν m k with
  | _ N ih =>
  have hA : ν * bc ν m (k + 1) = ν * (bc (ν - 1) m (k + 1) + 2 * bc (ν - 1) m k) := by
    rcases ν with _ | ν
    · simp
    · rw [bc_succ_left]; rfl
  have hB : m * bc ν m (k + 1) = m * (bc ν (m - 1) (k + 1) + bc ν (m - 1) k) := by
    rcases m with _ | m
    · simp
    · rw [bc_succ_right]; rfl
  have hIA : ν * bc (ν - 1) m (k + 1) ≤ ν * bc (ν - 1) m k := by
    rcases ν with _ | ν
    · simp
    · exact Nat.mul_le_mul_left _ (ih (ν + m) (by omega) ν m k (by omega) rfl)
  have hIB : m * bc ν (m - 1) (k + 1) ≤ m * bc ν (m - 1) k := by
    rcases m with _ | m
    · simp
    · exact Nat.mul_le_mul_left _ (ih (ν + m) (by omega) ν m k (by omega) rfl)
  have he := bc_euler ν m k
  have hmul : 6 * (ν + m) * bc ν m k ≤ (2 * ν + 3 * m + 6 * k) * bc ν m k :=
    Nat.mul_le_mul_right _ (by omega)
  rcases Nat.eq_zero_or_pos (2 * ν + 3 * m) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : ν = 0 ∧ m = 0 := by omega
    rw [bc_zero_zero]
    exact Nat.zero_le _
  · apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith

/-- A sequence that is nonincreasing from index `c` on has its first mode at most `c`. -/
theorem firstMode_le_of_antitone_from {b : ℕ → ℕ} {c : ℕ} (h : ∀ j, c ≤ j → b (j + 1) ≤ b j) :
    firstMode b ≤ c := by
  classical
  have hdec : ∀ i, b (c + i) ≤ b c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact (h (c + i) (by omega)).trans ih
  obtain ⟨m0, hm0, hmax⟩ := (Finset.range (c + 1)).exists_max_image b ⟨0, by simp⟩
  have hall : ∀ j, b j ≤ b m0 := by
    intro j
    by_cases hj : j ≤ c
    · exact hmax j (by simp; omega)
    · obtain ⟨i, rfl⟩ : ∃ i, j = c + i := ⟨j - c, by omega⟩
      exact (hdec i).trans (hmax c (by simp))
  have hex : ∃ m, ∀ j, b j ≤ b m := ⟨m0, hall⟩
  unfold firstMode
  rw [dif_pos hex]
  simp only [Finset.mem_range] at hm0
  exact (Nat.find_min' hex hall).trans (by omega)

/-- A matching has at most `n / 2` edges: `2 ν ≤ n`. -/
theorem two_mul_matchingNumber_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * matchingNumber G ≤ n := by
  classical
  obtain ⟨M, hM, hMcard, hMfin, hMdisj⟩ := Ceiling.matchingNumber_mem G
  rw [← hMcard, Set.ncard_eq_toFinset_card M hMfin]
  have hcard : ∀ e ∈ hMfin.toFinset, e.toFinset.card = 2 := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM he))
  have hdisj : (hMfin.toFinset : Set (Sym2 (Fin n))).PairwiseDisjoint (fun e => e.toFinset) := by
    intro e he f hf hef
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he hf
    rw [Function.onFun, Finset.disjoint_left]
    intro v hve hvf
    rw [Sym2.mem_toFinset] at hve hvf
    exact hMdisj he hf hef v hve hvf
  have h1 := Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul] at h1
  have h2 : (hMfin.toFinset.biUnion (fun e => e.toFinset)).card ≤ n := by
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  omega

/-- **Lemma B7:** `h_B ≤ ⌈(3n − 2ν)/6⌉`. -/
theorem hB_le (F : FiniteForest) : hB F ≤ (3 * F.n - 2 * matchingNumber F.graph + 5) / 6 := by
  apply firstMode_le_of_antitone_from
  intro j hj
  have h2 := two_mul_matchingNumber_le F.graph
  exact bc_succ_le _ _ _ (by omega)

/-! ## B2: the marginal bound `μ_F(λ) ≤ nλ/(1+λ)` -/

/-- Local LYM for independent sets: `(k+1) i_{k+1} ≤ (n − k) i_k` in any graph on `n` vertices. -/
theorem succ_mul_indCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (k + 1) * indCount G (k + 1) ≤ (Fintype.card V - k) * indCount G k := by
  classical
  have hsized : ((univ.filter (fun s : Finset V => s.card = k + 1 ∧ G.IsIndepSet s) :
      Finset (Finset V)) : Set (Finset V)).Sized (k + 1) := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    exact hs.2.1
  have hlym := Finset.card_mul_le_card_shadow_mul hsized
  have hsh : (univ.filter (fun s : Finset V => s.card = k + 1 ∧ G.IsIndepSet s)).shadow ⊆
      univ.filter (fun s : Finset V => s.card = k ∧ G.IsIndepSet s) := by
    intro t ht
    rw [Finset.mem_shadow_iff] at ht
    obtain ⟨s, hs, a, ha, rfl⟩ := ht
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨-, hcard, hindep⟩ := hs
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem ha, hcard]
      rfl
    · exact Set.Pairwise.mono (Finset.coe_subset.2 (Finset.erase_subset a s)) hindep
  have h1 := Finset.card_le_card hsh
  unfold indCount
  calc (k + 1) * (univ.filter (fun s : Finset V => s.card = k + 1 ∧ G.IsIndepSet s)).card
      = (univ.filter (fun s : Finset V => s.card = k + 1 ∧ G.IsIndepSet s)).card * (k + 1) := by
        ring
    _ ≤ ((univ.filter (fun s : Finset V => s.card = k + 1 ∧ G.IsIndepSet s)).shadow).card *
          (Fintype.card V - (k + 1) + 1) := hlym
    _ ≤ (univ.filter (fun s : Finset V => s.card = k ∧ G.IsIndepSet s)).card *
          (Fintype.card V - k) := by
        rcases Nat.lt_or_ge k (Fintype.card V) with hk | hk
        · have hkk : Fintype.card V - (k + 1) + 1 = Fintype.card V - k := by omega
          rw [hkk]
          exact Nat.mul_le_mul_right _ h1
        · have hkk : Fintype.card V - (k + 1) + 1 = 1 := by omega
          rw [hkk, mul_one]
          have hempty : (univ.filter (fun s : Finset V => s.card = k + 1 ∧
              G.IsIndepSet s)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s hs
            rw [Finset.mem_filter] at hs
            have hcu := Finset.card_le_univ s
            rw [hs.2.1] at hcu
            omega
          rw [hempty, Finset.shadow_empty, Finset.card_empty]
          exact Nat.zero_le _
    _ = (Fintype.card V - k) * (univ.filter (fun s : Finset V => s.card = k ∧
          G.IsIndepSet s)).card := by ring

theorem succ_mul_independenceCount_le (F : FiniteForest) (k : ℕ) :
    (k + 1) * independenceCount F (k + 1) ≤ (F.n - k) * independenceCount F k := by
  classical
  have h := succ_mul_indCount_le F.graph k
  rw [Fintype.card_fin] at h
  rw [independenceCount_eq, independenceCount_eq]
  exact h

theorem independenceCount_zero (F : FiniteForest) : independenceCount F 0 = 1 := by
  classical
  rw [independenceCount_eq]
  exact indCount_zero _

theorem one_le_partitionFn (F : FiniteForest) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ partitionFn F t := by
  unfold partitionFn
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, independenceCount_zero, Nat.cast_one]
  have hnn : 0 ≤ ∑ k ∈ range F.n, (independenceCount F (k + 1) : ℝ) * t ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- **Lemma B2:** `μ_F(t) (1 + t) ≤ n t` for every activity `t ≥ 0`. -/
theorem hardCoreMean_mul_le (F : FiniteForest) {t : ℝ} (ht : 0 ≤ t) :
    hardCoreMean F t * (1 + t) ≤ F.n * t := by
  have hZ := one_le_partitionFn F ht
  set S0 := partitionFn F t with hS0
  set S1 := ∑ k ∈ range (F.n + 1), (k : ℝ) * (independenceCount F k : ℝ) * t ^ k with hS1
  have key : S1 ≤ t * (F.n * S0 - S1) := by
    have e1 : S1 = ∑ k ∈ range F.n, ((k + 1 : ℕ) : ℝ) * (independenceCount F (k + 1) : ℝ) *
        t ^ (k + 1) := by
      rw [hS1, Finset.sum_range_succ']
      simp
    have e2 : t * (F.n * S0 - S1) =
        ∑ k ∈ range F.n, ((F.n - k : ℕ) : ℝ) * (independenceCount F k : ℝ) * t ^ (k + 1) := by
      rw [hS0, hS1, partitionFn, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_range_succ]
      have hlast : t * (↑F.n * ((independenceCount F F.n : ℝ) * t ^ F.n) -
          (F.n : ℝ) * (independenceCount F F.n : ℝ) * t ^ F.n) = 0 := by ring
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Nat.cast_sub hk.le]
      ring
    rw [e2, e1]
    refine Finset.sum_le_sum fun k hk => ?_
    have hc := succ_mul_independenceCount_le F k
    have hc' : ((k + 1 : ℕ) : ℝ) * (independenceCount F (k + 1) : ℝ) ≤
        ((F.n - k : ℕ) : ℝ) * (independenceCount F k : ℝ) := by
      exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have hmean : hardCoreMean F t = S1 / S0 := rfl
  rw [hmean, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- `μ_F(1/3) ≤ n/4`. -/
theorem hardCoreMean_one_third_le (F : FiniteForest) : hardCoreMean F (1 / 3) ≤ F.n / 4 := by
  have h := hardCoreMean_mul_le F (t := 1 / 3) (by norm_num)
  linarith

/-! ## B8: the join -/

theorem continuousOn_hardCoreMean (F : FiniteForest) :
    ContinuousOn (hardCoreMean F) (Set.Ici 0) := by
  have hnum : Continuous fun t : ℝ =>
      ∑ k ∈ range (F.n + 1), (k : ℝ) * (independenceCount F k : ℝ) * t ^ k := by
    fun_prop
  have hden : Continuous (partitionFn F) := by
    unfold partitionFn
    fun_prop
  exact hnum.continuousOn.div hden.continuousOn fun t ht =>
    (lt_of_lt_of_le one_pos (one_le_partitionFn F ht)).ne'

/-- **Lemma B8 (the join, corrected form):** every window rank lies within distance less than
one of the hard-core mean at some activity in `[1/3, 7/3]`. -/
theorem exists_activity_near (hocc : OccupationAt73) (F : FiniteForest) (k : ℕ)
    (hk1 : (F.n + 3) / 4 ≤ k) (hk2 : k ≤ hB F) :
    ∃ t : ℝ, 1 / 3 ≤ t ∧ t ≤ 7 / 3 ∧ |(k : ℝ) - hardCoreMean F t| < 1 := by
  by_cases hkμ : (k : ℝ) ≤ hardCoreMean F (7 / 3)
  · have hn4 : (F.n : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : F.n ≤ 4 * k)
    have hlow : hardCoreMean F (1 / 3) ≤ k := by
      have h13 := hardCoreMean_one_third_le F
      linarith
    have hcont : ContinuousOn (hardCoreMean F) (Set.Icc (1 / 3) (7 / 3)) :=
      (continuousOn_hardCoreMean F).mono fun t ht => le_trans (by norm_num) ht.1
    obtain ⟨t, ⟨ht1, ht2⟩, hteq⟩ :=
      intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 7 / 3) hcont ⟨hlow, hkμ⟩
    exact ⟨t, ht1, ht2, by rw [hteq, sub_self, abs_zero]; norm_num⟩
  · push Not at hkμ
    refine ⟨7 / 3, by norm_num, le_refl _, ?_⟩
    have hB7 := hB_le F
    have h2 := two_mul_matchingNumber_le F.graph
    have hk6 : 6 * k + 2 * matchingNumber F.graph ≤ 3 * F.n + 5 := by omega
    have hk6R : (6 * k + 2 * matchingNumber F.graph : ℝ) ≤ 3 * F.n + 5 := by exact_mod_cast hk6
    have hocc' := hocc F
    have hcc : (0 : ℝ) ≤ (numComponents F : ℝ) / 7 := by positivity
    unfold matchingEnvelopeMean at hocc'
    rw [abs_lt]
    constructor <;> linarith

end Join

open Join

/-- **R221's window from R221A and B5.** -/
theorem r221Window_of_R221A (hA : R221A) (hocc : OccupationAt73) : R221Window := by
  intro F hn k hk1 hk2
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨t, ht1, ht2, hclose⟩ := exists_activity_near hocc F k hk1 hk2
  obtain ⟨h1, h2, h3, hcurv⟩ := hA F hn t ht1 ht2 k hk_pos hclose
  refine ⟨h1, h2, h3, ?_⟩
  have hexp : 1 ≤ Real.exp (1 / (1650 * (F.n : ℝ))) := Real.one_le_exp (by positivity)
  have hP : (0 : ℝ) ≤ (independenceCount F (k - 1) : ℝ) * (independenceCount F (k + 1) : ℝ) := by
    positivity
  have hlt : ((independenceCount F (k - 1) * independenceCount F (k + 1) : ℕ) : ℝ) <
      ((independenceCount F k * independenceCount F k : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hlt

/-- **The ceiling from R221A and the occupation bound B5.** -/
theorem ceiling_of_R221A (hA : R221A) (hocc : OccupationAt73) : CeilingStatement 8400000 :=
  ceiling_of_R221Window (r221Window_of_R221A hA hocc)

end Erdos993
