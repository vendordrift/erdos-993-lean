import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push
import Erdos993.Star
import Erdos993.LogConcave

/-!
# Unimodality of the independence sequence of the path graph

The number of independent sets of size `k` in the path on `n` vertices is
`g(n,k) = C(n+1-k, k)`. We prove the sequence `k ↦ g(n,k)` is unimodal.

Proof idea: the ratio identity
`g(k+1) * (k+1) * (n+1-k) = g(k) * (n+1-2k) * (n-2k)`
implies the "decrease" predicate `g(k+1) ≤ g(k)` is upward closed, so the
sequence increases strictly up to the first decrease index and never
increases afterwards.
-/

/-- Independent-set counts of the path on `n` vertices: `g(n,k) = C(n+1-k, k)`. -/
def pathSeq (n k : ℕ) : ℕ := Nat.choose (n + 1 - k) k

/-- The key ratio identity (in ℕ, no division). -/
theorem pathSeq_succ_mul (n k : ℕ) (h : k ≤ n) :
    pathSeq n (k + 1) * (k + 1) * (n + 1 - k) =
      pathSeq n k * (n + 1 - 2 * k) * (n - 2 * k) := by
  have e1 : n + 1 - (k + 1) = n - k := by omega
  have e2 : n - k + 1 = n + 1 - k := by omega
  have e3 : n - k - k = n - 2 * k := by omega
  have e4 : n + 1 - k - k = n + 1 - 2 * k := by omega
  unfold pathSeq
  rw [e1, Nat.choose_succ_right_eq, e3]
  have key := Nat.choose_mul_succ_eq (n - k) k
  rw [e2, e4] at key
  calc Nat.choose (n - k) k * (n - 2 * k) * (n + 1 - k)
      = (Nat.choose (n - k) k * (n + 1 - k)) * (n - 2 * k) := by ring
    _ = (Nat.choose (n + 1 - k) k * (n + 1 - 2 * k)) * (n - 2 * k) := by rw [key]
    _ = Nat.choose (n + 1 - k) k * (n + 1 - 2 * k) * (n - 2 * k) := by ring

/-- Above the support the counts vanish. -/
theorem pathSeq_eq_zero (n k : ℕ) (h : n + 1 < 2 * k) : pathSeq n k = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- The arithmetic heart of the ratio comparison: with `u = n - 2k ≥ 1`,
`(u-1)(u-2)·(k+1)(u+k+1) ≤ (u+1)u·(k+2)(u+k)`. -/
theorem aux_cmp (k u : ℕ) (hu1 : 1 ≤ u) :
    (u - 1) * (u - 2) * ((k + 1) * (u + k + 1)) ≤ (u + 1) * u * ((k + 2) * (u + k)) := by
  have h1 : (u - 1) * (u - 2) ≤ (u + 1) * u := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (k + 1) * (u + k + 1) ≤ (k + 2) * (u + k) := by
    have g : ∀ w : ℕ, 1 ≤ w →
        (k + 2) * (w + k) = (k + 1) * (w + k + 1) + (w - 1) := by
      intro w hw
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hw
      rw [Nat.add_sub_cancel_left]
      ring
    have hid := g u hu1
    omega
  exact Nat.mul_le_mul h1 h2

/-- The decrease predicate is upward closed: once `g` stops increasing it never
increases again. -/
theorem pathSeq_anti_of_anti (n k : ℕ) (h : pathSeq n (k + 1) ≤ pathSeq n k) :
    pathSeq n (k + 2) ≤ pathSeq n (k + 1) := by
  by_cases hz : pathSeq n (k + 1) = 0
  · have hlt : n + 1 < 2 * (k + 1) := by
      by_contra hc
      push_neg at hc
      have hpos : 0 < Nat.choose (n + 1 - (k + 1)) (k + 1) := Nat.choose_pos (by omega)
      unfold pathSeq at hz
      omega
    rw [pathSeq_eq_zero n (k + 2) (by omega)]
    exact Nat.zero_le _
  · have hpos : 0 < pathSeq n (k + 1) := Nat.pos_of_ne_zero hz
    have hrange : 2 * k + 1 ≤ n := by
      by_contra hc
      push_neg at hc
      exact hz (pathSeq_eq_zero n (k + 1) (by omega))
    have r1 := pathSeq_succ_mul n k (by omega)
    have r2 := pathSeq_succ_mul n (k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 from rfl] at r2
    set u := n - 2 * k with hu
    have hu1 : 1 ≤ u := by omega
    have eA : n + 1 - k = u + k + 1 := by omega
    have eB : n + 1 - 2 * k = u + 1 := by omega
    have eD : n + 1 - 2 * (k + 1) = u - 1 := by omega
    have eE : n - 2 * (k + 1) = u - 2 := by omega
    have eF : n + 1 - (k + 1) = u + k := by omega
    rw [eA, eB] at r1
    rw [eD, eE, eF] at r2
    -- r1 : f1 * (k+1) * (u+k+1) = f0 * (u+1) * u
    -- r2 : f2 * (k+2) * (u+k)   = f1 * (u-1) * (u-2)
    have hcmp := aux_cmp k u hu1
    have hK : 0 < (k + 2) * (u + k) * ((k + 1) * (u + k + 1)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    have key : pathSeq n (k + 2) * ((k + 2) * (u + k) * ((k + 1) * (u + k + 1))) ≤
        pathSeq n (k + 1) * ((k + 2) * (u + k) * ((k + 1) * (u + k + 1))) := by
      calc pathSeq n (k + 2) * ((k + 2) * (u + k) * ((k + 1) * (u + k + 1)))
          = (pathSeq n (k + 1) * (u - 1) * (u - 2)) * ((k + 1) * (u + k + 1)) := by
            rw [show pathSeq n (k + 2) * ((k + 2) * (u + k) * ((k + 1) * (u + k + 1)))
                = (pathSeq n (k + 2) * (k + 2) * (u + k)) * ((k + 1) * (u + k + 1))
              from by ring, r2]
        _ ≤ (pathSeq n k * (u - 1) * (u - 2)) * ((k + 1) * (u + k + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)
        _ ≤ (pathSeq n k * ((u + 1) * u)) * ((k + 2) * (u + k)) := by
            rw [show (pathSeq n k * (u - 1) * (u - 2)) * ((k + 1) * (u + k + 1))
                = pathSeq n k * ((u - 1) * (u - 2) * ((k + 1) * (u + k + 1))) from by ring,
              show (pathSeq n k * ((u + 1) * u)) * ((k + 2) * (u + k))
                = pathSeq n k * (((u + 1) * u) * ((k + 2) * (u + k))) from by ring]
            exact Nat.mul_le_mul (Nat.le_refl _) hcmp
        _ = pathSeq n (k + 1) * ((k + 2) * (u + k) * ((k + 1) * (u + k + 1))) := by
            rw [show (pathSeq n k * ((u + 1) * u)) * ((k + 2) * (u + k))
                = (pathSeq n k * (u + 1) * u) * ((k + 2) * (u + k)) from by ring, ← r1]
            ring
    exact Nat.le_of_mul_le_mul_right key hK

/-- The decrease predicate: the sequence stops increasing at `k`. -/
def pathSeqDecr (n k : ℕ) : Prop := pathSeq n (k + 1) ≤ pathSeq n k

/-- **Unimodality of the independence sequence of the path.** -/
theorem pathSeq_unimodal (n : ℕ) : Unimodal (pathSeq n) := by
  classical
  have hdec : ∀ k, pathSeqDecr n k → pathSeqDecr n (k + 1) :=
    fun k hk => pathSeq_anti_of_anti n k hk
  have hex : ∃ k, pathSeqDecr n k := by
    refine ⟨n, ?_⟩
    show pathSeq n (n + 1) ≤ pathSeq n n
    rw [pathSeq_eq_zero n (n + 1) (by omega)]
    exact Nat.zero_le _
  set m := Nat.find hex with hmdef
  have hm : pathSeqDecr n m := Nat.find_spec hex
  have hmin : ∀ j, j < m → ¬ pathSeqDecr n j := fun j hj => Nat.find_min hex hj
  have hup : ∀ k, k ≤ m → ∀ i, i ≤ k → pathSeq n i ≤ pathSeq n k := by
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
      · have hstep : pathSeq n k < pathSeq n (k + 1) := Nat.not_le.mp (hmin k (by omega))
        exact (ih (by omega) i hik).trans (le_of_lt hstep)
      · have e : i = k + 1 := by omega
        subst e
        exact le_rfl
  have hdall : ∀ j, m ≤ j → pathSeqDecr n j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hm
    | succ j hj ih => exact hdec j ih
  have hdown : ∀ j, m ≤ j → ∀ i, m ≤ i → i ≤ j → pathSeq n j ≤ pathSeq n i := by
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
      · have hstep : pathSeq n (j + 1) ≤ pathSeq n j := hdall j (by omega)
        exact hstep.trans (ih (by omega) i hiM (by omega))
  exact ⟨m,
    fun i j hij hjm => hup j hjm i hij,
    fun i j hmi hij => hdown j (le_trans hmi hij) i hmi hij⟩

/-- The path independence sequence is log-concave (stronger than unimodal). -/
theorem pathSeq_logConcave (n : ℕ) : LogConcave (pathSeq n) := by
  intro k
  by_cases hz : pathSeq n (k + 1) = 0
  · have hlt : n + 1 < 2 * (k + 1) := by
      by_contra hc
      push Not at hc
      have hpos : 0 < Nat.choose (n + 1 - (k + 1)) (k + 1) := Nat.choose_pos (by omega)
      unfold pathSeq at hz
      omega
    rw [pathSeq_eq_zero n (k + 2) (by omega), Nat.mul_zero]
    exact Nat.zero_le _
  · have hpos : 0 < pathSeq n (k + 1) := Nat.pos_of_ne_zero hz
    have hrange : 2 * k + 1 ≤ n := by
      by_contra hc
      push Not at hc
      exact hz (pathSeq_eq_zero n (k + 1) (by omega))
    have r1 := pathSeq_succ_mul n k (by omega)
    have r2 := pathSeq_succ_mul n (k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 from rfl] at r2
    set u := n - 2 * k with hu
    have hu1 : 1 ≤ u := by omega
    have eA : n + 1 - k = u + k + 1 := by omega
    have eB : n + 1 - 2 * k = u + 1 := by omega
    have eD : n + 1 - 2 * (k + 1) = u - 1 := by omega
    have eE : n - 2 * (k + 1) = u - 2 := by omega
    have eF : n + 1 - (k + 1) = u + k := by omega
    rw [eA, eB] at r1
    rw [eD, eE, eF] at r2
    have hcmp := aux_cmp k u hu1
    have hAB : 0 < (k + 1) * (u + k + 1) * ((k + 2) * (u + k)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    have key : (pathSeq n k * pathSeq n (k + 2)) * ((k + 1) * (u + k + 1) * ((k + 2) * (u + k))) ≤
        (pathSeq n (k + 1) * pathSeq n (k + 1)) * ((k + 1) * (u + k + 1) * ((k + 2) * (u + k))) := by
      calc (pathSeq n k * pathSeq n (k + 2)) * ((k + 1) * (u + k + 1) * ((k + 2) * (u + k)))
          = (pathSeq n k * pathSeq n (k + 1)) * ((u - 1) * (u - 2) * ((k + 1) * (u + k + 1))) := by
            rw [show (pathSeq n k * pathSeq n (k + 2)) * ((k + 1) * (u + k + 1) * ((k + 2) * (u + k)))
                = (pathSeq n k * ((k + 1) * (u + k + 1))) * (pathSeq n (k + 2) * (k + 2) * (u + k))
              from by ring, r2]
            ring
        _ ≤ (pathSeq n k * pathSeq n (k + 1)) * ((u + 1) * u * ((k + 2) * (u + k))) :=
            Nat.mul_le_mul (Nat.le_refl _) hcmp
        _ = (pathSeq n (k + 1) * pathSeq n (k + 1)) * ((k + 1) * (u + k + 1) * ((k + 2) * (u + k))) := by
            rw [show (pathSeq n k * pathSeq n (k + 1)) * ((u + 1) * u * ((k + 2) * (u + k)))
                = (pathSeq n k * (u + 1) * u) * (pathSeq n (k + 1) * ((k + 2) * (u + k)))
              from by ring, ← r1]
            ring
    exact Nat.le_of_mul_le_mul_right key hAB

/-- The path independence sequence is unimodal: alternative proof via log-concavity. -/
theorem pathSeq_unimodal' (n : ℕ) : Unimodal (pathSeq n) :=
  unimodal_of_logConcave (pathSeq n) (pathSeq_logConcave n)
    (fun k hk j hkj => by
      have hlt : n + 1 < 2 * k := by
        by_contra hc
        push Not at hc
        have hpos : 0 < Nat.choose (n + 1 - k) k := Nat.choose_pos (by omega)
        unfold pathSeq at hk
        omega
      exact pathSeq_eq_zero n j (by omega))
    ⟨n + 1, fun j hj => pathSeq_eq_zero n j (by omega)⟩
