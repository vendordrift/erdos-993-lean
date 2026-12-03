
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Erdos993.HardCore

/-!
# The analytic route for forests with at least 61 vertices: shared definitions


This file fixes the interface between the parts of the analytic route; it contains definitions only.

Sources: T. Zhang, *Exact Certificates for Unimodality of Forest Independence Polynomials*,
v1.1, equations (45)–(46) (the conditional binomial mixture over a maximum-weight independent set);
the notes T1 (the no-valley lemma) and
T23 (the forest inputs).

* `binom M q j` — the binomial point mass `b_M(j; q)`, zero outside `0 ≤ j ≤ M`.
* `Mixture ι` — a finite mixture of shifted binomials: states `σ ∈ S`, weights `w σ`, a free count
  `M σ` and a fixed count `Y σ`; conditionally on `σ` the size is `K = Y σ + Bin(M σ, q)`, so
  `P(K = i) = ∑_σ w σ · b_{M σ}(i − Y σ; q)` (`Mixture.prob`).
* `forestMixture F B t` — the hard-core model of the forest `F` at activity `t`, conditioned on its
  configuration `σ` on `C = Bᶜ`, for an independent set `B`: the states are the independent subsets
  `σ ⊆ C`, with weight `t^|σ| (1 + t)^(M σ) / Z_F(t)`, fixed count `Y σ = |σ|` and free count
  `M σ = #{b ∈ B : b has no neighbour in σ}`.
* `marginal`, `weightW` (`W = ∑_{b ∈ B} π_b`), `hardCoreVar` (`V = Var K`), `IsMaxWeight`.
* `delta q k M Y = k − Y − qM` (Zhang's `δ`), `kappa` (T1's valley kernel `κ = f_L/q + f_R/(1−q)`).
* `NoValleyAt` — the conclusion of T1 Theorem 6.1 for every mixture satisfying the moment inputs.
* `ExplicitThreshold` — T1's explicit threshold condition (Theorem 3.1 + Lemma 5.1 + Theorem 6.1,
  with the fibre lower bound `h` left abstract; T1 Props 4.2/4.3 are one way to supply it).
* `Profile`, the input propositions O1–O5 and `AnalyticInputs`: the open analytic content of the
  route, one proposition per open object.  O4 is the
  no-valley property itself (`ThresholdNoValley`); its bounded-`m` part is discharged by T1 from
  `ThresholdNumerics`.

Activity range: `InRange t ↔ 1/3 ≤ t ≤ 7/3`.  The top activity is `7/3` (open object O6, option (b):
the package's B5 `occupationAt73`), so every input must hold on `[1/3, 7/3]`.
-/


namespace Erdos993.Analytic

open Finset

/-! ## Binomial point masses -/

/-- The binomial point mass `b_M(j; q) = C(M, j) q^j (1 − q)^(M − j)`, extended by zero outside
`0 ≤ j ≤ M`. -/
noncomputable def binom (M : ℕ) (q : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ (M : ℤ) then
    ((M.choose j.toNat : ℕ) : ℝ) * q ^ j.toNat * (1 - q) ^ (M - j.toNat)
  else 0

/-- The activity-to-probability map `q = t / (1 + t)`. -/
noncomputable def actQ (t : ℝ) : ℝ := t / (1 + t)

/-- Zhang's `δ = j − qM` with `j = k − Y`, at rank `k`. -/
noncomputable def delta (q : ℝ) (k : ℤ) (M Y : ℕ) : ℝ := (k : ℝ) - (Y : ℝ) - q * (M : ℝ)

/-- T1's valley kernel `κ(M, j) = f_L(M, j)/q + f_R(M, j)/(1 − q)`, with
`f_L = (1 − q) b_M(j) − q b_M(j − 1)` and `f_R = q b_M(j) − (1 − q) b_M(j + 1)`. -/
noncomputable def kappa (q : ℝ) (M : ℕ) (j : ℤ) : ℝ :=
  ((1 - q) * binom M q j - q * binom M q (j - 1)) / q +
    (q * binom M q j - (1 - q) * binom M q (j + 1)) / (1 - q)

/-! ## Finite binomial mixtures -/

/-- A finite mixture of shifted binomials.  Conditionally on the state `σ`, the size is
`K = Y σ + Bin(M σ, q)`. -/
structure Mixture (ι : Type*) where
  /-- the states -/
  S : Finset ι
  /-- the weight of a state -/
  w : ι → ℝ
  /-- the free count (number of free binomial trials) -/
  M : ι → ℕ
  /-- the fixed count -/
  Y : ι → ℕ

namespace Mixture

variable {ι : Type*} (X : Mixture ι)

/-- The weights form a probability distribution on the states. -/
def IsProb : Prop := (∀ σ ∈ X.S, 0 ≤ X.w σ) ∧ ∑ σ ∈ X.S, X.w σ = 1

/-- `E[g(M, Y)]`. -/
noncomputable def expect (g : ℕ → ℕ → ℝ) : ℝ := ∑ σ ∈ X.S, X.w σ * g (X.M σ) (X.Y σ)

/-- `P(K = i) = ∑_σ w σ · b_{M σ}(i − Y σ; q)`. -/
noncomputable def prob (q : ℝ) (i : ℤ) : ℝ :=
  ∑ σ ∈ X.S, X.w σ * binom (X.M σ) q (i - (X.Y σ : ℤ))

/-- `m = E M`. -/
noncomputable def meanM : ℝ := X.expect fun M _ => (M : ℝ)

/-- `Var M = E (M − m)²`. -/
noncomputable def varM : ℝ := X.expect fun M _ => ((M : ℝ) - X.meanM) ^ 2

/-- `P(M ≤ M')`. -/
noncomputable def cdfM (M' : ℕ) : ℝ := ∑ σ ∈ X.S with X.M σ ≤ M', X.w σ

/-- A weak valley of the law of `K` at rank `k`, in the tilted form: `(1 − q) P_k ≤ q P_{k−1}` and
`q P_k ≤ (1 − q) P_{k+1}` (for `P_i = c_i λ^i / Z` these say `c_k ≤ c_{k−1}` and `c_k ≤ c_{k+1}`). -/
def WeakValley (q : ℝ) (k : ℤ) : Prop :=
  (1 - q) * X.prob q k ≤ q * X.prob q (k - 1) ∧ q * X.prob q k ≤ (1 - q) * X.prob q (k + 1)

end Mixture

/-! ## The no-valley property and T1's explicit threshold -/

/-- **The conclusion of the no-valley lemma (T1 Theorem 6.1).**  Every probability mixture with
parameter `q`, `E M = m`, `E δ = 0` and `E δ² ≤ θ q(1 − q) m` at the rank `k`, `Var M ≤ D m` and
`P(M ≤ M') ≤ T M'` for `M' < M1` has no weak valley at `k`. -/
def NoValleyAt (q m θ D : ℝ) (T : ℕ → ℝ) (M1 : ℕ) : Prop :=
  ∀ (ι : Type) (X : Mixture ι) (k : ℤ), X.IsProb → X.meanM = m →
    X.expect (fun M Y => delta q k M Y) = 0 →
    X.expect (fun M Y => delta q k M Y ^ 2) ≤ θ * (q * (1 - q)) * m →
    X.varM ≤ D * m →
    (∀ M' : ℕ, M' < M1 → X.cdfM M' ≤ T M') →
    ¬ X.WeakValley q k

/-- **T1's explicit threshold condition** (T1 Theorem 3.1, Lemma 5.1 and Theorem 6.1, with the fibre
function `h` abstract).  There are a `δ²`-multiplier `ν > 0` (`a μ̃` in T1), a `δ`-multiplier `c`, a
fibre lower bound `h` (pointwise below `κ + cδ + νδ²`; T1 Props 4.2/4.3 supply one), a quadratic
minorant `π(M) = α + β(M − m) − γ(M − m)²` of `h` from `M1` on, and nonnegative nonincreasing tail
prices `S ≥ π − h` below `M1`, such that
`ν θ q(1 − q) m < α − γ D m − ∑_{M' < M1} S(M') (T(M') − T(M' − 1))` (with `T(−1) = 0`). -/
def ExplicitThreshold (q m θ D : ℝ) (T : ℕ → ℝ) (M1 : ℕ) : Prop :=
  ∃ (ν c α β γ : ℝ) (h S : ℕ → ℝ), 0 < ν ∧ 0 ≤ γ ∧
    (∀ (M : ℕ) (j : ℤ),
      h M ≤ kappa q M j + c * ((j : ℝ) - q * M) + ν * ((j : ℝ) - q * M) ^ 2) ∧
    (∀ M : ℕ, M1 ≤ M → α + β * ((M : ℝ) - m) - γ * ((M : ℝ) - m) ^ 2 ≤ h M) ∧
    (∀ M : ℕ, M < M1 → α + β * ((M : ℝ) - m) - γ * ((M : ℝ) - m) ^ 2 - h M ≤ S M) ∧
    (∀ M : ℕ, M < M1 → 0 ≤ S M) ∧
    (∀ M : ℕ, M + 1 < M1 → S (M + 1) ≤ S M) ∧
    ν * θ * (q * (1 - q)) * m <
      α - γ * D * m - ∑ M' ∈ range M1, S M' * (T M' - if M' = 0 then 0 else T (M' - 1))

/-- **T1's no-valley lemma in Lean form** (proved in `NoValley/Core.lean`): the explicit threshold condition
implies the no-valley property. -/
def T1Core : Prop :=
  ∀ (q m θ D : ℝ) (T : ℕ → ℝ) (M1 : ℕ), 0 < q → q < 1 →
    ExplicitThreshold q m θ D T M1 → NoValleyAt q m θ D T M1

/-! ## The hard-core model of a forest and its mixture over an independent set -/

variable (F : FiniteForest)

/-- The independent sets of `F`. -/
noncomputable def indepSets : Finset (Finset (Fin F.n)) := by
  classical
  exact univ.filter fun S : Finset (Fin F.n) => F.graph.IsIndepSet (S : Set (Fin F.n))

/-- The hard-core marginal `π_v(t) = P(v ∈ S)` at activity `t`. -/
noncomputable def marginal (t : ℝ) (v : Fin F.n) : ℝ := by
  classical
  exact (∑ S ∈ (indepSets F).filter (fun S => v ∈ S), t ^ S.card) / partitionFn F t

/-- Zhang's weight `W = ∑_{b ∈ B} π_b`. -/
noncomputable def weightW (t : ℝ) (B : Finset (Fin F.n)) : ℝ := ∑ b ∈ B, marginal F t b

/-- The variance `V = Var K` of the size of the hard-core set at activity `t`. -/
noncomputable def hardCoreVar (t : ℝ) : ℝ :=
  (∑ k ∈ range (F.n + 1),
      ((k : ℝ) - hardCoreMean F t) ^ 2 * (independenceCount F k : ℝ) * t ^ k) / partitionFn F t

/-- `B` is a maximum-weight independent set at activity `t` (Zhang's choice in (45)). -/
def IsMaxWeight (t : ℝ) (B : Finset (Fin F.n)) : Prop :=
  F.graph.IsIndepSet (B : Set (Fin F.n)) ∧
    ∀ B' : Finset (Fin F.n), F.graph.IsIndepSet (B' : Set (Fin F.n)) →
      weightW F t B' ≤ weightW F t B

/-- The free count `M(σ) = #{b ∈ B : b has no neighbour in σ}`. -/
noncomputable def freeCount (B σ : Finset (Fin F.n)) : ℕ := by
  classical
  exact (B.filter fun b => ∀ c ∈ σ, ¬ F.graph.Adj b c).card

/-- **The conditional binomial mixture (Zhang (45))** of the hard-core model of `F` at activity
`t`, relative to an independent set `B`: states are the independent subsets `σ` of `C = Bᶜ`, with
weight `t^|σ| (1 + t)^(M σ) / Z_F(t)`, `Y σ = |σ|` and `M σ = freeCount F B σ`. -/
noncomputable def forestMixture (B : Finset (Fin F.n)) (t : ℝ) : Mixture (Finset (Fin F.n)) := by
  classical
  exact
    { S := (univ \ B).powerset.filter fun σ => F.graph.IsIndepSet (σ : Set (Fin F.n))
      w := fun σ => t ^ σ.card * (1 + t) ^ freeCount F B σ / partitionFn F t
      M := freeCount F B
      Y := Finset.card }

/-- **The facts about the forest mixture that the assembly uses** (Zhang (45)–(46); PROVED ON PAPER;
proved in Lean in `HardCore/Mixture.lean`). -/
structure MixtureFacts : Prop where
  exists_maxWeight : ∀ (F : FiniteForest) (t : ℝ), 0 < t → ∃ B, IsMaxWeight F t B
  isProb : ∀ (F : FiniteForest) (t : ℝ) (B : Finset (Fin F.n)), 0 < t →
    F.graph.IsIndepSet (B : Set (Fin F.n)) → (forestMixture F B t).IsProb
  prob_eq : ∀ (F : FiniteForest) (t : ℝ) (B : Finset (Fin F.n)), 0 < t →
    F.graph.IsIndepSet (B : Set (Fin F.n)) → ∀ i : ℕ,
      (forestMixture F B t).prob (actQ t) i = (independenceCount F i : ℝ) * t ^ i / partitionFn F t
  mean_delta : ∀ (F : FiniteForest) (t : ℝ) (B : Finset (Fin F.n)), 0 < t →
    F.graph.IsIndepSet (B : Set (Fin F.n)) → ∀ k : ℕ, hardCoreMean F t = k →
      (forestMixture F B t).expect (fun M Y => delta (actQ t) k M Y) = 0
  var_delta : ∀ (F : FiniteForest) (t : ℝ) (B : Finset (Fin F.n)), 0 < t →
    F.graph.IsIndepSet (B : Set (Fin F.n)) → ∀ k : ℕ, hardCoreMean F t = k →
      (forestMixture F B t).expect (fun M Y => delta (actQ t) k M Y ^ 2) =
        hardCoreVar F t - actQ t * (1 - actQ t) * (forestMixture F B t).meanM
  weight_eq : ∀ (F : FiniteForest) (t : ℝ) (B : Finset (Fin F.n)), 0 < t →
    F.graph.IsIndepSet (B : Set (Fin F.n)) →
      actQ t * (forestMixture F B t).meanM = weightW F t B


end Erdos993.Analytic
