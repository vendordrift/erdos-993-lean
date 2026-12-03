import Erdos993.AnalyticDefs

/-!
# The open analytic inputs (part 2 of the Analytic interface)

Ported from the Palomar project's `Analytic/Defs.lean` (AI-generated, unrefereed),
rechecked by the Lean kernel on our toolchain (v4.36.0).
-/

namespace Erdos993.Analytic

/-! ## The open analytic inputs -/

/-- The activity range of the route: `[1/3, 7/3]` (top activity `7/3`, B5). -/
def InRange (t : ℝ) : Prop := 1 / 3 ≤ t ∧ t ≤ 7 / 3

/-- The quantitative profile carried between the inputs and the threshold numerics.  Each field
summarizes one object (scalarity check): `θb` bounds the second moment of `δ` (through
`V ≤ (1 + θ)(1 − q) W`), `Db` the variance of the free count `M`, `Tb` the lower tail of `M` (from
the Laplace transform of `M`), `M1b` the tail cutoff, `mfloor` the expected free count `m = E M`
(a lower bound valid at every interior rank of every forest with `n ≥ 61`).
Their consumer is the no-valley lemma (`ThresholdNumerics`). -/
structure Profile where
  /-- variance-ratio bound `θ(λ)` (O2) -/
  θb : ℝ → ℝ
  /-- variance bound `D(λ)`: `Var M ≤ D m` (O1) -/
  Db : ℝ → ℝ
  /-- lower-tail bound `T(λ, m, M') ≥ P(M ≤ M')` (O3) -/
  Tb : ℝ → ℝ → ℕ → ℝ
  /-- tail cutoff `M1(λ, m)`: the tail bound is used for `M' < M1` (O3, O4) -/
  M1b : ℝ → ℝ → ℕ
  /-- the floor of the expected free count: `m ≥ mfloor(λ)` at every interior integer-mean rank of
  every forest with `n ≥ 61` (O5) -/
  mfloor : ℝ → ℝ

/-- The activity `t` puts the hard-core mean of `F` exactly at an interior window rank:
`μ_F(t) = k` for an integer `⌈n/4⌉ < k < h_B` (the ranks at which the route excludes a weak valley;
open object O6, option (b)).  The inputs O1–O3 and O5
are needed only at such activities. -/
def AtInteriorRank (F : FiniteForest) (t : ℝ) : Prop :=
  ∃ k : ℕ, (F.n + 3) / 4 < k ∧ k < hB F ∧ hardCoreMean F t = k

variable (P : Profile)

/-- **O1 (the variance bound, T1's (H2)).** `Var M ≤ D(λ) m` for every forest with `n ≥ 61`, every
activity in range at an interior rank (`AtInteriorRank`) and every maximum-weight independent set. -/
def VarianceBound : Prop :=
  ∀ F : FiniteForest, 61 ≤ F.n → ∀ t : ℝ, InRange t → AtInteriorRank F t →
    ∀ B, IsMaxWeight F t B →
    (forestMixture F B t).varM ≤ P.Db t * (forestMixture F B t).meanM

/-- **O2 (the variance-ratio bound, T1's (H1)).** `V ≤ (1 + θ(λ)) (1 − q) W`, i.e.
`E δ² ≤ θ(λ) q(1 − q) m` (Zhang (46) and `qm = W`). -/
def VarianceRatioBound : Prop :=
  ∀ F : FiniteForest, 61 ≤ F.n → ∀ t : ℝ, InRange t → AtInteriorRank F t →
    ∀ B, IsMaxWeight F t B →
    hardCoreVar F t ≤ (1 + P.θb t) * (1 - actQ t) * weightW F t B

/-- **O3 (the tail input, T1's (H3)).** `P(M ≤ M') ≤ T(λ, m, M')` for `M' < M1(λ, m)`. -/
def TailBound : Prop :=
  ∀ F : FiniteForest, 61 ≤ F.n → ∀ t : ℝ, InRange t → AtInteriorRank F t →
    ∀ B, IsMaxWeight F t B →
    ∀ M' : ℕ, M' < P.M1b t (forestMixture F B t).meanM →
      (forestMixture F B t).cdfM M' ≤ P.Tb t (forestMixture F B t).meanM M'

/-- **O5 (the floor of the expected free count).** `m ≥ mfloor(λ)` at every interior rank of every
forest with `n ≥ 61`.  (Not a homogeneous density `m ≥ ρ n`: the valid floors use the integer rank
`k ≥ ⌈n/4⌉ + 1`, `W ≥ μ/2 = k/2`, `m = W/q` and certified affine density records.)
-/
def DensityBound : Prop :=
  ∀ F : FiniteForest, 61 ≤ F.n → ∀ t : ℝ, InRange t → AtInteriorRank F t →
    ∀ B, IsMaxWeight F t B →
    P.mfloor t ≤ (forestMixture F B t).meanM

/-- **O4 (the threshold numerics).** T1's explicit threshold condition holds at every activity in
range and every `m ≥ mfloor(λ)`. -/
def ThresholdNumerics : Prop :=
  ∀ t : ℝ, InRange t → ∀ m : ℝ, P.mfloor t ≤ m →
    ExplicitThreshold (actQ t) m (P.θb t) (P.Db t) (P.Tb t m) (P.M1b t m)

/-- **O4 (the no-valley property on the whole parameter domain).** At every activity in range and
every `m ≥ mfloor(λ)`, every probability mixture with the moment and tail inputs of the profile has no
weak valley at its rank.  Two routes discharge it: on bounded `m`, T1 (`T1Core`) applied to the
threshold numerics (`ThresholdNumerics`, `thresholdNoValley_of_numerics`); on large `m`, a
large-mean no-valley theorem (a binomial Fourier estimate). -/
def ThresholdNoValley : Prop :=
  ∀ t : ℝ, InRange t → ∀ m : ℝ, P.mfloor t ≤ m →
    NoValleyAt (actQ t) m (P.θb t) (P.Db t) (P.Tb t m) (P.M1b t m)

/-- **The open analytic content of the route**, one field per open object (O1–O5; O6 is decided
by option (b) and proved in Lean from B5). -/
structure AnalyticInputs : Prop where
  o1 : VarianceBound P
  o2 : VarianceRatioBound P
  o3 : TailBound P
  o4 : ThresholdNoValley P
  o5 : DensityBound P

end Erdos993.Analytic
