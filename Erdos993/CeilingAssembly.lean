import Erdos993.Join
import Erdos993.OccMain

/-!
# The conditional assembly of Erdős problem #993

With B5 (the occupation bound at activity `7/3`, `occupationAt73`) proved, the entire
ceiling-side argument of the forest unimodality problem reduces to exactly two unproved
ingredients:

* `FloorStatement 8400000` - every forest with fewer than 8,400,000 vertices has a unimodal
  independence sequence (the Zhang-Li floor certificate; a finite but enormous computation,
  not formalized here);
* `R221A` - the quantitative local-limit-theorem window estimate (the analytic heart of the
  ceiling proof; not formalized here).

`erdos993_of_floor_of_R221A` combines them with the proved ceiling chain
(Prefix + Tail + ValleyFree + Join + B5) into the full statement `Erdos993Statement`.
Everything in the proof term is kernel-checked; only the two named hypotheses are assumed.
-/

namespace Erdos993

/-- **Erdős #993, conditional on the floor and on R221A.** If every forest with fewer than
8,400,000 vertices has a unimodal independence sequence, and the analytic window estimate
R221A holds, then every finite forest has a unimodal independence sequence. -/
theorem erdos993_of_floor_of_R221A (hF : FloorStatement 8400000) (hA : R221A) :
    Erdos993Statement :=
  erdos993_of_floor_of_ceiling hF (ceiling_of_R221A hA occupationAt73)

end Erdos993
