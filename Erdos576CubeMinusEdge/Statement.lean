import FormalConjecturesUtil

/-!
# The Turán number of the cube minus an edge (Erdős #576, variant `missing_edge`): the statement

For every edge `e` of the 3-cube `Q₃` (8 vertices, 12 edges), the Turán number of `Q₃ − e`
(the cube with that edge deleted, all 8 vertices kept) is `Θ(n^{3/2})`: there are constants
`0 < c ≤ C` with `c n^{3/2} ≤ ex(n; Q₃ − e) ≤ C n^{3/2}` for all large `n`. This is a theorem of
Erdős and Simonovits (1970).

Source (verbatim): google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/576.lean`,
theorem `Erdos576.erdos_576.variants.missing_edge` (tagged `research solved`), added by commit
`1a8321c2d01abccab85b4364e31020b4d684770e` (#7131, 2026-12-12), unchanged on `main` at
`b82068059201485513dab40429d151705e3ba299` (2026-12-17). The formal-conjectures commit this
project depends on, `54914c8e4fcb429392af49d784274db329ae9feb`, predates that file, so the body
of the theorem is copied here as text. Every name it uses exists at `54914c8e`:
`SimpleGraph.hypercube` (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`,
the same file on `main`), `SimpleGraph.extremalNumber` (Mathlib) and `=Θ[atTop]`
(`Asymptotics.IsTheta`, Mathlib). The upstream file opens `Asymptotics Filter SimpleGraph`; so
does this one.

Edge cases: the quantifier ranges over the 12 edges of `Q₃` (a nonempty set, so the statement is
not vacuous). All 12 instances are isomorphic, since `Q₃` is edge-transitive, but each one is
covered. `=Θ[atTop]` asks for both `O` directions and ignores small `n`. `(3 / 2 : ℝ)` is a real
exponent. `deleteEdges {e}` keeps all 8 vertices, so `Q₃ − e` has 8 vertices and 11 edges.
-/

namespace Erdos576CubeMinusEdge

open Asymptotics Filter SimpleGraph

/-- Verbatim body of `Erdos576.erdos_576.variants.missing_edge` (formal-conjectures `1a8321c`). -/
def statement : Prop :=
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))

end Erdos576CubeMinusEdge
