# The Turán number of the cube minus an edge (Erdős #576) in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos576-cube-minus-edge-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos576-cube-minus-edge-lean/actions/workflows/lean_action_ci.yml)

A complete Lean 4 / Mathlib proof of a theorem of P. Erdős and M. Simonovits (1970): if $Q_3$ is
the cube graph and $e$ is one of its edges, then

$$\mathrm{ex}(n; Q_3 - e) = \Theta(n^{3/2}).$$

Here $\mathrm{ex}(n; H)$ is the Turán number of $H$, the largest number of edges of a graph on
$n$ vertices that has no subgraph isomorphic to $H$. The statement is formal-conjectures'
`Erdos576.erdos_576.variants.missing_edge`, copied verbatim. As far as we know, this is the first
Lean proof of that statement: a search on 2026-12-17 (formal-conjectures `main` and its open pull
requests, the Palomar registry, plby/lean-proofs, Left to Solve, and GitHub code and repository
search) found none.

[Erdős problem #576](https://www.erdosproblems.com/576) asks for the order of growth of
$\mathrm{ex}(n; Q_k)$. For the cube $Q_3$ itself it is open: Erdős asked whether
$\mathrm{ex}(n; Q_3) \asymp n^{8/5}$. This repository does not address that question.

## The theorem

```lean
open Asymptotics Filter SimpleGraph

def statement : Prop :=
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))

theorem Erdos576CubeMinusEdge.proof : Erdos576CubeMinusEdge.statement
```

The body of `statement` is the statement of `Erdos576.erdos_576.variants.missing_edge` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
file `FormalConjectures/ErdosProblems/576.lean`, added by commit
[`1a8321c`](https://github.com/google-deepmind/formal-conjectures/commit/1a8321c2d01abccab85b4364e31020b4d684770e)
(#7131, 2026-12-12) and tagged `research solved`. The file is unchanged on `main` as of
2026-12-17. This project depends on formal-conjectures at the earlier commit
[`54914c8e`](https://github.com/google-deepmind/formal-conjectures/tree/54914c8e4fcb429392af49d784274db329ae9feb),
which predates `576.lean`, so the body is copied as text into
`Erdos576CubeMinusEdge/Statement.lean`. Every name it uses exists at `54914c8e`:

- `SimpleGraph.hypercube n` (formal-conjectures,
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`, the same file on
  `main`) is the graph on `Fin n → Bool` in which two vertices are adjacent when they differ in
  exactly one coordinate. So `hypercube 3` is $Q_3$, with 8 vertices and 12 edges.
- `SimpleGraph.extremalNumber n H` (Mathlib) is the largest number of edges of a graph on
  `Fin n` that contains no copy of `H` as a subgraph, not necessarily induced.
- `=Θ[atTop]` (Mathlib's `Asymptotics.IsTheta`) asks for both $O$ directions for all large
  $n$, and ignores small $n$.

Points to note:

- The quantifier ranges over the 12 edges of $Q_3$, a nonempty set, so the statement is not
  vacuous. All 12 graphs $Q_3 - e$ are isomorphic, because $Q_3$ is edge-transitive, but the
  proof covers each edge directly.
- `deleteEdges {e}` keeps all 8 vertices, so $Q_3 - e$ has 8 vertices and 11 edges.
- `(3 / 2 : ℝ)` is a real exponent (`Real.rpow`).

The proof gives explicit constants: a graph on $n$ vertices with no copy of $Q_3 - e$ has at most
$5(\lfloor\sqrt n\rfloor + 1)\thinspace n \le 10\thinspace n^{3/2}$ edges, and for $n \ge 8$ there is such a graph
with at least $n^{3/2}/216$ edges. No attempt was made to optimise them.

## The mathematics

Both bounds are classical.

**Upper bound.** Erdős and Simonovits proved $\mathrm{ex}(n; Q_3 - e) = O(n^{3/2})$ with their
reduction theorem. In the survey of Füredi and Simonovits it is Corollary 7.4: for a bipartite
graph $L$ with classes $X$ and $Y$, let $K_{t,t} * L$ be $K_{t,t}$ with one side completely
joined to $X$ and the other side to $Y$. Then $\mathrm{ex}(n; K_{t,t} * L) = O(n^{2 - 1/(t+1)})$
for every tree $L$ (Corollary 7.3 of Theorem 7.2), and $Q_3 - e$ is a subgraph of
$K_{1,1} * P_6$. Concretely, $Q_3 - e$ is two vertices $u$ and $w$ together with a path
$x_1 y_1 x_2 y_2 x_3 y_3$, with $u$ joined to the $x_i$ and $w$ joined to the $y_i$; this is
$K_{1,1} * P_6$ without the edge $uw$.

The Lean proof (`Erdos576CubeMinusEdge/Upper.lean`) is a direct version of this argument with
$t = 1$ and $L = P_6$. Let $G$ have more than $5(\lfloor\sqrt n\rfloor + 1)\thinspace n$ edges.

1. Deleting vertices of small degree one at a time leaves a nonempty set $S$ in which every
   vertex has at least $\delta = 5(\lfloor\sqrt n\rfloor + 1)$ neighbours (`exists_minDeg_subset`).
2. Count the walks $u - x - y - w$ in $S$ with $u \ne w$. Each edge $xy$ is the middle of at
   least $\delta(\delta - 1)$ of them. If for every pair $u \ne w$ there were at most
   $7(|N(u)| + |N(w)|)$ adjacent pairs $(x, y)$ with $x \in N(u)$ and $y \in N(w)$
   (neighbourhoods taken in $S$), there would be at most $14\thinspace |S| \sum_{v \in S} d(v)$ walks,
   too few because $\delta(\delta - 1) > 14 n$. So some $u \ne w$ have more
   (`config_of_minDeg`).
3. Deleting from $N(u)$ and $N(w)$ the vertices with at most 7 neighbours on the other side
   keeps the number of such pairs above 7 times the number of remaining vertices, so it stops
   with every remaining vertex having at least 8 neighbours on the other side. There a path $x_1 y_1 x_2 y_2 x_3 y_3$ of distinct vertices
   with $x_i \in N(u)$, $y_i \in N(w)$, avoiding $u$ and $w$, is chosen greedily (`path_aux`).
4. These eight vertices carry a copy of $Q_3 - e$, for each of the 12 edges $e$
   (`Erdos576CubeMinusEdge/Pattern.lean`). The relabelling of the cube is checked by `decide`
   over the Boolean coordinates.

**Lower bound.** An edge of $Q_3$ lies on two of its six square faces, so $Q_3 - e$ still
contains a 4-cycle, and every graph without 4-cycles has no copy of $Q_3 - e$. For a prime $p$,
the point-line incidence graph of the affine plane over $\mathbb F_p$ (points $(x, y)$ and lines
$y = ax + b$) has $2p^2$ vertices and $p^3$ edges, and has no 4-cycle because two points lie on at
most one line (`Erdos576CubeMinusEdge/Lower.lean`). For $n \ge 8$, Bertrand's postulate gives a
prime $p$ with $k < p \le 2k$, where $k = \lfloor\sqrt{n/8}\rfloor$. Then $2p^2 \le n$ and
$216\thinspace p^3 \ge n^{3/2}$ (`Erdos576CubeMinusEdge/Proof.lean`). This is the standard construction
showing $\mathrm{ex}(n; C_4) = \Omega(n^{3/2})$.

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean v4.33.1 and depends
on formal-conjectures at commit `54914c8e`, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the axioms of the proof:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

CI runs the same steps and fails unless the list of axioms is exactly these three.

A port to Lean v4.35.0 and Mathlib alone, in the layout of the
[Palomar registry](https://palomar-registry.org/), is in
[erdos576-cube-minus-edge-palomar](https://github.com/tunaovul/erdos576-cube-minus-edge-palomar).

Layout: `Erdos576CubeMinusEdge/Statement.lean` (the statement),
`Erdos576CubeMinusEdge/Proof.lean` (the asymptotics, 82 lines), `Pattern.lean` (the cube minus
an edge, 148 lines), `Upper.lean` (the upper bound, 276 lines) and `Lower.lean` (the lower
bound, 122 lines).

## How it was made

The Lean proof was written by Claude (Anthropic), working from the statement alone; I chose the
target and approved the statement before any proving, and the proof was checked by Lean's
kernel. No new mathematics is claimed.

## Credits

- P. Erdős and M. Simonovits, for the theorem, and Z. Füredi and M. Simonovits, for the account
  of it followed here.
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
  for the statement (#7131) and `SimpleGraph.hypercube`, and Mathlib, for
  `SimpleGraph.extremalNumber` and everything else.

## References

- P. Erdős and M. Simonovits, *Some extremal problems in graph theory*, in Combinatorial Theory
  and Its Applications I (Proc. Colloq. Balatonfüred, 1969), North-Holland, Amsterdam, 1970,
  377–390.
- Z. Füredi and M. Simonovits, *The history of degenerate (bipartite) extremal graph problems*,
  in Erdős Centennial, Bolyai Soc. Math. Stud. 25, János Bolyai Math. Soc., Budapest, 2013,
  169–264. [arXiv:1306.5167](https://arxiv.org/abs/1306.5167), Theorem 7.2 and Corollaries 7.3
  and 7.4 (where the cube is called $Q_8$).
- [Erdős problem #576](https://www.erdosproblems.com/576)

## License

Apache-2.0 (`LICENSE`). The statement is copied from formal-conjectures (Apache-2.0, copyright
The Formal Conjectures Authors).
