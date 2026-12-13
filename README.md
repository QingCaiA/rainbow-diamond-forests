# Bridge endpoints in rainbow graphs with prescribed colour counts

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Lean index](CLAIMS.md) · [Prior art](PRIORITY.md) · [Verification](verification/check.txt) · [Credits](NOTICE.md)

**Three necessary tests still fail together.** Take three disjoint copies of a diamond, the graph obtained by deleting an edge of $K_4$. Connect the two nonadjacent vertices of the middle diamond to one spine vertex of each of the other diamonds, using two bridges.

![Each bridge forces both its endpoints to be marked. The middle diamond would have to mark two nonadjacent vertices.](diamonds.svg)

For fixed $H$, the [Wu–Yan threshold](https://arxiv.org/pdf/2309.05606v1#page=2) $g(H,k)$ is the least start from which, at every order $n$, every labelled nonnegative integer vector of sum $\binom n2$ admits an edge-colouring of $K_n$ with exactly these counts and no rainbow copy of $H$. Copies need not be induced. All their edges must have distinct colours, even across components.

The [twelve-vertex graph](Rainbow/Stars.lean#L77) has degeneracy two. It admits an independent open packing meeting every cycle. Every nonempty $m$-vertex set spans at most $\lfloor3m/2\rfloor-1$ edges. Among any $s\ge1$ poles there are at most $2s-1$ edge-disjoint paths of lengths one or two with distinct ends. Even the [injective assignment of short paths](Rainbow/Allocation.lean#L110) holds. Nevertheless

$$
 g(H,k)\le49153k^{4/3}\quad(k\ge4096),
 \qquad g(H,k)=o\left(\sqrt{k^3/\ln k}\right).
$$

There are [connected examples on $4t$ vertices](Rainbow/Stars.lean#L70) for every $t\ge3$. The separation [survives arbitrary forest extensions](Rainbow/Grow.lean#L137).

## A marking and a classification

Mark a single set of vertices. On every nonempty vertex set, let $m,r$ be the total and marked vertex counts, $e,u$ the total edge count and the count of edges with two marked ends. The [new necessary test](Rainbow/Orders.lean#L57) requires

$$
 e-u\le m,\qquad u\le\max(0,r-1),\qquad e+r+1\le 2m.
$$

On $2s$ vertices with $3s-1$ selected edges, $s\ge2$, exactly $s$ vertices and $s-1$ edges are marked. A [bridge between disjoint tight sets](Rainbow/BudgetTest.lean#L82) must have two marked ends. In the picture this forces vertices 2 and 3, yet the two marks inside any diamond have to be adjacent.

For any forest of disjoint diamonds linked by bridges, [two finite checks are exact](Rainbow/Selection.lean#L115).

| Test | Necessary and sufficient check for passing it |
|---|---|
| Feedback by an open packing spanning at most one edge, together with the short-path and density tests | Pick one spine vertex in each diamond. Each bridge uses zero or two picks, and at most one bridge in the whole graph uses two |
| Marking test | In each diamond all vertices used for bridges lie on a single edge of that diamond |

[Theorem C](PAPER.md#4-what-can-be-checked-exactly) classifies test outcomes. Passing both checks leaves the individual order undecided here. The [sharp order $k^{4/3}$](Rainbow/Sharp.lean#L26) is for the universal guarantee that every rainbow subgraph passes the marking test. The twelve-vertex graph only has an upper bound of that order in this work. The general degeneracy-two question remains open.

## Reproduce

Use Lean 4.19.0, Git and Python 3.10 or later. The [manifest](lake-manifest.json) fixes nine packages including mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. In a fresh checkout with Elan run

~~~sh
lake exe cache get
python verify.py
python inspect_graph.py --check
~~~

With matching prebuilt packages use the following command in place of the first two.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The [driver](verify.py) checks package revisions and tracked modifications, builds into an empty temporary directory with one Lean thread and warnings fatal, [prints statements and checks transitive axioms](Audit.lean), and [replays the project](Replay.lean) in a second kernel environment containing only external imports. It rejects project axioms, partial or unsafe declarations and inconsistent repetitions. The external software and compiled dependencies are trusted. The optional --record flag writes a fresh transcript on success.

The [transcript](verification/check.txt) covers 73 modules, 323 explicitly named public theorem and lemma commands and 1,353 distinct project declarations, including 1,040 theorem declarations. One identical repetition of an equation theorem was checked and counted once. The union of transitive axioms is `propext`, `Quot.sound` and `Classical.choice`. It also records 79 verification input hashes. The [15 example checks](verification/examples.json) are independent diagnostics. To test another small graph use the following command with zero-based labels and one entry per undirected edge, for example `{"n":3,"edges":[[0,1],[0,2],[1,2]]}`.

~~~sh
python inspect_graph.py graph.json
~~~

The diagnostic enumerates subsets and candidate marks. It accepts at most twenty vertices and can take exponential time. A null value for Q or marked means no witness was found by exhaustion. A null route_failure or density_failure means that test passed.

QingCaiA · 13 December 2026. Research, formalization, verification, comparison and writing with OpenAI Codex. MIT code, CC BY 4.0 text and diagram. No independent peer review or certification of priority.
