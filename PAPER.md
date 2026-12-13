# Bridge endpoints in rainbow graphs with prescribed colour counts

**QingCaiA · 13 December 2026**

Research, proof development, formalization and writing with OpenAI Codex. [Formal index](CLAIMS.md) · [Literature and scope](PRIORITY.md) · [中文说明](README.zh-CN.md)

## Abstract

Three necessary tests for the rainbow triangle order still fail together. The counterexamples include connected graphs of degeneracy two on every multiple of four vertices starting at twelve. They remain counterexamples after arbitrary forest extensions. In fact they pass a stronger injective assignment test on every packing of short paths. We retain the same marked set across all vertex subsets of one exact realization. Inside a tight subgraph of even order, half the vertices are marked and the marked edges attain the forest bound. Edges between disjoint tight subgraphs must join the marked halves. For disjoint diamonds connected by a forest of bridges we determine exactly when each of the old and strengthened tests passes. This gives upper bounds for individual rejected graphs. The order of enforcing the new restriction simultaneously on all rainbow subgraphs is sharp.

## 1. The question and the negative answer

Fix a finite simple graph $H$ containing a cycle. A legal vector has $k$ labelled nonnegative integer entries with sum $\binom n2$. A realization assigns colours to the edges of $K_n$, using each colour the prescribed number of times. A copy is injective on vertices and only needs to preserve edges. All edges of a rainbow copy must have different colours, including edges in different components. In [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2), $g(H,k)$ is the least $N$ such that at **every** $n\ge N$, for **every** legal vector, **some** realization avoids a rainbow copy of $H$. The value is infinite if no start works. Throughout, the target is fixed before $k$ grows. Write

$$
 F(k)=\sqrt{k^3/\ln k}, \qquad C(k)=k^{4/3}.
$$

We ask whether the following three restrictions together characterize $g(H,k)=\Theta_H(F(k))$. This particular conjunction is a subsidiary question formulated here. Its ingredients were previously proved necessary by different realizations.

* **Feedback.** There is $Q\subseteq V(H)$ meeting every cycle. Each vertex, including a member of $Q$, has at most one neighbour in $Q$. The whole graph contains at most one edge inside $Q$. See the [private-cycle criterion](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431).
* **Short paths.** For every nonempty set of $s$ poles, at most $2s-1$ pairwise edge-disjoint paths of length one or two can have distinct ends among the poles. Internal vertices may coincide with one another or with poles. See the [short-path theorem](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102).
* **Density.** Every nonempty set of $m$ vertices spans at most $m+\lfloor m/2\rfloor-1$ edges. See the [local palette theorem](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e).

A diamond is $K_4$ minus one edge. Call the two vertices of degree three its spine vertices and the other two its pages. These roles refer to the individual block.

**Theorem A.** Take a central diamond and at least two disjoint satellite diamonds. Use one bridge per satellite, from one of its spine vertices to a page of the centre. Use both central pages. Allow an arbitrary finite sequence of new leaves and isolated vertices, with a leaf attached to any vertex already present. Each resulting graph passes all three tests and has degeneracy two, yet

$$
 g(H,k)\le 49153 C(k) \quad(k\ge4096),\qquad g(H,k)=o(F(k)).
$$

Here the general assertion about bridge placement follows from Theorem C and the extension lemma below. The numbered family with one satellite on the first page and all others on the second also has a separate connectedness proof before extension. Already for three blocks use spines $01,45,89$, respective page pairs $(2,3),(6,7),(10,11)$ and bridges $(2,4),(3,8)$. In particular there is no edge between 2 and 3.

![The twelve-vertex counterexample and the forced marks](diamonds.svg)

The matching lower bound for this individual graph is open in this paper. We will show precisely which graphs in a larger class pass all three tests and fail the new one. On graphs passing the strengthened test we do not infer that the triangle order holds.

## 2. A single marking for all subsets

For one set $R$ of marked vertices and a nonempty vertex set $T$ write $m=|T|$, $r=|R\cap T|$, $e=e(T)$, $u=e(T\cap R)$. Require

$$
 e-u\le m,\qquad u\le\max(0,r-1),\qquad e+r+1\le 2m. \tag{1}
$$

The same $R$ must work for all $T$. We call this the marking test. A fixed $R$ works for induced sets exactly when it works for every selection of edges within such sets, by monotonicity of the three edge counts. The formal statement uses edge selections with one orientation per edge. Either formulation is a finite check. There is no requirement that $R$ equal or contain the feedback set $Q$.

**Theorem B.** If $k\ge4096$ and $n\ge49152 C(k)$, each legal vector admits one realization with a marking of its host vertices whose restrictions satisfy (1) on every rainbow subgraph. In particular the triangle order requires a passing set. If the test fails, the bounds in Theorem A hold. Let $A(k)$ be the least start for every vector to admit a realization in which all rainbow subgraphs individually pass the test. There is a positive integer $L$ such that eventually

$$
 C(k)/L<A(k)\le49153 C(k).
$$

The lower bound allows each rainbow subgraph to choose its own marking. The upper bound even uses the same host marking throughout.

### 2.1. Retaining the two palettes

We use the construction from the [gem paper, §§4–5](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/PAPER.md). Its allocation and scale bounds are inherited. For precision we specify the input and where the stronger invariant is established.

On an ordered left side $X$ and ordered right side $Y$, write $u_x,v_y$ for group indices in a common linear order. Labels $p_x,d_y,q_i$ may repeat. The left-left rule uses $p$ of the earlier endpoint. The cross rule uses $p_x$ with permission to substitute $d_y$ only when $u_x=v_y$. On the right use $d$ of the earlier vertex within a group and $q$ of the earlier group between groups. Mark precisely $Y$.

For a nonempty sample let $A,B$ be its left and right sets, $a=|A|$, $r=|B|$, $g$ the number of occupied right groups. Put in $J$ all members of $B$ except the last in each group. Enlarge $J$ to $D$ by adding back a last vertex when the group meets $A$. Then

$$
 |J|+g=r,\qquad |D|\le r,\qquad |D|+g\le r+a .
$$

Let $Z$ consist of all occupied right group indices except the greatest, with $Z$ empty if $g=0$. The edges having a left endpoint use the palette $P=p(A)\cup d(D)$. Edges with two right endpoints use $L'=d(J)\cup q(Z)$. Thus $|P|\le m$ and $|L'|\le\max(0,r-1)$. For $g>0$,

$$
 |P\cup L'|\le a+|D|+g-1\le 2a+r-1=2m-r-1 .
$$

For $g=0$ the union has at most $m\le2m-1$ labels. The union bound is essential here because a right vertex can be eligible in both palettes. Counting both occurrences in the total could destroy the saving. In a rainbow subgraph the numbers of edges in the two categories and in their union are bounded by the corresponding palette sizes, giving (1). See [marked_paint](Rainbow/Marked.lean) and [pull](Rainbow/Pull.lean).

**Quota input.** Here are the details needed to apply the inherited allocation. Write $t$ for the least integer with $t^3\ge64k$, $h=t^2$, $K=t^3$. At $k\ge4096$ we have $K\ge64h$. The base host has $t$ primary groups with $K$ left vertices and $h$ right pairs in each, $h$ buckets with $2h$ left vertices each, and $k$ individual groups with $t$ left vertices each. There is one further right vertex per label $i$. Set $\tau_i=w_i$ if $w_i<2h$, zero otherwise. Put this vertex in its own group if $\tau_i<t$, otherwise in bucket $\lfloor i/t\rfloor$ with zero-based indexing. Its internal charge to later vertices of that group is at most $\tau_i$. Choose exactly the balance in special cross incidences. In every primary pair designate one member for each left vertex in the group. This fixes the left and intergroup costs independently of how those pairs are split.

The [reserve lemma](Rainbow/Reserve.lean) pays those costs from the given vector after removing the tiny contributions, leaving a primary vector of sum $K^2$ plus all primary internal charges, each positive residual at least $2h$. In the [pair allocation](Rainbow/Allocate.lean), the fixed internal charges of the members of a pair are at most $2h$ each, the variable amount split between them is $K\ge32(2h)$ and the number of pairs is $th=K\ge64k$. Thus the hypothesis of at least four pairs per positive residual holds. [Slots](Rainbow/Slots.lean) makes the designations and [Ledger](Rainbow/Ledger.lean) counts each edge. These arithmetic results and their full proofs are included. We changed the property returned by [base_case](Rainbow/Assembly.lean) to retain the marked palettes.

The resulting base size $N_0$ satisfies $2k<N_0\le 4(tK+2K)\le49152 C(k)$ by [Parameter](Rainbow/Parameter.lean) and [Joint](Rainbow/Joint.lean). To pass from $n$ to $n+1$ above the base, averaging supplies a label of count at least $n$. Spend $n$ on the new star and realize the residual vector inductively. Leave its centre unmarked. For any sample containing it, the first palette and the union grow by at most one and the second palette is unchanged. A singleton has two empty palettes. Relabelling preserves all requirements. This verifies the induction with a single mark set before any sample is specified. See [marked_grow](Rainbow/Marked.lean) and [ExtendThin](Rainbow/ExtendThin.lean).

### 2.2. Least starts and sharpness

Given a target failing (1), the construction works simultaneously at every order from $\lceil49152C(k)\rceil$. The actual least start exists and is at most $49153C(k)$. The sixth power of $F(k)/C(k)$ is $k/(\ln k)^3$, which tends to infinity. For any fixed $M\ge0$, use the comparison at $49153M+1$ to obtain $M g(H,k)<F(k)$ eventually. The formal proof of exclusivity compares least elements at a common $k$.

If $r\ge1$, the first two inequalities give $e\le m+r-1$. Combining with the third yields the density bound. If $r=0$, $e\le m$ suffices for $m\ge2$, and a singleton has no edge. In particular the gem $P_5^2$ on five vertices and seven edges fails. The inherited [gem witness](Rainbow/GemLower.lean) supplies a legal vector at $\lfloor C(k)/L\rfloor$ forcing a rainbow gem in every realization for all sufficiently large $k$. Hence $A(k)$ must exceed this integer. This proves Theorem B. The use of the gem for the lower bound is a direct application of earlier work.

## 3. Tight sets and their bridges

A selected graph is tight here if it has $2s$ vertices and $3s-1$ edges with $s\ge2$. Additional ambient edges can be ignored.

**Lemma 1.** In a passing marking of a tight set, exactly $s$ vertices and exactly $s-1$ edges have all their vertices marked. Every edge between two disjoint tight sets joins marked vertices.

**Proof.** The first inequality of (1) gives $u\ge s-1>0$, so $r\ge s$. The last inequality gives $r\le s$. Thus $r=s$ and $u=s-1$. The $2s$ edges with at least one unmarked endpoint use the entire allowance in the first inequality. Two disjoint tight sets together use that entire allowance even before the connecting edge is counted. That edge can only have two marked endpoints. The formal proof [bridge](Rainbow/BudgetTest.lean) uses just the two selected edge sets and the single crossing edge. No assumption on the rest of the graph enters. $\square$

In a diamond exactly two vertices must be marked and they must be adjacent. Two bridges leaving via different pages force both of those nonadjacent pages if their other ends belong to tight blocks disjoint from the centre. This proves the obstruction in the diagram independently of any special positive results on diamonds.

## 4. What can be checked exactly

Number disjoint diamond blocks from zero. Each may add at most one edge to a block with smaller index, at arbitrary endpoints. This describes a forest of links, including isolated blocks. For a block $D$ let $U_D$ be its vertices incident with these links. Consider two finite conditions.

* **Local condition.** In each $D$, some edge of $D$ has both endpoints together covering $U_D$, i.e. $U_D$ is a subset of this two-element set.
* **Spine selection.** Select one spine vertex per block. Each link meets either two selected vertices or zero. Over the whole graph at most one link meets two.

**Theorem C.** On every such forest of diamonds the marking test holds exactly under the local condition. The conjunction of the three older tests holds exactly under spine selection. Thus among graphs passing the three tests, the new test excludes precisely those failing the local condition. Every nonempty such forest has degeneracy two. In particular when one spine vertex of each block is free of links, the old tests always hold and the new test fails exactly when at least one block uses both pages.

This is a classification of tests. It determines which members receive the new strict upper bound by failure of (1). We do not know that satisfying both conditions gives a matching lower bound at $F$.

### 4.1. Counting with a forest and a matching

We use elementary properties of graphs admitting a decycling matching. The sparsity fact is classical, see [Protti and Souza, 2018](https://dmtcs.episciences.org/4979). We include the proof for the additional marked counts. Give a forest ranks so every edge joins different ranks and each vertex has at most one lower neighbour. For a rooted tree distance to the root works. Every selected edge is charged to its higher end and on a nonempty set the minimum rank is unused. Such a graph has no cycle since a maximum on a cycle would have two lower neighbours.

Suppose all edges belong to a ranked forest or a matching and the matching crosses a chosen marking. Count matching edges first and charge remaining edges to the forest. On $m$ vertices the former cost at most $\min(r,m-r)$ and the latter at most $m-1$. This proves the density bound and the last inequality of (1). The marked edges lie in the forest, giving the second. To get the first it suffices to orient all edges having an unmarked endpoint with outdegree at most one. Charge each to its tail. The proof permits the covering forest to include extra edges. See [Accounts](Rainbow/Accounts.lean).

**Short paths.** If a path of one or two edges uses a matching edge, one endpoint of that edge is a pole of the path. Charge to such a pole. Disjointness allows at most one matching charge per pole. For any remaining path choose the higher pole, breaking ties consistently. Its first edge goes down in the forest. Otherwise the middle vertex of a two-edge path would have two lower neighbours. These charges are distinct because the lower neighbour of a vertex is unique. One minimum pole is unavailable, giving $s+(s-1)$ in total. This argument does not require internal vertices to be disjoint. See [Paths](Rainbow/Paths.lean).

In fact, take an injective ordering of all vertices reversing forest rank, breaking ties arbitrarily. Denote the new ranks by $\rho$. A path with ends $x,y$ has three possible slots, private $x$, private $y$, or the integer $\min(\rho(x),\rho(y))$ in a disjoint slot space. The two charging rules assign distinct slots to all paths at once. The construction of the order only uses the forest ranks and a fixed numbering of the vertices. This establishes the stronger [short-path assignment](Rainbow/Allocation.lean) for the examples, so replacing the numerical capacity test by that assignment does not repair sufficiency.

### 4.2. Realizing the local condition

Necessity follows by applying Lemma 1 to the two endpoint blocks of every link. For sufficiency, mark the ends of one edge covering the demands at each block, independently. Use local names $h,j$ for the spine and $p,q$ for the pages. The marks can be called either $h,j$ or $h,p$. Take the path $p,h,j,q$ and leave $pj,hq$ as a matching. The matching crosses the marks in either case. All links belong to the forest of paths. For a direct rank, root each path at its exit to the lower block, using any vertex if no exit exists. Give a vertex of block $i$ rank $4i$ plus its distance on the path to that exit. Only the exit can have a lower neighbour in another block. It has none lower in its own path.

All linking edges have two marked ends. The four edges of a block still requiring a tail can be oriented explicitly.

| Marked edge | Choice of outgoing edges |
|---|---|
| $hj$ | The directed cycle $h,p,j,q,h$ |
| $hp$ | The directed cycle $h,j,q,h$ and $p\to j$ |

Every vertex is charged at most once. Section 4.1 supplies all of (1). The [finite table](Rainbow/Blocks.lean) checks the five actual choices of a labelled edge. The [equivalence](Rainbow/Tight.lean) works for arbitrarily many blocks. The path and matching construction also proves the density and short-path tests when the local condition fails, simply by choosing arbitrary internal edges for this decomposition. No orientation of the links is needed for those two tests.

### 4.3. Feedback sets

Let $Q$ pass the feedback test. If a block has neither spine vertex in $Q$, both pages are required to meet its two triangles. This is impossible since they have a common neighbour. Choose a spine vertex in $Q$ in each block. A link out of a chosen vertex must end at the chosen vertex of the opposite block. Otherwise that endpoint sees the chosen spine of its own block and a second member of $Q$ across the link. The global budget on edges of $Q$ now gives spine selection.

Conversely use the selected spines as $Q$. Each remaining vertex sees just its own selected spine among the marked choices, and selected vertices see at most one other selection. Removing them leaves paths of length two and a subset of the forest of links. For a rank proof extend the local path by the removed vertex at the end, apply the preceding exit construction, then restrict to remaining vertices. This proves the feedback requirement. A maximum-ranked vertex in any nonempty subset of the original path and matching decomposition has at most two neighbours there. A triangle witnesses equality. This completes Theorem C. See [Selection](Rainbow/Selection.lean) and [Degree](Rainbow/Degree.lean).

## 5. Family, closure and limitations

In Theorem A orient the block tree toward the centre. Choose the spare spine in each satellite and any spine in the centre. These choices are independent and meet the feedback requirements. The two pages demanded at the centre cannot both be covered by an edge. Theorem C and Theorem B now apply. In [fan](Rainbow/Stars.lean) there are $n+3$ blocks with $n\ge0$. Every block connects internally to its first spine and every satellite links back to the central block. This gives the connected examples on $4(n+3)$ vertices.

**Extension lemma.** Suppose an obstruction to (1) has a forest and matching decomposition, and also admits an independent open packing whose deletion leaves a ranked forest. Under successive additions of isolates and leaves all these properties persist. Keep the matching and the independent packing unchanged. In both forests put each new vertex above the old ranks, in birth order, adding its parent edge when present and applicable. Each has at most one lower neighbour. A leaf sees at most one packing vertex and adds none to any earlier neighbourhood. A passing marking on the enlargement would restrict to one on the original through the inclusion, a contradiction. The original cycle remains. This includes attachments on a selected vertex, repeated attachments to new vertices and separate tree components. [Grow](Rainbow/Grow.lean) proves this with the new vertices ordered by their labels. [Degree](Rainbow/Degree.lean) and [Allocation](Rainbow/Allocation.lean) also handle the enlarged targets.

For disjoint assemblies, the choice of an edge covering demands is local to each block. The single link allowed in spine selection is counted **over all components**. Forest extensions above are guaranteed for the independent-packing examples. We make no additional claim that they preserve an unknown exact rate.

A natural next case is two diamonds connected by a single direct bridge. The new obstruction by itself cannot decide the positive direction. The central difficulty is that a prescribed bridge has to use a fresh colour while permitting both adjacent copies. Disjoint-copy forcing and forcing through paths of length at least three do not supply this interface. We leave that lower-bound problem open, along with the exact order of the twelve-vertex graph and the general classification in degeneracy two.

[Source versions and licences](NOTICE.md) · [Audit and replay](verification/check.txt)
