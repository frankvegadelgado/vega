# Degree splitting and the dominating-set approximation ratio

Replace a vertex $v$ by the path $v_1-w-v_2$. Give each original neighbor to exactly one of the two endpoints. Write $\gamma(G)$ for the domination number and $\Delta$ for the original maximum degree. We use base two for the degree threshold.

## Degree and projection

If the two neighbor groups have sizes $a$ and $d-a$, the endpoint degrees are $a+1$ and $d-a+1$. One split can leave a large degree on the second endpoint. To get an $O(\log \Delta)$ approximation parameter after splitting, the needed degree estimate is an upper bound $\Delta'=O(\log\Delta)$. Repeated splits can achieve this bound. For a cap $k\ge3$, split a degree-$d$ vertex with $d>k$ into groups of $k-1$ and $d-k+1$. Both groups have at least two neighbors. The sum over vertices of $\max(\deg(v)-k,0)$ decreases by at least one per split, so at most $2|E(G)|$ splits are needed.

Project all vertices descended from a split vertex, including the connector vertices, to their original vertex. A dominating set $S'$ of the transformed graph projects to a dominating set of the original graph of size at most $|S'|$. Indeed, if an original vertex is absent from the projection, its entire fiber contains no selected vertex. A vertex of that fiber must then have a selected neighbor in a different fiber, and the edge between the fibers comes from an original edge.

The approximation inequality gives only $|S'|\le\rho(\Delta')\gamma(G')$, with the optimum of the transformed graph on the right. Even a star begins with $\gamma(G)=1$, and any such degree reduction to cap $k$ retains at least $\Delta+1$ vertices. Its new domination number is at least $(\Delta+1)/(k+1)$ by closed-neighborhood counting. This obstruction holds for every partition.

## An exact optimum can decode poorly on a cover graph

Let $G$ be the cover graph of a star with $d=2^{k-1}$ leaves, where $k\ge4$. The original hub has degree $\Delta=2^k$. Each leaf and its edge vertex form a triangle with the hub. Thus $\gamma(G)=1$.

Repeatedly split the remaining high-degree copy of the hub. Peel off one whole triangle's two non-hub neighbors along with the incoming connector if there is one. The peeled group has two or three neighbors, within the cap $k$. The finished hub copies and the intervening connectors form an alternating path. The last copy keeps $h=\lfloor(k-1)/2\rfloor$ triangles, since its degree is $2h+1$ including the incoming connector. All other copies keep one triangle each. The maximum degree is $\max(4,2h+1)$, which is at most $k$.

Let $q=d-h+1$ be the number of hub copies. Each block consisting of one hub copy and its own triangle neighbors must contain a selected vertex, since the triangle neighbors have no neighbors outside the block. The $q$ hub copies dominate everything, including the connectors, so $\gamma(G')=q$.

Another exact optimum selects the odd-numbered hub copies and the terminal hub copy. In every remaining block it selects the original leaf of that block. Every connector meets a selected hub copy, and every block is dominated. The projection contains the original hub and $\lfloor(q-1)/2\rfloor$ distinct leaves. Its ratio to $\gamma(G)$ is $\Theta(\Delta)$ although the transformed solution was exact.

Taking nearly full batches also permits bad exact projections. For each integer $k\ge5$, set $q=\lfloor 2^k/(k-2)\rfloor$ and start with $q$ cliques of size $k-1$ sharing only a universal vertex. The original maximum degree $\Delta=q(k-2)$ satisfies $2^{k-1}<\Delta\le2^k$, and the optimum is one. Peel off each clique's $k-2$ non-hub neighbors as a block, with the incoming connector where applicable. The transformed maximum degree is $k$. Each of the $q$ blocks needs one vertex, and selecting odd hub copies and one non-hub vertex in every even block attains this optimum. Its projection has size $1+\lfloor q/2\rfloor=\Theta(\Delta/\log\Delta)$.

## Exhaustive finite search

A prior exhaustive search covered all 1,252 nonempty unlabeled simple graphs on at most seven vertices in the NetworkX Graph Atlas. For each vertex of degree above $\lceil\log_2\Delta\rceil$, the search tried every eligible nonempty partition of its neighbors up to exchanging the two endpoints. It enumerated every dominating set of each split graph, verified that its projection dominates the original, and computed both exact optima and the range of decoded sizes among exact split-graph optima.

| Outcome | Count |
| --- | ---: |
| Eligible single splits | 35,730 |
| Transformed optimum increases | 25,643 |
| Some exact optimum decodes suboptimally | 24,222 |
| Every exact optimum decodes suboptimally | 6,228 |
| Maximum degree strictly decreases | 6,067 |
| Maximum degree strictly decreases and every exact optimum decodes suboptimally | 39 |

The smallest example where all exact optima decode suboptimally is a five-vertex path split at its middle vertex. It becomes a seven-vertex path. The optimum increases from two to three, and all exact optima project to three vertices. The first such example with an actual degree decrease is Atlas graph 404. It consists of two triangles sharing a hub and a pendant leaf on a non-hub vertex of each triangle. Splitting the hub along the triangles reduces the maximum degree from four to three and increases the optimum from two to three. Every split-graph optimum projects to three vertices.

## General-graph hardness

For every sufficiently large fixed bound $B$, Chlebík and Chlebíková prove NP-hardness within $\ln B-C\ln\ln B$ on bipartite graphs of maximum degree at most $B$. A polynomial-time $O(\log\log\Delta)$ approximation on general graphs would beat this bound for sufficiently large $B$ and imply $P=NP$. The cover-graph example above addresses this specific split-and-project construction independently of that general-graph hardness result. [Chlebík and Chlebíková, Theorem 3](https://researchportal.port.ac.uk/ws/files/82933/DOMINATING_elsart.pdf#page=4)
