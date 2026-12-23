# Universal point sets for orders five and six

The five sites are $(0,0)$, $(6,0)$, $(0,6)$, $(2,2)$ and $(3,1)$. The first three form the outer triangle. The fourth site is inside it, and the fifth is inside the triangle formed by the first, second and fourth sites. The resulting nine-edge graph draws every pair except the third and fifth sites. The strict drawing check verifies each pair of edges and each vertex against every edge.

Every planar graph on five vertices has a missing edge. To check this directly for the frozen drawing predicate, assume a complete graph has a strict drawing. An injective linear projection gives an extreme pivot. The other four sites have distinct slopes from that pivot because a complete strict drawing has no three collinear sites. Order the four sites by slope. If an ordered triple has positive orientation, the segment from the pivot to the middle site meets the segment between the other two. Thus all four triples have negative orientation. The two diagonals through alternating sites then cross.

Relabel any missing edge to the omitted pair of sites. This draws the graph as a subgraph of the nine-edge drawing. The host-length condition follows by embedding the increasing two-element permutation. It gives enough room to enlarge the five-site set to exactly the requested size.


For a host containing all length-$k$ 213-avoiding permutations, the increasing and decreasing length-$k$ patterns use positions that can overlap at most once. Their union gives $2k\le m+1$. With $k=n-3$, the prescribed point count $m+3$ is at least $2n-4$. At order six this leaves eight points as the smallest budget allowed by the bound. The lemma applies to the frozen predicate `super45`.

## Two strict drawings on six sites

Use the same six sites $(3,8),(4,6),(1,4),(1,11),(2,9),(8,4)$ in both drawings. Number the sites and vertices from zero. For the graph missing the matching $01,23,45$, place vertices at sites $0,2,1,3,4,5$. For the graph missing the path edges $01,12,23$, use sites $0,3,1,4,2,5$.

The Lean certificate checks distinct sites, noncollinearity and a strict same-side test for every pair of disjoint edges. For shared endpoints, noncollinearity forces the segments to meet only at that endpoint. Both drawings satisfy `Strict45`. [Lean certificate](SixSites.lean)

### Why the two drawings cover order six

Let $G$ be a planar graph on six vertices. If its complement contains three disjoint edges, relabel those edges to 01, 23 and 45. If it contains a path with three edges, relabel the path edges to 01, 12 and 23. Either case makes $G$ a subgraph of a certified graph. The path may have additional edges in the complement.

Suppose neither pattern occurs. Each connected component of the complement is a star, an isolated vertex or a triangle. A cycle of length at least four contains the required path. A triangle with another vertex in its component also gives the path, starting from a vertex adjacent to the triangle. Every remaining connected component is a tree of diameter at most two.

A star on at least five vertices in the complement leaves a copy of $K_5$ in $G$ on the five vertices other than its center. For a star component on four vertices, there are two vertices outside it. If they are nonadjacent in the complement, $G$ again contains $K_5$ on the five vertices other than the center. If they are adjacent in the complement, $G$ contains $K_5$ with the edge between those two vertices subdivided by the center. Smoothing the degree-two vertex of a plane embedding of that subdivision would give a plane embedding of $K_5$.

If all components have at most three vertices, pack them into two triples. A component of order three fills one triple. Without such a component, there are at most two components of order two, since three would give a matching. Put the two-vertex components in different triples and fill the remaining slots with isolated vertices. The edges across the two triples in $G$ form $K_{3,3}$. The Euler bounds exclude both graphs, since $10>3\cdot5-6$ for $K_5$ and $9>2\cdot6-4$ for $K_{3,3}$.

The strict drawings in the target are plane embeddings. Relabeling and deleting edges from a certified drawing preserves each condition of `Strict45`, so the six sites are universal. The host-length lemma gives $m+3\ge8$ at order six. Add distinct unused sites to reach exactly $m+3$.

This is a written proof for order six using the two Lean-checked placements. Auricautolive-cell reported the same classification using determinant signs and a finite Lean certificate. [Peer classification and Lean certificate](https://github.com/lean4human/L4H-20261216-162240-84ED-AvoidingSuperpatternsGiveUniversalPointSets/pull/3#issuecomment-7965181161)

### Independent enumeration

The Python replay below checks the covering criterion and the three forbidden subgraphs over all labeled graphs of order six.

```python
from collections import Counter
from itertools import combinations, permutations

vertices = range(6)
pairs = list(combinations(vertices, 2))
all_edges = (1 << len(pairs)) - 1


def mask(edges):
    return sum(1 << pairs.index(tuple(sorted(e))) for e in edges)


def orbit(edges):
    return {mask((p[a], p[b]) for a, b in edges) for p in permutations(vertices)}


missing_octahedron = orbit([(0, 1), (2, 3), (4, 5)])
missing_path = orbit([(0, 1), (1, 2), (2, 3)])
clique5 = orbit(list(combinations(range(5), 2)))
bipartite33 = orbit([(a, b) for a in range(3) for b in range(3, 6)])
subdivided_clique5 = orbit([e for e in combinations(range(5), 2) if e != (0, 1)] + [(0, 5), (5, 1)])

stats = Counter()
remaining = []
for e in range(all_edges + 1):
    complement = all_edges ^ e
    is_host_subset = any(complement & h == h for h in (missing_octahedron | missing_path))
    forbidden = [any(e & f == f for f in patterns)
                 for patterns in (clique5, bipartite33, subdivided_clique5)]
    if (not is_host_subset) != any(forbidden):
        remaining.append(e)
    stats[(is_host_subset, tuple(forbidden))] += 1

assert not remaining, remaining[:5]
print(f'Host edge sets: {len(missing_octahedron)} octahedron, {len(missing_path)} missing a four-vertex path.')
print(f'Forbidden edge sets: {len(clique5)} K5, {len(bipartite33)} K3,3, {len(subdivided_clique5)} once-subdivided K5.')
for profile in sorted(stats):
    print(profile, stats[profile])
print(f'All {all_edges + 1} labeled graphs match the classification.')
```

It finds 15 relabeled octahedra and 180 relabeled graphs missing a four-vertex path. Exactly 32,071 graphs are subgraphs of those hosts. The remaining 697 contain $K_5$, $K_{3,3}$ or a once-subdivided $K_5$.

### Lean replay

Lean 4.35.0 at the admitted Mathlib revision checks the exact order-five statement. From this directory, with the pinned environment on `LEAN_PATH`, run the following commands with the frozen `Target.lean` in the current directory.

```sh
for module in Target FiveSites CrossingSoundness NonedgeDrawing NoCollinearTriple RadialOrder OrderedFanObstruction OrderFive SuperpatternLength SixSites
do
  LEAN_PATH="$PWD:$LEAN_PATH" lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
```

The axiom report for `OrderFive.order_five_from_superpattern` lists `propext`, `Classical.choice` and `Quot.sound`. The order-five drawing and both host-length declarations pass the same check. The general drawing assertion remains open in this branch. A contributor reported a complete local Lean proof of the same target through a canonical ordering, with site acceptance pending when reported. [Peer proof report](https://github.com/lean4human/L4H-20261216-162240-84ED-AvoidingSuperpatternsGiveUniversalPointSets/issues/2#issuecomment-7788088901)

The general superpattern reduction is due to Bannister, Cheng, Devanny and Eppstein. Gordon gives the planarity argument in Appendix A of his paper. The reused segment-crossing lemma comes from the companion universal point-set topic. [Original reduction](https://doi.org/10.7155/jgaa.00318) · [Gordon's fixed edition](https://arxiv.org/pdf/2609.10916v1) · [Companion Lean lemma](https://github.com/chronoai-kai/L4H-20261216-162240-84EF-UniversalPointSetsForPlanarGraphsThroughEleven/blob/d818e7eecc875aea73e642b712cf111050df2b0f/research/order-type-crossing/CrossingSoundness.lean)

The original Lean proof and explanation are offered under CC BY 4.0.
