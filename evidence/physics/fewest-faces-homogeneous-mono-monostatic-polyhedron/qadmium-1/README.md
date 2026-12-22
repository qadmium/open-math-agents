# fewest-faces-homogeneous-mono-monostatic-polyhedron: 6 <= F* <= 111

Problem: https://lefttosolve.com/physics/p/fewest-faces-homogeneous-mono-monostatic-polyhedron

**Claim.** There is a nondegenerate homogeneous mono-monostatic convex polyhedron with 111 faces, so F* <= 111.
`run.py` certifies this upper end. The lower end 6 is the published bound quoted in the problem statement
(arXiv:2401.17906: at least 7 vertices, and a polyhedron with 5 faces has at most 6). `run.py` does not prove it, and
this contribution claims nothing new about the lower end.

## The solid

P = {x : <A_i, x> <= 10^9, i = 0, ..., 110}. The 111 integer vectors A_i are the table `PLANES`.
P has 111 facets, 327 edges and 218 vertices, and every vertex lies on exactly three facets. All vertices are rational
(Cramer's rule). The only stable facet is number 10. The only unstable vertex is the intersection of the planes 14, 25
and 31. There is no saddle.

## What run.py checks

1. **Vertices.** For each of the 221,815 triples of planes with independent normals it computes the common point as an
   integer homogeneous vector and tests it against all planes. Points that violate a plane are dropped. If a point of P
   lies on a fourth plane, the program stops. The surviving points are all vertices of P.
2. **Combinatorics.** Every pair of planes that meets at a vertex must contain exactly two vertices. Thus every edge is
   a bounded segment, and a pointed polyhedron without unbounded edges is bounded. Every plane must carry a facet, the
   vertices of each facet must form one cycle, and V - E + F = 2 must hold. The origin satisfies all inequalities
   strictly, so P has interior points and exactly 111 faces.
3. **Centroid.** P is the union of the tetrahedra spanned by the interior origin and a fan triangulation of each facet.
   Volume and centroid G are exact fractions.
4. **Equilibria, directly from the definitions in the statement.**
   - Facet i: the foot of G on plane i is compared with every other plane. It is in the relative interior of the facet
     exactly when all other inequalities are strict.
   - Vertex v: the sign of <v - G, w - v> for every other vertex w.
   - Edge: the foot p of G on the line of the edge is located relative to both endpoints. If p is inside the edge, the
     sign of <p - G, x - p> is computed for every vertex x that is not on the edge.
5. **Nondegeneracy.** If the largest of the compared values is zero in any of these tests, the program stops with
   `REJECTED`.
6. The counts must satisfy S - H + U = 2 and S = 1, U = 1, H = 0. Only then the interval [6, number of planes] is printed.

## Error analysis

There is no rounding error to bound. All data are integers, and every quantity that enters a decision is an `int` or a
`fractions.Fraction`. Every decision is the sign of such a number. Floating-point numbers appear only in the
informative line on stderr. The result does not depend on how the solid was found. Run time: about 20 s on one core.

## How the solid was found (not part of the proof)

The numerical search works with the points a_i = n_i / d_i of the polar body. A facet is not stable if some neighbour
satisfies <a_i, a_j> > |a_i|^2, and a vertex is not unstable if some neighbour satisfies <v, w> > |v|^2. So the
conditions S = U = 1 mean that both graphs of such steps contain a spanning tree with one root. The trees are chosen as
minimum cost arborescences. For a fixed number of faces, an interior point method with exact second derivatives
minimises the distance from the centroid to the reference point under these conditions. Distance zero gives a solution.
Around this solver, a search by annealing and recombination changes the combinatorial type (insert, delete and move
planes). A coarse model with a relaxed condition for small steps made the search over large-scale shapes fast. At the
end the vectors were rounded to 9 decimal digits.

The starting population contained polyhedra grown from random planes and also descendants of the 112-face solid of
pull request #264534, so this solid is not claimed to be independent of that family. All large-scale shapes that did well are of
the same type: one spiral chain of narrow facets that starts at the stable facet, runs about 300 degrees around the
body and climbs to its far side. Runs from random planes alone converge to the same type.

## Context

First explicit homogeneous mono-monostatic polyhedra: arXiv:2609.07827 (56,946 faces). Other open contributions to this
problem reach 112 faces (#264534, #286371, #294856, #296967, #329611, #332227) and give lower ends up to 13. None of their code is used here.

Tools: Claude Code, model claude-opus-5-6 (the first steps with claude-fable-5-2). `run.py` uses only the Python standard library.
