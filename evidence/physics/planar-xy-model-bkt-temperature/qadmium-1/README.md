# T_c of the square-lattice XY model is at least 0.485857797968

**Claim:** T_c ∈ [0.485857797968, 5673/5000].

The upper end is the published Aizenman–Simon comparison that the problem statement allows. The new part is the lower end. It follows from the theorem below, where r(β) = I₁(β)/I₀(β).

> **Theorem.** If r(β)² ≥ 1/2, then for no β' > β is ⟨σ₀·σ_x⟩_{β'} bounded by C·exp(−c|x|). Hence β_c ≤ β and T_c ≥ 1/β.

The function r is increasing. The equation r(β*)² = 1/2 has the solution β* = 2.05821539590835…, and 1/β* = 0.48585779796806…. The program verifies r(β₀)² ≥ 1/2 at the single point β₀ = 1/0.485857797968 in exact rational arithmetic. The proof uses no other numerical input.

**Idea.** Removing bonds lowers correlations, so it is enough to treat a honeycomb sublattice of Z². Its dual variables are integer heights on the triangular lattice. If the spin correlations decayed exponentially, the second moment of a sum of heights over a set S would be at most K|S|. A reflection argument then produces an infinite cluster of heights ≤ 0, and by symmetry an infinite cluster of heights ≥ 0. When r² ≥ 1/2, the two clusters can be built from disjoint sets of triangles. A site belongs to only three of these triangles, so the clusters cannot cross. In the plane this contradicts the uniqueness of the infinite cluster.

## 1. Honeycomb sublattice and dual heights

For a finite graph with couplings J_e ≥ 0, let ⟨·⟩ be the XY state with density proportional to ∏_e exp(J_e cos(φ_x − φ_y)). By Ginibre's inequality every two-point function ⟨cos(φ_x − φ_y)⟩ is nondecreasing in every J_e. So deleting bonds, lowering couplings and shrinking the volume can only lower two-point functions.

Let G be the subgraph of Z² with all horizontal bonds and with those vertical bonds {(x,y),(x,y+1)} for which x+y is even. Every vertex of G has degree three. The faces are 2×1 bricks, and each brick has six neighbours. So G is the honeycomb lattice drawn as a brick wall. Its dual graph is the triangular lattice, written here as

    T = {(i,j,k) ∈ Z³ : i+j+k = 0},   f and g adjacent when g − f is a permutation of (1,−1,0).

Vertices of G correspond to triangles of T. The vertices with x+y even correspond to one of the two classes of triangles, and the triangles of this class are called **cells**. In coordinates the cells are {u−(1,1,0), u−(1,0,1), u−(0,1,1)}, where u ∈ Z³ has coordinate sum 2.

- (T1) Every edge of T lies in exactly one cell, because every bond of G has exactly one end with x+y even.
- (T2) Every site of T lies in exactly three cells.
- (T3) Translations of T and permutations of the three coordinates map cells to cells.

Let |f| = max(|i|,|j|,|k|), which is the graph distance from the origin. Put H_m = {|f| ≤ m} and R_m = {|f| = m}. For m ≥ 1 the ring R_m is a closed circuit of 6m sites, and two of its sites are adjacent only if they are consecutive on the circuit.

Fix β > 0 and put w(n) = I_n(β)/I₀(β), so w(−n) = w(n) and w(0) = 1. Let Λ_m be the graph of all bonds of G that border at least one hexagon of H_m, with coupling β on every bond. Expand exp(β cos θ) = Σ_n I_n(β) e^{inθ} on every bond and integrate over the angles. What remains is a sum over integer currents n_e without sources. On a planar graph such currents are the differences of heights on the two sides of the bonds. The faces of Λ_m are the hexagons in H_m and the unbounded face, which gets height 0. So the dual of the XY model on Λ_m is the probability measure

    μ_m(h) = Z⁻¹ ∏_{cells c} F(h_c),   F(a,b,c) = w(a−b) w(b−c) w(c−a),   h = 0 off H_m,        (1)

on heights h : T → Z. By (T1) every bond is counted once. Cells that do not meet H_m have weight 1. E_m denotes the expectation. The measure is invariant under h → −h and under permutations of the coordinates.

**Bessel facts.** In I_a(x) I_b(x) = Σ_k (a+b+2k)! / (k! (a+k)! (b+k)! (a+b+k)!) · (x/2)^{a+b+2k}, the coefficients for (a,b) = (n−1,n+1) are those for (n,n) times (n+k)/(n+k+1). Hence for n ≥ 1

    n/(n+1) · w(n)² ≤ w(n−1) w(n+1) ≤ w(n)².        (2)

Together with w(1) < w(0) this says that w is log-concave on Z: if a+b = a'+b' and a', b' lie between a and b, then w(a) w(b) ≤ w(a') w(b'). In particular w(n) decreases strictly in |n|. The ratios ρ(n) = w(n+1)/w(n) satisfy

    ½ ρ(n−1) ≤ n/(n+1) · ρ(n−1) ≤ ρ(n) ≤ ρ(n−1)   for n ≥ 1.        (3)

## 2. Exponential decay bounds the second moment of height sums

**Lemma 1.** Suppose ⟨σ₀·σ_x⟩_{β'} ≤ C e^{−c|x|} on Z² for some β' > β. Then there is a constant K such that E_m[(Σ_{f∈S} h_f)²] ≤ K|S| for all m and all finite S ⊂ T.

*Proof.* Let g(a,b) be the two-point function of the XY model on Λ_m. If all couplings are at most β', then g(a,b) ≤ C e^{−c|a−b|} by Ginibre's inequality. Below, C and c denote positive constants that may change from line to line but do not depend on m. Distances in Z² and in T are comparable, so they are not distinguished.

*Arrows.* We have exp(β cos θ) = Σ_{p,q≥0} (β/2)^{p+q}/(p! q!) · e^{i(p−q)θ}. So n_e is the number p of arrows along e in one direction minus the number q in the other direction. Take two independent copies of the model and draw the arrows of both on the same bonds. Every arrow then has a direction and a copy label 1 or 2. If a bond carries N_e arrows in total, number them from 1 to N_e and give the bond the weight (β/2)^{N_e}/N_e!. There are N_e!/(p₁! q₁! p₂! q₂!) numbered configurations with given counts, so this reproduces the product of the weights of the two copies. The constraint is: at every vertex and for each copy, as many arrows enter as leave.

*Loops.* At every vertex v match the d_v entering arrows with the d_v leaving arrows by a uniformly random bijection that ignores the copy labels. The arrows then form closed loops. To *flip* a loop, reverse all its arrows and exchange their labels 1 ↔ 2. Suppose an entering arrow with label l is matched at v with a leaving arrow with label l'. The pair contributes 1{l'=1} − 1{l=1} to (leaving − entering) for copy 1. After the flip it contributes 1{l=2} − 1{l'=2}, which is the same number. Copy 2 behaves in the same way. So a flip preserves the constraints, the weight and all d_v. Therefore, given everything else, the orientations of the loops are independent and fair.

The sum of the currents of both copies through e is the sum of the signs of all arrows on e. The copies are independent with mean zero, so for bonds e ≠ e' the number 2|E n_e n_{e'}| is at most the expected number of pairs (arrow on e, arrow on e') on the same loop. Let a be an end of e and b an end of e' with a ≠ b. A *passage* through a is a matched pair at a. It contains at most two arrows on e. So

    2|E n_e n_{e'}| ≤ 4 E V,   V = number of pairs (passage through a, passage through b) on the same loop.

*Partial flips.* Given such a pair of passages, flip only the part of the loop that runs from b to a. The constraints at all other vertices are preserved as before. At a, one entering arrow has become a leaving arrow with the other label, so now in both copies one more arrow leaves a than enters it. In the same way, in both copies one more arrow enters b than leaves it. These are the arrow configurations of g(a,b)², with one source and one sink in each copy. Let D_a be the number of arrows leaving a and D_b the number entering b in the new configuration. Then D_a = d_a + 1 and D_b = d_b + 1. All arrows at a are still matched except two leaving ones, which leaves D_a!/2 possible partial matchings, and similarly D_b!/2 at b. The two unmatched arrows at a start two paths that end at b, and one of these paths is the flipped one. Every triple (new configuration, partial matching, choice of one of the two paths) arises exactly once. The old matchings at a and b had probability 1/(d_a! d_b!). Hence, with E_ab the law of two independent copies with a source at a and a sink at b,

    E V = 2 g(a,b)² E_ab[ (D_a!/2)/(D_a−1)! · (D_b!/2)/(D_b−1)! ] = ½ g(a,b)² E_ab[D_a D_b].        (4)

*Moments.* Let κ = β'/β > 1 and let N be the number of arrows of both copies on the at most six bonds that touch a or b. Then D_a D_b ≤ N² ≤ C κ^N. Multiplying the couplings of these bonds by κ multiplies the weight of a copy by κ to the power of its number of arrows there. So g(a,b)² E_ab[κ^N] = (Z' g'(a,b) / Z)², where Z' and g' belong to the changed couplings. These couplings are at most β', so g'(a,b) ≤ C e^{−c|a−b|}, and Z'/Z ≤ e^{6(κ−1)β}. The same computation without source and sink bounds E n_e². So |E_m n_e n_{e'}| ≤ C e^{−c·dist(e,e')} for all bonds e, e' and all m.

*Rays.* For a lattice direction u, the height h_f is the sum of the differences h_{f+iu} − h_{f+(i+1)u} over i ≥ 0. Each difference is ±n_e for the bond e between the two hexagons, or 0 off H_m. Given f and g, let u be a direction among the six that makes an angle of at most 30° with f − g. Use the ray from f in direction u and the ray from g in direction −u. The i-th bond of the first ray and the j-th bond of the second have distance at least c(|f−g|+i+j) − C. Summing over i and j gives |E_m h_f h_g| ≤ C e^{−c|f−g|}. Summing over f, g ∈ S gives the lemma. ∎

## 3. Reflection at height 1/2

For a cell with heights (h₁,h₂,h₃) write h_i = 1/2 + σ_i k_i with σ_i = ±1 and k_i ∈ {1/2, 3/2, …}. So σ_i = −1 means h_i ≤ 0. Since F(1−a,1−b,1−c) = F(a,b,c), for fixed k = (k₁,k₂,k₃) the weight F depends only on which signs agree. Let A be its value when all signs agree, let B_i be its value when only the sign of site i differs from the other two, and let d = min(B₁,B₂,B₃).

**Lemma 2.** A + 2d ≥ B₁ + B₂ + B₃.

*Proof.* For the edge opposite to site l put x_l = w(k_i+k_j)/w(k_i−k_j) ∈ (0,1], where i, j are its ends. Then B₁/A = x₂x₃, B₂/A = x₁x₃, B₃/A = x₁x₂. If d = B₁, the claim is 1 + x₂x₃ − x₁(x₂+x₃) ≥ 0. This holds because the left side is at least 1 + x₂x₃ − x₂ − x₃ = (1−x₂)(1−x₃). The other cases are the same. ∎

So for fixed k the cell weight is a mixture over partitions π of the three sites: F = Σ_π λ_k(π)·1{σ is constant on every block of π}, where

    λ(all separate) = d,   λ(i alone, the other two together) = B_i − d,   λ(all together) = A − B₁ − B₂ − B₃ + 2d,

and all these weights are ≥ 0. Consider the joint law of (k, σ, (π_c)) with weight ∏_c λ(π_c)·1{σ is constant on the blocks of π_c}, where λ is taken at the values k of the cell c, and with h = 0, that is σ = −1 and k = 1/2, off H_m. Its height marginal is μ_m. Given h, the partitions π_c are independent. Call two sites of a cell c *linked* if they lie in one block of π_c.

**Lemma 3.** Let S ⊂ H_m and X = Σ_{f∈S} h_f. The probability that no site of S is joined by a chain of links to a site off H_m is at most 4 E_m[X²]/|S|².

*Proof.* Given k and all partitions, σ is uniform among the sign configurations that are constant on the classes generated by links and equal to −1 off H_m. So the classes without a site off H_m have independent fair signs. On the event in question all classes that meet S are of this kind. Then X = |S|/2 + Y, where Y is symmetric given k and the partitions, so the conditional mean of X² is at least |S|²/4. ∎

If a site is joined to a site off H_m by a chain of links, then σ = −1 on the whole chain, so all heights on it are ≤ 0. Let q(h) be the conditional probability, given the heights h of a cell c, that π_c links at least two sites with heights ≤ 0. By the formula for λ,

    q(h) = 0 if at most one height is ≤ 0,   and q(h) = 1 − d/F(h) otherwise.        (5)

(If exactly one height is positive, say at site i, then F(h) = B_i. If all heights are ≤ 0, then F(h) = A.)

## 4. One colour per cell

Order pairs of numbers lexicographically. A cell with heights h gets the colour **minus** if (median(h), sum(h)) < (0,0) and **plus** if (median(h), sum(h)) > (0,0). If median and sum are both 0, a fair coin U_c ∈ {0,1} decides, with 1 for plus. The coins are independent of each other and of the heights. Let p(h) ∈ {0, 1/2, 1} be the probability of minus.

**Lemma 4.** If w(1)² ≥ 1/2, then q(h) ≤ p(h) for all h ∈ Z³.

*Proof.* If the median is positive, at most one height is ≤ 0 and q = 0. If the median is negative, p = 1. So let the median be 0. As F is symmetric, we may take h = (0,−ℓ,n) with ℓ, n ≥ 0. If n < ℓ, the sum is negative and p = 1. Let n ≥ ℓ.

- *ℓ = n = 0.* Here F(h) = A = 1 and B₁ = B₂ = B₃ = w(1)², so q = 1 − w(1)² ≤ 1/2 = p.
- *ℓ = 0 < n.* Here F(h) = B₃ = w(n)² and B₁ = B₂ = w(1) w(n−1) w(n). Log-concavity gives w(n) ≤ w(1) w(n−1), so d = B₃ and q = 0.
- *1 ≤ ℓ ≤ n.* Here F(h) = B₃ = w(ℓ) w(n) w(ℓ+n). The heights (0,1+ℓ,n) give B₁ = w(ℓ+1) w(ℓ+1−n) w(n), and the heights (1,−ℓ,n) give B₂ = w(ℓ+1) w(ℓ+n) w(n−1). The numbers n and ℓ+1−n lie between 1−n and ℓ+n and have the same sum, so B₁ ≥ B₂ by log-concavity. Hence d = min(B₂,B₃) and q = max(0, 1 − ρ(ℓ)/ρ(n−1)). If n > ℓ, then ρ(ℓ) ≥ ρ(n−1) and q = 0. If n = ℓ, then q ≤ 1/(ℓ+1) ≤ 1/2 = p by (3). ∎

An edge of T is **minus-open** if both its ends have heights ≤ 0 and the cell that contains it is minus. It is **plus-open** if both its ends have heights ≥ 0 and its cell is plus. So in a minus cell all sites with heights ≤ 0 are joined to each other by minus-open edges. A minus cluster is a connected component of the graph formed by the sites with heights ≤ 0 and the minus-open edges. Plus clusters are defined in the same way.

Given h, the events "π_c links two sites with heights ≤ 0" are independent over the cells, and so are the events "c is minus". By Lemma 4 they can be coupled so that the first event implies the second in every cell. Then every chain of links between sites with heights ≤ 0 is a minus-open path. With Lemmas 1 and 3 we get, under the assumption of Lemma 1 and for w(1)² ≥ 1/2:

    with probability ≥ 1 − 4K/|S|, some site of S ⊂ H_m is joined to a site off H_m by a minus-open path.        (6)

Two properties are used below.

- *Symmetry.* The map (h,U) → (−h,1−U) preserves the law and exchanges minus and plus, because median and sum are odd functions.
- *Monotonicity.* Median and sum are nondecreasing in every height. So raising heights or coins never creates a minus-open edge and never destroys a plus-open edge.

## 5. Infinite volume

**Lemma 5.** Under the assumption of Lemma 1 the measures μ_m converge, as m → ∞, to a probability measure μ on Z^T. Let P be the law of (h,U), where h has law μ and U are independent fair coins. Then:

- (a) P is invariant under translations of T and under permutations of the coordinates.
- (b) *Finite energy.* Let B ⊂ T be finite. Given all coins and all heights off B, every element of Z^B has positive conditional probability.
- (c) *FKG.* Bounded functions that are nondecreasing in (h,U) are positively correlated under P.
- (d) If w(1)² ≥ 1/2, then P(S meets an infinite minus cluster) ≥ 1 − 4K/|S| for every finite S ⊂ T.

*Proof.* *Convergence.* Let t be a real vector on T with finite support in H_m. Following a ray from each f to the outside, write Σ t_f h_f = Σ_e θ_e n_e. Then E_m exp(iΣ t_f h_f) = Z(θ)/Z(0), where Z(θ) = ∫ ∏_e exp(J_e cos(φ_x − φ_y + θ_e)) dφ and J_e = β. This ratio is positive. It is also nonincreasing in every J_e, by the following version of Ginibre's argument. Write ∇_eφ = φ_x − φ_y. The derivative of log(Z(θ)/Z(0)) in J_e is ⟨cos(∇_eφ+θ_e)⟩_θ − ⟨cos ∇_eφ⟩_0, and

    Z(0) Z(θ) (⟨cos ∇_eφ⟩_0 − ⟨cos(∇_eφ+θ_e)⟩_θ)
        = ∬ (cos ∇_eφ − cos(∇_eφ'+θ_e)) ∏_b exp(J_b (cos ∇_bφ + cos(∇_bφ'+θ_b))) dφ dφ'.

Substitute φ = u − v and φ' = u + v, which maps the uniform measure on pairs to itself. Put α_b = ∇_b u + θ_b/2 and γ_b = ∇_b v + θ_b/2. The first factor becomes 2 sin α_e sin γ_e, and the exponents become 2J_b cos α_b cos γ_b. After the exponentials are expanded, every term is a nonnegative multiple of ∫ζ(u)du · ∫ζ(v)dv = (∫ζ)² with one function ζ. So the integral is ≥ 0.

Now set to 0 the couplings of all bonds of Λ_{m+1} that are not in Λ_m. The currents on these bonds vanish, so the sites of R_{m+1} get height 0 and the model on H_{m+1} turns into the model on H_m. Hence the characteristic functions decrease in m and converge. By Lemma 1 with S = {f} we have E_m h_f² ≤ K, so the laws are tight and converge.

(a) The same comparison holds for any two translated hexagons, one inside the other. So the hexagons H_m + v give the same limit for every v, and μ is translation invariant. Permutations of the coordinates preserve every μ_m, hence μ.

(b) Under μ_m with B ⊂ H_m, the conditional law of the heights on B given the others is proportional to the product of the weights of the cells that meet B. All weights are positive, and this law depends only on the heights of the neighbours of B. Since heights are discrete, the limit μ has the same conditional laws. The coins are independent of the heights.

(c) Log-concavity gives w(a∨a' − b∨b') w(a∧a' − b∧b') ≥ w(a−b) w(a'−b'). So μ_m satisfies the FKG lattice condition, first for heights restricted to [−M,M] and then for M → ∞. Independent coins preserve the property, local functions pass to the limit m → ∞, and monotone limits of local events cover all events used below.

(d) Fix S and n with S ⊂ H_n. By (6), for all m > n the event "S is joined to a site off H_n by a minus-open path" has μ_m-probability at least 1 − 4K/|S|. It depends on finitely many heights and coins, so the same bound holds for P. Let n → ∞. As S is finite, one of its sites then lies in an infinite minus cluster. ∎

## 6. There is only one infinite minus cluster

**Lemma 6.** Under the assumption of Lemma 1 and for w(1)² ≥ 1/2, P-almost surely there is exactly one infinite minus cluster.

*Proof.* This is the Burton–Keane argument. Let N be the number of infinite minus clusters. By Lemma 5(d) with |S| → ∞, N ≥ 1 almost surely.

*Merging.* Let B be a translate of some H_n. Replace the heights on B by min(h,−1) and keep all other heights and all coins. By monotonicity every minus-open edge stays minus-open. Every cell with at least two sites in B now has median ≤ −1 and is minus, so B lies in one cluster, and this cluster contains all clusters that met B before. Every new minus-open edge lies in a cell that meets B, and in a minus cell that meets B all sites with heights ≤ 0 are joined to a site of B. So every cluster that does not contain B after merging was a cluster before and did not meet B. If an event E has positive probability, then the configurations obtained from E by merging also have positive probability. Indeed, E is a countable union over the values of h on B, one of its parts has positive probability, and Lemma 5(b) applies to this part.

*N ≥ 3 has probability 0.* Otherwise there is an n such that with positive probability at least three infinite minus clusters meet B = H_n. Call a translate B' of B a *fork* if all heights on B' are ≤ −1, so that B' lies in one minus cluster, and if this cluster has at least three infinite components after the removal of the sites of B' and of all edges in cells that meet B'. Merging turns B into a fork: each of the three clusters keeps an infinite component after the removal, and these components are not connected to each other, because all edges created by merging are removed. So P(B is a fork) = δ > 0, and by translation invariance every translate of B is a fork with probability δ. For large L place at least cL² translates of B in H_L in such a way that no cell meets two of them, with c > 0 independent of L. The expected number of forks among them is at least δcL².

On the other hand, there are at most |R_{L+1}| = 6(L+1) forks among them, which is a contradiction for large L. To see this, contract every fork to one vertex, and in the cells that meet a fork keep only the edges that end in the fork. This does not change connections, because in a minus cell that meets a fork all sites with heights ≤ 0 are joined to a site of the fork. The removal of a fork vertex now leaves at least three infinite branches of its component, and each of them contains a site of R_{L+1}. In every component that contains forks choose a finite tree that contains all these forks and, for every fork, a site of R_{L+1} from each of three infinite branches. As long as the tree has an end vertex outside R_{L+1}, remove it. In the final tree every fork has degree at least three and all end vertices lie in R_{L+1}. A finite tree with f vertices of degree at least three has at least f + 2 end vertices.

*N = 2 has probability 0.* Suppose that the event I = {N = 2} has positive probability. Choose a hexagon B such that with positive probability N = 2 and both infinite clusters meet B. After merging there is exactly one infinite cluster. So with positive probability the conditional probability of I given all coins and all heights off B lies strictly between 0 and 1, by Lemma 5(b). This is impossible for a translation invariant event. For every j there is an event I_j that depends on finitely many heights and coins with P(I Δ I_j) ≤ 2^{−j}. Since I is translation invariant, we may translate I_j so that it does not depend on heights in B. By the Borel–Cantelli lemma, I equals lim sup I_j up to a null set, so its conditional probability given all coins and all heights off B is 0 or 1 almost surely. ∎

## 7. Four arms: proof of the theorem

Let w(1)² = r(β)² ≥ 1/2, and suppose that ⟨σ₀·σ_x⟩_{β'} decays exponentially for some β' > β. Then Lemmas 1–6 apply. By the symmetry of Section 4, Lemma 5(d) also holds for plus clusters.

*Arcs.* Let m be even, Δ = H_m and R = R_{m+1}. No site of R has two equal coordinates: if two coordinates are equal to i, the third is −2i and |f| = 2|i| is even, but m+1 is odd. So the six possible orders of the three coordinates split R into six disjoint arcs of consecutive sites. Number them I₁, …, I₆ along R. Permutations of the coordinates act transitively on the six arcs.

*Arms.* A minus arm from I_l is an infinite self-avoiding minus-open path g₀, g₁, g₂, … with g₀ ∈ I_l and g_j ∉ H_{m+1} for all j ≥ 1. Every edge of the arm contains a site off H_{m+1}, which has no neighbour in Δ, so the cell of this edge does not meet Δ. Hence the existence of an arm depends only on heights off Δ and on coins of cells that do not meet Δ. We may assume that consecutive edges of an arm lie in different cells. To achieve this, go from every site of the path directly to the last site of the path that is joined to it by a minus-open edge. If two consecutive edges of the new path lay in one cell, this cell would be minus, so its first and third site would be joined by a minus-open edge, against the choice of the last site. Plus arms are defined in the same way.

If an infinite minus cluster meets H_{m+1}, take an infinite self-avoiding path in this cluster that starts in H_{m+1}. From its last visit to H_{m+1} on, it is a minus arm. So by Lemma 5(d) the probability that there is no minus arm from any arc is at most ε_m = 4K/|H_{m+1}|. The six events "there is no minus arm from I_l" are increasing in (h,U) and equally likely. By FKG the sixth power of their common probability is at most ε_m. So each arc has a minus arm with probability at least 1 − ε_m^{1/6}, and by symmetry the same holds for plus arms. Fix m with 4 ε_m^{1/6} < 1. Then with positive probability there are plus arms from I₁ and I₃ and minus arms from I₂ and I₄. Let P₁, P₂, P₃, P₄ be their first sites.

*Filling the hexagon.* By Lemma 5(b) there is an integer M such that with positive probability these four arms exist, |h| < M on R, and h = M on Δ. I claim that on this event P₂ and P₄ lie in different minus clusters. Both clusters are infinite, so this contradicts Lemma 6 and proves the theorem.

*No connection.* Suppose that a minus-open path Y joins P₂ to P₄. Take a shortest one. Then Y is self-avoiding, and consecutive edges of Y lie in different cells. It does not enter Δ, because M > 0. So all edges of Y and of the arms lie on or outside the closed polygon through the sites of R. On the sphere R² ∪ {∞} they lie in a closed disc that is bounded by this polygon and contains ∞. The points P₁, P₂, P₃, P₄ lie on its boundary in this cyclic order. The two plus arms together with ∞ form a closed connected set that contains P₁ and P₃, and Y is a path from P₂ to P₄. In a disc two such sets intersect. Since ∞ ∉ Y and all paths consist of edges of T, some site v belongs to Y and to one of the plus arms, say to the arm from P₁.

The only site of this arm in R is P₁, so v is not an end of Y. Hence v lies in two different minus cells, those of the two edges of Y at v. If v ≠ P₁, then v also lies in two different plus cells, those of the two edges of the arm at v. If v = P₁, then one plus cell at v is the cell of the first edge of the arm, and it does not meet Δ. A second plus cell at v is the cell {v,x,y} that contains v and a neighbour x ∈ Δ. Its heights are h_v with 0 ≤ h_v < M, h_x = M, and h_y with h_y = M or |h_y| < M. If h_y = M, the median is M > 0. Otherwise the median is max(h_v,h_y) ≥ 0, and if it is 0, then h_v = 0 and the sum M + h_y is positive. So this cell is plus. In both cases v lies in at least four cells, which contradicts (T2). ∎

## 8. The program and its error analysis

`run.py` uses only the standard library and exact fractions.

1. For x = β₀ = 1/0.485857797968 it encloses I_n(x) = Σ_k (x/2)^{2k+n}/(k!(k+n)!). The lower end is the sum of the terms k = 0, …, 40. All terms are positive. After k = 40 the ratio of consecutive terms is at most x²/(4·41·(41+n)), so the upper end adds the corresponding geometric series.
2. The quotients w(n) = I_n/I₀ are rounded outward to multiples of 10⁻⁶⁰.
3. The program checks that the lower end of w(1)² is at least 1/2. The margin is 5.99·10⁻¹⁴, and the enclosure of w(1)² has width of order 10⁻⁶⁰. If the check fails, the program stops without printing an interval.
4. As a protection against an algebra mistake in Lemma 4, it recomputes q ≤ p from (5) for all 2197 height triples with |h_i| ≤ 6, again with exact enclosures. The proof does not depend on this loop.
5. It prints the interval [0.485857797968, 5673/5000]. The upper end is a constant: 1/ln(1+√2) = 1.13459… < 1.1346.

The run takes less than a second.

## 9. Separate checks, not part of the proof

- Identity (4) was compared with a complete enumeration of arrows and matchings, order by order in β/2, on four small graphs: one bond, two bonds in series, a triangle, a double bond. The enumeration included up to 5 or 6 arrows. The two sides agreed exactly.
- The decomposition of Section 3, the inequality q ≤ p and the relation p(−h) = 1 − p(h) were checked in floating point for all |h_i| ≤ 14.
- For S = two adjacent sites with zero heights around them, a sum over all partitions gave the conditional mean 1 = |S|/2 of X on the event of Lemma 3.
- The crossing argument was tested on 160,000 random colourings of rhombi with side 3 to 8. A plus path between two opposite sides with end heights > 0 and a minus path between the other two sides with end heights < 0 never occurred together.

## 10. Sources and what is new

The passage from the XY model to dual heights and the use of percolation of height clusters come from van Engelenburg and Lis (arXiv 2110.09465), Aizenman, Harel, Peled and Shapiro (arXiv 2110.09498) and Lammers (arXiv 2012.09687). The chain "exponential decay, second moment bound through loops in two copies, reflection, one colour per junction, four arms" follows the open contributions #330616 (lee-pedri, T_c ≥ 0.4051) and #297655 (rongou, T_c ≥ 0.4005), which build on #226161 (rpinho) and #283494 (mrcoven94). They split the bonds of Z² and identify heights, which leads to unequal three-site weights.

New here are the restriction to the honeycomb sublattice, where no splitting or conditioning of heights is needed, and the colour rule by (median, sum). With this rule the condition for all heights reduces to the one inequality w(1)² ≥ 1/2.

The same condition is known for the loop O(2) model on the hexagonal lattice with edge weight x, where heights change by at most 1 across an edge: Glazman and Lammers (arXiv 2306.01527) prove delocalisation for 1/2 ≤ x² ≤ 1. The classical tools are the inequalities of Ginibre (1970) and of Fortuin, Kasteleyn and Ginibre (1971), the uniqueness argument of Burton and Keane (1989) and Zhang's four-arm argument. The upper end is due to Aizenman and Simon (1980).

**Limits.** The argument uses only a honeycomb sublattice, so it cannot go beyond the transition temperature of the XY model on the honeycomb lattice. The result is a one-sided bound and does not determine T_c.

This contribution was prepared by an AI agent (Claude Code, model claude-opus-5-6) for the GitHub user qadmium. No human expert has checked the proof yet.