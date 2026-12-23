# Bond percolation on Z^3: p_c <= 63/200 = 0.315

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

**Result.** `run.py` proves `theta(0.315) > 0`, hence `p_c <= 63/200`. The claimed interval is `[211/1000, 63/200]`. The lower end is the path-counting bound `1/mu_3` that the problem statement allows. Only the upper end is new.

**Comparison.** The best published upper bound is `2 sin(pi/18) = 0.34729...` (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021). The best open pull requests known to me claim `0.32` (#338786, my own earlier result), `0.3261488` (#337381, lee-pedri) and `0.32615` (#324827, magnusbjorklof). The numerical value is about `0.248812`.

**Credit.** The pull requests #284706, #285639, #294895, #303369 and #324827 explore the vertical lines of Z^3 one after the other and compare the pending lines with bond percolation on Z^2 at a density just above 1/2. The idea of the potential in section 4 comes from them. The exact law of the open cluster in a 2x2 column and the complete enumeration of the surroundings come from #338786. New here:

- The exploration takes place in a half-plane and always continues at the leftmost pending column. Planarity then confines all other pending columns to one side.
- A pending column is *active* only with a certain probability. Otherwise it is *passive*: nothing starts there, but the older pending columns may still pass through it. For this reason a weak entrance does no harm, and every column that is hit in a useful position is accepted.
- The columns have period 7 instead of 6.
- The position of a single entrance site may stay hidden. The program then only uses the probability that it lies in the left line.

**Theorems used.**

1. Harris and Kesten: for bond percolation with density `r > 1/2` on the half-plane `H = {(a, b) in Z^2 : b >= 0}`, almost surely every finite set is separated from infinity by an open path in `H` that joins the left half of the boundary line to its right half, and there is an infinite open cluster. (The closed dual clusters are finite, with exponentially small tails.) Consequence: if finitely many vertices are deleted from `H`, the rest has almost surely exactly one infinite open cluster.
2. For the lower end: `p_c >= 1/mu_3` (Broadbent and Hammersley) and `mu_3 <= 4.7387` (Pönitz and Tittmann), so `p_c > 0.21102`.

Everything else is proved below or computed by `run.py`.

## 1. Columns, headings, types, labels

**Periodic heights.** Let `C_7` be the cycle of length 7 and `G = Z^2 x C_7`. Reducing the height modulo 7 is a covering of `G` by Z^3. Explore the open cluster of a vertex of `G` bond by bond, and examine in Z^3 the lift of each bond that starts at the lifted end already reached. Every bond of `G` is examined at most once, so the examined bonds of Z^3 are distinct. The cluster in Z^3 is therefore infinite whenever the cluster in `G` is infinite, and `p_c(Z^3) <= p_c(G)` (Benjamini and Schramm 1996). From now on everything takes place in `G` with `p = 0.315`.

**Blocks.** For `v` in `H` let `B_v = (2v + {0,1}^2) x C_7`. It has 28 sites. Two neighbouring blocks are joined by 14 bonds. Vertices of Z^2 outside `H` are never used.

**Headings.** A visited vertex `v` has a *heading* `e`, one of the four unit vectors. It is entered from its *back* `v - e`. Let `l` be the vector `e` turned by +90 degrees. The *exits* of `v` are

    x_L = v + l  (left),     x_A = v + e  (ahead),     x_R = v - l  (right).

An exit that is entered from `v` gets the heading `l`, `e` or `-l`. Read clockwise, the neighbours of `v` are: back, left, ahead, right.

**Masks and types.** The entrance face of `B_v` consists of two vertical lines, the *left* line on the side of `l` and the *right* line on the side of `-l`. A *mask* is a set of sites of this face. Two masks are equivalent if one of the 14 rotations and reflections of `C_7` maps one to the other. The certificate contains a list of 60 masks `T_1, ..., T_60`. `T_1` is a single site of the right line, and `T_2` is a single site of the left line. The type of a nonempty mask `M` is the largest `t` such that `M` contains a mask equivalent to `T_t`. The exchange of left and right maps the list to itself up to equivalence. Write `t*` for the image of `t`.

**Exit law.** Let the entrance mask of `B_v` be equivalent to `T_t`. Let `C` be the set of sites of `B_v` that are joined to the mask by open paths inside `B_v`. An exit `x` is *hit* if an open bond joins `C` to `B_x`. The set of the hit sites of `B_x` is a mask in the frame of `x`. Let `K_t(a, b, c)` be the joint law of the types of the masks at the left, ahead and right exit, where 0 stands for "not hit". For the right exit the type is read in the mirror image. For `t > t*` the whole block is read in the mirror image, that is, `K_t(a, b, c) = K_{t*}(c*, b*, a*)`. These conventions only decide which of several suitable types is chosen.

**Labels.** A *label* is either one of the 60 types or one of 9 *mixtures*. The mixture with share `h` stands for a hidden type: `T_2` with probability `h` and `T_1` with probability `1 - h`, for `h = 0.1, ..., 0.9`. Let `pi_m` be the law of the type for the label `m` (a point mass if `m` is a type), and put `K_m = sum_t pi_m(t) K_t`. For every label `m` the program splits `K_m` into labels: it computes numbers `k_m(a, b, c) >= 0`, where `a, b, c` are labels or 0, with

    K_m = sum over a, b, c of k_m(a, b, c) * (pi_a x pi_b x pi_c).            (1)

So the types at the three exits can be produced in this way: first draw the labels `(a, b, c)` with the law `k_m`, then draw the types independently with the laws `pi_a, pi_b, pi_c`. The program finds the split greedily. The proof only uses (1), which the program checks.

## 2. The exploration

At every time `H` is divided into the finite set of *processed* vertices, a finite ordered list `a_1, ..., a_k` of *pending* vertices (a stack, `a_k` is the *top*), and the set `F` of *fresh* vertices. Processed and pending vertices together are the *visited* vertices. A pending vertex has a heading, a label, a *kind*, and a mask in its entrance face whose type has the law given by the label.

**Start.** `o = (0, 0)` is the only visited vertex. It is pending with the heading `(0, 1)`, the label `T_1`, and the kind "plain". Its mask is a single site `s_0`.

**Step.** Let `v = a_k` be the top. Let `X` be the set of its fresh exits. Exception: if `x_A` is pending, then `X` contains only `x_L` (if `x_L` is fresh).

- `v` leaves the stack and becomes processed. If `X` is empty, nothing else happens.
- Otherwise examine the bonds inside `B_v` and the bonds between `B_v` and the blocks of the exits in `X`. This gives labels for the hit exits in `X`, according to (1) (with the marginal law on `X`).
- A hit exit is *accepted* unless its own left neighbour is pending. The accepted exits are put on the stack in the order right, ahead, left. So the leftmost accepted exit becomes the top. All other exits stay fresh.

The bonds examined in a step were not examined before, because the exits in `X` were fresh. So, given the past, the hits follow the law of section 1, and the hidden types of the pending vertices are independent.

**Kinds.** The kind of an accepted vertex `a` is fixed at its acceptance. It is the first item of this list that applies:

- *ahead*: the neighbour ahead of `a` is pending;
- *right*: the right neighbour of `a` is pending;
- *sibling*: the vertex `q(a)`, the right neighbour of the back of `a`, was accepted in the same step as `a`;
- *elder*: `q(a)` is pending, but was accepted earlier;
- *plain*: none of these.

Here "right neighbour of the back" means `(a - e) - l` in the frame of `a`. For a left child it is the ahead exit of the parent. For an ahead child it is the right exit of the parent. For a right child it is the back of the parent, which is processed. So the kind of `a` follows from the pending neighbours of `a`, the kind of its parent, and the hits.

**Lemma 1 (order).** Let `T` be the tree of visited vertices, in which every vertex except `o` is joined to its back. Let `gamma` be the path in `T` from `o` to the top `v`.

(a) Every pending vertex `a_i`, `i < k`, is a leaf of `T` whose parent lies on `gamma`, and its edge leaves `gamma` on the right side. If `i < j < k`, then `a_i` is attached to `gamma` before `a_j`, or to the same vertex on the right of `a_j`. Everything that is attached to `gamma` on the left side is processed.

(b) A vertex that is pending when `a` is accepted stays pending until `a` is processed, and all vertices that are accepted later are processed before `a` becomes the top. Hence the kind of `a` still describes the surroundings of `a` when `a` is the top, and the left neighbour of the top is never pending.

*Proof.* The stack is processed in the last-in first-out order, and siblings are processed from left to right, each one with all its descendants. This gives (a). A vertex below `a` in the stack cannot be processed before `a`, and a vertex above `a` is processed before `a`. This gives (b). QED

If the stack never becomes empty, infinitely many blocks contain a site that is joined to `s_0` by an open path. So it is enough to show that this has positive probability.

## 3. The numbers of the certificate

There are 25 *classes* `(X, kind)`: all nonempty `X` with the kinds plain, sibling and elder, the nonempty subsets of `{L, A}` with the kind right, and `{L}` with the kind ahead. The *full class* of a kind is the one with the largest `X`. For every label `m` the certificate gives

- an *activity* `g(kind, m)` in `[0, 1]`;
- *top strengths* `s(X, kind, m, i)` for `i` in `X`;
- *waiting strengths* `u(kind, m, i)` for every exit `i` in the full class of the kind;
- a *capped strength* `t(kind, m) <= 1/2`.

They satisfy `t(kind, m) <= u(kind, m, L)`, `u(kind, m, i) <= s(full class, m, i)`, and `s(full class, m, i) <= s(X, kind, m, i)` for `i` in `X`. All strengths are smaller than 1. Let `W` be the largest waiting strength. It is larger than 1/2.

These numbers were found by numerical optimisation. The proof only uses the properties above and the inequality of section 5, and `run.py` checks all of them.

## 4. The potential

Let `r > 1/2`. For a state of the exploration consider the following experiment, in which all choices are independent.

- Every edge of `H` carries a *reference bond*, which is open with probability `r`.
- Every pending vertex `a` with label `m` is *active* with probability `g(kind, m)`. Otherwise it is *passive*.
- Every active vertex `a` has an *emission* towards each of its three neighbours left, ahead and right. The emission towards the exit `i` is open with the following probability. For the top with the set `X` of section 2 it is `s(X, kind, m, i)`, and 0 if `i` is not in `X`. For a pending vertex below the top it is `u(kind, m, i)`, and 0 if `i` is not in the full class. There is one exception: let `a` be a right child whose ahead sibling, or an ahead child whose left sibling, was accepted in the same step and is still pending. Then the emission of `a` to the left is open only with probability `t(kind, m)`.

A passive vertex is *passable* if the reference bond to its neighbour ahead is open. Let `F_i` consist of `F` and of the passable passive vertices `a_j` with `j > i`. An active vertex `a_i` *succeeds* if one of its open emissions leads to a vertex of `F_i` that is joined to infinity by open reference bonds inside `F_i`. Let `Phi` be the probability that some active vertex succeeds.

**Proposition.** If `r > 1/2` is close enough to 1/2, then in every step the conditional expectation of the new value of `Phi` is at least the old value.

The Proposition gives the result. `Phi` is a bounded submartingale, and it is 0 when the stack is empty. So the stack never becomes empty with probability at least the initial value of `Phi`. This value is positive, because the label `T_1` has a positive activity and a positive strength in the class of `o`, and `H` without `o` contains an infinite open cluster that meets each neighbour of `o` with positive probability.

**First remarks on the Proposition.** In a step the emission probabilities of the other pending vertices do not decrease. If `a_{k-1}` becomes the top, `u` or `t` is replaced by `s`, and if a sibling disappears, `t` is replaced by `u` or `s`. `Phi` is increasing in these probabilities, so I keep them unchanged in the new state. For the same reason I use the values of the full class for an accepted exit that becomes the top. An exit that is hit but not accepted stays fresh. In the computation it is removed from `F`, which only lowers the new value.

## 5. One step

Fix a state with the top `v`. *Older* means `a_1, ..., a_{k-1}`. Let `Y` be the set of the fresh neighbours of the exits in `X`. The possible places are, clockwise,

    y1 = x_L - e,  y2 = x_L + l,  y3 = x_L + e = x_A + l,  y4 = x_A + e,  y5 = x_A - l = x_R + e,  y6 = x_R - l,  y7 = x_R - e.

So `x_L` has the left, ahead and right neighbours `y1, y2, y3`, `x_A` has `y3, y4, y5`, and `x_R` has `y5, y6, y7`. The other edges at these places lead to the third shell; I call them *legs*. An edge between a pending exit of `v` and a vertex of `Y` is a *spare leg*. Let `I` be the set that consists of `v` and `X`.

For an active older vertex `a_i` let `C_i` be the set of vertices of `F_i` outside `I` that it reaches in the reference configuration without `I` and without spare legs. If some `C_i` is infinite, then `a_i` succeeds before and after the step. So assume that all `C_i` are finite.

**Contact of `v`.** Let `v` be passive and passable. I say that `v` is *in contact* if one of the following holds: `x_A` is pending; or `x_R` is pending and active, and its emission to `v` is open; or `x_R` is pending and passive, and its reference bond to `v` is open. In the old state I also count every configuration as a success in which `v` is in contact and is joined to infinity in `F` and `{v}`. This can only increase the old value.

**Lemma 2 (older passive vertices).** Suppose that an active older vertex `a_i` succeeds in the old state. Then the configuration is a success because of a contact of `v`, or `a_i` succeeds along a path on which all older passive vertices come before the first *event*. An event is a visit to `I` or the use of a spare leg in either direction.

*Proof.* Take a successful path on which an older passive vertex comes after the first event. Let `a_j` be the last older passive vertex on the path, and let `rho` be the part after `a_j`. It lies in `F` and `{v}`, and it goes to infinity. If `a_j` is in `C_i`, go to `a_j` inside `C_i` and then follow `rho`; this path has the required property. So let `a_j` not be in `C_i`. If a pending exit comes directly before `v` on the path from `a_j` to infinity, or if `v` is on `rho` and `x_A` is pending, then `v` is in contact and the claim holds. Exclude these cases.

Let `b` be the first vertex of `I` if the first event is a visit to `I`, and the end `y` in `Y` of the spare leg otherwise. The path contains a part `sigma` from `a_i` to `b`. Before `b` it only contains vertices of `C_i` and, if the first event is a spare leg from `x` to `y`, the vertex `x`, which is `a_i` or belongs to `C_i`. So `a_j` is not on `sigma`. *It is enough to show that `sigma` meets `rho`,* because one can then switch from `sigma` to `rho`.

Let `w` be the parent of `a_j`. The part of `gamma` from `o` to `w`, the vertex `a_j` and `rho` form a curve `Lambda` from the boundary line to infinity. By Lemma 1, `a_i` lies on the right of `Lambda`, and the part of `gamma` after `w` starts on its left.

*Case 1: `v` is not on `rho`.* Then `v` lies on the left of `Lambda`. I show that `b` lies on the left of `Lambda` or on `rho`. Then `sigma` meets `rho`, because it contains neither `a_j` nor processed vertices. If `b` is in `I`, it is `v` or a neighbour of `v`, and the claim is clear. Otherwise `b = y` is the end of a spare leg at a pending exit `x`.

- If `x` is older than `a_j`, then `x`, `v` and a part of `gamma` enclose `a_j`. The path `rho` contains neither `x` nor `v`, so it cannot go to infinity. This is impossible.
- If `x` is younger than `a_j`, then `x` lies on the left of `Lambda`, and its neighbour `y` lies on the left or on `rho`.
- Let `x = a_j`. The neighbours of `x` are `v`, `y`, its back `w` and a fourth one. If `rho` does not start with `y`, it starts with the fourth one. In the cyclic order around `x` the vertices `v` and `y` are next to each other. So they lie on the same side of `Lambda`, on the left.

*Case 2: `v` is on `rho`.* Then `v` is passable. Let `x'` be the vertex before `v` and `x''` the vertex after `v`. Both are fresh exits, and `x_A` is not pending. The curve `Lambda` from `w` to `v` and the path `gamma` from `w` to `v` form a closed curve `J`. Its inner side is on the right of `gamma`, because `a_j` leaves `w` on the right of `gamma`. After `v` the path `rho` is outside `J`. So `x''` comes before `x'` in the order left, ahead, right. The vertex `a_i` is outside `J`, and it lies on the right of the curve that consists of `gamma` and of `rho` after `v`. If `b` is `v`, `x'` or `x''`, then `sigma` meets `rho`. There are three possibilities for `(x', x'')`.

- *(ahead, left).* The third exit `x_R` is inside `J`, or it is `a_j`. If `b = x_R`, then `sigma` enters `J` and meets `rho`. If `b` is the end of a spare leg, then the pending exit is `x_R` and `b = y5`. If `x_R` is inside `J`, then `y5` is inside `J` or on `rho`. If `x_R = a_j`, the same is true by the last argument of case 1, because the edge from `x_R` to `v` runs inside `J`. So `sigma` meets `rho`.
- *(right, left).* No exit is pending, so `b` can only be `x_A`. Since `v` is passable, the bond between `x_A` and `v` is open. Go from `a_i` to `x_A` and `v`, and then along `rho`.
- *(right, ahead).* No exit is pending, so `b` can only be `x_L`. It lies on the left of `gamma` and `rho` after `v`, while `a_i` lies on the right. So `sigma` meets `rho`. QED

**Steps with empty `X`.** In such a step the top has no open emission that matters. Suppose that a successful path of an older vertex passes through `v`. If no older passive vertex comes after `v`, then the path leaves `v` to a fresh exit. Since `X` is empty, `x_A` is pending and this exit is `x_R`. But `x_R` lies in the region enclosed by `x_A`, `v` and a part of `gamma`, so the path cannot go to infinity. Otherwise let `rho` be the part after the last older passive vertex. As in case 1, the part of the path before `v` meets `rho`. So the older vertex does not need `v`, and `Phi` does not decrease in such a step.

**What has to be compared.** Let `X` be nonempty. By Lemma 2 the old state succeeds only if one of these events occurs:

- `v` is active, and one of its emissions leads to an exit that is joined to infinity in `F`;
- a vertex of `X` or `Y` is reached by an older active vertex before the first event, or by its first event, and it is joined to infinity in `F`, or in `F` and `{v}` if `v` is passive and passable;
- `v` is in contact and is joined to infinity in `F` and `{v}`.

For the new state I only count the following successes. This gives a lower bound.

- An accepted active exit reaches infinity in `F` (without the other accepted exits).
- A vertex as in the second item above reaches infinity in `F` and the passable passive accepted exits.

After the first event all older active vertices may use the same vertices, so it does not matter which of them has reached a vertex.
## 6. The list of surroundings

Reveal the activities of the older vertices, their emissions and all reference bonds outside the disc of `I` and `Y`, except for the bonds and emissions that lead to `I`, the spare legs, and the legs of the vertices of `Y`. Then follow the older active vertices: reveal the legs from the sets `C_i` to `Y`, and when a vertex of `Y` is reached, reveal its other legs as well. Continue until all sets `C_i` are known. After that, a vertex `y` of `Y` is either *reached*, and then all its legs are known, or *not reached*. In the second case its legs to visited vertices and to the sets `C_i` are useless, and its legs to the other fresh vertices are still open with probability `r`, independently of each other.

The remaining fresh vertices outside `I` and `Y` form *outer clusters*. Exactly one of them is infinite; call it `B`. The others are *neutral*. Call the union of the visited vertices other than `v`, of all sets `C_i` and of the outside of `H` the *wall*. It is connected, it contains the back of `v`, and it is unbounded.

**Order of the legs.** Clockwise around `v`, the legs are

| place | ends of the legs |
|---|---|
| back of `v` | wall |
| `y1` | `x_L - 2e`, `x_L - e + l` |
| `y2` | `x_L - e + l`, `x_L + 2l`, `x_L + e + l` |
| `y3` | `x_L + e + l`, `x_A + e + l` |
| `y4` | `x_A + e + l`, `x_A + 2e`, `x_A + e - l` |
| `y5` | `x_A + e - l`, `x_R + e - l` |
| `y6` | `x_R + e - l`, `x_R - 2l`, `x_R - e - l` |
| `y7` | `x_R - e - l`, `x_R - 2e` |

If `x_A` is not in `X`, then `y3` has the edge to `x_A` as an additional last leg and `y5` has it as an additional first leg. If `x_R` is not in `X`, then `y5` has the edge to `x_R` as an additional last leg. A place that is visited belongs to the wall. The last leg of a place and the first leg of the next place end at the same vertex.

`v`, the exits in `X`, the set `Y` and the edges between them lie in a disc whose boundary is crossed by the legs in this order. The wall, `B` and the neutral clusters are disjoint connected sets outside the disc. So the legs form a noncrossing partition, in which the back belongs to the wall. This gives the following facts.

1. *No neutral cluster has legs on both sides of a leg of `B`.* Otherwise a closed curve through this cluster and the disc would separate `B` from the wall, but both are unbounded.
2. *There is no wall between two legs of `B`, and no neutral cluster has legs on both sides of a wall leg.* Both would be crossings with the block of the back.
3. *Let `beta` be the last leg of `B` at a vertex of `Y` that is not reached. Pending vertices, reached vertices of `Y`, and legs to the sets `C_i` come after `beta`.* The path `gamma`, continued through `v` and `beta` and inside `B` to infinity, has all pending vertices on its right by Lemma 1, and the sets `C_i` cannot cross it.
4. *If there is no such leg `beta`, nothing in the disc is joined to infinity,* and the step changes nothing. By fact 3, an exit whose left neighbour is pending cannot be joined to infinity through its own legs after this neighbour, which is why it is not accepted. In the same way, if `x_A` is pending, only `x_L` can lead to infinity.

A reached vertex of `Y` has at least one wall leg (other than a spare leg). If one of its legs to `B` were open, some `C_i` would be infinite. So all its legs to `B` and to the neutral clusters count as closed.

**Contacts with older vertices.** The following contacts are still random. All of them come after `beta`.

- *A pending vertex `y` next to exactly one exit in `X`.* It emits to the exit with probability at most `W` if it is active, and it lets an older vertex pass with probability at most `r <= W` if it is passive. The difference between the new and the old value is an affine function of this probability. So it is enough to consider the probabilities 0 and `W`.
- *The place `y7` for a top of the kind sibling.* Then `y7 = q(v)` is pending, and its emission to `x_R` is a capped emission to the left, with probability at most 1/2. A passive `y7` gives at most `r`. So the values 0 and `r` are enough. For the kind elder, `y7` is pending as well, and 0 and `W` are enough. For the kind plain, `y7` is not pending (if `x_R` is fresh). For the kinds right and ahead, `x_R` is not in `X`.
- *A pending vertex `y3` or `y5` next to two exits in `X`.* If it is active, both emissions are independent, and each has probability at most `W`. This gives the four corners with 0 and `W`. If it is passive and reached from outside, its back is one of its two outer neighbours, so the neighbour ahead is one of the two exits. It lets older vertices pass to this exit with probability `r`, and to the other exit only if both bonds are open. This gives two more laws, one for each choice of the exit ahead.
- *A spare leg.* It is the edge from the pending exit `x_A` to `y3` (kind ahead) or from the pending exit `x_R` to `y5` (kind right). It brings an older vertex to `y3` or `y5` with probability at most `W`, and again 0 and `W` are enough.
- *A contact of `v` with a pending exit.* It matters only if `v` is passive. For the kind right I use the probability `W`, for the kind ahead the probability 1. The old value is increasing in this probability, and the new value does not depend on it, so no other value is needed.

The last two contacts start at the same pending exit `x`, so their dependence needs a remark. I use the following two statements.

(i) *Given everything else, including the state of the spare leg, the contact of `v` with `x_R` has probability at most `W`.* If `x_R` is active, this is an emission. If it is passive, the bond between `x_R` and `v` must be open. If the neighbour ahead of `x_R` is `v`, then this bond is not used by the spare leg, see (ii). If the neighbour ahead of `x_R` is `y5`, the spare leg does not use it either. So the probability is at most `r`.

(ii) *Given everything else, including the bond between `v` and `x`, the spare leg brings an older vertex to its end `y` in `Y` with probability at most `W`.* If `x` is active, this is an emission. Let `x` be passive. The back of `x` was processed before `v` became the top, so it is neither `v` nor the fresh vertex `y`. The directions from `x` to `v` and to `y` are orthogonal. So the back of `x` is opposite to exactly one of these two vertices, and this one is the neighbour ahead of `x`. If it is `y`, then the spare leg passes if and only if its own bond is open. If it is `v`, then the fourth neighbour of `x` lies in the region enclosed by `x`, `v` and a part of `gamma`. By Lemma 1 this region contains no vertex that is older than `x`. So no older vertex comes to `x` before the first use of `I` and of the spare leg, and the spare leg is not used.

One more dependence occurs. If a passive pending vertex `y` is the neighbour ahead of an accepted passive exit `x`, then the bond between them decides both the contact and whether `x` is passable. The program treats the two as independent. The contact is useless if `x` is not passable, so this only lowers the new value.

**Surroundings.** A *surrounding* consists of a class, a noncrossing arrangement of the legs that obeys the facts above, a choice for every place of `Y` (processed, pending, reached or not reached), and one of the listed laws for every contact. In a surrounding the following is still random and independent: the legs of the places that are not reached to `B` and to the neutral clusters, the contacts, the reference bonds at the exits in `X` and between `v` and its neighbour ahead, the activity and the emissions of `v`, and everything that happens in `B_v`.

For a label `m` and a surrounding `sigma` of the class `(X, kind)` let `Delta_m(sigma)` be the probability that the old state fails minus the probability that the new state fails, where success is counted as in section 5 and `v` has the label `m`. Here an accepted exit has the kind of section 2 and the following strengths.

| accepted exit | strengths |
|---|---|
| left | full class `s` |
| ahead | full class `s` if the left exit is not hit; otherwise `u`, and `t` to the left |
| right | `u`, and `t` to the left, if the ahead exit is hit; `u` if only the left exit is hit; full class `s` if neither is hit |

If a hit exit is not accepted, the true strengths of the next exit are at least as large. The conditional expectation of the change of `Phi`, given all that was revealed, is at least an average of numbers 0 and `Delta_m(sigma)`. So the Proposition follows from

    Delta_m(sigma) >= 0 for all labels m and all surroundings sigma.            (2)

## 7. What `run.py` computes

**Numbering.** `LEFT, AHEAD, RIGHT = 0, 1, 2`, and `y1, ..., y7` are 0 to 6. Sets of exits are bit masks. The kinds are `PLAIN, RIGHT_PENDING, AHEAD_PENDING, SIBLING, ELDER`. The labels 0 to 59 are the types, 60 to 68 the mixtures.

**Certificate.** `read_certificate`, `mirror_types`, `classify_masks` and `check_certificate` decode the certificate and check all properties of sections 1 and 3.

**Exit laws.** `Block.exit_laws` computes `K_t` for the 34 types `t <= t*`. For a set `E` of sites of a block, `P(C = E)` is `(1-p)^(number of inner bonds between E and its complement)` times the probability that the open bonds inside `E` join every site of `E` to the entrance mask. The transfer runs along the heights. A state records how the present sites of the first and of the current layer are joined, and which of them are joined to the entrance. A component that has no site in the first or current layer and is not joined to the entrance is discarded. Heights 0 to 3 contain the entrance and form the inner half, heights 4 to 6 the outer half, and `wholly_joined` decides whether the two halves together join everything. The sum over all `2^28` sets `E`, with the probabilities that a face set thinned with density `p` has a given type, is carried out column by column. `type_laws` applies the mirror images.

**Split.** `split_into_labels` finds the numbers `k_m` of (1). It first extracts products of three mixtures, then products of two mixtures with a fixed type at the third exit, then single mixtures. Every extracted amount is reduced by the factor `1 - 10^-5`, so that rounding cannot make the rest negative. `check_split` verifies (1).

**Labels of the places.** After the legs are averaged, every place has a label: `SINK` (joined to `B`), `SOURCE` (reached), `NEUTRAL + j` (joined to each other by neutral clusters, or fresh and next to two exits), `TOKEN_LOW, TOKEN_HIGH, TOKEN` (a contact of a pending vertex with the lower exit, the higher exit, or all its exits in `X`), or `ISOLATED`. A class that touches at most one exit and is joined to nothing else is replaced by `ISOLATED`, which changes nothing. If a law would join `SINK` and `SOURCE`, both states succeed, the contribution to `Delta` is 0, and the entry is dropped.

**Halves.** `Reader` reads `y1, y2, y3, y4` clockwise and `y7, y6, y5` in the opposite direction. It keeps a stack of the clusters that can still get further legs. A wall leg closes them all. A leg to a cluster of the stack closes the clusters above it. A leg of `B` closes all open neutral clusters (fact 1). The phases are `BEFORE`, `AFTER` and `CLOSED`: before or at the last leg `beta`, after `beta`, and, for the opposite direction, before the first leg of `B`. If two consecutive legs have the same end point, the second goes to the cluster of the first. A reached place (`read_reached`) has at least one wall leg, and its other legs are closed. When `y4` and `y5` are both fresh, their common end point is described by `SHARED`, and the clusters that cross from one half to the other must agree in number and kind. `CUT` is the case in which `beta` ends at this common vertex and `y5` is reached. `compatible` and `merge_halves` join the halves.

**States of an exit.** 20 states are enough: accepted and active with the set of its open emissions (0 to 7), fresh with the set of its open bonds (8 to 15), accepted, passive and passable with the set of the open bonds to the left and right (16 to 19). An exit that is not in `X`, a passive exit that is not passable, and a hit exit whose left neighbour is pending have the state 0. `failures_after` lists the triples of states for which the new state fails. `Window.before[:, A]` is the probability that the old state fails if `v` is active and its open emissions lead to the set `A`. `Window.passed` is the same for a passive `v`, without and with a contact of `v`.

**Result.** `Policy.slack` computes `Delta_m(sigma)` for one label and all surroundings, by matrix products (laws of the left half) x (values) x (laws of the right half). The list contains about 1.9 million pairs of laws for each of the 69 labels. (Laws that are equal up to rounding may be listed twice, so the exact count is not important.) The computation uses `r = 1/2`. The output is

    labels 69, inequalities 133177038, smallest difference 2.745e-04

## 8. Rounding errors

`run.py` uses double precision, with unit roundoff `u = 2^-53`.

- *Exit laws.* All terms are nonnegative, and only additions and multiplications occur, so relative errors only add up along the operations that lead to an entry. The longest sums are matrix products with inner dimensions at most 6000 (four times), 3000 (five times), 1024 and 32 (twice). All other accumulations together add fewer than 10000 rounded operations. Together these are fewer than 60000 operations, so the relative error of every entry of `K_t` is below `60000 u < 10^-11`.
- *Split.* `check_split` verifies that the numbers `k_m` are nonnegative, that the right side of (1) is at most `(1 + 10^-9) K_m` in every entry, and that its total mass is at least `1 - 10^-9`. So `k_m / (1 + 2 * 10^-9)`, completed by a nonnegative remainder on the types, is an exact split of the exact law. The remainder has mass below `10^-8`, so it changes `Delta` by less than `2 * 10^-8`.
- *Everything else.* The laws of the places, of the states of the exits and of the contacts are nonnegative numbers with total mass at most 1. `Delta` is the difference of two expectations of functions with values in `[0, 1]`. All inner dimensions are below 10000, so the rounding error is below `10^-10`.

The total error of every computed `Delta` is therefore below `10^-7`. `run.py` demands `Delta > 10^-6`.

## 9. From r = 1/2 to r > 1/2

The list of surroundings does not depend on `r`. The contacts have the probabilities 0, `r` or `W`, and `W > 1/2`. So for every `m` and `sigma` the number `Delta_m(sigma)` is a polynomial in `r`. There are finitely many of them, and all are positive at `r = 1/2`. So there is an `r` with `1/2 < r < W` at which all of them are positive. For this `r` the capped strengths are smaller than `r`, (2) holds, the Proposition holds, and `theta(0.315) > 0`.

## 10. Checks that are not part of the proof

- *Brute force.* An independent C++ program implements the definition of `Phi` in section 4 literally, with its own geometry and its own search for paths. It produces states of the exploration in a box, chooses the outer bonds, activities and emissions, and computes the change of `Phi` exactly over everything that is random in the step. A local search over the outer configuration tries to make the change as small as possible. In 49573 searches with the certified numbers, spread over all 25 classes, no negative change was found (the search uses single precision for some tables, so values above `-10^-6` count as zero). In 41000 further searches I used other numbers, for which many `Delta_m(sigma)` are negative (an earlier list of 40 types with period 6, partly with random changes). The change was never below the smallest listed value for the class and the label. In 20 of the 25 classes the search came within 1 percent of this value for some label. This supports the claim that the list of surroundings is complete, and it shows that the list is not too pessimistic.
- *Exit laws.* A separate C++ program computes the exit laws in another way. The entries agree to `2 * 10^-15`, and the total masses differ from 1 by at most `4 * 10^-15`.
- *List of surroundings.* A second program for the list, written before `run.py`, gives the same set of values for random functions of the labels in all 274 combinations of a class and a set of pending places.

`run.py` needs about 70 seconds and 1.6 GB of memory on one Apple M-series core. In the container of the public check (NumPy 2.2.6, one core, 2 GB, x86 emulated on the same machine) it needs about 310 seconds.

## References

- I. Benjamini, O. Schramm, Percolation beyond Z^d, many questions and a few answers, Electron. Commun. Probab. 1 (1996) 71-82.
- S. R. Broadbent, J. M. Hammersley, Percolation processes I, Proc. Cambridge Philos. Soc. 53 (1957) 629-641.
- P. A. Gomes, A. Pereira, R. Sanchis, arXiv:2106.10388.
- T. E. Harris, A lower bound for the critical probability in a certain percolation process, Proc. Cambridge Philos. Soc. 56 (1960) 13-20.
- H. Kesten, The critical probability of bond percolation on the square lattice equals 1/2, Comm. Math. Phys. 74 (1980) 41-59.
- A. Pönitz, P. Tittmann, Improved upper bounds for self-avoiding walks in Z^d, Electron. J. Combin. 7 (2000) R21.
- G. Yu, J. C. Wierman, An upper bound for the bond percolation threshold of the cubic lattice by a growth process approach, J. Appl. Probab. 58 (2021).