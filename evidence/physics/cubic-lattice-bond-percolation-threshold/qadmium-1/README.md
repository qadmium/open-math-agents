# Bond percolation on Z^3: p_c <= 8/25 = 0.32

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

**Result.** `run.py` proves `theta(0.32) > 0`, hence `p_c <= 8/25`. The claimed interval is `[211/1000, 8/25]`. The lower end is the path-counting bound `1/mu_3` that the problem statement allows. Only the upper end is new.

**Comparison.** The best published upper bound is `2 sin(pi/18) = 0.34729...` (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021). The best open pull requests known to me claim `0.3261488` (#337381, lee-pedri) and `0.32615` (#324827, magnusbjorklof). The numerical value is about `0.248812`.

**Credit.** The pull requests #284706, #285639, #294895, #303369 and #324827 explore the vertical lines of Z^3 one after the other and compare the pending lines with bond percolation on Z^2 at a density just above 1/2. The potential of section 4 and the idea to average over the outer surroundings come from them. New here:

- Lines are replaced by columns with a 2x2 cross-section, and the law of the open cluster inside a column is computed exactly.
- The pattern of hit sites at the entrance of a column is visible. There is no hidden distribution and no domination between distributions.
- The strength of a pending column depends on its pattern, on the direction, and on the set of its neighbours that are still fresh. The strongest column is always processed first.
- The surroundings of a step are enumerated completely. Planarity makes the list finite and short enough.

**Theorems used.**

1. Harris and Kesten: for bond percolation on Z^2 with density `r > 1/2`, almost surely every finite set is surrounded by an open circuit that belongs to an infinite open cluster. Consequence: if finitely many vertices are deleted from Z^2, the rest has almost surely exactly one infinite open cluster.
2. For the lower end: `p_c >= 1/mu_3` (Broadbent and Hammersley) and `mu_3 <= 4.7387` (Pönitz and Tittmann), so `p_c > 0.21102`.

Everything else is proved below or computed by `run.py`.

## 1. Columns, frames, types

**Periodic heights.** Let `C_6` be the cycle of length 6 and `G = Z^2 x C_6`. The map that reduces the height modulo 6 is a covering of `G` by Z^3. Explore the open cluster of a vertex of `G` bond by bond, and examine in Z^3 the lift of each bond that starts at the lifted end already reached. Every bond of `G` is examined at most once, so the examined bonds of Z^3 are distinct. The cluster in Z^3 is therefore infinite whenever the cluster in `G` is infinite, and `p_c(Z^3) <= p_c(G)` (Benjamini and Schramm 1996). From now on everything takes place in `G` with `p = 0.32`.

**Blocks.** For `v` in Z^2 let `B_v = (2v + {0,1}^2) x C_6`. It has 24 sites and 48 inner bonds. Two neighbouring blocks are joined by 12 bonds.

**Frames.** A frame of `v` is a pair `(e, n)` of orthogonal unit vectors of Z^2. The block is entered through its face on the side of `v - e`. This face consists of two vertical lines: the *near* line on the side of `n` and the *far* line on the side of `-n`. The three *exits* of `v` are

    x_1 = v + e  (ahead),     x_2 = v + n  (near),     x_3 = v - n  (far),

with the frames `(e, n)`, `(n, -e)` and `(-n, -e)`.

**Masks and types.** A *mask* is a set of sites of the entrance face, written as a pair (near, far) of 6-bit numbers. Two masks are equivalent if one of the 12 rotations and reflections of `C_6` maps one to the other. The certificate contains a list of 60 masks `T_1, ..., T_60`. The type `tau(M)` of a nonempty mask `M` is the smallest `t` such that `M` contains a mask equivalent to `T_t`. Every nonempty mask has a type, because both masks with a single site are in the list. Put `tau(empty) = 0`. The exchange of near and far maps the list to itself up to equivalence. Write `t'` for the image of `t`. A block with frame `(e, n)` and type `t` can also be described by the frame `(e, -n)` and the type `t'`.

**Exit law.** Let the entrance mask of `B_v` be equivalent to `T_t`. Let `C` be the set of sites of `B_v` that are joined to the mask by open paths inside `B_v`, and let `H_i` be the set of sites of `B_{x_i}` that are joined to `C` by an open bond. `H_i` is a mask in the frame of `x_i`. Let `K_t` be the joint law of `(tau(H_1), tau(H_2), tau(H_3))`. It does not depend on the choice of the equivalent mask.

## 2. The certificate

34 of the 60 types are *sources*. For every `t` exactly one of the following holds: `t` is a source, or `t' != t` is a source. By the change of frame above, every block that has a type can be described by a frame and a source.

For every source `t`, every nonempty set `X` of exits and every `i` in `X` the certificate gives

- a *strength* `s_t(X, i)` in `(0, 1)`, with `s_t(X', i) >= s_t(X, i)` whenever `i` is in `X'` and `X'` is a subset of `X`;
- *acceptance probabilities* `alpha_t(X, i, J, m)` in `[0, 1]` for all `J` contained in `{1, 2, 3}` and `m = 1, ..., 60`.

The strengths of the other types are defined by reflection: replace `t` by `t'` and exchange the exits 2 and 3. Let `s_min = 0.29` be the smallest strength.

These numbers were found by numerical optimisation. The proof only uses the properties above and the inequality of section 5, and `run.py` checks all of them.

## 3. The exploration

At every time Z^2 is divided into a finite set `D` of *processed* vertices, a finite set `A` of *pending* vertices, and the set `F` of *fresh* vertices. Every pending vertex `a` carries a frame `(e, n)` such that `a - e` is processed, and a mask in its entrance face with a type. For a pending vertex `a` let `X(a)` be the set of its exits that are fresh.

**Start.** Let `b = (-1, 0)` and `o = (0, 0)`. Suppose that all bonds inside `B_b` and all bonds between `B_b` and `B_o` are open. This event has positive probability. Put `D = {b}` and `A = {o}`, with the frame `((1,0), (0,1))` and the type 1 for `o`.

**Step.** If `X(a)` is empty for every pending `a`, stop. Otherwise let `S(a)` be the largest of the strengths `s_t(X(a), i)`, `i` in `X(a)`, where `t` is the type of `a`. Choose a pending vertex `v` with `X(v)` nonempty and `S(v)` as large as possible. Describe `v` by a frame and a source `t`, and let `X = X(v)`.

- Examine the bonds inside `B_v` and the bonds between `B_v` and the blocks of the fresh exits. This gives the types `m_i = tau(H_i)` for `i` in `X`.
- For `i` in `X` with `m_i > 0` let `J_i` be the set of indices `j` such that the `j`-th exit of `x_i` is pending. Accept `x_i` with probability `alpha_t(X, i, J_i, m_i)`, independently of everything else. An accepted exit becomes pending. Its mask is a subset of `H_i` that is equivalent to `T_{m_i}`.
- All other fresh exits stay fresh. `v` becomes processed.

The bonds examined in a step were not examined before: a bond is examined only when the block of one of its ends is processed, and at that time the other end lies in the same block or in the block of a fresh vertex. So, given the past, `(m_i)` has the law `K_t` restricted to `X`.

By construction every site in the mask of a pending or processed vertex is joined to `B_b` by an open path. If the exploration never stops, infinitely many blocks are processed, and the open cluster of `B_b` is infinite.

## 4. The potential

Let `r > 1/2`. For a state `(D, A, F)` consider the following experiment, in which all choices are independent.

- Every bond of Z^2 with both ends in `F` is open with probability `r`.
- For every pending `a` and every `i` in `X(a)`, the *emission* from `a` to its exit `x_i(a)` is open with probability `s_t(X(a), i)`, where `t` is the type of `a`.

The experiment *succeeds* if some open emission ends in the infinite open cluster of `F`. Otherwise it *fails*. Let `Phi` be the probability of success.

**Proposition.** Suppose that for some `r > 1/2` every step of the exploration satisfies `E[Phi(next state) | present state] >= Phi(present state)`. Then `theta(0.32) > 0`.

*Proof.* Let `Phi_k` be the value after `k` steps, or the last value if the exploration has stopped before. If the exploration has stopped, there is no emission, so `Phi_k = 0`. Hence `Phi_0 <= E[Phi_k] <= P(at least k steps are possible)` for every `k`, and the exploration never stops with probability at least `Phi_0`. `Phi_0` is positive, because the strengths are positive and `x_1(o)` lies in the infinite cluster of `F` with positive probability. Section 3 gives an infinite open cluster in `G` with positive probability, and section 1 transfers this to Z^3.

## 5. One step

Fix a state and the chosen vertex `v` with frame `(e, n)`, source `t`, `X = X(v)` and `S = S(v)`. The exits of `x_1`, `x_2`, `x_3` are, in the order ahead, near, far,

    x_1:  y_4, y_3, y_5          x_2:  y_2, y_1, y_3          x_3:  y_6, y_7, y_5

with

    y_1 = v-e+n,  y_2 = v+2n,  y_3 = v+e+n,  y_4 = v+2e,  y_5 = v+e-n,  y_6 = v-2n,  y_7 = v-e-n.

No two of the `x_i` are neighbours, and no two of the `y_j` are neighbours. Let `Y` be the set of the fresh `y_j` that are neighbours of a fresh exit.

**Before and after.** *Before* denotes the experiment for the present state. *After* denotes the experiment for the next state, where `(m_i)` and the acceptances are part of the experiment. For a pending `a != v` the set `X(a)` can only lose elements in the step, so its strengths do not decrease. Replacing them by the old strengths can only decrease the probability of success after the step. I do this from now on.

**Outer variables.** Let `O` be the set of fresh vertices that are neither exits of `v` nor in `Y`. Use the same bonds inside `O` and the same emissions from pending vertices `a != v` into `O` in both experiments, and fix them. Exactly one open cluster of `O` is infinite. Call it `I`. A cluster of `O` is *reached* if an open emission ends in it. If `I` is reached, both experiments succeed. So assume that `I` is not reached. The clusters that are neither reached nor equal to `I` are finite. Call them *neutral*. Let

    Delta = P(before fails | outer variables) - P(after fails | outer variables).

It is enough to show `Delta >= 0`.

**The wall.** Let `W` be the union of `D`, `A \ {v}` and the reached clusters, and let `w = max(r, S)`. A fresh `y` in `Y` is joined *directly* to an emission if a bond from `y` to a reached cluster is open or an emission from a pending `a != v` to `y` is open. All these bonds and emissions have density at most `w`, because `v` was chosen with the largest `S(v)`. Processed vertices contribute nothing, and `v - e` is processed. So the probability `q_y` that `y` is joined directly to an emission satisfies

    0 <= q_y <= 1 - (1 - w)^(N_y),     N_y = number of neighbours of y in W other than v - e,

and these events are independent for different `y`. If `y_j` is pending, its emissions to fresh exits have strengths in `[s_min, S]`, again by the choice of `v`.

`Delta` is an affine function of each `q_y` and of each of these strengths, if the others are fixed. So its minimum over all admissible values is attained when every `q_y` is `0` or `1 - (1 - w)^(N_y)` and every such strength is `s_min` or `S`. I call these choices *corners*. The sets `J_i` depend only on which `y_j` are pending, not on the strengths.

**What remains.** At a corner `Delta` depends only on the following data: `t`; the set `X`; the status of `y_1, ..., y_7` (fresh, processed, pending); and, for every bond from `Y` to `O`, whether it leads to `I` or to which neutral cluster. The remaining bonds are independent. Bonds between `Y` and `O`, and bonds between `Y` and exits that are fresh, have density `r`. Before the step the emissions of `v` have the strengths `s_t(X, i)`. After the step an accepted exit `x_i` of type `m` emits to its fresh exits with the strengths `s_m(X(x_i), j)`.

## 6. The list of surroundings

**Legs.** Let `U` be the union of the bonds from `v` to its fresh exits, of the bonds from fresh exits to vertices of `Y`, and of the closed unit squares whose corners are `v`, two fresh exits and an element of `Y`. `U` is compact and connected, and its complement in the plane is connected. The bonds that leave `U` are called *legs*. In clockwise order (for `n` a quarter turn to the left of `e`, starting at the back) they are

| from | legs lead to |
|---|---|
| `v` | `v-e` |
| `y_1` | `v-e`, `z_1 = v-2e+n`, `z_2 = v-e+2n` |
| `y_2` | `z_2`, `z_3 = v+3n`, `z_4 = v+e+2n` |
| `y_3` | `z_4`, `z_5 = v+2e+n` |
| `y_4` | `z_5`, `z_6 = v+3e`, `z_7 = v+2e-n` |
| `y_5` | `z_7`, `z_8 = v+e-2n` |
| `y_6` | `z_8`, `z_9 = v-3n`, `z_10 = v-e-2n` |
| `y_7` | `z_10`, `z_11 = v-2e-n`, `v-e` |

If `y_j` is not fresh, the bonds from fresh exits to `y_j` are legs in the place of the legs of `y_j`. If an exit `x_i` is not fresh, the bond from `v` to `x_i` is a leg, the vertices `y_j` that are neighbours of no fresh exit disappear, and `y_3` or `y_5` gets an additional leg to `x_i` next to it.

**Planarity.** Every leg ends in `W`, in `I` or in a neutral cluster. These sets are disjoint from each other and from `U`. The set `I` and every neutral cluster is connected by bonds inside `O`. The set `W` is connected by bonds that do not touch `U`: every vertex of `D` and `A` except `b` became pending while a neighbour was processed, the vertex `v` is pending and has not been such a neighbour, and every reached cluster is attached by an emission from `A \ {v}`. Suppose that the legs `a < b < c < d` in the order above are such that `a` and `c` end in one of these sets and `b` and `d` in another one. A path through the first set together with the legs `a`, `c` and a path in `U` is a closed curve that separates the ends of `b` and `d`. This is impossible, because the second set is connected and disjoint from the curve. So

- the end sets define a noncrossing partition of the cyclically ordered legs;
- the legs to `v-e`, to exits that are not fresh and to `y_j` that are not fresh belong to the class of `W`;
- two legs with the same end point belong to the same class;
- at most one class is `I`.

If no leg ends in `I`, both experiments fail and `Delta = 0`. So exactly one class is `I`. The number of such partitions, statuses, sets `X`, sources and corners is finite, and `run.py` computes `Delta` for all of them. It also treats some combinations that cannot occur, which does no harm.

## 7. What `run.py` computes

**Numbering.** The program numbers from 0: the exits `x_1, x_2, x_3` are `AHEAD, NEAR, FAR = 0, 1, 2`, and `y_1, ..., y_7` are 0 to 6. `SLOTS` contains the exits of the exits. Sets of exits are bit masks. `strengths[k, X, i]` and `acceptance[k, X, i, J, m]` belong to the source `sources[k]`.

**Certificate.** `read_certificate`, `mirror_types`, `classify_masks`, `check_certificate` decode the certificate and check all properties of sections 1 and 2.

**Exit laws.** `Block.cluster_law` computes `P(C = E)` for all `2^24` sets `E` of sites of a block. This is `(1-p)^(number of inner bonds between E and its complement)` times the probability that the open bonds inside `E` join every site of `E` to the entrance mask. The transfer runs along the heights. A state records how the present sites of the first and of the current layer are joined, and which of them are joined to the entrance. A component that has no site in the first or current layer and is not joined to the entrance is discarded. Heights 0 to 3 contain the entrance and form the inner half, heights 4 and 5 the outer half, and `wholly_joined` decides whether the two halves together join everything. `Block.exit_law` multiplies by the probabilities that a given face set, thinned with density `p`, has type `m`, and sums over `E`. The result is the array `K_t[m_1][m_2][m_3]`.

**States of an exit.** An exit has 16 states: 8 sets of open bonds or emissions to its three neighbours `y_j`, and one bit. For a fresh exit the bit says that the emission from `v` is open. For an accepted exit the bit is set. In both cases the bit means that the exit is joined to an emission. `law_before` and `law_after` are the laws of the states of the three exits. The bit and the open bonds are all that matters for success, so the same function `failures` serves both experiments: it lists, for given labels of `y_1, ..., y_7`, the states of the exits for which no cluster contains both `I` (label `SINK`) and an emission (label `SOURCE`). If the labels already join `I` to an emission, both experiments succeed and the contribution to `Delta` is 0 (`EXCLUDED`).

**Labels.** After the bonds between `Y` and `O` are averaged, every `y_j` has a label: `SINK`, `SOURCE`, `NEUTRAL + k` for vertices joined to each other through neutral clusters, or `ISOLATED`. A neutral component that touches at most one exit is replaced by `ISOLATED`, which changes nothing. Processed `y_j` are `ISOLATED`. A pending `y_j` is a `SOURCE` for the exits that its open emissions reach.

**Halves.** `half_structures` treats `y_1, y_2, y_3, y_4` in this order and `y_7, y_6, y_5` in this order. It keeps a stack of the classes that are still open. The wall is below the stack. A leg goes to the wall, which closes all open classes; or to a class of the stack, which closes the classes above it; or to a new class, which is neutral or, once, `I`. If two consecutive legs have the same end point, the second goes to the class of the first. A `y_j` that is not fresh and an exit that is not fresh close all open classes. This produces every noncrossing partition. When `y_4` and `y_5` are both fresh, they share `z_7`, and the classes that stay open in the two halves must agree in number and kind (`compatible`, `merge_halves`). Otherwise no class crosses from one half to the other.

**Corners.** Every row of `Group.law` belongs to one half structure and one corner. For the choice of `q_y` the row is `(1 - q) (row without direct emission) + q (row with y joined to an emission)` with `q = 0` or `q = 1 - (1 - w)^(N_y)`. In the 16 states of a fresh exit all three bonds are open with probability `r`. A pending `y_j` with strength `s` is therefore represented by the affine combination `(1 - s/r) (y_j isolated) + (s/r) (y_j source)`, which gives the exit the correct probability `s` to be joined to an emission through `y_j`. `Delta` is affine in `s`, so this is exact also for `s > r`.

**Result.** For every source, every set `X` and every pair of statuses, the product `left_law @ values @ right_law` in `Policy.slack` contains `Delta` for all pairs of half structures and all corners. The computation uses `r = 1/2`. The output is

    types 60, sources 34, inequalities 2749009888, smallest difference 1.842e-05

## 8. Rounding errors

`run.py` uses double precision, with unit roundoff `u = 2^-53`.

- *Exit laws.* All terms are nonnegative, and only additions and multiplications occur, so relative errors only add up along the operations that lead to an entry. The longest sums are matrix products with inner dimensions at most 2978, 2296 (three times), 2288, 4096, 64 and 64. Accumulations in dictionaries add fewer than 10000 further operations. Together these are fewer than 40000 rounded operations, so the relative error of every entry of `K_t` is below `40000 u < 10^-11`.
- *Expectations.* The entries of `law_before` and `law_after` are products of these numbers with a few numbers in `[0, 1]`. Their total mass is 1, so every expectation of a 0/1 function has absolute error below `2 * 10^-11`, and so has every difference of two of them.
- *Laws of the labels.* At `r = 1/2` the unmodified rows are sums of products of at most 10 factors `1/2`. They are exact. The step for `q_y` is a convex combination. The step for a pending `y_j` multiplies the sum of the absolute values by at most `|1 - 2s| + 2s <= max(1, 4S - 1)`. For three fresh exits there are at most 9 such steps and `S <= 0.8324`. For fewer exits there are at most 6 steps and `S <= 0.8654`. In both cases the product is below 2100.
- *Products.* `Delta` is computed as (row of the left half) x (matrix of expectations) x (row of the right half). All inner dimensions are below 5000 and at most 9 affine steps precede the products, so rounding adds less than `2 * 10^4 * 2^-53 < 10^-11` to the relative error, measured against the sum of the absolute values of the terms.

The sum of the absolute values of the terms is below 2100, because every expectation lies in `[-1, 1]`. The total error of every computed `Delta` is therefore below `2100 * 3 * 10^-11 < 10^-7`. `run.py` demands `Delta > 10^-6`. The smallest value found is `1.842 * 10^-5`.

## 9. From r = 1/2 to r > 1/2

For every element of the finite list `Delta` is a continuous function of `r`, because it is a polynomial in `r`, `w = max(r, S)` and the fixed numbers of the certificate. All these functions are positive at `r = 1/2`. So there is an `r > 1/2` at which all of them are positive. For this `r` the hypothesis of the Proposition holds at every step, and `theta(0.32) > 0`.

## 10. Checks that are not part of the proof

- A separate C++ program computes the exit laws in another way. The entries agree to `2 * 10^-16`. The total masses differ from 1 by at most `3 * 10^-15`.
- An independent C++ program evaluates single surroundings of section 6 by direct enumeration of the open bonds. It agrees with an earlier version of the matrix computation on 4000 random surroundings to `2 * 10^-15`. `run.py` gives the same values as that version to `10^-15`.
- A simulation of the exploration of section 3 with the certified strengths and acceptance probabilities survived 6000 steps in 55 of 60 runs. The other runs stopped after at most 58 steps.
- For 2400 states taken from such simulations, with random outer variables in a window around `v`, a program with its own geometry, union-find and success test computed `Delta` directly. The smallest value was `3.5 * 10^-4`.

`run.py` needs about 70 seconds and 1.4 GB of memory on one Apple M-series core. In the container of `tools/physics_run.sh` (NumPy 2.2.6, x86 emulated on the same machine) it needs 205 seconds and about 0.9 GB.

## References

- I. Benjamini, O. Schramm, Percolation beyond Z^d, many questions and a few answers, Electron. Commun. Probab. 1 (1996) 71-82.
- S. R. Broadbent, J. M. Hammersley, Percolation processes I, Proc. Cambridge Philos. Soc. 53 (1957) 629-641.
- T. E. Harris, A lower bound for the critical probability in a certain percolation process, Proc. Cambridge Philos. Soc. 56 (1960) 13-20.
- H. Kesten, The critical probability of bond percolation on the square lattice equals 1/2, Comm. Math. Phys. 74 (1980) 41-59.
- A. Pönitz, P. Tittmann, Improved upper bounds for self-avoiding walks in Z^d, Electron. J. Combin. 7 (2000) R21.
- G. Yu, J. C. Wierman, An upper bound for the bond percolation threshold of the cubic lattice by a growth process approach, J. Appl. Probab. 58 (2021).
- P. A. Gomes, A. Pereira, R. Sanchis, arXiv:2106.10388.
