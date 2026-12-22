# Site percolation on Z^3: p_c <= 3289/8192 < 0.4015

Problem: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold

**Result.** `run.py` proves `p_c <= 3289/8192 = 0.4014892578125`. The claimed interval is `[1/5, 803/2000] = [0.2, 0.4015]`. The lower end is the elementary path-counting bound for a 6-regular graph. Only the upper end is new.

**Comparison.** The published bound is `p_c < 1/2` without an explicit constant (Campanino and Russo 1985). The best open pull request known to me claims `0.417991` (#303134, treybeathard-jpg). Numerical estimates give about `0.3116`.

**Credit.** Three ideas come from #303134, which uses 3x3x3 blocks: the exploration of disjoint blocks, the potential that compares the frontier with coarse percolation, and the chain of densities. New here are 4x4x4 blocks read layer by layer, an exact transfer over the layers in place of a census of block configurations, side gates in tensor-train form, and a rule that ignores infected block corners.

**Theorems used.**

1. `p_c <= 1/2`, hence `theta(q) > 0` for every `q > 1/2`. Campanino and Russo, Ann. Probab. 13 (1985) 478-491, prove the stronger `p_c < 1/2`. It is used once, for `q = 32834/65536 = 0.50101...`.
2. The Proposition of section 2, proved in section 3. It is used six times, once for each link of the chain in section 6.

`theta` is nondecreasing, so `theta(3289/8192) > 0` gives the bound.

## 1. Blocks, traces and gates

Split Z^3 into the blocks `B_z = 4z + {0,1,2,3}^3`. Two neighbouring blocks touch along a 4x4 face, and every site of that face has exactly one neighbour in the other block. Sites are open with probability `p`.

A block is entered through one face with an *entrance mask* `I`, a nonempty set of sites of this face. Number the four layers parallel to the face 1, 2, 3, 4, starting at the face. Define

- `R_1`: the union of the open clusters of layer 1 that contain a site of `I`;
- `R_h` for h = 2, 3, 4: the union of the open clusters of layer h that contain a site directly behind a site of `R_{h-1}`.

Clusters are taken inside one 4x4 layer. If every site of `I` is adjacent to a site joined to the seed by an open path, then every site of `R_1, ..., R_4` is joined to the seed. Connections that return from layer h+1 to layer h are ignored, which only loses sites.

The block has five exits: exit 0 through the opposite face, exits 1 to 4 through the side faces. The *trace* at an exit is the set of sites of the neighbouring block that are adjacent through this exit to a site of `R_1, ..., R_4`. At exit 0 it is a copy of `R_4`. At a side exit it consists of four rows `(r_1, r_2, r_3, r_4)`, where `r_h` is the set of positions along this side (0 to 3) that `R_h` occupies.

A trace is *rejected* if it is empty. A side trace is also rejected if `r_2 = r_3 = r_4 = {}` and `r_1` is contained in `{0, 3}`, that is, if it has only corner sites of the first layer. All other traces are *accepted*.

A *table* consists of

- a function `A` on the subsets of the 4x4 square with `0 <= A < 1`, `A({}) = 0`, `A(full) > 0`, invariant under the 8 symmetries of the square;
- a function `a` on the accepted side traces with `0 < a(O) <= A(O)`, invariant under reversal of the positions along the side.

An accepted trace gets a *label*: `A(R_4)` at exit 0 and `a(O)` at a side exit.

## 2. The proposition

Let `0 < p < q < 1`. Each exit has a state `c` (closed), `o` (open) or `a` (active). A *context* is a triple `(S, V, E)` with `S, V` subsets of `{0,...,4}` and `E` a graph on `{0,...,4}`. For a state vector `s` let `N` be the set of exits whose state is not `c`. Put `f_{S,V,E}(s) = 1` if the graph `E` restricted to `N` has a connected component that contains an element of `S` and also contains an element of `V` or an exit in state `a`. Otherwise `f_{S,V,E}(s) = 0`. This function is nondecreasing for the order `c < o < a`.

Three random state vectors are compared.

- `s(I)`: read a block with entrance mask `I`. An exit with an accepted trace gets state `a` with probability equal to its label and `c` otherwise. An exit with a rejected trace gets `o` with probability `q` and `c` otherwise. These choices are independent given the block.
- `t^a`: the exits are independent, each `a` with probability `q` and `c` otherwise.
- `t^o`: the exits are independent, each `o` with probability `q` and `c` otherwise.

**Condition (C).** For every nonempty mask `I` and every context, with `f = f_{S,V,E}`,

    E f(s(I))  >=  A(I) E f(t^a) + (1 - A(I)) E f(t^o).

**Proposition.** If (C) holds for `p`, `q` and some table, then `theta(q) > 0` implies `theta(p) > 0`.

## 3. Proof of the proposition

**Exploration.** Suppose that all 64 sites of the seed block `B_0` are open. At every time the blocks are divided into processed blocks, a finite set `F` of frontier blocks, and the set `U` of fresh blocks. No site of a frontier or fresh block has been looked at. Every frontier block carries a face to a processed block, a nonempty entrance mask on this face whose sites are all adjacent to sites joined to the seed by open paths, and a label `l <= A(mask)`. At the start `B_0` is processed, its six neighbours are the frontier with full masks and labels `A(full)`, and all other blocks are fresh.

While `F` is not empty, take the first block `z` of `F` in some fixed order, read it as in section 1 and call it processed. Every exit block that is fresh and has an accepted trace moves to the frontier with this trace as entrance mask and with the label of section 1. The faces are identified by isometries, and `A` is invariant, so `l <= A(mask)` holds again. Exit blocks that are fresh and have a rejected trace stay fresh. Exit blocks that are not fresh do not change.

**Potential.** For the current `F`, labels and `U`, define an auxiliary experiment: every frontier block is active with probability equal to its label, every fresh block is open with probability `q`, all independently. Let `Perc` be the event that some infinite connected component of open fresh blocks is adjacent to an active frontier block. Let `Phi_t` be the probability of `Perc` for the situation after `t` steps. If `F` is empty then `Phi_t = 0`, so `Phi_t <= 1{F_t not empty}`.

**One step.** I show `E[Phi_{t+1} | first t steps] >= Phi_t`. Let `z` be the block that is read, `I` its mask, `l <= A(I)` its label, and `J` the set of its exits that are fresh. Use the same auxiliary states before and after the step for all blocks of `F \ {z}` and `U \ J`, and fix them. Let `H` be the set of open blocks of `U \ J`. If an infinite component of `H` is adjacent to an active block of `F \ {z}`, then `Perc` holds before and after the step. Assume that this is not the case, and define

- `S`: the exits in `J` adjacent to an infinite component of `H`;
- `V`: the exits in `J` adjacent to an active block of `F \ {z}`, or to a component of `H` that is adjacent to an active block of `F \ {z}`;
- `E`: the pairs of exits in `J` that are adjacent to a common component of `H`.

After the step an exit in `J` is in state `a` (active frontier block), `o` (open fresh block) or `c` (neither). Claim: `Perc` holds after the step if and only if `f_{S,V,E} = 1`. Two exits are never adjacent, because they are neighbours of the same block and Z^3 is bipartite.

- Let `K` be a component of `E` on `N` as in the definition of `f`, and let `j` be an element of `K` and `S`. Suppose first that `K` contains an exit in state `a`. Follow a path in `K` from such an exit to `j`, and let `i` be the last exit on it in state `a`. The exits after `i` are open, consecutive ones share a component of `H`, and `j` is adjacent to an infinite component of `H`. So the active block `i` is adjacent to an infinite component of open fresh blocks. Suppose next that `K` has no exit in state `a`. Then the exits of `K` and the components of `H` adjacent to them lie in one component of open fresh blocks. It is infinite because of `S` and adjacent to an active block because of `V`.
- Conversely, let `Q` be an infinite component of open fresh blocks that is adjacent to an active block `y`. If `Q` contains no exit, it is a component of `H`. Then `y` is not in `F \ {z}`, so `y` is an exit in state `a` that belongs to `S`, and `f = 1`. If `Q` contains exits, they lie in one component `K` of `E` on `N`, because `Q` is connected and exits are not adjacent. Removing at most five exits from `Q` leaves finitely many components of `H`, so one of them is infinite, and it is adjacent to an exit of `Q`. So `K` meets `S`. If `y` is in `F \ {z}`, it is adjacent to an exit of `Q` or to a component of `H` that is adjacent to an exit of `Q`, so `K` meets `V`. If `y` is an exit in state `a`, it shares a component of `H` with an exit of `Q`, so `y` belongs to `K`. In all cases `f = 1`.

Before the step the exits in `J` are fresh and open with probability `q`. If `z` is not active, the claim with states `o` gives the conditional probability `E f(t^o)`. If `z` is active, every open exit is adjacent to the active block `z`. The block `z` has no neighbour in `H`. So `Perc` holds if and only if some component of `E` on the open exits meets `S`, and this has probability `E f(t^a)`. Hence the conditional probability of `Perc` before the step is `l E f(t^a) + (1 - l) E f(t^o)`. It is at most the right side of (C), because `l <= A(I)` and `f(t^a) >= f(t^o)` for the natural coupling. After the step it is `E f(s(I))`, since the sites of `B_z` are independent of the past. Exits outside `J` do not matter: they are isolated in `E` and do not belong to `S`. So (C) gives the claim after averaging over the fixed states.

**Conclusion.** Suppose `theta(q) > 0`. In percolation with density `q` on the coarse lattice, block 0 starts an infinite open self-avoiding path with positive probability. After its last visit to the six neighbours of block 0 the path stays in the initial set `U`. So with positive probability some neighbour of block 0 is adjacent to an infinite component of open fresh blocks. This neighbour is active with probability `A(full) > 0`, independently. Therefore `Phi_0 > 0`. Since `Phi` is a submartingale and `Phi_t <= 1{F_t not empty}`, the exploration runs forever with probability at least `Phi_0`. In that case infinitely many blocks enter the frontier. Each of them is adjacent to a block with a site joined to the seed, and a block has only six neighbours, so infinitely many sites are joined to the seed. Hence `theta(p) >= p^64 Phi_0 > 0`.

## 4. How run.py checks (C)

**Masks.** A symmetry of the square maps the reading with mask `I` to the reading with the image of `I` and permutes the side exits. Labels do not change and the set of contexts is invariant. So one mask from each of the 8547 orbits of nonempty masks is enough (`symmetries`, `ORBITS`).

**Contexts.** `contexts` runs over all 1024 graphs `E`, all 32 sets `V` and all nonempty `S`, computes `f` on the 243 state vectors and keeps the 28,652 different functions. For empty `S` both sides of (C) are 0.

**One layer** (`layer_terms`, `layer_plan`, `Layer`). For a function `g` of masks let `(Tg)(I) = E[g(R_1) | I]`. The event `R_1 = R` means: all sites of `R` are open, all sites of the boundary `dR` of `R` in the layer are closed, all other sites of `I` are closed, and every component of `R` contains a site of `I`. Hence

    (Tg)(I) = sum over R of g(R) p^|R| (1-p)^|dR| (1-p)^|I \ (R u dR)| * product over components C of R of (1 - 1{I and C are disjoint}).

Expanding the product gives 536,453 signed terms. Each term is a product over the 16 sites of one of the factors `1`, `1{i not in I}`, `(1-p)^{1{i in I}}`. Terms with equal factors are added first. Then the four rows of the layer are summed one after another as matrix products.

**Side gates** (`read_table`, `check_side_rule`). For accepted traces `a(O) = 1 - sigma - T(O)` with `T(O) = Z_1(r_1) Z_2(r_2) Z_3(r_3) Z_4(r_4)`, where `Z_1` is a row vector, `Z_2` and `Z_3` are matrices, and `Z_4` is a column vector of dimension `D <= 5`. The table stores `sigma` and the `Z_h` as doubles, and `A` as integers divided by 65536. The program checks `a(O) > 1e-9` and `A(O) - a(O) > 1e-9` for all accepted traces, the exact invariance of the `Z_h` under reversal of the positions, and that `T(O)` has the same value `T_0` on the four rejected traces up to a tiny `defect`, which enters the error bound.

**Joint law of the exits** (`functionals`). Let `e = 1` for a rejected trace and `e = 0` otherwise. At a side exit the states have the probabilities

    P(a) = 1 - b,   P(o) = q e,   P(c) = b - q e,   with b = sigma + T(O) + (1 - sigma - T_0) e.

At exit 0 the same holds with `b = 1 - A(R_4)`. So the law of `s(I)` is a linear combination of the `3^5 = 243` expectations of products with one factor per exit: `1`, `b` or `e` at exit 0 and `1`, `T(O)` or `e` at a side exit. Such a product is a chain over the four layers. For every side exit the chain has `D + 2` internal states: one for the factor `1`, one for the factor `e`, and `D` for `T(O)`. The program computes the expectations backwards: it starts with the factors of layer 4, applies the layer operator, multiplies by the matrices of layer 3, applies the layer operator, and so on. The symmetries of the square reduce the `(D+2)^4` index vectors to one per orbit (`canonical_labels`).

**Inequalities** (`verify`). For all 8547 masks and 28,652 functions the program forms the left side minus the right side of (C), subtracts the error bound of section 5, and stops with an error unless the result is positive.

## 5. Rounding errors

All densities are multiples of 1/65536, so `p`, `q`, `1 - p` and `A` are exact doubles. The other numbers of a table are defined as the stored doubles. The rest is ordinary double precision with an a priori bound. Let `u = 2^-53`.

- *One application of the layer operator.* The computed value differs from `(Tg)(I)` by at most `kappa max|g|` with `kappa = 1.01 u * sum over terms of p^|R| (1-p)^|dR| (m + 300)`. Here `m` is the number of terms that are added together with this term. The 300 covers at most 31 roundings for the powers, 1 for the product with `g`, 12 for the row factors and about 170 for four matrix products with inner dimension at most 41. `kappa` is `Layer.rounding`. The program checks that it is below `1e-11`.
- *Propagation through the layer operator.* The operator is an expectation. If `g` has an error at most `d(R)` at the mask `R`, then `Tg` has an error at most `E[d(R_1) | I]`. The program computes this expectation with the same operator.
- *Multiplication by the matrices of a layer.* An error grows at most by the product `growth` of the maximal absolute row sums (at least 1) of the four matrices. The products themselves add at most `100 (D + 2) u * growth * max|g|`.
- The factor 1.01 covers terms of second order and the rounding in this error recursion. The recursion involves only positive numbers. The program checks that their ratio is below `1e6`, so the relative error of the recursion is below `1e-5` per application.
- *Last step.* Every context value is a linear combination of the 243 expectations. Its absolute coefficients sum to at most `amplification`. The final sums add at most `1000 u * amplification * max|values|`. Replacing `T(O)` by `T_0` on rejected traces changes a context value by at most `9 defect`, because it changes each of the four side laws by at most `2 defect` in the l1 norm. The program adds `1e-12` to the computed `defect` for its own rounding.

`verify` adds these contributions to `allowance`, separately for every context.

## 6. The chain

| from q | to p | D | smallest margin in (C) | largest error bound |
|---|---|---|---|---|
| 32834/65536 = 0.50101 | 30147/65536 = 0.46001 | 2 | 3.2e-3 | 1.4e-8 |
| 30147/65536 | 28180/65536 = 0.42999 | 2 | 9.1e-4 | 1.2e-8 |
| 28180/65536 | 26837/65536 = 0.40950 | 4 | 4.1e-4 | 2.3e-4 |
| 26837/65536 | 26490/65536 = 0.40421 | 4 | 2.1e-4 | 3.8e-5 |
| 26490/65536 | 26352/65536 = 0.40210 | 5 | 3.7e-4 | 1.4e-7 |
| 26352/65536 | 26312/65536 = 0.40149 | 5 | 1.3e-4 | 1.4e-7 |

The last two columns are the minimum and the maximum over all masks and contexts. The program compares margin and error bound for every pair separately.

## 7. Origin of the tables and tests

The tables were found offline by a fixed-point iteration: compute the largest `A` that (C) allows, fit the tensor train below it, repeat. The proof does not depend on how they were found.

The following tests are not part of the proof. They were run to find mistakes in the program.

- The layer operator was compared with the full enumeration of the 65536 layer configurations for 467 masks and random functions. The largest difference was 2e-12.
- The joint law of the exits was compared with direct simulation of blocks for 12 masks and two of the tables. For one mask 12 million blocks were simulated. The differences were within the statistical error.
- Seven of the 243 expectations were recomputed for all masks without the symmetry reduction. They agree to 1e-15.
- `f` was compared with a direct search for an infinite cluster in 4000 random surroundings, with no mismatch.
- The exploration itself was simulated at `p = 0.40149`. All 80 runs were alive after 30,000 blocks.

## 8. Running

`python run.py` needs NumPy only. It takes about 2 minutes on one Apple M4 Pro core. In the Docker sandbox of `tools/physics_run.sh` on the same machine it takes about 5 minutes, because the x86-64 image runs under emulation there. Peak memory in the sandbox was 951 MB. The program sets `OPENBLAS_NUM_THREADS=1`, because extra threads slow it down when only one core is allowed.

What is not claimed: the bound is not sharp. A linearised estimate, not proved, suggests that this scheme with 4x4x4 blocks cannot go much below 0.40.

Prepared with Claude Code, model claude-opus-5-6.