# Oriented bond percolation on the square lattice: 167251/262144 <= p_c <= 170079/262144 = 0.64879989...

**Claim:** `["167251/262144", "170079/262144"]`. Both ends are proved here with the finite computation in `run.py`: the upper end in sections 1-7, the lower end in section 8.

`run.py` is self-contained (Python, NumPy). It reads about 1500 integers, proves the inequalities below and prints the interval.
It prints nothing on standard output if any check fails.

## 1. Principle

A row is a 0/1 word a = (a_x), 1 = infected. The next row has one site between any two neighbours x, x+1. Given the row, these new sites are independent and
infected with probability q_{a_x + a_{x+1}}, q_0 = 0, q_1 = p, q_2 = p(2-p). Suppose H is a function on finite sets with H >= 0, H(empty) = 1, H({0}) < 1 and

    E[ H(A') | A ] <= H(A)   for every finite A   (A' = next row).                                                        (1.1)

Start from {0}. Then P(row n is empty) <= E H(row n) <= H({0}) < 1 for every n, so the process survives with positive probability and p_c <= p.

## 2. The function H

There are d = 10 "near" states 0..d-1 and a half-infinite chain c_1, c_2, ... . The data are symmetric d x d matrices L, K_0, K_1
and numbers g > 0, 0 < r <= 2/5, all dyadic. The infinite symmetric band matrix LL is L on the near states, LL(d-1, c_1) = -g,
LL(c_j, c_j) = 2r, LL(c_j, c_{j+-1}) = -r. KK_a is K_a on the near states and the identity on the chain. Put

    M_a = I - KK_a LL     (a = 0: empty site, a = 1: infected site).

Structure (checked exactly): row 0 of K_0 is zero, the last columns of K_0 and K_1 are equal, K_1(0, d-1) = 0. For a row vector (x; y),
x on the near states and y on the chain, this gives, with N_a = I - K_a L, b = g K_a(., d-1) (the same for both a, b_0 = 0) and y_0 := 0,

    (x; y) M_a = ( x N_a + g y_1 e_{d-1} ;  (x.b) e_1 + y W ),   (yW)_j = (1-2r) y_j + r (y_{j-1} + y_{j+1}).        (2.1)

Hence e_0 M_0 = e_0. Let l be the column that solves LL l = c e_0 with l_0 = 1 and is constant (= l_c) on the chain; it is found by exact
rational elimination, and c > 0, l_c > 0 are checked. Then M_0 l = l - KK_0 c e_0 = l. For a finite set A let w be its word on an interval containing A and

    H(A) = e_0 M_{w_1} ... M_{w_n} l .

It does not depend on the interval, H(empty) = 1 and H({0}) = 1 - c K_1(0,0) = 0.71605... (checked to lie in [0,1)).
Because LL M_a = M_a^T LL, we have

    LL M_{w_1} ... M_{w_n} l = c ( e_0 M_{w_n} ... M_{w_1} )^T .                                                            (2.2)

## 3. Local inequalities

Let the row be a_0 a_1 ... a_{n+1} with a_0 = a_1 = a_n = a_{n+1} = 0 and zeros outside. The new sites are independent, so averages of products are products of averages:
with Mbar_ab = (1 - q_{a+b}) M_0 + q_{a+b} M_1,

    E H(A') = e_0 Mbar_{a_0 a_1} Mbar_{a_1 a_2} ... Mbar_{a_{n-1} a_n} l .

We change the old row into the new one from left to right. Put u_k = e_0 Mbar_{a_0 a_1} ... Mbar_{a_{k-1} a_k} (*left past*: new row left of the cut),
v_k = e_0 M_{a_n} ... M_{a_{k+1}} (*right past*: old row right of the cut, read towards the cut), R_k = M_{a_{k+1}} ... M_{a_n} l and

    V_k = u_k R_k + c u_k X_{a_k a_{k+1}} v_k^T .

The X_ab (a, b in {0,1}) are any matrices of the following kind: a finite block on the near states and the first k = 6 chain sites, plus a common part T = sum_{|h|<=6} c_h S^h
(S = shift of the chain, S^{-h} its transpose, all a, b have the same T). Row and column 0 of X_00 are zero. As T acts on the chain only, e_0 X_00 = 0 and X_00 e_0^T = 0, so
V_0 = H(A) and V_n = E H(A'). By (2.2) and M_0 - M_1 = (KK_1 - KK_0) LL, with E = K_1 - K_0 on the near states,

    E H(A') - H(A) = sum_k (V_k - V_{k-1}) = c sum_{k=1..n} F_{a_{k-1} a_k a_{k+1}} (u_{k-1}, v_k),
    F_abc(u, v) = (b - q_{a+b}) u E v^T + (u Mbar_ab) X_bc v^T - u X_ab (v M_b)^T .                                         (3.1)

The part T only sees the boundary of the chain, because all matrices act on the chain by the same W, b and g: (u Mbar) S^h v^T - u S^h (v M)^T is equal to
(u.b) v_{c_{1+h}} - r u_{c_1} v_{c_h} for h >= 1, to - u_{c_{1-h}} (v.b) + r u_{c_{-h}} v_{c_1} for h <= -1, and to (u.b) v_{c_1} - u_{c_1} (v.b) for h = 0. So F_abc is a bilinear form
in the near components and the first 7 chain components; `run.py` builds the eight matrices exactly.

*Short runs of zeros.* Inside a run of zeros between two ones nothing depends on X_00, so for g <= GS = 20 zeros we add the g terms of the run. With u = left past that ends with the
first one, v = right past that ends with the second one, u_0 = u, u_i = u Mbar_10 M_0^{i-1},

    B_g(u, v) = - p u E (v M_0^{g-1})^T + u_g X_01 v^T - u X_10 (v M_0^g)^T + sum_{i<g} (commutator of T with one letter)(u_i, v M_0^{g-1-i}),       B_1 = F_101 .

Therefore (1.1) follows from

* **F_abc(u, v) <= 0** for abc = 010, 011, 110, 111 and all left pasts u whose last old letter is a, all right pasts v whose last letter is c;
* **B_g(u, v) <= 0** for g <= GS and all pasts u, v that end with a one;
* **F_000, F_001, F_100 <= 0** for all pasts for which the letter in the middle belongs to a run of more than GS zeros (the zeros outside A are such runs; the empty past is e_0).

## 4. The vectors after a one

Right pasts are products of M_0 and M_1. In left pasts a one after a one is the letter Mbar_11, a one after a zero is Mbar_01, and a run of t >= 1 zeros after a one is Mbar_10 M_0^{t-1}.

ramp_J = (1, 2, ..., J, 0, ...). The cone R of the ramps is the set of y >= 0 with y_j / j nonincreasing. W maps R into R for r <= 2/5
(the image of ramp_J has y_j/j equal to 1 for j < J, 1 - r - r/J at J, rJ/(J+1) at J+1), and e_1 = ramp_1.
For each side (right, left) let Q be the cone { c_0 q_0 + c_1 q_1 + ... : c_0 >= |(c_1, ..., c_{d-1})| } spanned by the rows of a given matrix ("ball" with centre q_0 and half axes q_i).
For a start vector z let z^t = (alpha_t, n_t; y^t) be the vector after t zeros, alpha_t = component 0, n_t = the other near components, Y_t = first chain component.
Checked for both sides, for all z = (q; 0), q in Q, and z = (0; ramp_J), J >= 1, and for **all t >= 0**:

* (C1) the inputs of the chain (near part times b) are >= 0; (C2) the near part of z^t times the letter "one" lies in Q; (C3) so does the near part of e_0 times the letter "one"; (C4) l > 0 on the right cone Q.

By induction every past that ends with a one lies in C = { (x; y) : x in Q, y in R } of its side: (C1) keeps the chain part in R, (C2), (C3) keep the near part in Q.
Also H >= 0, because M_0 l = l and so H(A) = z.l for such a right past z. (C2) is tested for balls and t < 75 by the S-lemma: with Lambda = diag(1,-1,...,-1) and X the map in ball coordinates,
X Lambda X^T - s Lambda is positive definite for some s >= 0 (Cholesky factorisation with a margin above the error) and the centre stays inside.
All matrices agree on vectors (0; y), so the vectors of ramps are the same on both sides.

## 5. Long runs of zeros

*Representation.* Let Nbar be N_0 without row and column 0 and nu_u = g e_{d-1} Nbar^u. By (2.1) n_s = sum_{u<s} Y_{s-1-u} nu_u + n_0 Nbar^s. With y^s = sum_J beta_J ramp_J (beta_J >= 0, sum beta_J = Y_s),

    z M_0^{s+G} = alpha_s e_0 + sum_J beta_J V_J + sum_{u<s} Y_{s-1-u} N_u + (n_0 Nbar^s; 0) M_0^G,     V_J = (0; ramp_J) M_0^G,  N_u = (nu_u; 0) M_0^G,   G = 30.   (5.1)

For left balls z is the vector after the first zero, (q; 0) Mbar_10; its chain part (q.b) e_1 is a multiple of ramp_1 and belongs to y^0.
All statements "for all t" below are proved by induction on t: (5.1) at time t uses (C1) for earlier times only.

*History weights.* Inputs are >= 0, W >= 0 and y^{s-m} >= Y_{s-m} e_1, so Y_s >= p_m Y_{s-m} with p_m = (e_1 W^m)_1, and p_{a+b} >= p_a p_b. Together with the norms of the powers of Nbar
(computed up to the power 60, products of blocks beyond) this bounds all terms with u >= U = 120 by a small multiple of Y_s ("tail"). For u < U we use two-sided bounds L_u <= Y_{s-1-u}/Y_s <= H_u:

* ramps, s < 70: minimum and maximum of the exact ratios over J (a finite set, because only J <= s+1 matters);
* s >= 70, lags m <= 40: rho_m Y_{s-m} <= Y_s <= up_m Y_{s-m}. With t = s-m-G >= 0, (5.1) at the times t+G and t+G+m shows, for V_J(i), N_u(i) = first chain component of (0; ramp_J), (nu_u; 0) after i zeros,

      Y_s - rho Y_{s-m} >= Y_t ( min_J [V_J(G+m) - rho V_J(G)] - sum_u [N_u(G+m) - rho N_u(G)]^- / p_{u+1} - tail ),

  and the mirrored upper bound. rho_m is the largest and up_m the smallest value (bisection) for which the sign of the bracket is proved;
* s >= 70, larger lags: L_u = 0 and H_u = 1/(rho_40 p_{u+1-40}).

*Late ramps* (t >= G zeros). The vacuum component never decreases ("vacuum gain", checked for all times), so alpha_s >= 0. Hence z^t is a nonnegative combination of e_0 and of points V_J + sum_u h_u N_u + tail,
where L <= h <= H for one of the 71 pairs (L, H) above (s = 0, ..., 69 and s >= 70).

*Late balls* (t >= 75 zeros). For s >= 45 the vacuum component alpha_s is positive and never decreases (checked), so all terms are measured by alpha_s: Y_s <= eta alpha_s, Y_{s-1-u} <= H_u alpha_s.
For s <= 260 these bounds are explicit (maximum of Y over the ball, minimum of alpha). Later l_c Y_s <= z.l - alpha_s, because M_0 l = l and n_s.l >= 0 (checked), and this bound never increases.
The start term n_0 Nbar^s is bounded by norms. The vacuum components of N_u and of the small terms can be negative; together they use at most a share 1 - cal of alpha_s.
So z^t is a nonnegative combination of e_0 and of points cal e_0 + eta' V + sum_u h_u N'_u + tail with V in the hull of the V_J, 0 <= eta' <= eta, 0 <= h <= H for one of the listed H, N'_u = N_u without component 0.
In the form 000 the vacuum component does not count. There balls with the empty word are explicit up to 260 zeros, and later ones are treated like late ramps with s >= 70; the start term is added to the tail.

*Suprema.* A linear functional f is at most max_J f(V_J) + max_{(L,H)} sum_u (H_u f(N_u)^+ - L_u f(N_u)^-) + |f(tail)| on the points of the late ramps, and similarly on the points of the late balls; f(e_0) <= 0 is a separate test.
A cheaper bound, with one pair (L, H) that is valid for all ages at once, is tried first; only what it leaves open gets the full test.
(C1), the vacuum gain, n_s.l >= 0 and (C2) for all late t are checked in this way (for (C2) with the concave function c_0 - |c_rest| in ball coordinates); earlier t are explicit.

## 6. The finite check

Take a past that ends with a one, add t zeros and then a word s (s is empty or begins with 1; letters of the old row). By section 4 its vector is a nonnegative combination of these *generators*: the ball after t zeros and s,
and the ramps after t zeros and s (ramps longer than the visible window all look alike). For t >= 30 the ramps, for t >= 75 also the balls are replaced by the late sets of section 5. If there is no one before s, the only generator is e_0 M_s ("vacuum").
We call (t, s) a *set of pasts*; its generators span a convex cone.

First partition: s = longest suffix that begins with 1 and has at most 5 letters (3 for the forms B_g, g >= 2), t = number of zeros before it. For each of the 27 forms all pairs (left set, right set) are tested; for 000, 001, 100 only
the pairs whose zeros next to the letter form a run of more than GS zeros. The forms are bilinear, so it is enough to test pairs of generators:

* ramp x ramp (or vacuum): one number; ball C + zA, |z| <= 1, against a ramp: f_0 + |f_1| <= 0;
* ball x ball: with F = -phi + f_1.z + f_2.z' + z M z'^T, |z|, |z'| <= 1,

      -F >= phi (1 - |f_1|/phi)(1 - |f_2|/phi) - || M + f_1 f_2^T / phi ||_F ;

* late set x ramp: the supremum of section 5; late set x late set: the same supremum, applied term by term to the second set;
* late set x ball: the same supremum with the maximum over the ball in every term. If this does not settle the pair, another section of the same cone is used: for |beta| < 1 the cone over {C + zA : |z| <= 1}
  is also the cone over the ellipsoid {(1 - beta.z) C + zA : |z| <= 1 - beta.z}, on which a functional f with f(C) = c_f, f(A) = v has the maximum

      g2 (c_f - beta.v) + sqrt( g2 (|w|^2 - w_1^2) + g2^2 w_1^2 ),     g2 = 1/(1 - |beta|^2),  w = v - c_f beta,  w_1 = w.beta/|beta| .

  This holds for every beta with |beta| < 1. We take the beta for which F(e_0 M_s, .) is constant on the ellipsoid (s = word of the late set); in the form 000, where the vacuum
  does not count, a typical element of the late set takes the place of e_0 M_s.

If a pair of generators is not settled, the set with fewer letters (t + length of s) is split by its previous letters: the vector before "t zeros, s" lies after a one, so the parts are the sets with the word 1 0^t s.
The parts are tested against those generators of the other set that are not settled against the whole set; the others are settled for the parts too, because the cones of the parts lie in the cone of the set.
This repeats until nothing is open (at most 12 levels, 2.0e10 pairs of generators in total). Late sets and the vacuum are never split; a pair of them that is not settled is an error.

## 7. Rounding

Integers are exact Python integers: the products with M_0^t for t <= 75 (260 in the visible window), the letters "one", the images of the balls, of the ramps and of nu_u, and all forms. They are converted to double precision with one correct rounding.
The matrix of a word is a product of the matrices of "a one and the zeros after it"; every product carries an entrywise bound R -> |A| R + gamma_n |A||P| (standard model, gamma_n = n u/(1 - n u), u = 2^-53).
Every generator has such an error vector, and every sign test is F + (error bound) <= 0 with the error |du| |B| |v| + |u| |B| |dv| + gamma |u||B||v| evaluated by columns.
Points on the second section of a cone (section 6) are at most 1/(1 - |beta|) times larger than on the first one; the error bound is multiplied by this factor. Scalars (p_m, rho_m, weights) are inflated by 1 + 1e-9, far above their relative rounding error of about 1e-13.

## 8. The lower end

Let p = 167251/262144 = 0.63801193.... Take the process started from all sites <= 0 and look at its right edge. Keep the W = 18 sites left of the edge and, after every step, infect all sites further left; by monotonicity the edge of
this process is never to the left of the true one. The window is a Markov chain with 2^18 states. `run.py` computes a bounded function h (75 steps of value iteration) and checks for all 2^18 windows

    E[ displacement of the edge + h(next window) ] - h(window) <= -4e-4 .

A new site right of the edge (probability p) gives the displacement +1/2; if the first infected new site is number j to the left, the displacement is 1/2 - j; beyond the window all new sites have two infected parents. So edge + h + 4e-4 n is a
supermartingale whose steps have bounded second moments, and the edge tends to -infinity almost surely. By reflection the left edge of the process from [0, infinity) tends to +infinity. The process from {0} (same bonds) lies between the two edges
as long as it is alive, so it dies out almost surely, and p_c >= p. p has 20 bits, so p and p(2-p) are exact; each entry is a chain of at most 40 convex combinations of numbers below 30, which gives an error below 1e-12.

## 9. Reproduction and origin

One core: about 8 minutes in the sandbox, 0.6 GB of memory; progress goes to standard error. The data were found by us: a least squares fit of the local identities, started from our matrices for the contact process (#339834), then a one-sided least squares optimisation
of matrices and flux on points of the two invariant cones, with the worst points of the whole cones added in every round, and semidefinite programs for the two cones. The final matrices and flux are a weighted mean (weights 0.3 and 0.7) of two solutions
found in this way: the mean needs far fewer pairs in the finite check than the second solution. The search is not part of the proof.
An independent program evaluated E H(A') / H(A) - 1 by the definition for 1584 sets A (all words of up to 11 letters, random words, long gaps); all values were negative.
The idea of a supermartingale goes back to Holley and Liggett (1978) and Liggett (1995, p_c <= 2/3). Open contributions to this problem use supermartingales given by structured matrix products with a positive cone (for example #332834, 0.6491);
the infinite chain with a common edge, the indefinite matrix L, the quadratic cones, the forms for short runs and the treatment of long zero runs used here are different. The numerical value is about 0.6447, consistent with the bounds.