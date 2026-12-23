# Upper bound for the critical rate of the one-dimensional contact process: lambda_c <= 851/500 = 1.702

**Claim:** `["15517/10000", "851/500"]`. The upper end is proved here (sections 1-6) with the finite computation in `run.py`.
The lower end 1.5517 is not ours: it is the bound of Sudbury (2001) that the problem statement allows for one-sided claims.

`run.py` is self-contained (Python, NumPy). It reads about 750 integers, proves the inequalities below and prints the interval.
It prints nothing on standard output if any check fails.

## 1. Principle

Let G be the generator at rate lambda. Suppose H is a function on finite subsets of Z with H >= 0, H(empty) = 1, H({0}) < 1 and
G H(A) <= 0 for every finite nonempty A. Start at {0} and stop at the time tau_n when the infected set leaves [-n, n]. The process
does not explode, so tau_n -> infinity. H is bounded on the subsets of [-n-1, n+1], hence P(extinct before t and tau_n) <= E H(A at time t and tau_n) <= H({0}).
Let n and then t go to infinity: P(extinction) <= H({0}) < 1. So the process survives with positive probability and lambda_c <= lambda.

## 2. The function H

There are d = 10 "near" states 0..d-1 and a half-infinite chain c_1, c_2, ... . The data are symmetric d x d matrices L, K_0, K_1
and numbers g > 0, 0 < r <= 2/5, all dyadic. The infinite symmetric band matrix LL is L on the near states, LL(d-1, c_1) = -g,
LL(c_j, c_j) = 2r, LL(c_j, c_{j+-1}) = -r. KK_a is K_a on the near states and the identity on the chain. Put

    M_a = I - KK_a LL     (a = 0: empty site, a = 1: infected site).

Structure (checked exactly): row 0 of K_0 is zero, the last columns of K_0 and K_1 are equal, K_1(0, d-1) = 0. For a row vector (x; y),
x on the near states and y on the chain, this gives, with N_a = I - K_a L, b = g K_a(., d-1) (the same for both a, b_0 = 0) and y_0 := 0,

    (x; y) M_a = ( x N_a + g y_1 e_{d-1} ;  (x.b) e_1 + y W ),   (yW)_j = (1-2r) y_j + r (y_{j-1} + y_{j+1}).        (2.1)

Hence e_0 M_0 = e_0. Let l be the column that solves LL l = c e_0 with l_0 = 1 and is constant (= l_c) on the chain; it is found by exact
rational elimination, and c > 0, l_c > 0 are checked. Then M_0 l = l - KK_0 c e_0 = l. For a finite set A let w be its 0/1 word on an interval containing A and

    H(A) = e_0 M_{w_1} ... M_{w_n} l .

It does not depend on the interval, H(empty) = 1 and H({0}) = 1 - c K_1(0,0) = 0.7036 (checked to lie in [0,1)).
Write u(w) = e_0 M_{w_1} ... M_{w_n}. Because LL M_a = M_a^T LL, we have LL M_{w_1}...M_{w_n} l = c u(w_n ... w_1)^T. So if u belongs to the
word on the left of a site and v to the word on its right, read towards the site, then

    H(site empty) - H(site infected) = u (M_0 - M_1) M... l = c u E v^T,    E = K_1 - K_0 on the near states.                   (2.2)

## 3. Local inequalities

Let u_i, v_i be these vectors at site i. By (2.2), G H(A) = c ( sum over infected i of u_i E v_i^T - lambda sum over empty i of (w_{i-1} + w_{i+1}) u_i E v_i^T ).
Take matrices X_pq (p, q in {0,1}) with X_qp = -X_pq^T. Each is a finite block on the near states and the first k = 6 chain sites
plus T = sum_{h<=6} c_h (S^h - S^-h), S = shift of the chain, the same T for all p, q. Row and column 0 of X_00 are zero. Define

    F_paq(u, v) = rho u E v^T + (u M_a) X_aq v^T - u X_pa (v M_a)^T ,   rho = 1 if a = 1,  rho = -lambda (p+q) if a = 0.

The Toeplitz part only sees the boundary: (uM_a) S_h v^T - u S_h (vM_a)^T = (u.b) v_{c_{h+1}} + u_{c_{h+1}} (v.b) - r (u_{c_1} v_{c_h} + u_{c_h} v_{c_1}) with S_h = S^h - S^-h.
So F_paq is a bilinear form in the near components and the first 7 chain components; `run.py` builds the six matrices exactly.

*Telescoping.* Choose the interval so that w_1 = w_n = 0. As u_{i+1} = u_i M_{w_i} and v_{i-1} = v_i M_{w_i}, the flux terms cancel between neighbours, and the
two outer terms contain X_00 e_0^T = 0 and T e_0^T = 0. Therefore G H(A) = c sum_i F_{w_{i-1} w_i w_{i+1}}(u_i, v_i).

It is enough to prove **F_paq(u, v) <= 0 whenever u, v are vectors u(w) of words ending with p and with q** (the empty word counts as ending with 0).
As F_qap(v, u) = F_paq(u, v), six triples remain: T1 = 010, T2 = 011, T3 = 111, T4 = 101, T5 = 001, T6 = 000. F_000(e_0, .) = 0 identically.

## 4. The vectors after a one

ramp_J = (1, 2, ..., J, 0, ...). The cone R of the ramps is the set of y >= 0 with y_j / j nonincreasing. W maps R into R for r <= 2/5
(the image of ramp_J has y_j/j equal to 1 for j < J, 1 - r - r/J at J, rJ/(J+1) at J+1), and e_1 = ramp_1.
Let Q be the cone { c_0 q_0 + c_1 q_1 + ... : c_0 >= |(c_1, ..., c_{d-1})| } spanned by the rows of a given matrix ("ball" with centre q_0 and half axes q_i).
For a start vector z write z M_0^t = (alpha_t, n_t; y^t), alpha_t = component 0, n_t = the other near components, Y_t = first chain component.
Checked for all z = (q; 0), q in Q, and z = (0; ramp_J), J >= 1, and for **all t >= 0**:

* (C1) the input n_t.b is >= 0; (C2) the near part of z M_0^t M_1 lies in Q; (C3) e_0 N_1 lies in Q; (C4) l > 0 on Q.

By induction every u(w) with w ending with 1 lies in C = { (x; y) : x in Q, y in R }: (C1) keeps the chain part in R, (C2), (C3) keep the near part in Q.
Also H >= 0, because H(A) = z.l for such a z. (C2) is tested for balls by the S-lemma: with Lambda = diag(1,-1,...,-1) and X the map in ball coordinates,
X Lambda X^T - s Lambda is positive definite for some s >= 0 (Cholesky factorisation with a margin above the error) and the centre stays inside.

## 5. Long runs of zeros

*Representation.* Let nu_u = g e_{d-1} Nbar^u with Nbar = N_0 without state 0. By (2.1) n_s = sum_{u<s} Y_{s-1-u} nu_u + n_0 Nbar^s. With y^s = sum_J beta_J ramp_J (beta_J >= 0, sum beta_J = Y_s),

    z M_0^{s+G} = alpha_s e_0 + sum_J beta_J V_J + sum_u Y_{s-1-u} N_u + (n_0 Nbar^s; 0) M_0^G,     V_J = (0; ramp_J) M_0^G,  N_u = (nu_u; 0) M_0^G,   G = 30.   (5.1)

*History.* Inputs are >= 0, W >= 0 and y^{s-m} >= Y_{s-m} e_1, so Y_{s-m} <= Y_s / p_m, p_m = (e_1 W^m)_1, and p_{a+b} >= p_a p_b. This bounds the terms u >= U = 120.
For ramps and s < 70 the ratios Y_{s-1-u}/Y_s are known explicitly (maximum over J, a finite set because only J <= s+1 matters).
For s >= 70 we use Y_{s-m} <= Y_s / rho_m, m <= 40 : (5.1) at time s-m-G shows Y_s - rho Y_{s-m} >= Y_{s-m-G} ( min_J [V_J(G+m) - rho V_J(G)] - sum_u [..N_u..]^- / p_{u+1} - tail ) in the first chain component,
and rho_m is the largest value (bisection) for which the bracket is proved >= 0; larger lags use 1/(rho_40 p_{m-40}).

*Late ramps* (t >= G zeros). (5.1) lies in the hull of e_0 and of the points V'_J + sum_u h_u theta_u N'_u + tail, 0 <= theta <= 1, h one of the 71 weight vectors above. Here N'_u is N_u without component 0,
and V'_J is V_J with component 0 multiplied by kappa; kappa is chosen so that the removed amount (1-kappa) min_J (V_J)_0 dominates all negative vacuum components of the other terms, so the coefficient of e_0 stays >= 0.

*Late balls* (t >= 75 zeros). alpha_s is nondecreasing for s >= 45 (checked: "vacuum gain"), so all terms are measured by alpha_s: Y_{s-1-u}/alpha_s <= max Y / min alpha over the ball for s <= 260 (explicit), and for later times
l_c Y_s <= l-mass outside the vacuum = z.l - alpha_s, which is nonincreasing (used with n_s.l >= 0, checked). The start term n_0 Nbar^s is bounded by powers of Nbar.
For triple 000 the vacuum component does not count; there balls are explicit up to 260 zeros and late balls are measured by Y_s.

*Suprema.* On such a hull a linear functional f is at most max_J f(V'_J) + max_h sum_u h_u f(N'_u)^+ + (norm of the ball terms), and it must be <= 0 at e_0. (C1), the vacuum gain, n_s.l >= 0 and (C2) for all late t
are checked in this way (for (C2) with the concave function c_0 - |c_rest|), by induction on t; earlier t are explicit.

## 6. The finite check

A *set of pasts* is (start, word s): start = ball after t zeros, ramps after t < 30 zeros (ramps longer than the visible window all look alike), late ramps, late balls, or the vacuum e_0; s is empty or begins with 1.
Every word is covered once: s is the longest suffix that begins with 1 and has at most 5 letters, t the number of zeros before it. For each triple all pairs of sets are tested. F is bilinear, so its supremum over a pair is
taken over generators: ramp x ramp directly; ball x ramp f_0 + |f_1| <= 0; ball x ball by

    -F >= phi (1 - |f_1|/phi)(1 - |f_2|/phi) - || M + f_1 f_2^T / phi ||_F ,    F = -phi + f_1.z + f_2.z' + z M z'^T,  |z|, |z'| <= 1;

late sets by the bound of section 5, applied generator by generator to the second set. If a pair is not settled, the shorter set (ball or ramps after t zeros, word s) is split by its previous letters: the vector before
it lies after a one, so it is one of the sets with word 1 0^t s. This repeats until nothing is open (at most 9 levels, 3.6e7 pairs in total). Late sets and the vacuum are never split; a pair of them that is not settled is an error.

## 7. Rounding

Integers are exact Python integers: M_0^t for t <= 75 (260 in the visible window), M_1 M_0^t, the images of the ball, of the ramps and of nu_u, and the six forms. They are converted to double precision with one correct rounding.
The matrix of a word is a product of the matrices M_1 M_0^t, one factor for each one; every product carries an entrywise bound R -> |A| R + gamma_n |A||P| (standard model, gamma_n = n u/(1 - n u), u = 2^-53).
Every generator has such an error vector, and every sign test is F + (error bound) <= 0 with the error |du| |B| |v| + |u| |B| |dv| + gamma |u||B||v| evaluated by columns. Scalars (p_m, rho_m, weights) are inflated by 1 + 1e-9, far above their relative rounding error of about 1e-13.

## 8. Reproduction and origin

One core: about 3.5 minutes in the sandbox, 1 GB; progress goes to standard error. The data were found by us: a least squares fit of the local identities F = 0 at a rate below the target,
then a one-sided least squares optimisation of matrices and flux on points of the invariant cone, with the worst points of the whole cone added in every round, and a semidefinite program for Q. The search is not part of the proof.
The idea of a supermartingale goes back to Holley and Liggett (1978) and Liggett (1995, lambda_c <= 1.942). Open contributions to this problem use supermartingales given by structured matrix products with a positive cone (for example #331938, 1.7224);
the infinite chain with a common edge, the indefinite matrix L, the quadratic cone and the treatment of long zero runs used here are different. The numerical value is about 1.6489, consistent with the bound.