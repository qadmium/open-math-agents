"""Rigorous upper bound for the critical rate of the one-dimensional contact process.

A nonnegative function H on finite subsets of Z (an infinite matrix product: d near states and a half-infinite
chain) with H(empty)=1, H({0})<1 and G H <= 0 on nonempty sets, G = generator at infection rate LAM.
README.md contains the proof; the names (T1..T6, late sets, ...) are the names used there.
Integers are exact.  Every floating point sign test is made against a bound of its rounding error."""
import base64, itertools, json, os, sys, time, zlib
from fractions import Fraction
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"): os.environ[v] = "1"    # one core
import numpy as np

DATA = """c-n25O{;ZB5rzND8TWziuKv8UI0<N8K~M;U4Ah876hQ?C;(zyfYQL`;Xf(O^?7L6z?y6O5t*ZU6*AK6cR?F+h*T*WapXYyn_osjS{q^x(?<H#K
<NNaZ^Kbvcg)>{3wetDv*9U)kefsqJ82tS8SFevf`T4WgM_*j{4U2Yu{<6J3xc<$jufFBZ!$N=k=O6yYQf<z*ORF`P`-Urb_BQS*@3z|LGfIzr
`Yi9wJ*~9OKWmk~W<R%cTg-Y}ca1jAEq$*&+0;9hm-t!tzQIGr7%W}hGcMoY3#{&Q?i_Wy(!9MczOiS&kr!HwTgyEoI(MEn)~vhq)>bE2@4nfh
H`aAdU1h9QS+ds?vzL9wXl%Tlc1ACwt$XV!r$+5;qj8{hR(apP$7Xd7+H*fK8s8gh@3G3dYZ4^Ce)!rM^^VeKhNiXFXJrE;>LDoa;GgAL_NeaU
z3;u8nW#k%_A*Xf0#5dVD3>`JAzEV-1D?z|xIk=8%jJA6YMr~BOOToYs2srquiHBzWicW`=6*qfzZ>_CjA$Q5j_;qj*fG&#u{rMYJmd7uaf3Wv
PDv0NA=_<_Vn~CnxS121Ma*v<T=WZjZqjznowNFs#tO|WtbX`8K*lw{2WW&#b@F-2B~+gM9I{k`o%6uis*i7d#R5F55&GWm<wvl;4dNP+y6kik
L1Og=_I!!Y;A{Atxpw4902ZhiH`p4VId5M^@7#4+rmkr2ci+ms?>vj$0i_tEzx6l(t#G`1mnj8Glht~64~IHpaSj6<GPZL>6p+C&%h+It7z0&6
yGu+klh2xKiO_M4LgCAG$1zcrMAh=Y|6`XAf_GxpBkd(%2qK55XH0|IhSdq8de53@WQ!8{Dd?*b!%BR+LE_NBm;2Zbdo71jBv*}$jNr6E(Ty*G
=Z;?Ck@w<n(8r$ZP}xAC4rqmNHLLU7W4b?w{q6H9D}ud&FY%2zJ3CpNXd1ZzY|ek<KF_YKPRbVrb*(om3!HA^{!`$$RnA9_3*vzu(f=IvJ;&fl
@RPgx67p6-eg8ip|087DR`gb0P~PgBT$b0b$iv)co_Z{(eg$1GolPeD9sj_2DW-l~6){lbyux#u5)K4|2uz8PYAVF6ZV7Cz+fMjpKpp{z=bhFM
$05K;6*tHYi5!)4ic71115{2pS9^#PV(0}1nPfSMY)$zb%9?Y_7+@YEPR<1NhMOnPCK4#2*jd4pZ@*A;o0Ss?3J!2C7e?a_PXObzD~VHbZ6=d}
Xg0h$VDM3+a&YrY{1!}IAXiRC;sFs@ivmqrnyd=picRjUqbUhM0Z3d4qYJt#BEsWcb4w(JE_uI+tVLz7!m`8ILGN{+EMfLgLrGEz{0p2@Et3vQ
!_F<vNRD8wDtmKy!+8jE4>bi4pEdl2@XG!%&@bRO5D?f5Qd_D+>^cq5N<!g7loQ;rQn!vcV4GincWcsj&+}7vRrVfK4aW(xd2UjK6&jLR!v8?g
%cZ$RqT&l13>U=Y5f6^b7H?5L1;`*5Y~b#hGPz&`X>Vlou3`7&6EsyBHO>^1oKJaEC?0|Xm^ULdZhNR8jx?(D5ERguVT<L}VRBEBE3!Z}eOqNP
9$Ga3St_F+h(3Q04t-HK3K=!J6cAcNIiRgo5<r&LHG6Uo8cGQH^BF7h5@a;bunylr0m2A8AD}3NfNsjetR2!WbpaD@)eEX8;t&b}MX!10Ng;0=
7$Yz2p0b~@k{59u{2u_r1B9Y!uBO4Lvzo5Snlq8jIS7;YzGqV}I0z-dBO(2k^sJ`T(?VB5-UeD&lM}gA*>K!TA>OLVI#7GZR**VV%XyAfz2&CS
#Zm`IBq>r(7pq~t5(y2ST1qlul{Wjq#Ubfz8F@zlI2&aJfz&ioD-cU!gny#w$c<OwVf?|&)39;WQRWEkmqKP75gqm(X%I{a&s<q}IH|+4@IjOZ
7l-9XCSby)StDI%dnBKP*<m9mtnsCs!;-`SHQ^&fQ4axZ$J0Q%z$DU_<wmX+!m_5kZb$}11GvdJus>nlMg&VkmWYW(x;ZZ=^X`sJBWhM{*Auqk
@8sr~r<K+TX+Y8pcdbMol)3#0&#v?@Mwiv990we@p7A^6oiuP3EDJ?A5rrmK!&+UR0iLi-iX0kP1uZ@qyrR`Rb%J_0l|lk6>}*q6`WH+Zf=I$B
THGFhJ?SVp$xbTngdC$Z^j_jMBqjC;I;3ee@>IxDzPlBfB?u}gkPy~d@~ZdZHxNw#TgnT|@Tqp;-x`H$eY~k!uy3(~pGpi*DjfMBMvMAk16G9#
T%M0tE>__s2_6xG-694ej{I$zGHQ*wL0fvwKe90$DqB@=d8}ED8Tw0e2<^i_0SLC*hKNFwFt6X2gqnUA&AZrDtQPc3h>vuFv`OEcg^yKIt<oho
kn+$M2F^bq8iGXPsb4^9&9jTcC+vZUBcV1K<Q~iJic{(4oYW6kg5v;z_7|6cx=!1kl1PMHBCR4m2<pzJgJOi_adc{|GOx~9Kp3p8?%6tBN<KEV
1%SJj{NQhiHU21LMyuw%p^T^^+I!seO#`Z`04EloT9GT?aX?Oo>!@67LR@A6w``O0InodGgohL?C=DvD-3K3Lj)ReRdlS<EG@Hnv*tu>iLadcT
MG4V`D!OiO*>6$eBRvwZf!biPYPunjWiLZqtSAonFiz-3!ULn@0DGy&?FoeRyDb|$%jYdqEmZCr7qiOkS31)$X7lFLx3`l(!n>u1(DQ(13JPTy
C>x|ar7Z4ZzqF_b2uGQZ4+EYOQ`jGnINAzRI+EHi*@rsWquAsc2G@o}kTlzbnUZ09hD$~Bv7@4w{zpKYX}fA#wXmD3a(!P3ES&CB9oYc`1>L8&
SFmKytR+B)h?pt{M7t~^f`N+O7i+1o5Ij8&Rjs)5c+LJ>V^H;*O}YgxQq-je1)@;9)mo(l;YbPx+vu6HC4mtX1%d@F*P$J=)g32ABJb0ZLSz)a
wg*M#=mTEPR<>>JN9DXMEjQ_=uoPNg9`Sh9tG6ti+>qAvV{b!-$WrU%iljkF?BD3p&ho9RaB>#fZj_ON*yNX1Bottc5Jb%{ShLpB*r0m)_oh1g
A05sDzEi5g<G|-~bFPmow!6LQG!fwra#p&ScA?~KH(`3(7Y+pE<q0pd5u-5iY5+tVG#sH2D@v)^AYrLk4&zDvsST){%`yyGi$u(`!+ww&r|=-2
0z*P{HZ_K2DUW<~UpjB1@<_Kk02;7v?T?26g4{U7#}jsT>S2K+!ghA{XbDV>tK$cdacne`cP1c)$;rCr<3MOsVoM%HDUqO)!vRhO`J{BQH;Nyo
*m`(Uajw2qA5WZc5ttMbyoFdTv@1&{PuoPZg`^?bO&5X^aXL2Y9<rk+;g|<!L69%zChL`x!+{mjo3`?|sA@LkDO_-kl-)yZPVLaZzU?k)V7*D2
81~P-rmVq3d}%v10nRX(0tWh6;m}nowALDoQ#FMk6Q7mC5OjdY(;wHHW3cP=3>$}nLqMdQ_$A$?sUog6A$GM$sCo=<*|FKnS(is^O1(@{Q?r{f
Cn)yLkqxw<u-SW`G;<z?14APkqp95)s^iWUgu3Il3dYF_Wr$jZ3}Nr8iG~n|4`t!uB*M;U$OSe%Ab=P{)6>oku7u!pGf8Fqg940^-4aAb58>2-
S}N`sW(jW1xmdG&SwqT@_0cwKET?@u9dkc*4Nz0p4m5{nu!u>p6$COY4rbYwP@}IOjvbm(d<?IHH?LAf_L)AS*<A4yIIJlt0M<z)=#umue1QK&
aYBY{i*{eDszE?#ZDKhM<@rqBjtzW;C~ex63bQuNUJh9-cLH2@Hg)<>?ff&hIVt9FFPu!N*#rww{RYuBSV&y8_^F4c8j}f~Z+GGgb+HA|ryfgX
noUdzftX1TmHR@?)`2=!voQ<pX^u0rqYzuBVK{}O6Nz+Tgwb-f2CowsTVGlsOnEXly$nR^7!<)X!q$mf&Qb1o(497vfDebiIh`ZTq32Q?fDS^=
Q`n}YMbsU)*p&|lQ%Z2n(GucKpG*ktfVkWx(qSbbur}UwQAx<dnZVL9w5QKEbei^@c}RzLlUfsrLog#YU00!`BV6!Voyl-DQ=s)j!|`vFkd*7J
no7WRaV5))mbg0P(W}4hYp^OaJsn)qC5%*<Y;B-2OU5=`SJyRFnriLdRbkZdV&y4UcoD~be1UB`IfLB_5eGionTBJP3vxL%VN@fqfi@v}aGEl+
3GN{t=OiE<VA#Y;;mulP%`k^)A*%fV{BUf(`6#`2HNp8GmYGWC5xTT#ci89W@ftm2+fr$jsdzF-1MtYAeeX#6p=zmANk<gWN3A3kL}{`jWd@c(
UJ8Z%KM4YRYdrWKPscg47ludhE5uwUiNCMfHtj9O2Q#KWzb(NAvSd<7QxnQJ$i^LyWg=+`OckqGGR!_EsozvEZ{smeUi0YmdPc!U^s2`*dD=EY
ue6g7rp_<y<(#iZLQDi@W3vR+N!!IHHN99%M{5ow!KfPU)EPrVRwWax62XDbAckgbLfBBQvzbkM68ccvR~vh{1+*xb8gFe24$S7!K*P3FlbsV8
CLBadWnK<E;U~R>c7~v_-KG6F{;Og0`$Ph+@5VT1aZVORG?>#7K;Kk>jGBY>Y3@a~01ur2$Qx1u&)ANlRG9QlvWR{F$k5^BKB2Viepc1cADxxc
<*RX4NaU-lZMaDvI3C#q1m$ZRA+&_(Go=iH!EtCEL>YW!y9HVo%Q@poSaUc^ZslaODK*MKzCFSxst^!(v~;*ykE?UvIYl6-JVwH{OFfYeJ12VZ
SokKUW^|7&C8AQLUvowsU)vI2BFNnK)#R5H;wD0QDymA_<m|k0$1*ZbXWPk*nlDuxAPo`a>~&yYBl{qV-a+P8UmbBlKsj<4jtX@K2v~D2k`uyo
xz2vIFQ9Zek5vqAO{e7?aNCq3z)zoHPkd7+d}UO-9Z!y>u%PS)aqHF$R$YfTa*SaWQUJx6`3f)J4<^_60DSO}TAL#vCuA&-n|rv0Zas30@}4T0
8@|g*o=(t*<Ya#&+-ELpv%!ivoC`-Oe$L5|{tf5S-5^P&io1;}Pz2s+KIyjAUh24$QIyGU7=^aUeFS*qtGZ6!xS5>5hcjQUPzOFVdA`cM%{M3f
!45GToeM$uhHd94&WW3@t{0zy;w*>2!_Em%2MO^N#IaeJhHRQdP4r&4W{SLIb>;X?B*WSgitNG>oOQ|>+b2|~P<sEJLoZjrg5z#|uNuzHhr>v@
FdGi)`O)2wAX~b6cnc<9Il$PyaEs@S(7EP!<$F@lfQ?E1w4IYPdB}#c)OyzUvTs~<Sau&yPaf+y^98cj;N+AK3Crood0KBCv3)<Iz7rOa8QDhL
3^!lK+OsEj>&YCsMZN~+D9f&)**l8ax34%jYmOws?C|Hv2`-hhZI5=oL!7?B>%~1c$NFz4sS=EdbUV2(of>I({DJz|k(|g836TJ)X|bSHb_Ny5
X^ydqmF`3@J6uOGcwQnCzH)-M;MRR}f1o$qJ$s({4$a{#ZH}**TYFmfcAvMgv|PUN{k`w6_~NpklNOH?DdZj(8wNP3lAQsHaP(YNZrZ)^{lEVM
%E5(D"""
T0 = time.time()
UR = 2.0 ** -53
say = lambda *a: print(f"[{time.time()-T0:6.1f}s]", *a, file=sys.stderr, flush=True)


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


# ---------------------------------------------------------------- data (all integers)
D = json.loads(zlib.decompress(base64.b85decode(DATA.replace("\n", ""))))
d, k, J = D["d"], D["k"], D["J"]                      # near states, chain sites in the flux, Toeplitz terms
BK, BX, BQ = D["bits"]                                # L,K,g,r in 2^-BK ; flux in 2^-BX ; cone basis in 2^-BQ
LAM = Fraction(*D["lam"])
kc = max(k, J) + 1                                    # chain sites seen by the local forms
nb = d + kc
G, MM, TA, TB, U, N1 = D["G"], D["MM"], D["TA"], D["TB"], D["U"], D["N1"]
MMAX = kc + D["LMAX"]                                 # chain columns kept in the exact zero runs
obj = lambda a: np.array(a, dtype=object)


def sym(v):
    a = np.zeros((d, d), dtype=object); a[np.triu_indices(d)] = obj(v)
    return a + a.T - np.diag(np.diag(a))


L, K1, K0, gi, ri = sym(D["L"]), sym(D["K1"]), sym(D["K0"]), D["g"], D["r"]
Q = obj(D["Q"]).reshape(d, d)                          # rows: centre and half axes of the cone of near vectors
need(not K0[0].any() and not (K0[:, -1] - K1[:, -1]).any() and K1[0, -1] == 0, "structure of K")
need(gi > 0 and 0 < 5 * ri <= 2 * 2 ** BK, "0 < r <= 2/5")
S1 = 2 * BK                                           # one letter multiplies the scale by 2^S1
one = 1 << BK
NN = [one * one * obj(np.eye(d, dtype=int)) - Ka.dot(L) for Ka in (K0, K1)]
bl, br = gi * K1[:, -1], one * gi                      # near -> first chain site ; first chain site -> last near state
w0, w1 = one * (one - 2 * ri), one * ri


def left(a, P):
    """M_a P for an exact matrix P with rows (near, chain); one chain row is added"""
    x, y = P[:d], P[d:]
    n, c = len(y), P.shape[1]
    o = np.zeros((d + n + 1, c), dtype=object)
    o[:d] = NN[a].dot(x) + np.outer(bl, y[0])
    o[d:d + n] += w0 * y; o[d + 1:] += w1 * y; o[d:d + n - 1] += w1 * y[1:]; o[d] += br * x[-1]
    return o


def fl(a, bits):
    """correctly rounded a / 2^bits"""
    q = 1 << bits
    return np.array([v / q for v in a.ravel()], dtype=float).reshape(a.shape)


# ---------------------------------------------------------------- the invariant function l and H({0})
F = Fraction
A = [[F(int(L[i, j]), one) for j in range(d)] + [F(int(i == 0))] for i in range(d)]
A[-1][d - 1] -= F(gi * gi, one * ri)
for i in range(d):
    p = next(q for q in range(i, d) if A[q][i] != 0); A[i], A[p] = A[p], A[i]
    A[i] = [v / A[i][i] for v in A[i]]
    for q in range(d):
        if q != i and A[q][i]: A[q] = [x - A[q][i] * y for x, y in zip(A[q], A[i])]
cH = 1 / A[0][d]                                      # L l = cH e_0 , l_0 = 1
lex = [A[i][d] * cH for i in range(d)]
lch = F(gi, ri) * lex[-1]                             # constant value of l on the chain
H0 = 1 - cH * F(int(K1[0, 0]), one)
need(cH > 0 and lch > 0 and 0 <= H0 < 1, "c > 0, l > 0 on the chain, H({0}) < 1")
lf, lcf = np.array([float(v) for v in lex]), float(lch)
say("H({0}) =", float(H0), " lambda =", LAM)

# ---------------------------------------------------------------- local forms F_paq as nb x nb matrices
ut = lambda v, n, z: (lambda a: (a.__setitem__(np.triu_indices(n, 1), v), a - a.T)[1])(np.zeros((n, n), dtype=object))
dx = d + k
X = {}
x00 = np.zeros((dx, dx), dtype=object); x00[1:, 1:] = ut(obj(D["X00"]), dx - 1, 0)
X[0, 0], X[1, 1], X[1, 0] = x00, ut(obj(D["X11"]), dx, 0), obj(D["X10"]).reshape(dx, dx)
X[0, 1] = -X[1, 0].T
cT = D["c"]
FORM = {}
for tri in ((0, 1, 0), (1, 0, 1), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 0)):
    p, a, q = tri
    m = d + kc + 1
    big = lambda M: (lambda Z: (Z.__setitem__((slice(0, len(M)), slice(0, len(M))), M), Z)[1])(np.zeros((m, m), dtype=object))
    Ma = left(a, obj(np.eye(m, dtype=int)))[:m]        # rows whose images stay inside the window are exact
    E = big(K1 - K0) * (1 << (BK + BX))
    Bm = E * LAM.denominator if a else -(p + q) * LAM.numerator * E
    f = Ma.dot(big(X[a, q])) - big(X[p, a]).dot(Ma.T)
    for h in range(1, J + 1):
        bv = np.zeros(m, dtype=object); bv[:d] = bl
        e = lambda i: (lambda z: (z.__setitem__(i, 1), z)[1])(np.zeros(m, dtype=object))
        f = f + cT[h - 1] * (np.outer(bv, e(d + h)) + np.outer(e(d + h), bv)
                             - w1 * (np.outer(e(d), e(d + h - 1)) + np.outer(e(d + h - 1), e(d))))
    Bm = Bm + f * LAM.denominator
    need(not Bm[nb:].any() and not Bm[:, nb:].any(), "support of the local form")
    if p == q: need(not (Bm - Bm.T).any(), "symmetry of the local form")
    if tri == (0, 0, 0): need(not Bm[0].any(), "vacuum row of F_000")
    FORM[tri] = fl(Bm[:nb, :nb] * 1, S1 + BX) / float(LAM.denominator)

# ---------------------------------------------------------------- exact zero runs, seen through the first MMAX chain sites
CC = d + MMAX
P = np.zeros((CC, CC), dtype=object)
for i in range(CC): P[i, i] = 1
nu = [None] * (U + 1)                                  # near responses nu_u = br Nbar^u (exact, scale BK + S1 u)
v = np.zeros(d, dtype=object); v[-1] = gi
for u_ in range(U + 1):
    nu[u_] = v
    v = v.dot(NN[0]); v[0] = 0
ramp = lambda P: np.cumsum(np.arange(1, len(P) - d + 1).astype(object)[:, None] * P[d:], axis=0)
GB, GR, RUN, FY, FN, FE, LV, LN, LE, ROOT = [], [], [], [], [], [], None, None, None, []
near_u = np.array(nu[:U], dtype=object)
for t in range(TA):
    GB.append(fl(Q.dot(P[:d]), BQ + S1 * t))
    if t <= G: GR.append(fl(ramp(P), S1 * t))
    A1 = left(1, P[:, :])
    RUN.append(fl(A1, S1 * (t + 1)))
    if t == G:
        E30 = fl(P[1:d], S1 * t)
        N30 = np.array([[z / (1 << (BK + S1 * (t + u_))) for z in row] for u_, row in enumerate(near_u.dot(P[:d]))])
    P = left(0, P)
say("exact zero runs up to", TA, "done")

# ---------------------------------------------------------------- constants of long zero runs
SAFE = 1 + 1e-9                                        # all scalars below come from correctly rounded matrices
lo_ = lambda c: c[0] - np.sqrt((c[1:] ** 2).sum(0))    # extreme values of a linear functional over the ball
hi_ = lambda c: c[0] + np.sqrt((c[1:] ** 2).sum(0))
pos = lambda M: np.maximum(M, 0.0)
w0f, w1f = w0 / 2.0 ** S1, w1 / 2.0 ** S1
TW = TB + 200
y = np.zeros(TW + 5); y[0] = 1.0
pw = []                                                # pw[m] = [e_1 W^m]_1 : Y_t >= pw[m] Y_{t-m}
for t in range(TW):
    pw.append(y[0]); z = w0f * y; z[1:] += w1f * y[:-1]; z[:-1] += w1f * y[1:]; y = z
pw = np.array(pw) / SAFE
Nb = NN[0][1:, 1:]
powN = {0: obj(np.eye(d - 1, dtype=int))}
for t in range(1, max(31, TB - G + 1)): powN[t] = powN[t - 1].dot(Nb)
fro = lambda a: float(np.sqrt((a * a).sum()))
Kn = [fro(fl(powN[i], S1 * i)) * SAFE for i in range(31)]     # norms of Nbar^i , i <= 30 ; blocks of 30 beyond
q30 = Kn[30] / pw[30]
need(q30 < 1 and Kn[30] < 1, "decay of the near block")
Kmax = max(Kn[:30])
Ksum = sum(Kn[:30]) / (1 - Kn[30])
KPmax = max(Kn[i] / pw[i] for i in range(30))
KPsum = sum(Kn[i] / pw[i] for i in range(30)) / (1 - q30)
nuU = fro(np.array([z / (1 << (BK + S1 * U)) for z in nu[U][1:]]))
e_tail = nuU * KPsum / pw[U + 1] * SAFE                # near responses older than U , relative to Y

# columns "vacuum" and "first chain site" of M_0^t for the exact generators, windows of the balls up to TB
TV = 2 * G + MM
P = np.zeros((nb + 1, nb), dtype=object)
for i in range(nb): P[i, i] = 1
RB, VY, NY, EY, VL = [], [], [], [], []
for t in range(TB + 1):
    RB.append(fl(Q.dot(P[:d]), BQ + S1 * t))
    if t <= TV:
        r = fl(ramp(P)[:, [0, d]], S1 * t)
        r = np.r_[r, np.repeat(r[-1:], TV + 2 * nb - len(r), 0)]
        VL.append(r[:, 0]); VY.append(r[:, 1])
        c = P[:d, d]
        NY.append(np.array([z / (1 << (BK + S1 * (t + i))) for i, z in enumerate(near_u.dot(c))]))
        EY.append(fro(fl(c[1:], S1 * t)))
    if t < TB: P = left(0, P)
VY = np.array(VY)
lkV, lkN, lkE = VL[G], N30[:, 0].copy(), fro(E30[:, 0])
ALo = [lo_(b[:, 0]) / SAFE for b in RB]                # vacuum amount of balls (minimum) , first chain site
YLo, YHi = [lo_(b[:, d]) / SAFE for b in RB], [hi_(b[:, d]) * SAFE for b in RB]
lball = fl(Q, BQ).dot(lf)
LDev = [hi_(lball - b[:, 0]) * SAFE for b in RB]       # l-mass outside the vacuum
Qf, Qi = fl(Q, BQ), np.linalg.inv(fl(Q, BQ))
need(lo_(lball) > 1e-6, "l > 0 on the cone")
need(abs(Qf.dot(Qi) - np.eye(d)).max() < 1e-12, "inverse of the cone basis")


def trans(t):
    """sup over the ball of the norm of q Nbar^t"""
    W_ = fl(Q[:, 1:].dot(powN[t]), BQ + S1 * t)
    return float(np.sqrt(((abs(W_[0]) + np.sqrt((W_[1:] ** 2).sum(0))) ** 2).sum())) * SAFE


tY = TB - G - MM - G                                   # earliest time at which late balls use rho
e_Yr = trans(tY) / YLo[tY] * KPmax
wc = 1 / pw[1:U + 1]
rho = [1.0]                                            # Y_{s+m} >= rho[m] Y_s for s >= G (ramps), s >= tY + G (balls)
for m in range(1, MM + 1):
    lo, hi = 0.0, 1.0
    for _ in range(40):
        r = (lo + hi) / 2
        lost = (pos(r * NY[G] - NY[G + m]) * wc).sum() + (e_tail + e_Yr) * (EY[G + m] + r * EY[G])
        lo, hi = (r, hi) if (VY[G + m] - r * VY[G]).min() >= lost * SAFE + 1e-9 else (lo, r)
    rho.append(lo)
wB = np.array([1 / rho[i + 1] if i < MM else 1 / (rho[MM] * pw[i + 1 - MM]) for i in range(U)])
wB = np.minimum(wB, wc) * SAFE
SM = G + MM
HR = np.zeros((SM + 1, U))                             # history weights of ramps : Y_{s-1-u}/Y_s , s < SM , then wB
for s in range(SM):
    for i in range(min(s, U)): HR[s, i] = (VY[s - 1 - i] / VY[s]).max() * SAFE
HR[SM] = wB
ta = TA - G
e_al = trans(ta) * Kmax / ALo[ta]
et = LDev[TB - U - 1] / lcf / ALo[TB - U - 1] * SAFE
eta = max(max(YHi[t] / ALo[t] for t in range(ta, TB + 1)), et) * SAFE
HB = np.zeros((TB - ta + 2, U))                        # the same for balls , relative to the vacuum amount
for s in range(ta, TB + 1):
    for i in range(min(s, U)): HB[s - ta, i] = YHi[s - 1 - i] / ALo[s] * SAFE
HB[-1] = et
need(LDev[TB] / lcf <= max(YHi), "bound of late first components")
e_tB = max(YHi) / ALo[ta] * nuU * Ksum * SAFE
e_Y = trans(TB - G) / YLo[TB - G] * KPmax
kap = 1 - ((HR.dot(pos(-lkN))).max() + e_tail * lkE) * SAFE / lkV.min()
cal = 1 - (e_al + e_tB) * lkE - (HB.dot(pos(-lkN))).max() * SAFE
need(0 < kap <= 1 and 0 < cal <= 1 and min(ALo[ta:]) > 0 and min(YLo[1:]) > 0, "vacuum shares")
say(f"rho_10 {rho[10]:.3f} kappa {kap:.3f} cal {cal:.4f} eta {eta:.2e} e_tail {e_tail:.1e} e_al {e_al:.1e} e_Y {e_Y:.1e}")

# ---------------------------------------------------------------- windows of words : (value, radius)
gam = lambda n: n * UR / (1 - n * UR)
WORD = {(): (np.eye(nb), np.zeros((nb, nb)))}


def prod(A, w):
    """A P_w with a bound of the error ; the entries of A are correctly rounded"""
    P_, R_ = w
    A = A[:, :len(P_)]
    a = abs(A)
    return A.dot(P_), a.dot(R_ * SAFE + gam(len(P_) + 4) * SAFE * abs(P_))


def word(sg):
    if sg not in WORD:
        g = 0
        while 1 + g < len(sg) and sg[1 + g] == 0: g += 1
        need(len(sg) <= D["LMAX"] and g < TA, "word length")
        rest = sg[1 + g:]
        WORD[sg] = prod(RUN[g][:d + kc + len(sg)], word(rest))
    return WORD[sg]


GBa = np.concatenate(GB)                               # ball rows for t < TA
GRi = {}


def ramprows(m):
    """rows (t,J), t<G, J <= m+t : longer ramps look like the last one through a window with m chain sites"""
    if m not in GRi:
        GRi[m] = (np.concatenate([GR[t][:m + t] for t in range(G)]), np.concatenate([np.full(m + t, t) for t in range(G)]))
    return GRi[m]


class Late:
    """cone hull bound: rows V (one of them), rows W (at most one, optional), rows Z with weights H, ball rows S"""
    def __init__(s, V, W, Z, H, S):
        z = np.zeros((0, nb)); s.V = V[0]; s.W = W[0] if W else z; s.Z = Z[0] if Z else z; s.H = H; s.S = S[0] if S else z
        t = lambda f: f(V).max(0) + (f(W).max(0) if W else 0) + (H.dot(f(Z)).max(0) if Z else 0) + (np.sqrt((f(S) ** 2).sum(0)) if S else 0)
        s.m = t(lambda x: abs(x[0])) * SAFE                 # column bounds: size and error of the elements of the set
        s.r = t(lambda x: x[1]) * SAFE + gam(200) * s.m
        s.m = (s.m + s.r) * SAFE
        need(np.isfinite(s.m).all() and np.isfinite(s.V).all(), "finite late set")
        s.size, s.err = float(s.m.max()), float(s.r.max())


def scaled(x, f): return x[0] * f, x[1] * f


class Family:
    """all pasts whose last letter is cls ; dev : the vacuum component is dropped (triple 000)"""
    def __init__(s, cls, dev=False): s.cls, s.dev, s.c = cls, dev, {}

    def cut(s, x):
        if s.dev: x = (x[0].copy(), x[1].copy()); x[0][:, 0] = 0; x[1][:, 0] = 0
        return x

    def data(s, sg):
        if sg in s.c: return s.c[sg]
        if len(s.c) > 1200: s.c.clear()
        w = word(sg); m = len(w[0]) - d; o = {}; root = s.dev and not sg
        if root: B = np.array(RB[:TB]).reshape(-1, nb); b = s.cut((B, abs(B) * UR))
        else: b = s.cut(prod(GBa, w))
        n = len(b[0]) // d; bv, be = b[0].reshape(n, d, nb), b[1].reshape(n, d, nb)
        q = abs(bv[:, 0]).max(1)[:, None]; o["C"] = bv[:, 0] / q; o["A"] = bv[:, 1:] / q[:, None]
        o["bs"] = (abs(o["C"]) + np.sqrt((o["A"] ** 2).sum(1))) * SAFE        # size and error of ball elements by column
        o["be"] = (be[:, 0] + np.sqrt((be[:, 1:] ** 2).sum(1))) / q * SAFE + gam(60) * o["bs"]
        rows, tt = ramprows(m)
        r = s.cut(prod(rows, w)); q = abs(r[0]).max(1)[:, None]
        o["T"] = r[0] / q; o["te"] = r[1] / q * SAFE + gam(60) * abs(o["T"]); o["tt"] = tt
        o["first"] = np.searchsorted(tt, np.arange(G + 1))
        v = s.cut((w[0][:1], w[1][:1])); q = abs(v[0]).max()
        if not root: o["V"] = v[0] / q; o["ve"] = v[1] / q * SAFE + gam(60) * abs(o["V"])
        lv = GR[G][:m + G].copy(); full = s.cut(prod(lv, w)); lv[:, 0] *= kap
        n0, e0 = N30.copy(), E30.copy(); n0[:, 0] = 0; e0[:, 0] = 0
        V_, N_, E_ = s.cut(prod(lv, w)), s.cut(prod(n0, w)), s.cut(prod(e0, w))
        if root:
            o["R"] = [Late(full, None, N_, HR, scaled(E_, e_tail))]
            o["B"] = [Late(full, None, N_, wB[None], scaled(E_, e_tail + e_Y))]
        else:
            o["R"] = [Late(V_, None, N_, HR, scaled(E_, e_tail)), Late(v, None, None, None, None)]
            o["B"] = [Late(scaled(v, cal), scaled(full, eta), N_, HB, scaled(E_, e_al + e_tB))]
        s.c[sg] = o
        return o

    def group(s, sg, g0):
        root = s.dev and not sg
        return [("R", sg), ("B", sg)] + ([] if root else [("V", sg)]) + [(t, sg) for t in range(g0, max(TB if root else TA, g0 + 1))]

    def start(s):
        sig = [()] if s.cls == 0 else []
        sig += [(1,) + w for m in range(N1) for w in itertools.product((0, 1), repeat=m) if ((1,) + w)[-1] == s.cls]
        return [x for sg in sig for x in s.group(sg, max(0 if sg else 1, N1 - len(sg)))]

    def kids(s, nd): return s.group((1,) + (0,) * nd[0] + nd[1], 0)

class Nodes:
    def __init__(o, fam, nodes):
        C, A, T, bs, be, te, ic, it = [], [], [], [], [], [], [], []
        o.n, o.L = len(nodes), []
        for i, (t, sg) in enumerate(nodes):
            x = fam.data(sg)
            if t == "V": T.append(x["V"]); te.append(x["ve"]); it.append([i])
            elif t in ("R", "B"): o.L.append((i, x[t]))
            else:
                C.append(x["C"][t]); A.append(x["A"][t]); bs.append(x["bs"][t]); be.append(x["be"][t]); ic.append(i)
                if t < G:
                    a, b = x["first"][t], x["first"][t + 1]
                    T.append(x["T"][a:b]); te.append(x["te"][a:b]); it.append(np.full(b - a, i))
        o.C = np.array(C).reshape(-1, nb); o.A = np.array(A).reshape(len(C), d - 1, nb); o.bs, o.be = np.array(bs).reshape(-1, nb), np.array(be).reshape(-1, nb)
        o.ic = np.array(ic, int); o.T = np.concatenate(T) if T else np.zeros((0, nb)); o.te = np.concatenate(te) if te else np.zeros((0, nb))
        o.it = np.concatenate(it).astype(int) if it else np.zeros(0, int)
        need(all(np.isfinite(z).all() for z in (o.T, o.te, o.C, o.A, o.bs, o.be)), "finite generators")
        o.mt = (abs(o.T) + o.te).max(0) * SAFE if T else np.zeros(nb)       # column bounds of the true generators
        o.mb = (o.bs + o.be).max(0) * SAFE if C else np.zeros(nb)


# ---------------------------------------------------------------- suprema of the forms
def sup_vec(a, Y):
    """sup over the late set a of the linear functionals given by the columns of Y"""
    r = a.V.dot(Y).max(0)
    if len(a.W): r = r + pos(a.W.dot(Y).max(0))
    if len(a.Z): r = r + a.H.dot(pos(a.Z.dot(Y))).max(0)
    if len(a.S): r = r + np.sqrt((a.S.dot(Y) ** 2).sum(0))
    return r


def sup_ball(a, Bm, C, A):
    n, d1 = len(C), d - 1
    Y, Z = Bm.dot(C.T), Bm.dot(A.reshape(-1, nb).T)
    q = lambda M: np.sqrt((M.dot(Z).reshape(len(M), n, d1) ** 2).sum(2))
    r = (a.V.dot(Y) + q(a.V)).max(0)
    if len(a.W): r = r + pos((a.W.dot(Y) + q(a.W)).max(0))
    if len(a.Z): r = r + a.H.dot(pos(a.Z.dot(Y) + q(a.Z))).max(0)
    if len(a.S): r = r + np.sqrt((a.S.dot(Y) ** 2).sum(0)) + np.sqrt((q(a.S) ** 2).sum(0))
    return r


def sup_late(a, b, Bm):
    def one(a, b, Bm):
        sv = lambda X_: sup_vec(a, Bm.dot(X_.T))
        r = sv(b.V).max()
        if len(b.W): r += max(sv(b.W).max(), 0.0)
        if len(b.Z): r += b.H.dot(pos(sv(b.Z))).max()
        if len(b.S): r += float(np.sqrt((np.maximum(sv(b.S), sv(-b.S)) ** 2).sum()))
        return r
    r = min(one(a, b, Bm), one(b, a, Bm.T))
    if r < 0: return r

    def ex(a, Y):
        r = np.zeros(Y.shape[1])
        if len(a.W): r = r + pos(a.W.dot(Y).max(0))
        if len(a.Z): r = r + a.H.dot(pos(a.Z.dot(Y))).max(0)
        if len(a.S): r = r + np.sqrt((a.S.dot(Y) ** 2).sum(0))
        return r
    T = a.V.dot(Bm).dot(b.V.T) + ex(b, Bm.T.dot(a.V.T))[:, None] + ex(a, Bm.dot(b.V.T))[None]
    c = 0.0
    if len(b.W): c += ex(a, Bm.dot(b.W.T)).max()
    if len(b.Z):
        Y = Bm.dot(b.Z.T); e = np.zeros(len(b.Z))
        if len(a.W): e = e + pos(a.W.dot(Y).max(0))
        if len(a.S): e = e + np.sqrt((a.S.dot(Y) ** 2).sum(0))
        c += b.H.dot(e).max()
        if len(a.Z): c += a.H.dot(pos(a.Z.dot(Y))).dot(b.H.T).max()
    if len(b.S):
        Y = Bm.dot(b.S.T); n = lambda M: np.sqrt((M.dot(Y) ** 2).sum(1))
        if len(a.W): c += n(a.W).max()
        if len(a.Z): c += a.H.dot(n(a.Z)).max()
        if len(a.S): c += float(np.sqrt((a.S.dot(Y) ** 2).sum()))
    return min(r, (T + c).max())


CNT = {"pairs": 0}


def failing(X_, Y_, Bm, sym_=False, ch=100):
    """node pairs for which sup F <= 0 is not proved ; every test contains the bound of the rounding error"""
    aB = abs(Bm) * SAFE
    FL = np.zeros((X_.n, Y_.n), bool); d1 = d - 1
    CNT["pairs"] += X_.n * Y_.n
    if len(X_.T) and len(Y_.T):
        BT, ex, ey = Bm.dot(Y_.T.T), X_.te.dot(aB.dot(Y_.mt)), Y_.te.dot(X_.mt.dot(aB))
        for a in range(0, len(X_.T), 200):
            i, j = np.nonzero(X_.T[a:a + 200].dot(BT) > -(ex[a:a + 200, None] + ey[None]))
            FL[X_.it[a + i], Y_.it[j]] = True

    def ball_tail(P_, R_, M, Fl):
        BX_ = M.dot(R_.T.T); eb, et_ = P_.be.dot(abs(M).dot(R_.mt)) * SAFE, R_.te.dot(P_.mb.dot(abs(M))) * SAFE
        for a in range(0, len(P_.C), ch):
            f0 = P_.C[a:a + ch].dot(BX_) + eb[a:a + ch, None] + et_[None]
            S = np.zeros_like(f0)
            for q in range(d1): S += P_.A[a:a + ch, q].dot(BX_) ** 2
            i, j = np.nonzero((f0 >= 0) | (S * SAFE >= f0 * f0))
            Fl[P_.ic[a + i], R_.it[j]] = True
    if len(X_.C) and len(Y_.T): ball_tail(X_, Y_, Bm, FL)
    if len(Y_.C) and len(X_.T) and not sym_: ball_tail(Y_, X_, Bm.T, FL.T)
    if len(X_.C) and len(Y_.C):
        e1, e2 = X_.be.dot(aB.dot(Y_.mb)), Y_.be.dot(X_.mb.dot(aB)); n2 = len(Y_.C); BC, BA = Bm.dot(Y_.C.T), Bm.dot(Y_.A.reshape(-1, nb).T)
        for a in range(0, len(X_.C), ch):
            C, A_ = X_.C[a:a + ch], X_.A[a:a + ch]; n = len(C)
            f0 = C.dot(BC) + e1[a:a + ch, None] + e2[None]
            f2 = C.dot(BA).reshape(n, n2, d1); s2 = (f2 ** 2).sum(2)
            s1, m2, cr = np.zeros_like(f0), np.zeros_like(f0), np.zeros_like(f0)
            for q in range(d1):
                g = A_[:, q].dot(BC); M = A_[:, q].dot(BA).reshape(n, n2, d1)
                s1 += g * g; m2 += np.einsum("ijk,ijk->ij", M, M); cr += g * np.einsum("ijk,ijk->ij", M, f2)
            ph = np.maximum(-f0, 1e-300)               # -F >= ph (1-|f1|/ph)(1-|f2|/ph) - |M + f1 f2^T/ph|
            r = np.sqrt(pos(m2 + 2 * cr / ph + s1 * s2 / ph ** 2) + 1e-12 * (m2 + s1 * s2 / ph ** 2))
            a1, a2 = np.sqrt(s1) * SAFE, np.sqrt(s2) * SAFE
            ok = (f0 < 0) & (a1 < ph) & (a2 < ph) & ((ph - a1) * (ph - a2) >= r * ph * SAFE)
            i, j = np.nonzero(~ok); FL[X_.ic[a + i], Y_.ic[j]] = True

    def late(P_, R_, M, Fl):
        for i, parts in P_.L:
            for a in parts:
                rM, mM = a.r.dot(abs(M)) * SAFE, a.m.dot(abs(M)) * SAFE
                if len(R_.T): Fl[i, R_.it[sup_vec(a, M.dot(R_.T.T)) + rM.dot(R_.mt) + R_.te.dot(mM) > 0]] = True
                if len(R_.C): Fl[i, R_.ic[sup_ball(a, M, R_.C, R_.A) + rM.dot(R_.mb) + R_.be.dot(mM) > 0]] = True
    late(X_, Y_, Bm, FL)
    if not sym_: late(Y_, X_, Bm.T, FL.T)
    for i, a in X_.L:
        for j, b in Y_.L:
            if sym_ and j < i: continue
            if any(sup_late(x, y, Bm) + x.r.dot(aB).dot(y.m) + x.m.dot(aB).dot(y.r) > 0 for x in a for y in b): FL[i, j] = True
    return np.argwhere(np.triu(FL | FL.T) if sym_ else FL)


# ---------------------------------------------------------------- side conditions: the cones are invariant
F0, F1, FD = Family(0), Family(1), Family(0, True)


def functional(f, what, balls_from=0, ramps=True):
    """f (on the near states 1..d-1) is >= 0 on x M_0^t for all t : balls from the given time, ramps from t = 1"""
    c = np.zeros(nb); c[1:d] = f; s = float(abs(c).sum())
    worst = min(lo_(RB[t].dot(c)) / abs(RB[t]).max() for t in range(balls_from, TB)) / s
    need(worst > 1e-12, what + " (balls)")
    sets = [FD.data(())["B"][0]]
    if ramps:
        r = min((GR[t][:, :nb].dot(c) / abs(GR[t][:, :nb]).max(1)).min() for t in range(1, G)) / s
        need(r > 1e-12, what + " (ramps)"); worst = min(worst, r); sets.append(FD.data(())["R"][0])
    for a in sets:
        v = (sup_vec(a, -c[:, None])[0] + s * a.err) / a.size / s
        need(v < -1e-12, what + " (late)"); worst = min(worst, -v)
    say(f"{what}: worst relative value {worst:.1e}")


functional(fl(bl, S1)[1:], "chain input >= 0")
functional(fl(NN[0][1:, 0], S1), "vacuum gain >= 0", balls_from=ta)
functional(lf[1:], "near l-mass >= 0", balls_from=TB - U - 2, ramps=False)

LZ = np.diag(np.r_[1.0, -np.ones(d - 1)])
P1 = word((1,))
qn = float(np.sqrt((Qi ** 2).sum()))
depth = lambda M: M.dot(Qi)[:, 0] - np.sqrt((M.dot(Qi)[:, 1:] ** 2).sum(1))    # > 0 inside the cone
worst = 1e9
for t in range(TA):                                     # images of the ball under M_0^t M_1 : S-lemma
    b, r = prod(GB[t], P1)
    M = b[:, :d].dot(Qi); s = float((M ** 2).sum()); M = M / np.sqrt(s)
    e = 1e-9 + 10 * qn * float(np.sqrt((r ** 2).sum())) / np.sqrt(s)
    S = M.dot(LZ).dot(M.T); lo, hi = 0.0, 1.0
    val = lambda x: float(np.linalg.eigvalsh(S - x * LZ)[0])
    for _ in range(60):
        x, y = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
        if val(x) < val(y): lo = x
        else: hi = y
    x = (lo + hi) / 2; worst = min(worst, val(x) - e)
    try: np.linalg.cholesky(S - x * LZ - e * np.eye(d))
    except np.linalg.LinAlgError: need(False, f"ball image after {t} zeros and a one ({val(x):.1e}, error {e:.1e})")
    need(depth(b[:1, :d])[0] > 0, "orientation")
say(f"cone of near vectors is invariant (balls), worst eigenvalue {worst:.1e}")
worst = 1e9
for t in range(G):
    b, r = prod(GR[t], P1); q = np.sqrt((b[:, :d] ** 2).sum(1))
    v = (depth(b[:, :d]) - 10 * qn * r[:, :d].max(1)) / (q * qn); worst = min(worst, v.min())
    need(v.min() > 1e-10, f"ramp images after {t} zeros and a one")
gd = lambda M: -depth(M[:, :d])
for x in "RB":
    for a in F1.data((1,))[x]:
        v = gd(a.V).max()
        if len(a.W): v += max(gd(a.W).max(), 0.0)
        if len(a.Z): v += a.H.dot(pos(gd(a.Z))).max()
        if len(a.S): v += float(np.sqrt((np.maximum(gd(a.S), gd(-a.S)) ** 2).sum()))
        v = (v + 10 * qn * a.err) / (a.size * qn); worst = min(worst, -v)
        need(v < -1e-10, "late images in the cone")
v = F1.data((1,))["V"][:, :d]; need(depth(v)[0] > 1e-9 * qn, "vacuum followed by a one is in the cone")
say(f"cone of near vectors is invariant (ramps, late sets), worst depth {worst:.1e}")

# ---------------------------------------------------------------- the six inequalities
BIG = 10 ** 6
size = lambda nd: BIG if isinstance(nd[0], str) else nd[0] + len(nd[1])
key = lambda nd: (str(nd[0]), nd[1])
show = lambda nd: f"{nd[0]}|" + "".join(map(str, nd[1]))


def verify(name, FP, FQ, tri):
    Bm = FORM[tri]; sy = FP is FQ
    n1, n2 = FP.start(), FQ.start()
    X_ = Nodes(FP, n1); Y_ = X_ if sy else Nodes(FQ, n2)
    op = [(n1[i], n2[j]) for i, j in failing(X_, Y_, Bm, sy)]
    hist = [len(op)]
    while op:
        need(len(hist) < 25 and len(op) < 400000, name + f": no convergence {hist} {[(show(a), show(b)) for a, b in op[:5]]}")
        left_, right_ = {}, {}
        for a, b in op:
            need(min(size(a), size(b)) < BIG, f"{name}: {show(a)} , {show(b)}")
            if size(a) <= size(b): left_.setdefault(a, []).append(b)
            else: right_.setdefault(b, []).append(a)
        nxt = set()
        for grp, f1, f2, sw in ((left_, FP, FQ, False), (right_, FQ, FP, True)):
            for a, bs in sorted(grp.items(), key=lambda z: key(z[0])):
                bs = sorted(set(bs), key=key); ka = f1.kids(a)
                for i, j in failing(Nodes(f1, ka), Nodes(f2, bs), Bm.T if sw else Bm):
                    x, y = (bs[j], ka[i]) if sw else (ka[i], bs[j])
                    nxt.add(tuple(sorted((x, y), key=key)) if sy else (x, y))
        op = list(nxt); hist.append(len(op))
    say(f"{name} {tri}: F <= 0 on all pairs of pasts ; {len(n1)} x {len(n2)} start sets, open pairs by level {hist}")


for name, FP, FQ, tri in (("T1", F0, F0, (0, 1, 0)), ("T2", F0, F1, (0, 1, 1)), ("T3", F1, F1, (1, 1, 1)),
                          ("T4", F1, F1, (1, 0, 1)), ("T5", F0, F1, (0, 0, 1)), ("T6", FD, FD, (0, 0, 0))):
    verify(name, FP, FQ, tri)
say(f"all checks passed, {CNT['pairs']} pairs of sets ; lambda_c <= {LAM}")
print(json.dumps({"interval": [str(Fraction(*D["lower"])), str(LAM)]}))