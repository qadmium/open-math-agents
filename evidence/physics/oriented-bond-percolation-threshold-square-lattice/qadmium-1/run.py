"""Rigorous upper bound for the critical probability of oriented bond percolation on the square lattice.

A nonnegative function H on finite sets of sites of a row (an infinite matrix product: d near states and a half-infinite
chain) with H(empty)=1, H({0})<1 and E[ H(next row) | row A ] <= H(A) for every finite A.
README.md contains the proof; the names (left/right pasts, late sets, forms abc, ...) are the names used there.
Integers are exact.  Every floating point sign test is made against a bound of its rounding error."""
import base64, itertools, json, os, sys, time, zlib
from fractions import Fraction
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"): os.environ[v] = "1"    # one core
import numpy as np

DATA = """c-noNOUo`<QicD^H_jLK{c>jQq@nE++6y#DPgD@GK~ceh_}_h=m0y8ngH>?Od2g9}$BtOBVnyVCef`7Nk6NCufByQhp0D5J&%gVp|M>T>AAdW_
)63JwAD*v&<>fl1*Y&i*>tBEU;G?gfe){^sx4!=RS6@H&<nKTG`q36|{0$dv{QVd8>j&@u_NQO{{_Dr#jbHy2-|&OR6`rp@{>y)I<$9jAZYhI{
KYMch-|}voW$ZHdSfkwMGul3Voipy}&l+Qo+vi^E>AT)J>#S!zvzFeLZxpV1+p3F;)Y_j<U-y<;S|7bXZLiZBSG;#|$1?loyN4@$X03H{!Bgh*
IpgrJ)n=dl>Als>ZN0(ssk5!#N?CRA#dY{W>9Y;4Q1)(ja=Xd(MqR!8Dev*CTlYC<k9Hbs+HDT+Q8s(;YjM4^%i7O}TMh0y?yhA&bKQCBs=HyN
4+|`d|N70wc41fTvX%4HzWXfo9!&GB)3IN{u=C-zt>3$6FDu663+<k^pITW$J9`Z+*m#9OS}m13^~-9?<jQrs<$>|ILBB4ra!q&TN2~NzD;wCO
KDBN3vTvKy8@tSPU2S_tpO|3nf-zP(z4p#A4u3N0T#ZBTuC?^x!tu9HWi6~@j-tu1erv-oA1yIzJ7tV|7oXMMcDbC#Ecorh2nR>tr<#n-9;|m<
UmbgLLYyro`wYy-iEJ$XblkR{+Q#w_c-7DCg}>^<5w1D#rP;V3M>=aS7XwU=4j<dKk5lmsU5qo|i(6;?ckPAQdVBiB44ld0XSn&FSG`}`H*Y+>
C0@neD?jBf*lyH;iJr#65PyShxE&5+-@^Spz=eC<JNR4!UCfPlvB{_A@R|pB@%h&Kd&q?Y!)~*Bh{Yv04uOlg3)X-=IpaepdqHf&Ib-DhU|2SC
SfP$iJn$_Xe0yUrKR7v@M0<0iapK#&TH2V;?>OF?kQ(=R{=f@oGC9!Zor$S^$0ZW+<Wt%hywQBong@wB1SNKTuf}H$tcUC1Hsb*+4CT3Zf6l}&
2PR@gz(VIRJXXDAaPk}T5t#0L00Qv<&uU_2mcT}QH9FrdjbJ)4tY<-lmdEAu-Dafm$-4bET+yAgZ?>}c1TokSzS?`ojzq*@og=}0@a$oP2qc_8
KI^_gCLs3czo!`$7}KladKD+by4Ze$2+!Ig6yIWHV_rS2a7B@55x<9vc|thF77M|ar=G+bma9Z1cCWh(Ze}pM0RojH9$2pHX&eIP8JKDVn<b!x
?;pLf9ZV-QaL1!n^yPvtm*-FauNN=G4_PDU$R#)<Q2B^l2Rmc&GWF@U!A*dygUQ4kunQsx<a`m&$FI2ic^dG^@<<CBkJA|qllS>2ZpP+05qt$C
=g@oUc=W;rSU-5ixesH>;Kip2ZY<WOp@Y)_6l4~ngtOQs-@{Eh2+W!NZ$|^Axh3}@23Z12+j@x*R2LTl&_S*MCL1bRf42vqzzXfUJC2ux({TG$
f9Ym~5&nHJ|HdY>bG^blU8ie&r*3X~ax#2@l@A>g@8ri<K>NS0)`=iCMOv));UIAXVy_8218Z?Q3!C4^(A9O>?k`;pLsvGufJMB!7`J@1-0C4o
ti`2%>1gCx0{)T_rpc8wPa4KUf9Yra2;y}KR{y`B{Ug+Z9NjOu5tM$u{*5;<vnC&Ay072;rEEp2P?K_Ta}uT$0#gxHn2yUW4w!7o`7FOAJV0e|
r8BYwutI}8q(-R>IiDLq7H~??Pm{ND@EY-m3|n)+;3fx!6{nu-y@82osv|0iEu0eY!>FEOeI3{+>>dCq>3Dize-bB7g|VvOM*=wlJ!i?^27*vV
#1zuRcm#$KYy)FRF{Drqq@4P2*6@O!1lYw^0N1U9Zn)q!y1)R9MVw-ct9b;Rs!>2l?reG|vn?1OCTu};OoLIYOCjBGKcWa<f+JmaVN_sIu3?&9
CRsC04{sXM1hNswHw55C#Bkd!OL7m8ywO?D;bdex%|Hg~$+iTs9MN>w9*i|SIue6<jrSoHY_)4fmrwW-SNq`wd&b?Dp31tDT9a~wYf{@XT@X*=
)AqDG93oa@pGnI}+mKU^m^`C@AHK9S0W5(S6(E*GjMsd#3t_;`^^!-cb|U^_AP{{EPmr4ZCIc+n!Y9dZ^&!r36*#9Ka}R%w^HtI2<2rC$9KLvO
7A-Vle@r57PLYC0lAHK5ObI8c?61qdNc8vyUd#F`C=tIcNe0B$@8sQKbfKqQl&~<VxxsT+92yG3ffDE@2HXfN)Y_o;^n9<>1F!*PCMyMyu$?FZ
=c&o6oQm-8+tmZc(qv~+_7=XgS&$OnWqG7xu$wGvgn%odIEOn5G^7e}JH{(DDOYPk%J&Q;avsNh5W2EStabO0$@_gFpKrm;_@85f2-Ms7Hf-jK
*MJc|l8@Lb(UFiRFA<1P?2(iM8>?^HWd(dC3<{vEo+`P7aD&p~Iq)?xfPfsrg&wtDg8_*wfQaCBAYHbJ?MzccqV<@>w8Mw=$R+h1!V&xfjWD8?
5oN7~J}EVDKDa(LQi9nx{Kr|u<au35_;12k;==Rl4}0v^Kg1aE@DduGS%%lep4CIg!8{U-=wLe4eM(@%><XZ3IC4b%2L`9h<BOpWlUqvLo6r#A
Y6XTr?vh+Z;2cvRt|J4Ev-chH*Mg?q6#Tjn1m1HP)&=4d9#Vte6q8UmeST}*T|<6|E!-;sK@_$}c($(MSMEXHIfN@>m4o6eu0@^;8(jAz;AjNt
5N8S{)(fa_B-Z;)Gsim9;`sMPD)dP?a3Gf_=^FD*sYPoNQjnotU16JrIB)7&6XomuR5Uv5wI0L4fg9eG0}{G?ia$Y7riQazn5Hhx1heA0)x4O4
_ozfgqK{+%9^r9e0p!VQ0hlP|@UKq&p)`Z#Z})jzimq2YBJhEIvKG=f*lS`f9uKGBiDL_W@nao8d3Lr`%lt*EghddKtUtJpe_sjB4YwImBg*7v
MeNVz-ju?+M{*|_-}Au)dp|g~N%~R|$osEJaa+$<i=&x5-m6jWB^ESCVswMDCq)xHw0)!K6?51WwvAtbM=Tbz;D{y=i$k(9??Z(soZMuScSEnq
b2s{dX&f7K*=|z7v>-QrtEfOQ5K!C&w1@fg8C-$G-WYu;7(j0)CHz!Qn55Am+)OL4H$pE&<BCVkl*E?me6v-v<iviaF_>+V19k6K-ROP(46vLD
L2jTzkGpP<FM~2V64e)p%pHrRggG@LY`TaE{FB9S`ndC>CR0FLN^S`PNu#^A^X+{A8xF!@j?e~TaVuNk79GZe71eH1E#se94ak)%bcv17)@A8n
v~G-raC=b9JQc^T-sM`wk_EP)HLYe$MjQ@5;Efc#lSIFD&B=!L?C=|m<SB+6z*ls97?UZaNJMnBWiEnlf;sHu=PZjSvE*~x0k}8;>||*kc|qQ{
s_Qlq@eTMph+|^l3zqal9yLk$USz&M!7*CG8X8Y_9{62Y4F|9eyF6CZ&m30z`ZS=x#jkLSgO2&8D@#-hjV0tlB}@sMtu1p6mo_Q0+EDSXwzVaO
RT`<FW$m1E{#jt)r_K0(W0j1ds-`++)xN5C8CDY{x9ti%$riQaQ7KWrN-DvpE$1=6KUbR}!kTgi`O8$;bQ3-8h);?$C3%HQQ*h1qGyvLbPQ!ar
{VfG4xm&aHBKzJ%v2OF6)G||=wBI-?q&S$YB?)E$ZdAgOuE7ob!U9Iuwy*|PQ`TC!R7<|c5&%m1A`&<+F_=kTszrRJ>_*yurs$)oIR2m;YlL1v
T51>wg??4BJ61YYr38oE^@z;?CY<(Kh;gT?hq&j>wk!sgf)h?#lc6npq#R@}!bOz8*B~z99@eyI20OSc(MV|cTeTCsS7-%_4c^hms}w1Fy~#i?
Bv)*4azQ#N9AFW<8#BbPM8_4@<b;F+*JmwfdjwDF^YRK+R6<+>oCLr*kEEszs+tN|c?z8EQJ)je$)2n|xed9QJ#7OJkE#+L+;mDN$u-jV<cE`b
hLTr&BG}lIdfkyIL9l##hQ(~-mvs?I(P6bRfs;ZH`>H;wVWir#FyO{ko*@^6HFdYjXk?*ddCQU$a?5-}ppb9%^kWWbvgskgz^muB&b@-jF)MT8
Y#Zq3>O@uK!=d$0cp=3N(L%IRZH*Akh|5=aC8k`P#~^--XD-8#1olV+mbM(La6_o}9QQSPa0{~u|K!k)kRe>oMCE-;I8OYU!3i>alGADOM4~&$
LxrK6chv|<gL*j`eycsH;Py~qj`muKysS^;9$^e-7~Zcq!6R2z%adnWdqP%qpYn<#N6}855Gxg7%bFE%f(e3K1hp>;5J%zFq8ps#H*j2)Pne1#
T%^`S!*Z#zXk(?y$|xdSN$;UJT@aXZLaElV{ujN49Q;11OO9jRfiad2rC7#kDhzo>ViwU2h1us#CFBVBH5tOXL6wQ^m-fEEKBcCh<+wovIHEv~
6CI&*NS7@6@Ds{%6CojB2!5pMfF?frK)nIA6PqpT|0|y+D%dVqkcNRgr>Gl|i?IZUx@G$+xIOf{2_h<@#QTiKD`CX(w#k(n^bkA%ciT-d%T0sw
XirrjmRQ30@lIvn6NaRUsRTd-k=kq87mJjRZ6{UUiH4pW!0I?F2ue+ov229wm}+B2vP-vgX4%8G$c)p&E4kkkTJaZC`Bg{2>Qj-*LPbjvv`TrD
#Zb<B-uj6cy=teXYal{FldLz@9HG7xi$u*^u;}MA6kX+=EmIMzj1m{ak_!eu?j1=U04vvDk)srfW=S$F_f<lOlJ6}ymEh?YJIMya#|&Jsk|Q}W
iG9jRj*e`$Qh*S$2QQ=$S$YtrZV%j+k^%%$9Rae)I_w3%1Mvux1i~1ybcH-^qu0Em8@cC7)*@BomrBC8hbghzw=1bu!E4YkIt=AqHBSQF>V+eP
t$4BIs3qA`aoAXtbF0TH8fgbDff>kvCAuh;ZV#riM&hp>fzK~TsfqMwV~Pkp5{$>HNH%F}i(6JMz#j06XW5q-=^Q+gV6uov!v=QiV!6OX-USKo
D=Te(jZq#_2&*5~VrpDK|8ePn_S-p9XOjxqk%BEviIas7^#wnMfs%RPM)$Fqpw3o%V3yc8o?=wWYoo+)!~^jJD<Pw`Sx9yTi<V*%{;*Q^$)py>
%XzUjxFfl3KNjPFmY(l7El2fVm>byorukwZQe9e>obiSQKyD%~MN!GVnfFo8!dD(yi##oIlU4l8xmdocy%qH~`>U3ziqO^*tji|Xu(%*=kjHQi
7sW~9Em$g+O9@hCF64XF3QeQLP$ds89P71r!}q4)2X7$(+~iWJ+_({m%+o4Nsd8jViV3OHr-oTUCl#DtQtr$Cio8JseQwgJ#A<ThS3<y9jz?@#
ej~6fnAKv)CHk3`e=T}#pW21NP<YujI*naw8+XQLnvFDJ&8i>hAeZ3-pmmY#oA_jIRt01-6>K>l8KorCb|r8&vwdZYLgo$TJ>md+890tgB4q6<
3RZ8AJ4|%~!2`aDp;$$jwRyv&#E$G#t9bXE<o1Q_Vh-93g@zNd)Al8fZ%0dVVI=`ATSCOt?MX^<X3X^1BnGFl2BSdnPTA-K5}G^JJUJ#YEBeYv
vrv`&O-H86n%uQb-Y0m0$8gBjJ(1pKRJ5stXR5wxZt1sPQ?IT#6%3+MfiQrYR2Za!mMH`SA+Q88$@B#53^c`N<BRPUWjC#6?Q2@+#n9iC2;GT=
9Hf(YN~Y>MSO~NZSUrmsUDGBrJoj<9z;uuXZnzye?4}luHYH;x?0_G_&HTvMsxe|L2g+20caL0>oXqO)io`~}fxk$ulhWAty^1#0!rScvlq;Fc
CM;oGqKn(7oNtBOqzG}&S9)Z>k9~i$L1bAne0P4~tkgC3TBr-E1sj1$LiKBG%RC#glk_Po0mevv%N~?D#KsYhd|wnJrYNqx>wwDwaa6C0$R-Ju
rKr@~v4<6!i1(<tMg(k@dNX}6wqG)Qpt1%S+dYzwYFQg7a4rrPCNHNc;jkQ6PnQBz=xN^ACJk&gwR@!zPCoLxMMzP>AhPYDa?IQEbLz~nOC2En
2uQhX2FR&VN$sr|LtCbmsRhW%Hj$-x+ph>|H4%^TOi1~m1dz0SQdHP|@1?vAaHxSv2fD!xZE?wH$Xz<Hy#;)yL%4LX+$o|P35`>Tl-jITDU)n-
9H&}%kzSL2Meg2jz$PqG;Q)udn16L!vV(|$%P8={Zr(Zpk35lCsfu2Ox!N7hT5wV5#g2?Cb4q-vCfEjzhVGa_-)V+Om#arWeOvI(sS};_vWC+A
O%Imh?OHWQFv1%x1TH62)Q*f&yX!=?Z462;XjDmnNq#iNa|s7i7k=S6$;MLg>wF)ow5uHD5C>peRAb2%+ZM9JKgA*&pHhjk5Ac#2e89uCLR1nk
RLH252x`wEK6XT~>pOchg*f}2pER4TWcJ%+Sn1ml+%G8`NsdQRj8Im=Z0YD+GPGS8y}1SG)1-eTrmLWvrV1_qh=<Bq0FybRyFlbx2(4xNRk^YU
?j+9+Wopi#IC8MaT4XB?!*vO^=|OYnCGAefgmh@zfonPhF(WSn(p`x{nj{k)E+T<c#+4n{2-ru~pHx$*3feo{V&5tKGdAl{PZJA12FbH{8Xmb?
A&c4HtuxDGEbYd+>a~4!2M#ipWAB51-IqhNV$U0Xxr~_b<YR+xIxRG}jz?~&;V9~(3iK{LU3N=zh#x4c%s5r_9c41EL@zrAAIThk+|=nfoWv`{
j98h0uvB%{kjrRl>CrklLYxsL-~fP;l1P)_Mx4QE7E?q>T-0q1Rpu8rkE#*-Y0jHKS+*3a+pGbYm$Z=xQ7Y!-BvrCsJI-5~^q4T*o=wUbS>F_A
OBr(t8xnJ?2k8;fK+(nBSW6AB-l<*vJemS^Mbw{fk%1i)A;6NhOF_bSB-R<mkkYBBLM5d>$MGeP-(uovnF+{z&{9EMCNr>k8r#?opq$AfPHF`_
;dVtu&C<!ayR`IR8po_tqA)I%-4G0&^m*|v-E%;Q8@lJMLORm<<N`*GWDBqc?*gaTQMA%p5G^Y&p;CYt%Jr<1L~mq)B0B>+P>2!n#$JWjw1;5F
iQ|`SlY@sHh%L8?ac;0Bs^3y<w+iIM!Mzt=sUwd11YS$l-zIfCw3tP#lp0tG*;>qClFjpns}SnSs+p*etWg1h*y(}~S^6sus&MEyq|)vf<a$Ys
gJ{J!3HVGf;BX4nuWafpC*^)o7nc7{N8i9=C8Q*@43yzAi8z~O?kQs*Z@C)vs#vh7S(S{SbcZxRE_1oFP=MF8!6OJx8zDV}i|8sgNx<7~?J<(*
NJ|E>jde(gRhhlLm%B=W`23{5Qm2=}WJh^k&Bq=}H!!M#ba{KCHt?|-`GbV6h{b)>Q1G=VC-zHsa--$Wj3Y`Z(sOva0~KTjIeobS4QX&XQQ!eS
y!HN<&RIi45KHK)sJ2tjLyB^!pY-@F=szA62axd}=LnbmQ1ei8{!P5(MWl2NayrpMeWvpWoGPM%h`G>t4kuj;IIA3Q=Yh{0Pjg7}I#kf?w2;qB
`iNrWIce!`)uvZG?hcMR1ya%=e!H|+wMZj4A_e@OOtE!ESoI1=VS!6K+z#CM{&{7=>OKGxkV978GfY5)M!_2PBs?!JS!X5<z^)WhCVnS<sJq8Z
+O_Z};O?7=9X~al+s5h<8ts*5G^oc;$t#W+?&6%*vbAt)rc1)n@J<bCf{hr+Z_|RH3I#-zXeFSSgP<*8(nYIBaF%LcHNCAi<ElwSDNdXPwdEXa
H6n+Ney4Hp5<4PbD<MGA;MO*`WXf_fim7tnX%TzkqorqW$8Mw<>`cs!oI1XlhI1VmCMI7xgCn)YAJn+FN{_08a~Ct}^itSWCz0(sd-N(2XUBb}
_~m;Ro$^lkiyIYD2|yz2yc4}Z$c%_>9kP?iBz);mcwkNxr<WvfJO2|FlZN34H3Ol>+rSWnlq8B!Vw@MVF?j0;+jKI*;t1$-b_EtFMu%dWLmj&^
GQF$=43SS~CQoN3-^M%8y;FuAXDcFmX%HtqD5oUv>0iSUYG}F|xX?o><oJXs%$crl!QJU_OS%?xkm~1q0ME*VUq(y3#5KKTF4XjH`@nIWD@l3W
*ZXI4<?M6CXPsxuz$`g6odJ(YIyeo{k~vG)YXQIPSUn)nJ6r1bOt?1*aEo{X!2X_*kp1EXJ<S@&jLHsuQ{1Gevi+N3t&pm>kiTLJ@c7u)xsvZE
tpew1lZ2<})g104&g;$C9AwR&LsMkd%OATsqej-;H&d;T+DT|xSIyGL+<{;5xdHWO*orgTcsNB*Yp;A~gdAb^ows$BkahcYwg4%DSG0?1Pg75Q
hv+Q|k0RbOg~H<vjiXrP$V2Tx78@Mh@Z@}!ieOE!;B-}`6&xL*)I&%hhpZ&;Ncon&PtDlfxZiRZpxR@=B8;|3O2=*jn~e4evCy8*H`;Zu!_rzr
4Mz!5*1v-y<8Ay}7~p_%NcG-J;u3mn>~j9jCt1Zg<swy=z|44i6n(t4l`uT6X`|_T9IKg}rW0jqlbIiMiZnyokM$Z%N%0_>H(V)waJhx;r2W<d
wiq07NWEkm0z?l3)6wnRu^+91FDeQi?k$dhh!{FW+H!v0`Tdtt8&${ge`f?73Nc}K4@ggxE-N9lbhd5M^mpu^M5T|J3^HPljg~DuCv)s@!e)kD
3kL-<P8*4g<CnyiZ(qr@x({Itb0Qex^B^s%!*xj9X15u&I4As0*AGqE%##@xcd*IFIaCh%-tNH*4+{vziceadSCX4K6e{6&Kn0ROzI4uItqi89
O$Z%2ff@*ylq%cD7hn=K+HRLzCElvTFG5=CEz+aY(l;a8)yEHP{yP#TEgcTX6zeLy#OB)k9`;EpQjGZcwJBSGMNAvYR@h;m9Eash>0&-6k)1mH
q+76KM}XyN&S8;t94DVD<WA3B8=;!f(1>edE$2>;3MQr9iTb7jZ1*@__2R^AhHUL@MJBV;2{$3*9$QZe7J2L@o!6x>ydqE=A2w6fOL`u=nJ+!1
T5QhIIF7@1ZR%9pdf;sF@e&E8mDStWU#a)-x(u~*z*az}Gp90a{gqJY>*6w0EjGfJq(>%p+mF~#z8}uv!w%)-sT0lEQv1kEZ9?pn*we?6(uCD4
hAJ3uSKJ9aA4j3i$>S{c$5ldnCP`I}Fi^9+d9I?RgS~Gi@3`r3l>2>p$Z7WRO)cIjK>Ki+;9E|&uZ;0Jo%@Q$*XJgbX&<|}9z==C(0g`ekK~oh
WczPNC~|e?trRq!hf7yS*k`3mF6M&gogKu%T%@d6pn0=dx2Kg!aR7Sdd6r!>LmPG3q2k~wDgJ#H<&~;{<hMiN@Q9B{DH8eMN6M`>Gj3VqEG(fq
x#R<7*8#t7!&SCGFa<yZtO?;f5Ysa^M3z#PoasMwduMnI7Xl&G7Vmy%sF#^u9e+iGEid7-5FdGJ0kUvy!#~I7+)3Eyv4$!4Q3JKlurq5?OuA8B
v0K_S*EweAacicJr;CWlWN$$gPMn4QN|(B<70T@c4YncJQ%m$Zl+NNFpZg$x>Br5-*1G)*A9HcG$QENa+M2qIVbmj(92?OJMq8eK6n|9woMC|+
`KZPA`2y#QNlcsyybe5b5K@eX$`}k8F|p&leOBNmua1ZW4rV=qfsZ9*D$oHL(Xgh@!mlz(<oJi9ClYZmt9(Bfz*lhcBqB1N1WS4@sY>r@*st2Q
-J9&OzqNnxUDa)8&>Y;i<({!CV1G@A!7{*N_HDu+yT7*GGT50`CC=f{vw>LC8PFH2lC?hoP=?bC#nGYrLYs9+OA7=jcVg68PTtJ3De}hks=vg8
T6J?u-u9Hwb120~1FNt%9Xc{Y=NTkR3vlD6a>nS(DLN;HuMf)v35&ALdY^imLGVoH*)156(s7U)mrRczP>irteWK)@pUj-abn0+K9dpPsj~|@$
__nJXQad+~x5o2AN2bparmJDDF=Z--*m-%MMRC|)7A7N;CW16eI;X73pZqAJ&?_C7F<x46l*pP@Tt+WWR1{7_`Vrw^y|XUP#m))?{`)ldZE0r^
He+bkd(N@!5kEh+5hd$nV8>=HldE%)PCf|?XT|$$vW18G-~j92nRHbsTV|PQlt=2b2`9EF!Lf}${P+I=__647"""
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
PN, PS = D["p"]                                       # p = PN / 2^PS
PC = Fraction(PN, 1 << PS)
kc = max(k, J) + 1                                    # chain sites seen by the local forms
nb = d + kc
G, MM, TA, TB, U, N1 = D["G"], D["MM"], D["TA"], D["TB"], D["U"], D["N1"]
GS = D["GS"]                                          # gaps of at most GS zeros between two ones are one letter
KW = kc + GS - 1                                      # chain sites of the widest window
MMAX = KW + D["LMAX"]                                 # chain columns kept in the exact zero runs
obj = lambda a: np.array(a, dtype=object)


def sym(v):
    a = np.zeros((d, d), dtype=object); a[np.triu_indices(d)] = obj(v)
    return a + a.T - np.diag(np.diag(a))


L, K1, K0, gi, ri = sym(D["L"]), sym(D["K1"]), sym(D["K0"]), D["g"], D["r"]
QQ = [obj(D[q]).reshape(d, d) for q in ("QR", "QL")]    # rows: centre and half axes of the cones of near vectors (right, left)
need(not K0[0].any() and not (K0[:, -1] - K1[:, -1]).any() and K1[0, -1] == 0, "structure of K")
need(gi > 0 and 0 < 5 * ri <= 2 * 2 ** BK, "0 < r <= 2/5")
S1 = 2 * BK + 2 * PS                                  # one letter multiplies the scale by 2^S1
one, FP = 1 << BK, 1 << (2 * PS)
q1, q2 = PN << PS, PN * ((2 << PS) - PN)               # infection by one / two infected parents, scale 2^(2 PS)
need(0 < q1 < q2 < FP, "0 < p < 1")
# letters 0, 1: M_0, M_1 (old row) ; 2, 3: mixtures (1-q) M_0 + q M_1 with q = q1, q2 (new row)
NN = [FP * one * one * obj(np.eye(d, dtype=int)) - ((FP - q) * K0 + q * K1).dot(L) for q in (0, FP, q1, q2)]
bl, br = FP * gi * K1[:, -1], FP * one * gi            # near -> first chain site ; first chain site -> last near state
w0, w1 = FP * one * (one - 2 * ri), FP * one * ri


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
say("H({0}) =", float(H0), " p =", PC, "=", float(PC))

# ---------------------------------------------------------------- local forms F_abc as nb x nb matrices
dx = d + k
X = {(0, 1): obj(D["X01"]).reshape(dx, dx), (1, 0): obj(D["X10"]).reshape(dx, dx), (1, 1): obj(D["X11"]).reshape(dx, dx)}
X[0, 0] = np.zeros((dx, dx), dtype=object); X[0, 0][1:, 1:] = obj(D["X00"]).reshape(dx - 1, dx - 1)
cT = D["c"]                                            # Toeplitz coefficients c_{-J} .. c_J
TRI = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
FORM = {}
m = d + kc + 1
big = lambda M: (lambda Z: (Z.__setitem__((slice(0, len(M)), slice(0, len(M))), M), Z)[1])(np.zeros((m, m), dtype=object))
unit = lambda i: (lambda z: (z.__setitem__(i, 1), z)[1])(np.zeros(m, dtype=object))
MW = [left(a, obj(np.eye(m, dtype=int)))[:m] for a in range(4)]   # rows whose images stay inside the window are exact
bv = np.zeros(m, dtype=object); bv[:d] = bl
TP = np.zeros((m, m), dtype=object)
for h in range(J + 1):                                 # (u Mbar) S^h v - u S^h (v M) sees only the boundary of the chain
    TP += cT[J + h] * np.outer(bv, unit(d + h))
    TP -= cT[J - h] * np.outer(unit(d + h), bv)
    if h: TP += w1 * (cT[J - h] * np.outer(unit(d + h - 1), unit(d)) - cT[J + h] * np.outer(unit(d), unit(d + h - 1)))
for a, b, c in TRI:
    q = (0, q1, q2)[a + b]
    Bm = (b * FP - q) * big(K1 - K0) * (1 << (BK + BX)) + MW[(0, 2, 3)[a + b]].dot(big(X[b, c])) - big(X[a, b]).dot(MW[b].T) + TP
    need(not Bm[nb:].any() and not Bm[:, nb:].any(), "support of the local form")
    if (a, b, c) == (0, 0, 0): need(not Bm[0].any() and not Bm[:, 0].any(), "vacuum row and column of F_000")
    FORM[a, b, c] = fl(Bm[:nb, :nb], S1 + BX)

# ---------------------------------------------------------------- gap forms : g zeros between two ones as one letter (the free blocks X_00 cancel)
GAP = {}
for g in range(2, GS + 1):
    m = d + kc + g                                     # wide enough: paths that leave this window do not come back within g letters
    M0_, M2_ = [left(a, obj(np.eye(m, dtype=int)))[:m] for a in (0, 2)]
    pow0 = [obj(np.eye(m, dtype=int))]
    for i in range(g): pow0.append(pow0[-1].dot(M0_))
    Us = [pow0[0]] + [M2_.dot(x) for x in pow0[:-1]]   # left vectors inside the gap: u, u Mbar_10, u Mbar_10 M_0, ...
    Bm = -q1 * big(K1 - K0).dot(pow0[g - 1].T) * (1 << (BK + BX)) + Us[g].dot(big(X[0, 1])) - big(X[1, 0]).dot(pow0[g].T)
    for i in range(g): Bm = Bm + Us[i].dot(big(TP)).dot(pow0[g - 1 - i].T)
    n = d + kc + g - 1
    need(not Bm[n:].any() and not Bm[:, n:].any(), "support of the gap form")
    GAP[g] = fl(Bm[:n, :n], S1 * g + BX)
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
near_u = np.array(nu[:U], dtype=object)
# right pasts are products of M_0, M_1 ; left pasts of Mbar: a one after a zero (or a zero after a one) is letter 2, a one after a one is letter 3
GR = []                                                # ramps after t zeros (the same on both sides: letters 0 and 2 agree on pure chain vectors)
GB = [[], [np.concatenate([fl(QQ[1], BQ), np.zeros((d, MMAX))], axis=1)]]                             # balls after t zeros ; left, t > 0 : first letter 2, then t-1 letters 0
RUN = {"R": [], "L0": [fl(left(2, P), S1)], "L1": [fl(left(3, P), S1)]}   # a one followed by t zeros ; L0 / L1: previous old letter 0 / 1
for t in range(TA):
    GB[0].append(fl(QQ[0].dot(P[:d]), BQ + S1 * t))
    if t <= G: GR.append(fl(ramp(P), S1 * t))
    RUN["R"].append(fl(left(1, P), S1 * (t + 1)))
    A2 = left(2, P)
    GB[1].append(fl(QQ[1].dot(A2[:d]), BQ + S1 * (t + 1)))
    RUN["L0"].append(fl(left(2, A2), S1 * (t + 2)))
    RUN["L1"].append(fl(left(3, A2), S1 * (t + 2)))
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
NK = 60                                                # norms of Nbar^i , i <= NK ; products of blocks of NK beyond
Kn = [fro(fl(powN[i], S1 * i)) * SAFE for i in range(NK + 1)]
qK = Kn[NK] / pw[NK]
need(qK < 1 and Kn[NK] < 1, "decay of the near block")
Kmax = max(Kn[:NK])
Ksum = sum(Kn[:NK]) / (1 - Kn[NK])
KPmax = max(Kn[i] / pw[i] for i in range(NK))
KPsum = sum(Kn[i] / pw[i] for i in range(NK)) / (1 - qK)
nuU = fro(np.array([z / (1 << (BK + S1 * U)) for z in nu[U][1:]]))
e_tail = nuU * KPsum / pw[U + 1] * SAFE                # near responses older than U , relative to Y

# columns "vacuum" and "first chain site" of M_0^t for the exact generators, windows of the balls up to TB
TV = 2 * G + MM
P = np.zeros((nb + 1, nb), dtype=object)
for i in range(nb): P[i, i] = 1
RB, VY, NY, EY, VL = [[], []], [], [], [], []          # RB[side][t]: balls after the first letter of the zero run (left: letter 2) and t letters 0
for t in range(TB + 1):
    RB[0].append(fl(QQ[0].dot(P[:d]), BQ + S1 * t))
    RB[1].append(fl(QQ[1].dot(left(2, P)[:d]), BQ + S1 * (t + 1)))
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
Qf = [fl(q, BQ) for q in QQ]
Qi = [np.linalg.inv(q) for q in Qf]
for a in (0, 1): need(abs(Qf[a].dot(Qi[a]) - np.eye(d)).max() < 1e-12, "inverse of the cone basis")
need(lo_(Qf[0].dot(lf)) > 1e-6, "l > 0 on the right cone")
START = [QQ[0], QQ[1].dot(NN[2])]                      # near part of the balls when the letters 0 begin
SCALE = [BQ, BQ + S1]


def trans(a, t):
    """sup over the ball of the norm of n_0 Nbar^t"""
    W_ = fl(START[a][:, 1:].dot(powN[t]), SCALE[a] + S1 * t)
    return float(np.sqrt(((abs(W_[0]) + np.sqrt((W_[1:] ** 2).sum(0))) ** 2).sum())) * SAFE


class Ball: pass


tY = TB - G - MM - G                                   # earliest time at which late balls use rho (one step earlier on the left,
                                                       # where g zeros are one letter 2 and g - 1 letters 0)
BL = [Ball(), Ball()]
for a in (0, 1):
    s = BL[a]
    s.ALo = [lo_(b[:, 0]) / SAFE for b in RB[a]]       # vacuum amount of balls (minimum) , first chain site
    s.YLo, s.YHi = [lo_(b[:, d]) / SAFE for b in RB[a]], [hi_(b[:, d]) * SAFE for b in RB[a]]
    lball = Qf[0].dot(lf) if a == 0 else fl(QQ[1].dot(NN[2]), BQ + S1).dot(lf) + fl(QQ[1].dot(bl), BQ + S1) * lcf
    s.LDev = [hi_(lball - b[:, 0]) * SAFE for b in RB[a]]   # l-mass outside the vacuum (l-mass is conserved by letters 0)
    s.e_Yr = trans(a, tY - a) / s.YLo[tY - a] * KPmax
e_Yr = max(s.e_Yr for s in BL)
wc = 1 / pw[1:U + 1]
rho = [1.0]                                            # Y_{s+m} >= rho[m] Y_s for s >= G (ramps), s >= tY + G (balls)
for m in range(1, MM + 1):
    lo, hi = 0.0, 1.0
    for _ in range(40):
        r = (lo + hi) / 2
        lost = (pos(r * NY[G] - NY[G + m]) * wc).sum() + (e_tail + e_Yr) * (EY[G + m] + r * EY[G])
        lo, hi = (r, hi) if (VY[G + m] - r * VY[G]).min() >= lost * SAFE + 1e-9 else (lo, r)
    rho.append(lo)
up = [1.0]                                             # Y_{s+m} <= up[m] Y_s for the same s
for m in range(1, MM + 1):
    lo, hi = 0.0, 4.0
    for _ in range(40):
        r = (lo + hi) / 2
        gain = (pos(NY[G + m] - r * NY[G]) * wc).sum() + (e_tail + e_Yr) * (EY[G + m] + r * EY[G])
        lo, hi = (lo, r) if (VY[G + m] - r * VY[G]).max() + gain * SAFE + 1e-9 <= 0 else (r, hi)
    need(hi < 4, "growth of the first chain component")
    up.append(hi)
wB = np.array([1 / rho[i + 1] if i < MM else 1 / (rho[MM] * pw[i + 1 - MM]) for i in range(U)])
wB = np.minimum(wB, wc) * SAFE
SM = G + MM
HR = np.zeros((SM + 1, U))                             # history weights of ramps : Y_{s-1-u}/Y_s , s < SM , then wB
for s in range(SM):
    for i in range(min(s, U)): HR[s, i] = (VY[s - 1 - i] / VY[s]).max() * SAFE
HR[SM] = wB
wL = np.array([1 / up[i + 1] if i < MM else 0.0 for i in range(U)]) / SAFE
LR = np.zeros((SM + 1, U))                             # lower bounds of the same weights
for s in range(SM):
    for i in range(min(s, U)): LR[s, i] = (VY[s - 1 - i] / VY[s]).min() / SAFE
LR[SM] = wL
ta = TA - G
for a in (0, 1):
    s = BL[a]
    s.ta = ta - a; s.e_al = trans(a, s.ta) * Kmax / s.ALo[s.ta]
    s.et = s.LDev[TB - U - 1] / lcf / s.ALo[TB - U - 1] * SAFE
    s.eta = max(max(s.YHi[t] / s.ALo[t] for t in range(s.ta, TB + 1)), s.et) * SAFE
    s.HB = np.zeros((TB - s.ta + 2, U))                # history weights of balls , relative to the vacuum amount
    for t in range(s.ta, TB + 1):
        for i in range(min(t, U)): s.HB[t - s.ta, i] = s.YHi[t - 1 - i] / s.ALo[t] * SAFE
    s.HB[-1] = s.et
    need(s.LDev[TB] / lcf <= max(s.YHi), "bound of late first components")
    s.e_tB = max(s.YHi) / s.ALo[s.ta] * nuU * Ksum * SAFE
    s.e_Y = trans(a, TB - G - a) / s.YLo[TB - G - a] * KPmax
    s.cal = 1 - (s.e_al + s.e_tB) * lkE - (s.HB.dot(pos(-lkN))).max() * SAFE
    need(0 < s.cal <= 1 and min(s.ALo[s.ta:]) > 0 and min(s.YLo[1:]) > 0, "vacuum shares of balls")
    say(f"{('right', 'left')[a]}: rho_10 {rho[10]:.3f} up_10 {up[10]:.3f} cal {s.cal:.4f} eta {s.eta:.2e} e_tail {e_tail:.1e} e_al {s.e_al:.1e} e_Y {s.e_Y:.1e}")

# ---------------------------------------------------------------- windows of words : (value, radius)
gam = lambda n: n * UR / (1 - n * UR)
NW = d + KW
WORD = {(): (np.eye(NW), np.zeros((NW, NW)))}


def prod(A, w):
    """A P_w with a bound of the error ; the entries of A are correctly rounded"""
    P_, R_ = w
    A = A[:, :len(P_)]
    a = abs(A)
    return A.dot(P_), a.dot(R_ * SAFE + gam(len(P_) + 4) * SAFE * abs(P_))


def word(sg, side="R"):
    """window matrix of the word sg ; side: R right pasts, L0 / L1 left pasts with previous old letter 0 / 1"""
    if not sg: return WORD[()]
    if (sg, side) not in WORD:
        g = 0
        while 1 + g < len(sg) and sg[1 + g] == 0: g += 1
        need(len(sg) <= D["LMAX"] and g < TA, "word length")
        rest = word(sg[1 + g:], side if side == "R" else ("L0" if g else "L1"))
        if len(WORD) > 3000: WORD.clear(); WORD[()] = (np.eye(NW), np.zeros((NW, NW)))      # bounded memory
        WORD[sg, side] = prod(RUN[side][g][:d + KW + len(sg)], rest)
    return WORD[sg, side]


def window(sg, side, kw):
    """the same matrix seen through a window with kw chain sites"""
    P_, R_ = word(sg, side); n, c = d + kw + len(sg), d + kw
    return P_[:n, :c], R_[:n, :c]


GBa = [np.concatenate(GB[0][:TA]), np.concatenate(GB[1][1:TA])]     # ball rows: right t < TA ; left 1 <= t < TA (t = 0 needs the other word)
GRi = {}


def ramprows(m):
    """rows (t,J), t<G, J <= m+t : longer ramps look like the last one through a window with m chain sites"""
    if m not in GRi:
        GRi[m] = (np.concatenate([GR[t][:m + t] for t in range(G)]), np.concatenate([np.full(m + t, t) for t in range(G)]))
    return GRi[m]


class Late:
    """cone hull bound: rows V (one of them), rows W (at most one, optional), rows Z with weights between L and H, ball rows S ;
    multiples of the vacuum are treated as a set of their own ; v0 = reference vector for the sections in open_balls"""
    def __init__(s, V, W, Z, H, S, L=None, v0=None):
        z = np.zeros((0, V[0].shape[1])); s.V = V[0]; s.W = W[0] if W else z; s.Z = Z[0] if Z else z; s.H, s.L = H, L; s.S = S[0] if S else z; s.v0 = v0
        s.h1, s.l1 = H.max(0) if Z else None, L.min(0) if Z and L is not None else None        # weights for all ages at once
        t = lambda f: f(V).max(0) + (f(W).max(0) if W else 0) + (s.h1.dot(f(Z)) if Z else 0) + (np.sqrt((f(S) ** 2).sum(0)) if S else 0)
        s.m = t(lambda x: abs(x[0])) * SAFE                 # column bounds: size and error of the elements of the set
        s.r = t(lambda x: x[1]) * SAFE + gam(1000) * s.m
        s.m = (s.m + s.r) * SAFE
        need(np.isfinite(s.m).all() and np.isfinite(s.V).all(), "finite late set")
        s.size, s.err = float(s.m.max()), float(s.r.max())


def scaled(x, f): return x[0] * f, x[1] * f


class Family:
    """all left (side 1) or right (side 0) pasts whose last letter is cls, seen through kw chain sites ;
    dev : the vacuum component is dropped (form 000)"""
    def __init__(s, side, cls, dev=False, kw=kc):
        s.side, s.cls, s.dev, s.c, s.b, s.kw, s.n = side, cls, dev, {}, BL[side], kw, d + kw
        need(kw == kc or not dev, "window")

    def cut(s, x):
        if s.dev: x = (x[0].copy(), x[1].copy()); x[0][:, 0] = 0; x[1][:, 0] = 0
        return x

    def data(s, sg):
        if sg in s.c: return s.c[sg]
        if len(s.c) > 120: s.c.clear()                    # bounded memory
        w = window(sg, "L0" if s.side else "R", s.kw); m = len(w[0]) - d; o = {}; root = s.dev and not sg
        w1_ = window(sg, "L1", s.kw) if s.side else w              # word seen directly after a one
        if root:
            B = np.array(RB[s.side][:TB]).reshape(-1, nb)
            if s.side: B = np.concatenate([np.zeros((d, nb)), B[:-d]]); B[:d, :d] = Qf[1]
            b = s.cut((B, abs(B) * UR))
        else:
            b = prod(GBa[s.side], w)
            if s.side: b0 = prod(GB[1][0], w1_); b = (np.concatenate([b0[0], b[0]]), np.concatenate([b0[1], b[1]]))
            b = s.cut(b)
        n = len(b[0]) // d; bv, be = b[0].reshape(n, d, s.n), b[1].reshape(n, d, s.n)
        q = abs(bv[:, 0]).max(1)[:, None]; o["C"] = bv[:, 0] / q; o["A"] = bv[:, 1:] / q[:, None]
        o["bs"] = (abs(o["C"]) + np.sqrt((o["A"] ** 2).sum(1))) * SAFE        # size and error of ball elements by column
        o["be"] = (be[:, 0] + np.sqrt((be[:, 1:] ** 2).sum(1))) / q * SAFE + gam(120) * o["bs"]
        rows, tt = ramprows(m)
        r = prod(rows, w)
        if s.side: r0 = prod(GR[0][:m], w1_); r = (np.concatenate([r0[0], r[0][m:]]), np.concatenate([r0[1], r[1][m:]]))
        r = s.cut(r); q = abs(r[0]).max(1)[:, None]
        o["T"] = r[0] / q; o["te"] = r[1] / q * SAFE + gam(120) * abs(o["T"]); o["tt"] = tt
        o["first"] = np.searchsorted(tt, np.arange(G + 1))
        v = s.cut((w[0][:1], w[1][:1])); q = abs(v[0]).max()
        if not root: o["V"] = v[0] / q; o["ve"] = v[1] / q * SAFE + gam(120) * abs(o["V"])
        V_, N_, E_ = [s.cut(prod(x, w)) for x in (GR[G][:m + G], N30, E30)]
        v0 = V_[0][-1] + ((wB + wL) / 2).dot(N_[0]) if root else v[0][0]      # reference vector for the choice of the sections: typical element or vacuum
        o["R"] = [Late(V_, None, N_, HR, scaled(E_, e_tail), LR, v0)]
        if root: o["B"] = [Late(V_, None, N_, wB[None], scaled(E_, e_tail + s.b.e_Y), wL[None], v0)]
        else:
            n0, e0 = N30.copy(), E30.copy(); n0[:, 0] = 0; e0[:, 0] = 0      # their vacuum is part of cal
            N_, E_ = s.cut(prod(n0, w)), s.cut(prod(e0, w))
            o["B"] = [Late(scaled(v, s.b.cal), scaled(V_, s.b.eta), N_, s.b.HB, scaled(E_, s.b.e_al + s.b.e_tB), None, v0)]
        s.c[sg] = o
        return o

    def start(s, n1):
        """partition of all pasts: longest suffix of at most n1 letters that begins with a one, zeros before it"""
        sig = [()] if s.cls == 0 else []
        sig += [(1,) + w for m in range(n1) for w in itertools.product((0, 1), repeat=m) if ((1,) + w)[-1] == s.cls]
        return items_of(s, [(sg, max(0 if sg else 1, n1 - len(sg))) for sg in sig])

    def kids(s, nd):
        """the vector before "t zeros, word" lies after a one: all its pasts"""
        return items_of(s, [((1,) + (0,) * nd[0] + nd[1], 0)])


BIG = 10 ** 6
size = lambda nd: BIG if isinstance(nd[0], str) else nd[0] + len(nd[1])


class Items:
    """generators of several sets of pasts: tails T (single vectors), balls C + z A, late sets L ; own[kind] = index of the set"""
    def __init__(o, nodes, sz, T, te, tn, C, A, bs, be, bn, L, ln):
        o.nodes, o.sz, o.T, o.te, o.C, o.A, o.bs, o.be, o.L = nodes, sz, T, te, C, A, bs, be, L
        o.own = {"T": tn, "B": bn, "L": ln}
        o.mt = (abs(T) + te).max(0) * SAFE if len(T) else np.zeros(T.shape[1])      # column bounds of the true generators
        o.mb = (bs + be).max(0) * SAFE if len(C) else np.zeros(T.shape[1])

    def take(o, sel):
        t, b, l = (sel.get(q, np.zeros(0, int)) for q in "TBL")
        return Items(o.nodes, o.sz, o.T[t], o.te[t], o.own["T"][t], o.C[b], o.A[b], o.bs[b], o.be[b], o.own["B"][b], [o.L[i] for i in l], o.own["L"][l])

    def part(o, mask): return o.take({q: np.flatnonzero(mask[o.own[q]]) for q in "TBL"})


def items_of(fam, groups):
    """all generators of the groups (word, first number of zeros)"""
    nodes, T, te, tn, C, A, bs, be, bn, L, ln = [], [], [], [], [], [], [], [], [], [], []
    for sg, g0 in groups:
        x = fam.data(sg); n = len(nodes); m = len(x["C"])
        nodes += [("R", sg), ("B", sg), ("V", sg)] + [(t, sg) for t in range(g0, m)]
        L += [x["R"], x["B"]]; ln += [n, n + 1]
        if "V" in x: T.append(x["V"]); te.append(x["ve"]); tn.append(np.array([n + 2]))
        a = x["first"][min(g0, G)]
        T.append(x["T"][a:]); te.append(x["te"][a:]); tn.append(n + 3 + x["tt"][a:] - g0)
        C.append(x["C"][g0:]); A.append(x["A"][g0:]); bs.append(x["bs"][g0:]); be.append(x["be"][g0:]); bn.append(n + 3 + np.arange(m - g0))
    c = np.concatenate
    T, te, C, A, bs, be = c(T), c(te), c(C), c(A), c(bs), c(be)
    need(all(np.isfinite(z).all() for z in (T, te, C, A, bs, be)), "finite generators")
    return Items(nodes, np.array([size(z) for z in nodes]), T, te, c(tn).astype(int), C, A, bs, be, c(bn).astype(int), L, np.array(ln))

# ---------------------------------------------------------------- suprema of the forms
def hist(a, X, quick=False):
    """sum of h_i X_i , largest value for history weights L <= h <= H (one row of weights for every age of the set) ;
    quick: one row that bounds the weights of all ages"""
    if quick:
        r = a.h1.dot(pos(X))
        return r if a.L is None else r - a.l1.dot(pos(-X))
    r = a.H.dot(pos(X))
    return r if a.L is None else r - a.L.dot(pos(-X))


def sup_vec(a, Y, quick=False):
    """sup over the late set a of the linear functionals given by the columns of Y"""
    r = a.V.dot(Y).max(0)
    if len(a.W): r = r + pos(a.W.dot(Y).max(0))
    if len(a.Z): x = hist(a, a.Z.dot(Y), quick); r = r + (x if quick else x.max(0))
    if len(a.S): r = r + np.sqrt((a.S.dot(Y) ** 2).sum(0))
    return r


def sup_ball(a, Bm, C, A, beta=None, quick=False):
    """sup over the late set a and the balls C + z A, |z| <= 1 ;
    with beta: over the sections (1 - beta.z) C + z A, |z| <= 1 - beta.z, of the same cones"""
    n, d1 = len(C), d - 1
    Y, Z = Bm.dot(C.T), Bm.dot(A.reshape(-1, A.shape[2]).T)
    if beta is not None:
        b2 = (beta ** 2).sum(1); g2 = 1 / (1 - b2); un = beta / np.maximum(np.sqrt(b2), 1e-300)[:, None]

    def val(M):
        """centre and half width of the range of the functionals given by the rows of M"""
        c, v = M.dot(Y), M.dot(Z).reshape(len(M), n, d1)
        if beta is None: return c, np.sqrt(np.einsum("ijk,ijk->ij", v, v))
        w = v - c[:, :, None] * beta; wp = np.einsum("ijk,jk->ij", w, un)
        return g2 * (c - np.einsum("ijk,jk->ij", v, beta)), np.sqrt(g2 * pos((w ** 2).sum(2) - wp ** 2) + (g2 * wp) ** 2)
    c, q = val(a.V); r = (c + q).max(0)
    if len(a.W): c, q = val(a.W); r = r + pos((c + q).max(0))
    if len(a.Z): c, q = val(a.Z); x = hist(a, c + q, quick); r = r + (x if quick else x.max(0))
    if len(a.S): c, q = val(a.S); r = r + np.sqrt((c ** 2).sum(0)) + np.sqrt((q ** 2).sum(0))
    return r


def open_balls(a, M, C, A, err):
    """balls for which F <= 0 on a x ball is not proved. Last test: the section on which F(v0, .) is constant ;
    a point of the ball is at most 1/(1-|beta|) times smaller than its multiple in the section, so are all errors"""
    j = np.flatnonzero(sup_ball(a, M, C, A, None, True) + err > 0)
    if len(j): j = j[sup_ball(a, M, C[j], A[j]) + err[j] > 0]
    if len(j) and a.v0 is not None:
        y = a.v0.dot(M); f0, fA = C[j].dot(y), A[j].dot(y)
        beta = fA / np.where(f0 < 0, f0, -1.0)[:, None]; b = np.sqrt((beta ** 2).sum(1)); k = (f0 < 0) & (b < 0.95)
        beta[~k] = 0; b[~k] = 0
        j = j[~(k & (sup_ball(a, M, C[j], A[j], beta) + err[j] / (1 - b) * SAFE <= 0))]
    return j


def sup_late(a, b, Bm, err):
    """sup of F over two late sets ; cheap bounds first, the next one only when F + err <= 0 is not yet proved"""
    def one(a, b, Bm, quick):
        sv = lambda X_: sup_vec(a, Bm.dot(X_.T), quick)
        r = sv(b.V).max()
        if len(b.W): r += max(sv(b.W).max(), 0.0)
        if len(b.Z): r += hist(b, sv(b.Z)[:, None], quick).max()
        if len(b.S): r += float(np.sqrt((np.maximum(sv(b.S), sv(-b.S)) ** 2).sum()))
        return r
    for quick in (True, False):
        for x, y, M in ((a, b, Bm), (b, a, Bm.T)):
            r = one(x, y, M, quick)
            if r + err <= 0: return r

    def ex(a, Y):
        r = np.zeros(Y.shape[1])
        if len(a.W): r = r + pos(a.W.dot(Y).max(0))
        if len(a.Z): r = r + hist(a, a.Z.dot(Y)).max(0)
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
        if len(a.Z):
            X = a.Z.dot(Y); P2 = a.H.dot(pos(X)).dot(b.H.T)
            if a.L is not None and b.L is not None: P2 = P2 - a.L.dot(pos(-X)).dot(b.L.T)
            c += P2.max()
    if len(b.S):
        Y = Bm.dot(b.S.T); n = lambda M: np.sqrt((M.dot(Y) ** 2).sum(1))
        if len(a.W): c += n(a.W).max()
        if len(a.Z): c += a.H.dot(n(a.Z)).max()
        if len(a.S): c += float(np.sqrt((a.S.dot(Y) ** 2).sum()))
    return (T + c).max()


CNT = {"pairs": 0}


def scan(P, Q, ch=256, cw=1536):
    """index pairs with (P Q^T)_ij > 0, computed in blocks that fit into the cache"""
    I, J, buf = [], [], np.empty((ch, cw))
    for a in range(0, len(P), ch):
        p = P[a:a + ch]
        for b in range(0, len(Q), cw):
            q = Q[b:b + cw].T
            v = np.dot(p, q, out=buf) if p.shape[0] == ch and q.shape[1] == cw else p.dot(q)
            if v.max() > 0: i, j = np.nonzero(v > 0); I.append(a + i); J.append(b + j)
    return (np.concatenate(I), np.concatenate(J)) if I else ([], [])


def failing(X_, Y_, Bm, ch=128, cw=1024):
    """pairs of generators for which F <= 0 is not proved, as (kind, indices, kind, indices) ; every test contains the bound of the rounding error"""
    aB = abs(Bm) * SAFE; out = []; d1 = d - 1
    CNT["pairs"] += (len(X_.T) + len(X_.C) + len(X_.L)) * (len(Y_.T) + len(Y_.C) + len(Y_.L))

    def add(p, i, q, j):
        if len(i): out.append((p, i, q, j))
    if len(X_.T) and len(Y_.T):                        # value + error of the left vector + error of the right vector as one matrix product
        i, j = scan(np.c_[X_.T, X_.te.dot(aB.dot(Y_.mt)), np.ones(len(X_.T))], np.c_[Bm.dot(Y_.T.T).T, np.ones(len(Y_.T)), Y_.te.dot(X_.mt.dot(aB))])
        add("T", i, "T", j)

    def ball_tail(P_, R_, M, swap):
        n, BX_ = len(P_.C), M.dot(R_.T.T).T; eb, et_ = P_.be.dot(abs(M).dot(R_.mt)) * SAFE, R_.te.dot(P_.mb.dot(abs(M))) * SAFE
        C1, A1 = np.c_[P_.C, eb, np.ones(n)], P_.A
        I, J = [], []
        for b in range(0, len(BX_), cw):
            y = BX_[b:b + cw]; Q = np.c_[y, np.ones(len(y)), et_[b:b + cw]].T; y = y.T
            for a in range(0, n, ch):
                f0 = C1[a:a + ch].dot(Q); v = A1[a:a + ch].reshape(-1, A1.shape[2]).dot(y).reshape(-1, d1, y.shape[1])
                S = np.einsum("ijk,ijk->ik", v, v)
                ok = (f0 < 0) & (S * SAFE < f0 * f0)
                if not ok.all(): i, j = np.nonzero(~ok); I.append(a + i); J.append(b + j)
        if I:
            I, J = np.concatenate(I), np.concatenate(J)
            add("T", J, "B", I) if swap else add("B", I, "T", J)
    if len(X_.C) and len(Y_.T): ball_tail(X_, Y_, Bm, False)
    if len(Y_.C) and len(X_.T): ball_tail(Y_, X_, Bm.T, True)
    if len(X_.C) and len(Y_.C):
        e1, e2 = X_.be.dot(aB.dot(Y_.mb)), Y_.be.dot(X_.mb.dot(aB)); n2 = len(Y_.C); BC, BA = Bm.dot(Y_.C.T), Bm.dot(Y_.A.reshape(-1, Y_.A.shape[2]).T)
        for a in range(0, len(X_.C), ch):
            C, A_ = X_.C[a:a + ch], X_.A[a:a + ch]; n = len(C)
            f0 = C.dot(BC) + e1[a:a + ch, None] + e2[None]
            f2 = C.dot(BA).reshape(n, n2, d1); s2 = np.einsum("ijk,ijk->ij", f2, f2)
            s1, m2, cr = np.zeros_like(f0), np.zeros_like(f0), np.zeros_like(f0)
            for q in range(d1):
                g = A_[:, q].dot(BC); M = A_[:, q].dot(BA).reshape(n, n2, d1)
                s1 += g * g; m2 += np.einsum("ijk,ijk->ij", M, M); cr += g * np.einsum("ijk,ijk->ij", M, f2)
            ph = np.maximum(-f0, 1e-300)               # -F >= ph (1-|f1|/ph)(1-|f2|/ph) - |M + f1 f2^T/ph|
            r = np.sqrt(pos(m2 + 2 * cr / ph + s1 * s2 / ph ** 2) + 1e-12 * (m2 + s1 * s2 / ph ** 2))
            a1, a2 = np.sqrt(s1) * SAFE, np.sqrt(s2) * SAFE
            ok = (f0 < 0) & (a1 < ph) & (a2 < ph) & ((ph - a1) * (ph - a2) >= r * ph * SAFE)
            i, j = np.nonzero(~ok); add("B", a + i, "B", j)

    def late(P_, R_, M, swap):
        BX_, AM = M.dot(R_.T.T), abs(M)
        for i, parts in enumerate(P_.L):
            bt, bb = np.zeros(len(R_.T), bool), np.zeros(len(R_.C), bool)
            for a in parts:
                rM, mM = a.r.dot(AM) * SAFE, a.m.dot(AM) * SAFE
                if len(R_.T):
                    e = (rM.dot(R_.mt) + R_.te.dot(mM)) * SAFE; j = np.flatnonzero(sup_vec(a, BX_, True) + e > 0)
                    if len(j): bt[j[sup_vec(a, BX_[:, j]) + e[j] > 0]] = True
                if len(R_.C): bb[open_balls(a, M, R_.C, R_.A, (rM.dot(R_.mb) + R_.be.dot(mM)) * SAFE)] = True
            for q, b in (("T", bt), ("B", bb)):
                j = np.flatnonzero(b); z = np.full(len(j), i)
                add(q, j, "L", z) if swap else add("L", z, q, j)
    late(X_, Y_, Bm, False); late(Y_, X_, Bm.T, True)
    for i, a in enumerate(X_.L):
        for j, b in enumerate(Y_.L):
            for x, y in itertools.product(a, b):
                e = float(x.r.dot(aB).dot(y.m) + x.m.dot(aB).dot(y.r)) * SAFE
                if sup_late(x, y, Bm, e) + e > 0: add("L", np.array([i]), "L", np.array([j])); break
    return out

# ---------------------------------------------------------------- lower bound : drift of the right edge of the process from a half line
def edge_step(h, W, p):
    """E[displacement of the right edge + h(next window)] for the 2^W windows left of the edge (first bit next to the edge);
    all sites further left are filled.  Every entry is a chain of convex combinations with exact weights p, 1-p, q, 1-q."""
    q = p * (2 - p); red = [h]                         # red[i] = h averaged over its last i bits (new sites with two infected parents)
    for i in range(W): a = red[-1].reshape(-1, 2); red.append((1 - q) * a[:, 0] + q * a[:, 1])
    t = np.empty(1 << (W + 1))                         # function of the new sites b_1 .. b_{W+1} left of the new site next to the edge
    for j in range(1, W + 2): t[1 << (W + 1 - j): 2 << (W + 1 - j)] = red[j - 1] + (0.5 - j)     # b_1 = .. = b_{j-1} = 0, b_j = 1 is the new edge
    t[0] = red[W][0] + (-0.5 - W - 1 / q)              # no infected site up to b_{W+1}
    t = (1 - p) * t + p * (np.repeat(h, 2) + 0.5)      # the new site right of the edge is infected with probability p
    w = np.array([[[1.0, 0.0], [1 - p, p]], [[1 - p, p], [1 - q, q]]])   # w[old, old'][new]
    x = t.reshape(2, -1); t = np.stack([w[1, n, 0] * x[0] + w[1, n, 1] * x[1] for n in (0, 1)]).reshape(-1)
    for m in range(W - 1):
        x = t.reshape(1 << m, 2, 2, -1)
        t = np.stack([np.stack([w[e, n, 0] * x[:, e, 0] + w[e, n, 1] * x[:, e, 1] for n in (0, 1)], 1) for e in (0, 1)], 1).reshape(-1)
    x = t.reshape(-1, 2, 2)
    return np.stack([w[e, 1, 0] * x[:, e, 0] + w[e, 1, 1] * x[:, e, 1] for e in (0, 1)], 1).reshape(-1)


def lower_bound(W, PL, bits, steps):
    """p = PL / 2^bits <= p_c if E[displacement + h(next window)] - h < 0 for some bounded h"""
    p = PL / (1 << bits); need(bits <= 25, "p and p(2-p) are exact")
    h = np.zeros(1 << W)
    for _ in range(steps): h = edge_step(h, W, p); h = h - h[-1]
    drift = float((edge_step(h, W, p) - h).max())
    size = float(abs(h).max()) + W + 4
    err = 8 * (2 * W + 6) * UR * size                  # at most 2 W + 4 combinations of numbers of this size, a few roundings each
    need(size < 1000 and drift + err < 0, f"drift of the right edge {drift}")
    say(f"window {W}: drift of the right edge <= {drift:.2e} (rounding error <= {err:.0e}), p_c >= {PL / (1 << bits)}")
    return Fraction(PL, 1 << bits)

# ---------------------------------------------------------------- side conditions: the cones are invariant
FAM = {(a, c): Family(a, c) for a in (0, 1) for c in (0, 1)}
DEV = {a: Family(a, 0, True) for a in (0, 1)}
NAME = ("right", "left")


def functional(f, what, balls_from, ramps=True):
    """f (on the near states 1..d-1) is >= 0 on all vectors reached by letters 0 : balls from the given time, ramps from t = 1"""
    c = np.zeros(nb); c[1:d] = f; s = float(abs(c).sum())
    for a in (0, 1):
        worst = min(lo_(RB[a][t].dot(c)) / abs(RB[a][t]).max() for t in range(balls_from - a if balls_from else 0, TB)) / s
        need(worst > 1e-12, what + " (balls)")
        sets = [DEV[a].data(())["B"][0]]
        if ramps:
            r = min((GR[t][:, :nb].dot(c) / abs(GR[t][:, :nb]).max(1)).min() for t in range(1, G)) / s
            need(r > 1e-12, what + " (ramps)"); worst = min(worst, r); sets.append(DEV[a].data(())["R"][0])
        for x in sets:
            v = (sup_vec(x, -c[:, None])[0] + s * x.err) / x.size / s
            need(v < -1e-12, what + " (late)"); worst = min(worst, -v)
        say(f"{what}, {NAME[a]}: worst relative value {worst:.1e}")


bf = fl(bl, S1)
functional(bf[1:], "chain input >= 0", 0)
need(lo_(Qf[1].dot(bf)) > 1e-12 * float(abs(bf).sum()) * abs(Qf[1]).max(), "chain input of the first letter on the left")
functional(fl(NN[0][1:, 0], S1), "vacuum gain >= 0", ta)
functional(lf[1:], "near l-mass >= 0", TB - U - 2, ramps=False)

LZ = np.diag(np.r_[1.0, -np.ones(d - 1)])
for a in (0, 1):
    qi = Qi[a]; qn = float(np.sqrt((qi ** 2).sum())); wd = lambda t: word((1,), "R" if a == 0 else ("L0" if t else "L1"))
    depth = lambda M: M.dot(qi)[:, 0] - np.sqrt((M.dot(qi)[:, 1:] ** 2).sum(1))    # > 0 inside the cone
    worst = 1e9
    for t in range(TA):                                 # images of the ball after t zeros and a one : S-lemma
        b, r = prod(GB[a][t], wd(t))
        M = b[:, :d].dot(qi); s = float((M ** 2).sum()); M = M / np.sqrt(s)
        e = 1e-9 + 10 * qn * float(np.sqrt((r ** 2).sum())) / np.sqrt(s)
        S = M.dot(LZ).dot(M.T); lo, hi = 0.0, 1.0
        val = lambda x: float(np.linalg.eigvalsh(S - x * LZ)[0])
        for _ in range(60):
            x, y = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
            if val(x) < val(y): lo = x
            else: hi = y
        x = (lo + hi) / 2; worst = min(worst, val(x) - e)
        try: np.linalg.cholesky(S - x * LZ - e * np.eye(d))
        except np.linalg.LinAlgError: need(False, f"{NAME[a]} ball image after {t} zeros and a one ({val(x):.1e}, error {e:.1e})")
        need(depth(b[:1, :d])[0] > 0, "orientation")
    say(f"{NAME[a]} cone of near vectors is invariant (balls), worst eigenvalue {worst:.1e}")
    worst = 1e9
    for t in range(G):
        b, r = prod(GR[t], wd(t)); q = np.sqrt((b[:, :d] ** 2).sum(1))
        v = (depth(b[:, :d]) - 10 * qn * r[:, :d].max(1)) / (q * qn); worst = min(worst, v.min())
        need(v.min() > 1e-10, f"{NAME[a]} ramp images after {t} zeros and a one")
    gd = lambda M: -depth(M[:, :d])
    for x in "RB":
        for z in FAM[a, 1].data((1,))[x]:
            v = gd(z.V).max()
            if len(z.W): v += max(gd(z.W).max(), 0.0)
            if len(z.Z): v += hist(z, gd(z.Z)[:, None]).max()
            if len(z.S): v += float(np.sqrt((np.maximum(gd(z.S), gd(-z.S)) ** 2).sum()))
            v = (v + 10 * qn * z.err) / (z.size * qn); worst = min(worst, -v)
            need(v < -1e-10, "late images in the cone")
    v = FAM[a, 1].data((1,))["V"][:, :d]; need(depth(v)[0] > 1e-9 * qn, "vacuum followed by a one is in the cone")
    say(f"{NAME[a]} cone of near vectors is invariant (ramps, late sets), worst depth {worst:.1e}")

# ---------------------------------------------------------------- the inequalities
show = lambda nd: f"{nd[0]}|" + "".join(map(str, nd[1]))


def zeros(nd):
    """number of zeros at the end of the past (long runs and the vacuum: at least G)"""
    t, sg = nd
    if sg: return next(n for n in range(len(sg)) if sg[-1 - n])
    return G if isinstance(t, str) else t


def refine(name, FP, FQ, X_, Y_, Bm, lev, hist):
    """F <= 0 on all pairs: split the larger set of every open pair ; only the generators of the other set that are still open are tested again"""
    bad = failing(X_, Y_, Bm)
    if not bad: return
    need(lev < 40, name + ": no convergence")
    while len(hist) <= lev: hist.append(0)
    hist[lev] += sum(len(b[1]) for b in bad)
    left_, right_ = {}, {}                             # left_[set of X_] = generators of Y_ to test against its parts
    for p, i, q, j in bad:
        a, b = X_.own[p][i], Y_.own[q][j]
        z = X_.sz[a] <= Y_.sz[b]
        w = np.minimum(X_.sz[a], Y_.sz[b]) >= BIG
        if w.any(): need(False, f"{name}: {show(X_.nodes[a[w][0]])} , {show(Y_.nodes[b[w][0]])}")
        for u_ in np.unique(a[z]): left_.setdefault(u_, {}).setdefault(q, []).append(j[z][a[z] == u_])
        for u_ in np.unique(b[~z]): right_.setdefault(u_, {}).setdefault(p, []).append(i[~z][b[~z] == u_])
    pack = lambda s: {q: np.unique(np.concatenate(v)) for q, v in s.items()}
    for a, s in left_.items(): refine(name, FP, FQ, FP.kids(X_.nodes[a]), Y_.take(pack(s)), Bm, lev + 1, hist)
    for b, s in right_.items(): refine(name, FP, FQ, X_.take(pack(s)), FQ.kids(Y_.nodes[b]), Bm, lev + 1, hist)


def verify(name, Bm, FP, FQ, n0, gmin=0):
    """F <= 0 for all pairs of pasts ; gmin > 0: only for zeros that belong to a run of at least gmin zeros"""
    X_, Y_, hist, c0 = FP.start(n0), FQ.start(n0), [], CNT["pairs"]
    zx, zy = (np.array([min(zeros(x), gmin) for x in Z.nodes]) for Z in (X_, Y_))
    for z in np.unique(zx):
        sel = zy >= gmin - 1 - z
        if sel.any(): refine(name, FP, FQ, X_.part(zx == z), Y_.part(sel), Bm, 0, hist)
    say(f"form {name}: F <= 0 ; {len(X_.nodes)} x {len(Y_.nodes)} start sets, {(CNT['pairs'] - c0) / 1e6:.1f} million pairs of generators, open pairs by level {hist}")


LONG = ((0, 0, 0), (0, 0, 1), (1, 0, 0))               # letters of runs with more than GS zeros
for tri in TRI:
    dev = tri == (0, 0, 0)
    verify("".join(map(str, tri)), FORM[tri], DEV[1] if dev else FAM[1, tri[0]], DEV[0] if dev else FAM[0, tri[2]], N1, GS + 1 if tri in LONG else 0)
FAM.clear(); DEV.clear()
for g in range(2, GS + 1): verify(f"gap {g}", GAP[g], Family(1, 1, False, kc + g - 1), Family(0, 1, False, kc + g - 1), D["N2"])
say(f"all checks passed, {CNT['pairs'] / 1e6:.0f} million pairs of generators ; p_c <= {PC}")
PL = lower_bound(*D["low"])
print(json.dumps({"interval": [str(PL), str(PC)]}))
