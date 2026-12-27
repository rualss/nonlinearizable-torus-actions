# Two stabilizations of the Russell cubic

## 1. The marked isomorphism

Let $k$ be a field of characteristic zero and write

$$
R_q=k[t,x,y,z]/(x+x^2y+z^2+t^q).
$$

For a $k$-algebra $A$, let $A^{[m]}$ denote the polynomial extension by $m$ independent variables.

**Theorem.** For every positive odd $q$ there is an isomorphism
$$
\phi:R_1^{[2]}\longrightarrow R_q^{[2]}
\quad\text{over }k[t]
$$
such that $\phi(x)-x,\ \phi(y)-y,\ \phi(z)-z$ belong to $tR_q^{[2]}$. These congruences hold in the entire double cylinder. In particular at $q=3$, $k=\mathbb C$, the Russell cubic times the affine plane is isomorphic to affine five-space.

The [explicit congruences](../../KorasRussell/Stabilization/Family.lean#L26), [equivalence of line algebras](../../KorasRussell/Stabilization/Family.lean#L36) and [Russell cubic](../../KorasRussell/Stabilization/Family.lean#L77) are unconditional Lean results. The [direct presentation tests](../../verification/Presentations.lean) check the marked assertion on the literal complex quotient. The proof constructs algebra equivalences, using existence arguments for approximating polynomials and a module basis. It gives no practical degree bound for the resulting coordinates.

This note follows the argument of cycle 7, §§1–21, with three changes. We use a lower shear for which the new scalar has a square multiplier, a monic quartic for the integral estimates, and finite-order representatives for the final gluing. The argument for the hypersurface exponent $d$ appears in §10.

## 2. A chart off the parameter divisor

Fix positive integers $j,m,e$ with $m+j=2e$ and set

$$
n=m+2e,\qquad A=t^m,\quad b=t^e,\quad c=t^j,\qquad
Ac=b^2,\quad Ab^2=t^n .
$$

Write $K=k[t,t^{-1}]$, $\delta=t^n$ and consider the traceless matrix
$$
N=\begin{pmatrix}D&X\\V&-D\end{pmatrix},
\qquad D^2+XV=-\delta .
$$

In $R_n[1/t][u,w]$, put $X=x$, $D=z+xu$, $V=1+xy-2zu-xu^2$ and
$$
h=\frac{-2u-3xyu-zy+3zu^2+xu^3}{2\delta}.
$$
The second scalar $w$ is unchanged. With $a=(2\delta)^{-1}$ the inverse is
$$
u=Xh+aD(V-1),\quad z=D-Xu,\qquad
y=-2aV(V-1)+2Dh-u^2 .
$$
Both compositions are identities over any commutative ring in which $2\delta$ is invertible. This [chart calculation](../../KorasRussell/Quadrics/Chart.lean) avoids dividing by $x$.

We evaluate all five entries at $u=w=0$ in $\mathcal D=\widehat R_n[1/t]$, where the completion is taken before localization. In the actual localized cylinder we require the matrix equation and generation over $K$. For either parameter power $t^n$ or $c$, call a point **attainable** if it is in the closure of the resulting five-tuples of values. A basis of neighbourhoods of zero in $\mathcal D$ is $t^i\widehat R_n$ for $i\ge0$. This is a ring topology since every element has a finite pole.

The [closure argument](../../KorasRussell/Approximation/Reach.lean#L168) permits replacing one scalar by its sum with any limit of polynomials in the retained entries over $K$. It also permits conjugation by an upper or lower unipotent matrix with a coefficient obtained this way from entries that remain unchanged. The proof fixes a polynomial operation first. By continuity it preserves the closure. Closedness then permits a limit of values of such operations. This order matters when the degrees and poles of the approximants grow.

For a column $v$ put $L(v)=vv^{\mathsf T}\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. Conjugation by $1+\lambda L(v)$ preserves $v^{\mathsf T}\begin{pmatrix}0&1\\-1&0\end{pmatrix}Nv$ when $v$ is formed from the two fixed scalars. The inverse uses $-\lambda$. Thus the [transvection](../../KorasRussell/Approximation/MatrixMoves.lean) may depend on this pairing as well.

## 3. The ends of the path

Choose $X,Y,Z\in\widehat R_n$ congruent to $x,y,z$ modulo $t$, with $Z=z$ and $X+X^2Y+Z^2=0$. One may also prescribe $X+X^2Y+Z^2=-c$. Indeed the variation $(1-2xy,4y^2)$ of $(x,y)$ has derivative $(1+2xy)(1-2xy)+4x^2y^2=1$ in the equation. [Hensel's lemma](../../KorasRussell/Approximation/Hensel.lean) in this single direction gives both lifts.

Use the central lift, and put
$$
V=1+XY,\quad H=ZY,\quad J=XY^2,\qquad
B=\begin{pmatrix}Z&X\\V&-Z\end{pmatrix},\qquad
M=\begin{pmatrix}H&V\\J&-H\end{pmatrix}.
$$
Here $B^2=M^2=0$, $BM+MB=1$. The [matrix path](../../KorasRussell/Transport/Surface.lean) is
$$
N(s)=(A+s^2)B-b^2M+bs(BM-MB).
$$
It satisfies $N(s)^2=-Ab^2\,1$. Its value at $1$ reduces to $B$ and $N(0)/A=B-cM$ has square $-c\,1$.

Two integral matrices on the same quadric reducing to $B$ can be connected by elementary conjugations. Indeed $N_2 F+F N_1$ intertwines them, where $F=\begin{pmatrix}0&1\\-Y&0\end{pmatrix}$. This matrix reduces to the identity. Normalize its determinant by an inverse square root congruent to one. Its upper left entry is a unit. The [elementary factorization](../../KorasRussell/Quadrics/Conjugation.lean) has coefficients of constant reduction. At each step the matrix and $Y$ still generate the residue algebra, so the remaining scalar can be used to hold the coefficient. Approximation modulo $t$ iterates to approximation to every order by subtracting an approximation, dividing the remainder by $t$ and repeating.

At the input the chart recovers all three original coordinates using its first scalar. Put $Y$ in the second scalar and perform the preceding conjugations. The [entry step](../../KorasRussell/Transport/Ends.lean#L34) gives $N(1)$ with scalars $Y$ and an arbitrary second value. At the output, once we have $B-cM$ and the scalar $Y$, the same argument gives the matrix of the prescribed lift for $-c$ and the scalar required by the inverse chart. The [exit step](../../KorasRussell/Transport/Ends.lean#L75) is therefore reduced to recovering $Y$ during the matrix transition.

## 4. A smaller algebra and an input conductor

Work temporarily in $L=K[X,Z,V,H,J]$ with the topology given by powers of $t$ times $L_0=k[t,X,Z,V,H,J]$. The [inclusion into the localized completion](../../KorasRussell/Transport/Subring.lean) is continuous. We do not assume $Y\in L$. We use
$$
XV=-Z^2,\quad ZH=V(1-V),\quad XJ=(V-1)^2,\quad
XH=Z(V-1),\quad ZJ=H(V-1),\quad H^2=-VJ .
$$

**Input density.** The entries $D_1,a_1,W_1$ of $N(1)$ together with $Z$ generate a dense $K$-algebra in $L$.

Let $S$ be its closure. Direct calculation gives
$$
(D_1-b)X=(a_1+b^2)Z,\qquad
(1+A)X^2+(2bZ-a_1)X+b^2Z^2=0.
$$
The entries of $N(1)$ successively recover $V,H,J$ after adjoining $X$. Multiplication by $1+A$ reflects membership in $S$ by truncated geometric sums. Hence $(D_1-b)L\subseteq S$. The [general conductor argument](../../KorasRussell/Approximation/Conductor.lean) applies even when the displayed quadratic is not monic.

Modulo this conductor we have $(a_1+b^2)Z=(a_1+b^2)H=0$ and $2bV=(1+A)Z-b^2H$. Consequently $(a_1+b^2)V=0$. Writing $w=Z/b$ gives
$$
V^2-(1+2w)V+(1+A)w^2=0 .
$$
The image of $w$ is integral in the image of $L_0$, since $(1+A)w=2V+bH$ and $w$ has finite pole. Modulo $t$ we have $w=2V$ and $V^2=V$. Start with $w/2$ and subtract the quadratic times $-1+w/3$ at each iteration. The error acquires at least one order per step. This recovers $V$ to arbitrary precision modulo the conductor, hence in $S$, and the displayed entries recover the other generators. See [input density](../../KorasRussell/Transport/InputDensity.lean#L95).

The conclusion persists when $Z$ is replaced by $Z+\mu\zeta+\mu^2s$ for fixed $\zeta,s\in L$ and $\mu=t^l$ with $l$ sufficiently large. It suffices to approximate the five generators to order one inside $L_0$. The [limit algebra](../../KorasRussell/Approximation/Limits.lean) of sequences of observations is closed by diagonal selection. Approximation of the finitely many generators to order one therefore holds simultaneously at every sufficiently large index.

## 5. Two transvections and one lower shear

Write $N(V)=\begin{pmatrix}D&a\\W&-D\end{pmatrix}$. The central identities are
$$
a=AX-(Z-b)^2 V,\quad f=\frac{Z-2b}{b^2}V,\quad
G=\frac{(Z-b)^2}{b^2},\qquad
q=V+fZ=GV=\frac{AX-a}{b^2}.
$$
For $v_1=(X,-Z)^{\mathsf T}$ and $v_2=(Z,V)^{\mathsf T}$ one has $L(v_1)=XB$ and $L(v_2)=-VB$. The [first conjugation](../../KorasRussell/Transport/Shifts.lean) by $1-YL(v_1)/b$ takes $N(1)$ to $N(V)$. Follow it by the lower shear $G_f=\begin{pmatrix}1&0\\f&1\end{pmatrix}$ and change the scalars from $(X,Z)$ to $(Z,q)$. This is an invertible affine operation over the upper entry $a$, since $A/b^2$ is a unit. The last conjugation by $1-L(G_fv_2)/b$ gives $G_f N(0)G_f^{-1}$. Divide the matrix by $A$ to change the parameter to $c$.

These central formulas alone do not show that the coefficients are available. The next steps realize them with the same two scalars throughout.

## 6. Interpolation of the middle coefficient

Choose paths $P_1=X+\mu\xi+\mu^2r$ and $P_2=Z+\mu\zeta+\mu^2s$ with $\xi=Y/b^2+u$ and $u,\zeta,r,s\in L$. Write $P_2$ in the second scalar and use input density to obtain $P_1$ by rescaling and shifting the first. Define
$$
Q=W_1P_1^2+2D_1P_1P_2-a_1P_2^2+b^2P_1,\qquad \lambda=-Q/(b\mu).
$$
At $\mu=0$, $Q$ vanishes. Its linear coefficient is $d_1\xi+d_2\zeta$ where
$$
d_1=b^2(2V-1)-2bZ,\qquad d_2=2bX+2b^2Z .
$$

This row generates the unit ideal of $L$. In fact $d_1X+d_2Z=-b^2 X$ first puts $X$, then $Z$, then $2V-1$ in the ideal. Use $XJ=(V-1)^2$. As $Y(1-d_1/b^2)=-2J+2H/b$, we can arrange $\dot Q=Y$. Dots denote coefficients of $\mu$. The [first transvection](../../KorasRussell/Transport/Perturbation.lean) uses $1+\lambda L((P_1,-P_2)^{\mathsf T})$, with allowable parameter by §2. Its central value is the required first conjugation.

Let $D_\mu,a_\mu$ be the new diagonal and upper entries. Put
$$
R_\mu=P_1a_\mu-AP_1^2-P_2^2(P_2-b)^2,\qquad
K_\mu=P_1D_\mu-a_\mu P_2+bP_2(P_2-b).
$$
Both constant terms vanish. The [determinant identity](../../KorasRussell/Transport/SecondInvariant.lean)
$$
b^2R_\mu=a_\mu Q+K_\mu(K_\mu-2bP_2(P_2-b))
$$
implies, with superscript $0$ denoting $r=s=0$,
$$
\dot R^0=A(V-1)/b^2+(Z-b)h,\qquad
\dot R=\dot R^0-2X^2 Z(Z-b)(d_1r+d_2s).
$$
The [variation calculation](../../KorasRussell/Transport/Variation.lean) gives $h$ explicitly.

Choose $N\ge12$ so large that $Z^N h\in K[X,Z,V]$. This is possible since $Z^2Y=V(1-V)$. Put $\kappa=-b^{1-N}/A$. Then $f-\kappa Z^N\dot R^0=-1/b+(Z-b)h_1$ with $h_1\in K[X,Z,V]$. In this last ring approximate $h_1$ modulo $Z^{N+5}$ by a polynomial in $a,X,Z$. Indeed $(AX-a)/b^2=(1-Z/b)^2V$, so a finite geometric iteration suffices. The resulting error has the factor $(Z-b)Z^{N+5}$. Since $Z^4=X^2 V^2$, the unimodular row gives $r,s\in L$ absorbing this error exactly. We obtain
$$
f=p(a,X,Z)+\kappa Z^N\dot R.
$$
See [interpolation](../../KorasRussell/Transport/Match.lean) and [the choice of the coefficients](../../KorasRussell/Transport/Choose.lean). Use the actual lower shear with parameter
$$
f_\mu=p(a_\mu,P_1,P_2)+\kappa P_2^N R_\mu/\mu .
$$
Its arguments are unchanged by this shear. The [remaining operations](../../KorasRussell/Transport/Sequence.lean) follow §5 with $q_\mu=(AP_1-a_\mu)/b^2$. They yield a matrix $\mathcal N_\mu$ with scalars $P_2,q_\mu$.

## 7. A quartic at the output

Write $D,U,W$ for the entries of $\mathcal N_0=G_f(B-cM)G_f^{-1}$. Then
$$
U=X-cV,\quad D=Z-cH-fU,\quad E=c+GU,\quad
cV^2+UV+Z^2=0,\quad EV+DZ=0 .
$$
The closed algebra generated by $D,U,W,Z$ over $K$ contains $EL$, since adjoining $V$ recovers every generator and $c$ is invertible. To recover $V$ modulo $E$ put $r=Z^2/c$ and $L_1=AG$. In the quotient
$$
G(V^2+r)=V,\qquad (L_1-A-r)^2=4Ar .
$$
Eliminating $L_1$ gives the [monic quartic](../../KorasRussell/Transport/Quartic.lean#L24) for $w=V^2+r$,
$$
w^4-2(A+V^2)w^3+((A+V^2)^2-2AV)w^2
 -2AV(A-V^2)w+(AV)^2=0.
$$
Thus the algebra $T$ obtained by adjoining $r,L_1$ to the image of $L_0$ is finite. A [uniform loss of precision](../../KorasRussell/Approximation/Finite.lean) suffices to return from $T$ to that image. Choose a finite set of module generators and clear their denominators together.

Modulo each prime of $T$ containing $t$, the equations give $V(V-1)^2=0$, $L_1=r$ and $r(V^2+r)=0$. Hence $(V,r)$ is one of $(0,0),(1,0),(1,-1)$. Choose $h>0$ with $Gc^h$ divisible by $t$ in $T$. Then $I=G(1+r)^{2h}$ belongs to $T$ and has respective residues $0,1,0$. Indeed $G(1-V^2)^{2h}$ is divisible by $t$ by $(V-1)^2=XJ$, $X=U+cV$ and $GU=-c$. In the remaining difference use
$$
(1+r)^{2h}-(1-V^2)^{2h}
 =\big((1+r)^h-(1-V^2)^h\big)\big((1+r)^h+(1-V^2)^h\big).
$$
The first factor is divisible by $V^2+r$. Multiplication by $G$ replaces this divisor by $V$. This [indicator calculation](../../KorasRussell/Transport/Indicator.lean) does not require the quotient to be reduced.

Set
$$
v_0=I-L_1,\qquad F=(2I-1)(1+r)^{2h}-A/2,\qquad \ell=GF/c .
$$
Both $c\ell=(2I-1)I-L_1/2$ and $U\ell=-F$ lie in $T$. On the three residues, $v_0=V$ and $\ell(2cV+U)=1$. Iterating $v\mapsto v-\ell(cv^2+Uv+Z^2)$ therefore recovers $V$. More precisely the errors lie in successive powers of the ideal generated by the initial and linear errors. A power of this two-generated ideal lies in $tT$. This proves [output density](../../KorasRussell/Transport/OutputDensity.lean#L59). The same small linear error gives $\alpha,\beta\in L$ with
$$
\alpha E^2+\beta(2cV+U)\in1+tL_0 .
$$
Indeed, a sufficiently high power of $1-\ell(2cV+U)$ is small modulo $E$. Subtract that power from one and then square the resulting Bézout identity.

## 8. Recovering Y

Write $D_\mu',U_\mu,W_\mu$ for the three output entries and let $G_\mu=(P_2-b)^2/b^2$, $E_\mu=c+G_\mu U_\mu$. A coefficient is controlled if its products by $X,Z,V-1$ all lie in $L$. In particular $Y$ is controlled. All matrix entries have constant terms in $L$ and controlled first variations. For the first transvection, $X\dot\lambda\in L$ by $XY^2=J$. For the lower shear, every coefficient of $R_\mu$ becomes a member of $L$ after multiplication by $Z^9$. This [uniform bound](../../KorasRussell/Transport/Higher.lean) follows by counting the factors of $Y$ in the polynomial path. The factor $P_2^N$ therefore controls both required coefficients of $P_2^N R_\mu/\mu$. In the last transvection every extra term in the upper entry has a factor $P_2$, with $\dot P_2\in L$. Consequently
$$
\dot U-\dot a/A\in L,\qquad
\dot q+\dot U/c-AY/b^4\in L .
$$
This is the [first-order cancellation](../../KorasRussell/Transport/Release.lean).

Compare with $v_\mu=V-(U_\mu-U)/c$. The two defects
$$
E_\mu(E_\mu v_\mu+D_\mu' P_2),\qquad
c v_\mu^2+U_\mu v_\mu+P_2^2
$$
vanish at zero and their first variations are in $L$. In the first expression the extra factor $E$ sends controlled coefficients into $L$. In the second the contribution of $\dot U$ is $-X\dot U/c$. Also $q_\mu-G_\mu v_\mu$ has first variation $AY/b^4$ modulo $L$.

Here is how the [prediction](../../KorasRussell/Transport/Predictor.lean#L74) uses these estimates. At index $i$ take $\mu=t^i$ and use the closed algebra generated by the moving observations $D_\mu',U_\mu,W_\mu,P_2$. The algebra of limits of sequences drawn from these algebras contains $L$ by output density. Approximate $V,\alpha,\beta$ and the linear coefficient of the combined defect by such sequences. Starting at the approximation to $V$, subtract the combined defect with the approximated multipliers and add $\mu$ times the approximating linear coefficient. The resulting quadratic update has defect $o(\mu)$ at $v_\mu$ and linear error coefficient of positive order. The [finite contraction estimate](../../KorasRussell/Approximation/Contraction.lean) shows that $2i$ iterations give an observable $v_i^*$ with $(v_i^*-v_\mu)/\mu\to0$.

Subtract $G_\mu v_i^*$ and a suitable $\mu$ times an observable correction from $q_\mu$, divide by $\mu$, and pass to the limit. The resulting scalar is $AY/b^4$. Rescale to obtain $Y$. With $U,Z,Y$ available, use $(1-cY)X=U+c$ to recover $X$ by geometric approximation, then $V$ and $f$. Undo the lower shear. This [releases the missing coordinate](../../KorasRussell/Transport/FreeScalar.lean) and gives $B-cM$ with scalars $Z,Y$.

## 9. Extraction and gluing

The inverse chart is continuous. Its three required values lie in prescribed open residue classes. Thus one actual generating frame meets all three conditions. The [intersection calculation](../../KorasRussell/Stabilization/Completion.lean) for the localized completion makes its zero-section values integral in $R_n$. Clear denominators in the two scalar values by a common rescaling. Dilate the input free variables by a high power of $t$ to put every nonconstant term in $tR_n^{[2]}$. This gives the [integral step](../../KorasRussell/Stabilization/Clear.lean#L115) from $R_j^{[2]}$ to $R_n^{[2]}$ with generation after localization.

For $n\equiv3\bmod 4$, take $j=1$. The source is polynomial over $k$ since $t=-x-x^2y-z^2$. The [closed-fibre identification](../../KorasRussell/Stabilization/Fibre.lean) and the [finite-order gluing theorem](Gluing.md) give the global equivalence. For $n>1$ with $n\equiv1\bmod4$, take $j=3$ and precompose with the already globalized case $1\to3$. The full congruence in the two free variables is what makes this composition possible. The identity handles $n=1$. See [the complete construction](../../KorasRussell/Transport/Transition.lean#L43). The [punctured comparison](../../KorasRussell/Stabilization/Family.lean#L47) and [localization of any cleared transition](../../KorasRussell/Stabilization/Family.lean#L90) are also formalized.

## 10. Changing the modification exponent

For $d\ge2$ write $R_{q,d}=k[t,x,y,z]/(x+x^dy+z^2+t^q)$. The [one-variable comparison](Cylinders.md) with $d=2$, followed by adjoining a second variable, yields $R_{q,d}^{[2]}\simeq k^{[5]}$. This step need not preserve $t$. For $q\ge3$ odd, the unstabilized rings are nonpolynomial. Thus there is a [common threshold](../../KorasRussell/Stabilization/Family.lean#L117) $s_q\in\{1,2\}$ such that, for every $d\ge2$ and $m\ge0$,
$$
R_{q,d}^{[m]}\simeq k^{[m+3]}\quad\Longleftrightarrow\quad m\ge s_q .
$$
The proof leaves the choice between one and two open. In particular it does not decide whether the one-variable cylinder over the Russell cubic is affine four-space.
