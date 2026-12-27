# A polynomial pair and cancellation on its open chart

## 1. The marked functions

Let $m\ge 2$, let $k$ be a field of characteristic zero, and let
$F\in k[U]$ be nonzero. A polynomial $P(X,U)$ divisible by $X$ can be
written as $XG(X,U)$ with $G$ arbitrary. In $B=k[x,y,z]$ put

$$
u=xz-y^m,\qquad f=F(u),\qquad S=xG(x,u)+fy.
$$

Put $\Delta_m(s,t)=\sum_{i=0}^{m-1}s^i t^{m-1-i}$ and define

$$
v=f^m z+G(x,u)\Delta_m(S,fy).
$$

Then $xv=S^m+uf^m$ since
$(S-fy)\Delta_m(S,fy)=S^m-(fy)^m$. This description includes the case
$F(U)=U^a$ and $P(X,0)=X^r$. The
[definition](../../KorasRussell/RelativeCancellation/Model.lean) and
[polynomial identity](../../KorasRussell/RelativeCancellation/PolynomialPair.lean)
also work over arbitrary commutative rings and natural exponents.

## 2. Open chart

Write $R=k[U,V,1/(F(U)V)]$. There is an isomorphism

$$
R[T]\longrightarrow B[1/(fv)]
$$

sending $U,V,T$ to $u,v,S$. To see this in the opposite direction set

$$
x'=\frac{T^m+UF(U)^m}{V},\quad
y'=\frac{T-x'G(x',U)}{F(U)},\quad
z'=\frac{V-G(x',U)\Delta_m(T,F(U)y')}{F(U)^m}.
$$

With $U$ temporarily independent, the polynomial identity of §1 still
gives
$x'V=T^m+(x'z'-(y')^m)F(U)^m$. Hence $x'z'-(y')^m=U$.
The formulas also show uniqueness because each division uses a unit.
Thus the two homomorphisms are inverse, including over points where
$x'=0$. Both composites are checked in
[Model.pairChart](../../KorasRussell/RelativeCancellation/Chart.lean).

## 3. Cancellation after this localization

Let $A$ be a commutative $k$-algebra and assume a cylinder equivalence

$$
\phi:B[l_1,\ldots,l_n]\simeq A[s_1,\ldots,s_n]
$$

over $k$ with $\phi(u)=a,\ \phi(v)=b$ for specified $a,b\in A$.
Then there is a $k$-algebra isomorphism

$$
R[T]\simeq A[1/(F(a)b)]
$$

carrying $U,V$ to $a,b$. The chosen image of $T$ in this assertion
need not be $\phi(S)$.

Indeed, [localize the cylinder equivalence](../../KorasRussell/RelativeCancellation/LocalizeCylinder.lean)
using the common denominator. The chart from §2 gives an equivalence
between the polynomial cylinders on the two displayed algebras. Since
$\phi$ respects the marked functions, this equivalence is over $R$.
The ring $R$ is a localization of a polynomial ring over a field and
is a factorial domain. Apply [relative line cancellation](RelativeLine.md).
The formal result is
[Model.openCancellation](../../KorasRussell/RelativeCancellation/OpenCancellation.lean).
The [independent statements](../../Statements/PolynomialPair.lean) include
the two marked equations in both conclusions. The Lean proof also covers
$n=0$ and all natural values of $m$.

This proves the open-chart assertions used in cycle 9, *Relative cancellation
for a nonhomogeneous pair*, §§2–3, and their generalization in cycle 10,
*Relative cancellation for two triangular transformations over an axis*,
§§1 and 3. The global assertion that $A$ is a polynomial algebra over $k$
requires further control along $F(a)b=0$.
