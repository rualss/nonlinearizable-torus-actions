# Changing the modification exponent on a one-variable cylinder

## Theorems

Let $k$ be a field of characteristic zero. For positive integers $p,q$ put
$H(z,t)=z^p+t^q$ and
$$
R_d=k[x,y,z,t]/(x+x^d y+H(z,t)).
$$
For any $d,e\ge 2$ there is a $k$-algebra isomorphism
$$
R_d[s] \longrightarrow R_e[S]
$$
that sends the class of $x$ to the class of $x$. Equivalently, the cylinders
are isomorphic over $\mathbb A^1_x$. Indeed, an algebra homomorphism
preserving $x$ commutes with the structure homomorphisms from $k[x]$.

The isomorphism works without coprimality or distinctness of $p,q$. For
$p,q\ge 2$ coprime and $d\ne e$ the original rings $R_d$ and $R_e$
are nonisomorphic as $k$-algebras, even if $x$ is allowed to move.
Taking $k=\mathbb C$ gives the assertion for the Koras–Russell family.
These results do not determine whether its common cylinder is affine
four-space.

The combined Lean theorem is
[`KorasRussell.cylinderCancellationFailure`](../../KorasRussell/Cylinders/Cancellation.lean#L19).
The absolute non-isomorphism is
[`KorasRussell.baseNotIsomorphic`](../../KorasRussell/Cylinders/Bases/Separation.lean#L67).
The more general one-cylinder statement is
[`KorasRussell.cylinderEquivExists`](../../KorasRussell/Cylinders/Equivalence.lean#L120).
The same file defines `cylinderEquiv` and proves `cylinderEquiv_x`.
The [reference statement](../../Statements/Cylinders.lean) is checked against
the public theorem by Lake Comparator. The [line-algebra version](../../KorasRussell/Cylinders/Stabilization.lean#L96) uses the two specified structure maps.

## 1. Polynomial shears

We give a finite proof following the symmetric shear construction of the
sixth research cycle, *Cylinders over Koras–Russell threefolds of the first
kind*, §§20–23. A polynomial interpolation argument below replaces the
second-order operator calculation. It avoids formal power series.

Write $P=(y,z,t)$ and abbreviate $H(P)=H(z,t)$. On a pair $(y,r)$ apply
the following shears in the displayed order, always using the current
coordinates on the right.
$$
\begin{aligned}
(y,r)&\mapsto(y,r)+u(y+r)^2(1,-1),\\
(y,r)&\mapsto(y,r)+u(y-r)^2(1,1),\\
(y,r)&\mapsto(y,r)-2ur^2(1,0).
\end{aligned}
$$
In each shear the polynomial multiplying the direction is invariant.
Thus the inverse uses the opposite parameter. For $a=1/(4p)$ and
$b=1/(4q)$ let $F_v$ perform the three shears on $(y,z)$ at $u=av$
and then on $(y,t)$ at $u=bv$. Set
$$
\Theta_v=F_{-v}^{-1}\circ F_v .
$$
These are polynomial transformations of the entire triple with
$\Theta_{-v}=\Theta_v^{-1}$. They commute with every change of coefficient
ring preserving the chosen scalars. The formal identities are in
[Shears.lean](../../KorasRussell/Cylinders/Shears.lean).

If $u^2=0$, the three shears on one pair give
$(y+2uy^2,r(1-4uy))$. For $v^2=0$ the change of $y$ in the first
pair does not affect the first-order term in the second pair. Raising the
two scaled coordinates to their respective powers therefore gives
$$
H(F_v P)=(1-vy)H(P).
$$
Applying this identity in the quotient by $(v^2)$ shows that the error
$E(v,P)=H(F_v P)-(1-vy)H(P)$ is divisible by $v^2$ in any of the rings
under consideration.

## 2. Interpolation on the second thickening

Work in a commutative $k$-algebra where $v^3=0$. Let
$Q=\Theta_v P$. Reduction modulo $v$ gives $Q=P+vD$ for some triple $D$.
With a free indeterminate $W$, apply the divisibility just proved in the
polynomial ring to obtain
$$
 E(v-2W,P+WD)=(v-2W)^2 B(W).
$$
The values at $W=0$ and $W=v$ agree because $B(v)-B(0)$ is divisible by
$v$. Consequently $E(v,P)=E(-v,Q)$. Since $F_v P=F_{-v}Q$, we obtain
$$
 (1+vQ_y)H(Q)=(1-vy)H(P).
$$
Assume also $v^2 H(P)=0$. Then $(1-2vy)H(P)$ satisfies the same equation
as $H(Q)$ because $Q_y-y$ is divisible by $v$. The factor $1+vQ_y$ has
inverse $1-vQ_y+(vQ_y)^2$. This proves
$$
 H(\Theta_v P)=(1-2vy)H(P).
$$
See [Interpolation.lean](../../KorasRussell/Cylinders/Interpolation.lean),
in particular `step_cusp`.

## 3. Comparing the equations modulo a power of x

Suppose $2\le d\le e\le 2d-1$. Write
$f_d(x,P)=x+x^d y+H(P)$ and take $v=x^{d-1}/2$. In the quotient by $(x^e)$
we have
$$
 v^3=0,\qquad v^2 x=0,\qquad 2vx=x^d.
$$
If $f_d(x,P)=0$ in this quotient, then $H(P)=-x(1+2vy)$, so $v^2H(P)=0$.
Section 2 yields $H(\Theta_v P)=-x$ and hence
$f_e(x,\Theta_v P)=0$. Conversely, if $f_e(x,Q)=0$, then
$H(Q)=-x$. Setting $P=\Theta_{-v}Q$ gives $H(P)=-x(1+2vQ_y)$.
Since $P_y-Q_y$ is divisible by $v$, this is $-x(1+2vP_y)$, as required.
The two implications lift to exact divisibilities in the original ring by
[Transition.lean](../../KorasRussell/Cylinders/Transition.lean).

## 4. Recovering the free variable

In $R_d[s]$ form $P=(y+x^{e-d}s,z,t)$. Then $f_d(x,P)=x^e s$.
Section 3 gives divisibility of $f_e(x,Q)$ by $x^e$ for
$Q=\Theta_v P$. Put
$$
 S=f_e(x,Q)/x^e,\qquad Y=Q_y-S,\quad Z=Q_z,\quad T=Q_t.
$$
These elements satisfy the target equation. This constructs a
homomorphism $R_e[S]\to R_d[s]$ over $k[x]$. In reverse, start in
$R_e[S]$ with $Q=(Y+S,Z,T)$, apply $P=\Theta_{-v}Q$, and take
$s=f_d(x,P)/x^e$ and $y=P_y-x^{e-d}s$.

For uniqueness, $x$ is regular on each hypersurface because $x$ is prime
in the polynomial ring and does not divide the defining equation.
It remains regular after adjoining a polynomial variable, by comparison
of coefficients. Each composite fixes $x$ and its corresponding triple,
since the two polynomial changes are mutually inverse. The equation and
regularity of $x$ then force the composite to fix $y$, and the first
entry of the triple forces it to fix the free variable. This proves both
inverse identities in the coordinate rings. See
[Regular.lean](../../KorasRussell/Basic/Regular.lean),
[Presentation.lean](../../KorasRussell/Cylinders/Presentation.lean) and
[Equivalence.lean](../../KorasRussell/Cylinders/Equivalence.lean).

In particular, $e=d+1$ is allowed for every $d\ge 2$. Induction from
$2$ followed by inversion and composition proves the cylinder isomorphism
for every pair of exponents.

## 5. The initial hypersurface

For the rest of the proof assume $p,q\ge 2$ coprime and $d,e\ge 2$.
Put $A=R_d$, $B=k[x,z,t]\subset A$ and $F=x+x^dy+H$. The inclusion is
injective because a nonzero polynomial in the ideal $(F)$ has positive
degree in $y$. We follow the strategy of §§10–12 of the sixth-cycle
manuscript, using a single lexicographic filtration and a direct
calculation of trajectory degrees.

Give the polynomial ring $S=k[x,y,z,t]$ weights in
$\mathbb Z^2$ with lexicographic order, namely
$$
 w(x)=(-1,0),\quad w(y)=(d,pq),\quad w(z)=(0,q),\quad w(t)=(0,p).
$$
The initial form of $F$ is $F_0=x^dy+z^p+t^q$. Write $A_0=S/(F_0)$.
This ring is a domain by primitivity and linearity in $y$. Indeed, a
factorization would have a factor independent of $y$ dividing both
$x^d$ and $H$. Such a factor is a unit.

Every element of either quotient has a representative of $z$-degree
less than $p$, by replacing $z^p$ using the corresponding equation.
A nonzero representative of this kind has nonzero initial class in
$A_0$, since its highest weight part still has $z$-degree less than $p$.
In $A_0$ reduction preserves homogeneity.

The formal reductions are in
[NormalForm.lean](../../KorasRussell/Cylinders/Bases/NormalForm.lean),
[PolynomialFacts.lean](../../KorasRussell/Cylinders/Bases/PolynomialFacts.lean)
and [Cone.lean](../../KorasRussell/Cylinders/Bases/Cone.lean).

## 6. Passing to leading derivations

Let $D$ be a nonzero locally nilpotent $k$-derivation of $A$.
Lift the images of the four variables to reduced representatives in $S$.
These define a derivation $\delta$ on $S$. Let $s$ be the greatest
difference between the weight of an occurring term and that of the
variable whose derivative it represents. Retain the component of weight
$w(u)+s$ in $\delta u$ for each variable $u$ to define $\delta_0$.
At least one retained component has nonzero class in $A_0$.

If $f$ has weights at most $r$ with component $g$ of weight $r$,
then $\delta f$ has weights at most $r+s$ with component $\delta_0g$
there, by the product rule on each monomial. This remains true if
the indicated component is zero. Consequently $\delta^j f$ has
component $\delta_0^j g$ at its upper bound $r+js$. Every leading
component of a multiple of $F$ is divisible by $F_0$, since the initial
form of a product is the product of the initial forms in $S$. Applying
these facts to $F$, and then to iterates on each generator, proves that
$\delta_0$ descends to a nonzero locally nilpotent derivation $E$ on
$A_0$. Initial forms of elements of $\ker D$ are in $\ker E$.

Suppose $\ker D$ contains a class outside $B$. A monomial
$x^iy^jz^rt^a$ with $dj-i\le 0$ lies in $B$ modulo $F$, since
$x^dy=-x-H$. Thus the leading part of a reduced representative of this
class has positive first weight. It is divisible by $y$ and nonzero in
$A_0$. Factorial closure of the kernel of $E$ gives $Ey=0$.

The proof of descent is in
[Leading.lean](../../KorasRussell/Cylinders/Bases/Leading.lean),
[DerivationTransfer.lean](../../KorasRussell/Cylinders/Bases/DerivationTransfer.lean),
[InitialDerivation.lean](../../KorasRussell/Cylinders/Bases/InitialDerivation.lean)
and [NegativeWeights.lean](../../KorasRussell/Cylinders/Bases/NegativeWeights.lean).

## 7. Degrees of polynomial trajectories

Write $\lambda(f)$ for the degree in $T$ of $\exp(TE)f$. The
[flow construction](../../KorasRussell/Derivations/Flow.lean) gives
polynomials because $E$ is locally nilpotent. Products of nonzero
elements have additive degrees, and $\lambda(f)=0$ holds exactly
when $Ef=0$. If $Ef\ne0$, then $\lambda(Ef)<\lambda(f)$.
In particular $x\mid Ex$ would imply $Ex=0$.

In fact $Ex\ne0$. Otherwise $H=-x^dy$ is a nonzero invariant.
Differentiating $H$ gives
$$
 p H Ez=t^{q-1}(pt Ez-qz Et).
$$
If $Ez\ne0$, then $Et\ne0$ as well, and
$\lambda(t)\le\lambda(Ez)<\lambda(z)$. Interchanging $z,t$ gives
the opposite inequality. Hence all four coordinates would be invariant.

Set $m=\lambda(x)>0$, $n=\lambda(z)$ and $l=\lambda(t)$.
Since $x\nmid Ex$, a homogeneous representative of $Ex$ contains a
term of $x$-exponent zero. Its first weight is a multiple of $d$,
so the first component of $s$ is $1$ modulo $d$. Every monomial of
$Ez$ and $Et$ therefore has $x$-exponent congruent to $-1$ modulo $d$.
Thus whenever $n>0$ we have $n>(d-1)m$ and hence $pn>dm$.
Likewise $l>0$ implies $ql>dm$. Among the three trajectory degrees
of the terms of $x^dy+z^p+t^q=0$, a maximum must occur at least twice.
Consequently
$$
 pn=ql>dm.
$$

These bounds are proved in
[OrbitDegree.lean](../../KorasRussell/Cylinders/Bases/OrbitDegree.lean),
[InvariantLevel.lean](../../KorasRussell/Cylinders/Bases/InvariantLevel.lean)
and [OrbitBounds.lean](../../KorasRussell/Cylinders/Bases/OrbitBounds.lean).

## 8. Homogeneous invariants and the Derksen invariant

A reduced monomial $x^iy^jz^rt^a$ has bidegree
$(dj-i,pqj+qr+pa)$ and trajectory degree $im+rn+al$.
At a fixed bidegree, reduction modulo $p$ determines $r$ uniquely,
since $0\le r<p$ and $p,q$ are coprime. Increasing $j$ by one
while keeping the bidegree fixed changes $i$ by $d$ and $a$ by $-q$.
It changes the trajectory degree by $dm-ql\ne 0$.
Hence distinct monomials of a fixed bidegree have distinct trajectory
degrees. No highest trajectory coefficient can cancel. A nonzero
homogeneous invariant must therefore have the weight of a power of $y$.

The last nonzero iterates $E^m x$ and $E^n z$ are homogeneous invariants
of weights $w(x)+ms$ and $w(z)+ns$. Apply the functional
$L(r_1,r_2)=dr_2-pqr_1$, which vanishes on $w(y)$. We obtain
$$
 pq+mL(s)=0,\qquad dq+nL(s)=0.
$$
Eliminating $L(s)$ gives $pn=dm$, a contradiction. Thus every kernel
of a nonzero locally nilpotent derivation of $A$ lies in $B$.

The triangular derivations
$$
 x^d\partial_z-pz^{p-1}\partial_y,\qquad
 x^d\partial_t-qt^{q-1}\partial_y
$$
show that the subalgebra generated by all these kernels is exactly $B$.
This proves
[`KorasRussell.derksenInvariant`](../../KorasRussell/Cylinders/Bases/Derksen.lean#L98).
See also
[DegreeSeparation.lean](../../KorasRussell/Cylinders/Bases/DegreeSeparation.lean),
[InvariantWeights.lean](../../KorasRussell/Cylinders/Bases/InvariantWeights.lean)
and [Triangular.lean](../../KorasRussell/Cylinders/Bases/Triangular.lean).

## 9. Recovering the exponent

Every isomorphism $R_d\to R_e$ carries the base subalgebra $B$ to
the corresponding subalgebra by §8. Within $B$, the elements $b$ for
which $ba\in B$ for some $a\in A\setminus B$ form precisely the
ideal $(x)$. Indeed $a=x^{d-1}y$ witnesses the property for $x$ and
its multiples. This $a$ lies outside $B$ since $xa=-x-H$ is not
divisible by $x$ in $B$. Conversely, clear denominators by writing
$x^N a\in B$ with $N>0$ minimal. If $ba\in B$, then $x$ divides
$b(x^N a)$ in $B$. By minimality and primality $x$ divides $b$ there.
The ideal $(x)$ is therefore preserved in $B$.

Write $J=x+H$. If $b\in B$ belongs to $xA$, then $b\in(x,J)$ in
$B$ by reduction of the defining equation modulo $x$. If instead
$b\in x^{d+1}A$, write
$$
 b=x^{d+1}U+F V
$$
in $S$. Differentiate with respect to $y$ to obtain
$$
 0=x^{d+1}U_y+x^d V+F V_y.
$$
Since $x\nmid F$, we have $V_y=x^d W$. Cancelling $x^d$ gives
$V=-xU_y-FW$. Substituting back shows $b\equiv -J^2 W\pmod{x}$.
In particular $b\in(x,J^2)$ in $B$, by setting $y=0$.

Suppose $d>e$ and let $\phi$ be an isomorphism from $R_d$ to $R_e$.
Since $J=-x^dy$ in the source and $\phi$ preserves the boundary ideal,
$\phi(J)$ lies in $x^{e+1}R_e$ and thus in $(x,J^2)$ in the target
base. In the reverse direction $\phi^{-1}(J)$ lies in $(x,J)$ in
the source base. Composition would give $J\in(x,J^2)$. This is
impossible since $J$ reduces modulo $x$ to the nonzero nonunit $H$
of the domain $k[z,t]$. Interchanging $d,e$ proves $d=e$ is necessary.

The algebraic argument appears in
[Boundary.lean](../../KorasRussell/Cylinders/Bases/Boundary.lean),
[Exponent.lean](../../KorasRussell/Cylinders/Bases/Exponent.lean) and
[Separation.lean](../../KorasRussell/Cylinders/Bases/Separation.lean).

## 10. The common kernel

Under the hypotheses of §9, the Makar-Limanov invariant is exactly $k[x]$.
Here the invariant is the intersection of the kernels of all locally
nilpotent $k$-derivations, including the zero derivation.

Let $D$ be such a derivation. For every $c\in k$, its flow at time $c$
preserves the principal ideal $(x)$ by §9. The orbit polynomial of $x$
therefore vanishes in $(R_d/(x))[T]$ at every element of $k$. The quotient
is a domain by [primality of the cusp](../../KorasRussell/CyclicCovers/Cusp.lean).
As $k$ is infinite, the polynomial vanishes identically in this quotient.
Its linear coefficient gives $x\mid D x$. The
[logarithmic derivative test](Relative.md) yields $D x=0$.

Conversely, an element fixed by every such derivation belongs to $k[x,z,t]$
by §8. The two triangular derivations there translate $z$ and $t$ separately
at speed $x^d$ and fix $x$. In the fraction field, evaluate the successive
flows at $-z/x^d$ and $-t/x^d$. This sets both $z$ and $t$ to zero while
preserving the chosen element. Consequently it equals a polynomial in $x$.
The [formal proof](../../KorasRussell/Cylinders/Bases/MakarLimanov.lean#L163)
uses injectivity of the map to the fraction field to return to $R_d$.

## 11. Polynomiality and stabilization levels

In a polynomial ring with at least two variables, every generator lies
in the kernel of a nonzero partial derivative. Thus the Derksen invariant
is the whole ring. In $R_d$ it is proper by the boundary witness of §9.
Transporting the partial derivatives rules out a polynomial presentation.
In particular, $\operatorname{Spec}R_d$ is not affine three-space.

It follows from §4 that the sets

$$
\{m\in\mathbb N\mid R_d^{[m]}\simeq k^{[m+3]}\}
$$

coincide for all $d\ge2$ and exclude zero. The [statement and proof](../../KorasRussell/Cylinders/Bases/Nonpolynomial.lean#L97)
also apply if the set is empty. Existence of a positive stabilization is
a further assertion.
