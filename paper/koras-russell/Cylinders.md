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

### Polynomiality and stabilization levels

In a polynomial ring with at least two variables, every generator lies
in the kernel of a nonzero partial derivative. Thus the Derksen invariant
is the whole ring. In $R_d$ it is proper by the boundary witness of §9.
Transporting the partial derivatives rules out a polynomial presentation in at least two variables.
The [version for every index set](../../KorasRussell/Cylinders/Bases/Coordinates.lean#L90)
uses the common kernel calculation. In a polynomial presentation of the threefold ring, $x$ would be annihilated by every partial derivative in the new
coordinates and hence be constant, contradicting injectivity on $k[x,z,t]$.
In particular, $\operatorname{Spec}R_d$ is not affine three-space.

It follows from §4 that the sets

$$
\{m\in\mathbb N\mid R_d^{[m]}\simeq k^{[m+3]}\}
$$

coincide for all $d\ge2$ and exclude zero. The [statement and proof](../../KorasRussell/Cylinders/Bases/Nonpolynomial.lean#L97)
also apply if the set is empty. For $p=2$ and odd $q\ge3$ the
[double-cylinder theorem](DoubleCylinder.md) places $2$ in the set.
In this case its common minimum is either $1$ or $2$.

In fact every isomorphism of bases takes $x$ to a nonzero scalar
multiple of $x$. In §9 the restrictions in both directions take $x$
to a multiple of itself. Composing and cancelling $x$ shows that
the multipliers are units of polynomial rings. See
[the axis theorem](../../KorasRussell/Cylinders/Bases/Axis.lean#L24).

## 11. Two consequences for the one-variable cylinder

The first consequence concerns the original free variable $s$. If
$g\in A^\times$, then $f+sg$ cannot be a coordinate in a polynomial
presentation of $A[s]$ over $k$. Indeed the fibre at zero is isomorphic
to $A$, by evaluation at $s=-f/g$, and a coordinate fibre would be
polynomial. The formal proof of
[`unitSlopeNotCoordinate`](../../KorasRussell/Cylinders/UnitSlope.lean#L83)
constructs the induced equivalence on coefficient rings. This argument
does not cover a nonunit slope or a coordinate independent of $s$.

For the second consequence assume $k$ algebraically closed and put
$D=\partial_s$. Let $E$ be any locally nilpotent derivation on $A[s]$
with $Ex\ne0$. Then the bracket rank of $D,E$ in the
[finite rank criterion](BracketRank.md) is at least three, and there is
no pair of algebraically independent common invariants. Indeed their
kernels differ. If the first three fields $D,E,[D,E]$ were dependent,
the criterion for restriction to the kernel would make $E|_A$ a regular
multiple of a locally nilpotent derivation on $A$. Section 10 would give
$Ex=0$. The algebra $A[s]$ is factorial by
[polynomial base change](Factorial.md) and has
[transcendence degree four](../../KorasRussell/Cylinders/Transcendence.lean#L54),
as required by the rank theorem.

This is [`movingXRank`](../../KorasRussell/Cylinders/MovingRank.lean#L67).
It isolates the moving-$x$ case of Theorem 2 in the ninth-cycle manuscript
on common invariants. The result does not imply that every coordinate
derivation of a hypothetical polynomial presentation of the cylinder
moves $x$.

## 12. The degree of x in a free variable

**Theorem.** Suppose $k$ is algebraically closed of characteristic zero,
$p,q\ge 2$ are coprime and $d\ge 2$. For every $k$-algebra isomorphism
$R_d[s]\simeq T[w]$ the degree of $x$ in $w$ differs from one.
The coefficient algebra $T$ can be arbitrary. Equivalently, if $E$ is a
locally nilpotent derivation of $R_d[s]$ with a global slice, then
$E^2x=0$ implies $Ex=0$.

See [`cylinderXNotLinear`](../../KorasRussell/Cylinders/Linear/AxisObstruction.lean#L91)
and [`sliceXNotLinear`](../../KorasRussell/Cylinders/Linear/AxisObstruction.lean#L107).
For the second assertion, a slice $w$ with $Ew=1$ gives
$R_d[s]=(\ker E)[w]$ by the [slice theorem](Relative.md).
If $E^2x=0$, both $Ex$ and $x-(Ex)w$ belong to the kernel.
Conversely use $E=\partial_w$ in a proposed decomposition.
The theorem permits degree zero, as happens in the original presentation.
It concerns the expression for $x$ in a new variable. Section 11 considers
the degree of a proposed coordinate in the original variable $s$.

We follow the ninth-cycle manuscript *The first function of the cylinder
cannot be linear in a slice*, §§1–6. Our proof uses a reduced fraction
at the exceptional fibre, Krull's height theorem on ordinary fibres and
faithfully flat descent on an auxiliary surface.

Suppose $x=aw+b$ with $a,b\in T$ and $a\ne0$. Then $T$ is a finitely
generated factorial domain of transcendence degree three. Indeed, the
polynomial ring $T[w]$ has these properties with transcendence degree
four. Finite generation descends by evaluation at zero, and unique
factorization descends by the same retraction and Noetherianity.
See [Coefficients.lean](../../KorasRussell/CyclicCovers/Coefficients.lean).
Write $B=T[w]$.

## 13. Two distinct prime factors of the slope

Specializing at $x=0$ and parametrizing the cusp gives
$$
 \rho:B\longrightarrow N=k[\lambda,y,s],\qquad
 z\mapsto\lambda^q,\qquad t\mapsto\epsilon\lambda^p,
 \qquad \epsilon^q=-1.
$$
The kernel is $(x)$, by reduction in $z$ and comparison of exponents
modulo $p$. No image has order one in $\lambda$, since differentiation
in $\lambda$ sends every image into $(\lambda)$. Also
$\lambda^M N\subseteq\rho(B)$ for $M=pq-p-q+1$ by the two-generator
Frobenius number theorem. See
[SpecialMap.lean](../../KorasRussell/Cylinders/Linear/SpecialMap.lean)
and [SpecialFibre.lean](../../KorasRussell/Cylinders/Linear/SpecialFibre.lean).

Write $F=\rho|_T$. This map is injective by comparison of degrees in
$w$. For every $u\in\rho(B)$ some $F(a)^n u$ belongs to $F(T)$,
since $F(a)\rho(w)=-F(b)$. Apply this to $\lambda^M$ and
$\lambda^{M+1}$, use a common denominator and cancel common factors
in $T$. We obtain nonzero relatively prime $u,v\in T$ with
$$
 F(u)=\lambda F(v).
$$
The gap at order one forces $F(v)=\lambda r$ for some $r\in N$.

Put $m=M+2$. Both quotients $F(v)^m/F(u)$ and $F(u)^m/F(v)$ lie in
$\rho(B)$ by the conductor bound. For example, the first is
$\lambda^M r^{M+1}$. Clearing powers of $F(a)$ shows that
$u\mid a^i v^m$ and $v\mid a^j u^m$ for some $i,j$. Thus each divides
a power of $a$. Choose prime factors $f\mid u$ and $g\mid v$ with
$\lambda\mid F(f)$ and $\lambda\mid F(g)$. They are relatively prime
and both divide $a$. Moreover
$$
 v^m\in(f,b),\qquad u^m\in(g,b)
$$
in $T$. For the first containment, write $F(v)^m=F(u)\rho(G)$ with
$G\in B$. Then $v^m-uG\in(aw+b)$, and evaluation at $w=0$ suffices.
The formal argument appears in
[Clearing.lean](../../KorasRussell/Cylinders/Linear/Clearing.lean)
and [Columns.lean](../../KorasRussell/Cylinders/Linear/Columns.lean).

## 14. A derivation on the surface

Let $D$ be the original translation $\partial_s$, transported to $B$.
It cannot kill $T$, since $Dx=0$ would force $Dw=0$ as well.
Let $m$ now denote the maximal degree in $w$ of the values of $D$ on
$T$. It exists by finite generation and the Leibniz rule.
The equation $D(aw+b)=0$ gives $\deg_w Dw\le m+1$. The homogeneous
derivation of shift $m$ acts by
$$
 D_0(t)=w^m\delta(t)\quad(t\in T),\qquad D_0w=h w^{m+1}
$$
where $\delta(t)$ and $h$ are the respective coefficients.
The coefficient of degree $n+jm$ in $D^j P$ for $\deg P\le n$
is the one obtained by applying $D_0^j$ to the term of degree $n$.
Thus $D_0$ is locally nilpotent. It kills $w$ by divisibility and
kills $aw$ by the initial equation. Hence $\delta$ is nonzero, locally
nilpotent, and kills $a$. See
[UnivariateLeading.lean](../../KorasRussell/Cylinders/Linear/UnivariateLeading.lean)
and [TopDerivation.lean](../../KorasRussell/Cylinders/Linear/TopDerivation.lean).

Write $S=T/(f)$, and continue to denote residue classes by the same
letters. The derivation $\delta$ fixes $f,g,v$ by factorial closure.
Divide $\delta$ by the largest common power of $f$ in its values.
Since $f$ is invariant, the quotient is still locally nilpotent
and induces a nonzero locally nilpotent derivation on $S$. Its kernel
contains $g,v$ and also $b$, since $b$ divides the nonzero class of
$v^m$ with the exponent from §13.

Here $\operatorname{trdeg}_k S\le2$. Indeed, lift a transcendence
basis of $S$ to $T$. The algebra generated by the lifts embeds into $S$.
If $f$ were algebraic over this algebra, some nonzero element of it
would be divisible by $f$, by taking a polynomial relation with nonzero
constant term. This contradicts the embedding. Consequently, once $b$
is known to be transcendental, $g$ must be algebraic over $k[b]$ in $S$.
Otherwise a derivation fixing both would vanish by characteristic zero.
See [PrimitiveRestriction.lean](../../KorasRussell/Cylinders/Linear/PrimitiveRestriction.lean)
and [SurfaceDependence.lean](../../KorasRussell/Cylinders/Linear/SurfaceDependence.lean).

## 15. Nonempty fibres and generic primality

At every $\alpha\ne0$, elimination of $y$ gives
$B/(x-\alpha)\simeq k[z,t,s]$. The restriction of the quotient map to
$T$ is again injective, and again every element becomes an image from
$T$ after multiplication by a power of $a$. The image of $f$ is a
nonunit because all units are scalars. At $\alpha=0$, the same follows
from $\lambda\mid F(f)$. Modulo $f$, the class of $x$ is $b$.
Consequently $b-\alpha$ is a nonunit in $S$ for every $\alpha$, and
in particular $b$ is transcendental over $k$.

Write $a=f^r c$ with $f\nmid c$. In all but finitely many nonzero
fibres, the images of $f$ and $c$ are relatively prime. Indeed, the
preimage $P$ of a common prime divisor is a prime ideal of $B$ generated
by $x-\alpha$ and a lift of the prime element. Its height is at most
two by Krull's height theorem. Since $(0)\subsetneq(f)\subsetneq P$,
it is minimal over $(f,c)$. There are finitely many such minimal primes,
and $P$ determines $\alpha$ uniquely.
See [OrdinaryFibre.lean](../../KorasRussell/Cylinders/Linear/OrdinaryFibre.lean)
and [GenericCoprimality.lean](../../KorasRussell/Cylinders/Linear/GenericCoprimality.lean).

In such a fibre suppose $\bar f=u_1u_2$. Clear denominators to write
$\bar a^{m_i}u_i=\bar v_i$ with $v_i\in T$. Injectivity gives
$v_1v_2=a^{m_1+m_2}f$ in $T$. Write $v_1=f^j h$ with $f\nmid h$,
so $h$ divides a power of $c$. Thus $\bar h$ is relatively prime to
$\bar f$. Comparing
$$
 \bar f^{rm_1}\bar c^{m_1}u_1=\bar f^j\bar h
$$
gives two cases. If $j\le rm_1$, then $u_1\mid\bar h$, so $u_1$
is a unit. Otherwise $\bar f\mid u_1$, so $u_2$ is a unit.
Thus $\bar f$ is prime in the polynomial fibre. The quotient by
$\bar f$ is $(S/(b-\alpha))[w]$, proving that $b-\alpha$ is prime
in $S$ for all but finitely many $\alpha$.
See [PrimePersistence.lean](../../KorasRussell/Cylinders/Linear/PrimePersistence.lean)
and [SurfaceFibres.lean](../../KorasRussell/Cylinders/Linear/SurfaceFibres.lean).

## 16. Descent to the parameter algebra

We use the following independent
[descent theorem](../../KorasRussell/Cylinders/Linear/PolynomialDescent.lean#L59).
Let $S$ be a finite type integral $k$-algebra and $b\in S$
transcendental. Assume each $b-\alpha$ is a nonunit and all but finitely
many are prime. Every $g\in S$ algebraic over $R=k[b]$ belongs to $R$.

The $R$-module $S$ is flat since $R$ is a principal ideal domain and
$S$ is torsion-free. It is faithfully flat because every nonunit of
$R$ remains a nonunit. For a nonzero nonunit, take a linear factor.
Consider $Z=S\otimes_R S$ and its two maps $\eta,\xi:S\to Z$.
It suffices by faithfully flat descent to prove
$\eta(g)=\xi(g)$. Every nonzero element of $S$ has regular image
under $\eta$, by flatness of $Z$ over the left copy of $S$.

Take a nonzero polynomial relation $P(g)=0$ over $R$, with leading
coefficient $r$. On every integral fibre on which the image of $r$
is nonzero, the relation specializes to a nonzero polynomial over $k$.
Thus $g$ reduces to a scalar there. Put $L=r\prod_\alpha(b-\alpha)$,
where the product ranges over the exceptional parameters for primality.
At every $k$-point of $Z$ the two values of $b$ agree. It follows that
$\eta(L)(\eta(g)-\xi(g))$ vanishes at every such point and hence is
nilpotent, since $Z$ is of finite type over $k$. Regularity of $\eta(L)$
gives nilpotence of $\eta(g)-\xi(g)$.

Choose a relation $P$ of minimal degree. Then $P'(g)\ne0$.
Put $a=\eta(g)$ and $c=\xi(g)$. Over $Z$ write
$P(X)=(X-a)Q(X)$. We have $(a-c)Q(c)=0$, while
$Q(a)=\eta(P'(g))$ is regular. Since $a-c$ divides $Q(a)-Q(c)$,
the equality $(a-c)^{n+1}=0$ gives $(a-c)^nQ(a)=0$ for every $n\ge1$
with this property. Successive cancellation shows $a=c$.
See [FlatParameter.lean](../../KorasRussell/Cylinders/Linear/FlatParameter.lean),
[ScalarSpecialization.lean](../../KorasRussell/Cylinders/Linear/ScalarSpecialization.lean),
[NilDifference.lean](../../KorasRussell/Cylinders/Linear/NilDifference.lean)
and [SimpleRoots.lean](../../KorasRussell/Cylinders/Linear/SimpleRoots.lean).

## 17. Finishing the degree-one obstruction

Apply §16 to $S=T/(f)$, with $g$ the second prime of §13.
We have $g=P(b)\bmod f$ with $P\in k[X]$. All of $F(f),F(g),F(b)$
are divisible by $\lambda$, so $P(0)=0$. Since $F(b)=-F(a)\rho(w)$
and $f\mid a$, this proves $F(f)\mid F(g)$. Interchange $f$ and $g$
to obtain the opposite divisibility. All units of $N$ are scalars.
Injectivity on $T$ would then make $f$ and $g$ associates, contrary
to their coprimality. This is the contradiction in
[ColumnComparison.lean](../../KorasRussell/Cylinders/Linear/ColumnComparison.lean).
