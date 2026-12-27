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

## 18. Separated polynomial expressions

**Theorem.** Under the hypotheses of §12 let $B=R_d[s]=T[w]$.
For $a,b\in T$, $a\ne0$, and any nonconstant $P\in k[U]$,
$$
 x\ne aP(w)+b.
$$
This includes all powers and, after translating $w$, all expressions
$a(w-r)^n+b$ with $r\in T$ and $n>0$. If $P$ is monic of positive
degree at most $\min(p,q)$ one may even take $P\in T[U]$. In particular,
if $x=aw^2+cw+b$ and $a\ne0$, then $a\nmid c$.

The respective Lean theorems are
[cylinderXNotSeparated](../../KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L31),
[cylinderXNotPower](../../KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L39),
[cylinderXNotShiftedPower](../../KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L47),
[cylinderXNotLowMonic](../../KorasRussell/Cylinders/Separated/LowDegree.lean#L60)
and [cylinderXQuadratic](../../KorasRussell/Cylinders/Separated/LowDegree.lean#L69).
For a locally nilpotent derivation with slice $w$ the scalar polynomial
assertion applies with arbitrary invariant $a,b$, by the same slice
equivalence as in §12. See
[sliceXNotSeparated](../../KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L59).

In fact the [translation argument](../../KorasRussell/Cylinders/Separated/Translation.lean#L14)
excludes $aP(w-r)+b$ for every $r\in T$ and every nonconstant
$P\in k[U]$. If $x=\sum_{j=0}^n a_j w^j$ with $n>0$ and $a_n\ne0$,
some $a_j$ with $0<j<n$ is [linearly independent of $a_n$](../../KorasRussell/Cylinders/Separated/Independent.lean#L52)
over $k$. Otherwise write each positive-degree coefficient as $c_j a_n$
and take the scalar polynomial $\sum_{j>0} c_j U^j$.

The proof addresses the separated and power obstructions of the ninth
research cycle. It uses a finite resultant calculation and an argument on
the conormal module. The only assumption about $T[w]$ is the given
$k$-algebra isomorphism. In particular we need no choice of polynomial
coordinates on $T$.

[Exchange](../../KorasRussell/Cylinders/Separated/Ordering.lean)
$z,t$ if necessary to arrange $p<q$. Suppose $x=aP(w)+b$.
For a scalar polynomial, absorb its leading coefficient into $a$,
so in either case $P$ is monic. Write $n=\deg P>0$.
Let $I=(x,z,t)$, with $B/I=k[y,s]$. The relation gives $x\in I^2$.
If $J$ is any prime with $x\in J^2$, every $k$-derivation sends $x$ into
$J$. There is a derivation sending $x$ to $-pz^{p-1}$, $z$ to
$1+dx^{d-1}y$, and $y,t,s$ to zero. There is also one interchanging
the roles of $z$ and $t$. Hence $I\subseteq J$. These derivations
also show that $z,t$ freely generate $I/I^2$ over $B/I$.
See [Tangent.lean](../../KorasRussell/Cylinders/Separated/Tangent.lean).

## 19. Reduction on the special fibre

Use $\rho,F,\lambda,N$ of §13, with $F=\rho|_T$.
We first show that the two conditions
$$
 \lambda^p,\lambda^q\in \rho(T[P(w)])
$$
are incompatible with the proposed expression for $x$.
Replace $P$ by $P-P(0)$ and adjust $b$ so that $P(0)=0$.
Clearing powers of $a$ on the special fibre works for every element
of $T[P(w)]$, since $F(a)\rho(P(w))=-F(b)$. Thus coprimality gives
$\lambda\in\operatorname{Frac}(F(T))$. Injectivity of $F$ follows as
before by degree in $w$.

The argument of §13 now gives the same two coprime prime factors $f,g$
of $a$ with $\lambda\mid F(f),F(g)$. In detail, for a reduced fraction
$\lambda=F(u)/F(v)$ the conductor gives relations of the form
$v^m=uG+xH$, $u^m=vG'+xH'$ in $B$. For any prime divisor of $u$,
reduction of the first relation modulo that divisor makes the nonzero
constant $v^m$ a multiple of the image of $x$. Its leading coefficient
$a$ must vanish there. The second relation handles $v$.
[ColumnSelection.lean](../../KorasRussell/Cylinders/Separated/ColumnSelection.lean)
carries out the selection.

The derivation argument of §14 extends to every positive degree.
For any nonzero locally nilpotent $D$ killing $x$, some $D(t)$ with
$t\in T$ is nonzero, since otherwise $Dx=aP'(w)Dw$.
Let $m$ be the greatest degree of the images of $T$. Then
$\deg Dw\le m+1$. Indeed the leading derivation for a larger shift
would send $w$ to a nonzero multiple of $w$ and be locally nilpotent.
The leading derivation at shift $m$ likewise kills $w$. Consequently
one obtains a nonzero locally nilpotent derivation of $T$ killing the
leading coefficient $a$. See
[HighestCoefficient.lean](../../KorasRussell/Cylinders/Separated/HighestCoefficient.lean).

## 20. Recovering prime levels from split divisors

On the ordinary fibres of §15 we still have injectivity on $T$ and
nonunit images of the chosen primes. The difference is that $\bar f$
may split. For general $\alpha\ne0$ it is squarefree. Indeed there is
a locally nilpotent derivation $D$ of $B$ fixing $x$ with $f\nmid Df$.
Otherwise $\partial_s$ and the extensions of all locally nilpotent
derivations of $R_d$ would annihilate $f$ by the logarithmic derivative
argument. The Makar–Limanov calculation would put $f$ in $k[x]$,
contradicting degree in $w$. By §15 the images of $f,Df$ are relatively
prime for general $\alpha$. Since $D$ descends to these fibres, no
repeated prime may divide $\bar f$. See
[Detection.lean](../../KorasRussell/Cylinders/Separated/Detection.lean).

Consider the multiplicative operation
$$
 \mathcal N(G)=\operatorname{Res}_U(P(U)-P(w),G(U)).
$$
It takes values in $T[P(w)]$, sends $t\in T$ to $t^n$, and $G$ divides
$\mathcal N(G)$ by the factor $U-w$. It respects congruence modulo
$x-\alpha$ since the substitutions $U,w$ have equal $P$-values.
See [Correspondence.lean](../../KorasRussell/Cylinders/Separated/Correspondence.lean)
and [Pair.lean](../../KorasRussell/Cylinders/Separated/Pair.lean).

Write $a=f^r c$ as in §15 and choose a general ordinary fibre
where $\bar c,\bar f$ are relatively prime and $\bar f$ is squarefree.
Let $u$ be a prime divisor of $\bar f$ and let $G$ lift $u$.
Then $\overline{\mathcal N(G)}$ divides $\bar f^n$ and is a nonunit.
It and the complementary norm can be cleared by powers of $\bar a$.
The same comparison of powers of $f$ as in §15 shows
$\bar f\mid\overline{\mathcal N(G)}$. If $u\mid\bar t$ for $t\in T$,
multiplicativity now implies $\bar f\mid\bar t^n$, hence
$\bar f\mid\bar t$ by squarefreeness. Lifting and setting $w=0$ gives
$t\in (f,b-\alpha)$, and the converse is immediate. Thus the
contraction of $(u)$ to $T$ is $(f,b-\alpha)$. This proves generic
primality of $b-\alpha$ in $T/(f)$, the remaining input for §§16–17.
The contradiction there proves the desired incompatibility.
See [FibreNorm.lean](../../KorasRussell/Cylinders/Separated/FibreNorm.lean),
[Surface.lean](../../KorasRussell/Cylinders/Separated/Surface.lean)
and [ParameterObstruction.lean](../../KorasRussell/Cylinders/Separated/ParameterObstruction.lean).

## 21. The conormal module in a vertical projection

Suppose $I=(I\cap T)B$. Then $D=\partial_w$ preserves $I$.
Evaluate in $J=k[y,s][t]/(t^q)$ by sending $x,z$ to zero.
Differentiating the defining equation shows that $Dx$ vanishes there,
since $Dt$ maps into $(t)$. As $P$ is monic and $I$ extended, $P'(w)$
is nonzero modulo $I$. Its image in $J$ is regular by the filtration
by powers of $t$. From $Dx=aP'(w)$ we see that $a$ and then $b$ vanish
in $J$.

Translate $w$ by an indeterminate $v$ and evaluate in $J[v]$.
The image of $x$ is zero and that of $t$ is divisible coefficientwise
by $t$. Thus the translated $z$ has zero $p$th power and zero
constant coefficient. Its coefficient of $v$, the image of $Dz$,
has zero $p$th power. Write $Dz=r x+u z+h t$. Then $(h t)^p=0$
in $J$, so $h\in I$ since $p<q$. We have shown
$Dz\in(z)+I^2$.
See [TransverseJet.lean](../../KorasRussell/Cylinders/Separated/TransverseJet.lean)
and [FirstLine.lean](../../KorasRussell/Cylinders/Separated/FirstLine.lean).

The two successive lines generated by $z,t$ in the conormal filtration
are now stable. On either line, if the induced operator sends the
generator to $\gamma$ times itself, its iterates have coefficients
$u_0=1$, $u_{i+1}=\bar D u_i+\gamma u_i$. For $\gamma\ne0$ the two
summands cannot cancel when $u_i\ne0$, by comparing their degrees
along $\bar D$. This contradicts local nilpotence. Therefore
$$
 Dz\in I^2,\qquad Dt\in (z)+I^2.
$$
Both ideals on the right are stable. Taking successive derivatives,
starting from the highest degree, places every positive-degree
coefficient of $z,t$ in the corresponding ideal.
See [InvariantLine.lean](../../KorasRussell/Cylinders/Separated/InvariantLine.lean)
and [Conormal.lean](../../KorasRussell/Cylinders/Separated/Conormal.lean).

## 22. A finite correspondence and its trace

Set $A=N[U]/(P_F(U)-\rho(P(w)))$, with $P_F$ obtained by applying $F$
to coefficients. Let $\eta,\xi:B\to A$ be the maps over $F$ sending
$w$ to $\rho(w),U$, respectively. Both kill $x$. Since $I$ is extended,
$$
 (\xi z,\xi t)=(\eta z,\eta t)=(\eta t).
$$
Here $s_0=\eta t=\epsilon\lambda^p$ is regular by freeness over $N$.
Write $\xi z=s_0 v,\ \xi t=s_0 u$. Cancellation gives $(u,v)=A$.
The cusp relation implies $u\mid v^p$, so $u$ is a unit.
This uses no reducedness of $A$.
See [Conjugate.lean](../../KorasRussell/Cylinders/Separated/Conjugate.lean).

Taking norms in the displayed finite algebra gives
$\rho(\mathcal N(t))=c\rho(t)^n$ with $c\in k^\times$,
because $N$ has only scalar units. Since $\mathcal N(t)\in T[P(w)]$,
both maps agree on this norm. Their common kernel on $B$ contains
$(x)$, so $(\xi t)^n=(\eta t)^n$, and the cusp equation similarly
gives $(\xi z)^{pn}=(\eta z)^{pn}$.

For $G=z$ or $t$, let $\mathcal T(G)$ be the coefficient of $V$ in
$\mathcal N(1+VG)$. This trace belongs to $T[P(w)]$. The equality
of powers implies $\rho(\mathcal T(G))=c_G\rho(G)$ for some $c_G\in k$.
Indeed over an algebraic closure of $\operatorname{Frac}N$ the
resultant is a product indexed by all roots with multiplicities.
At each such root the value of $G$ is a root-of-unity multiple of
$\rho(G)$, and all these roots of unity belong to $k$.
By §21, $\mathcal T(z)\equiv nz\bmod I^2$ and
$\mathcal T(t)\equiv nt\bmod (z)+I^2$. Both classes are nonzero and
both ideals contain $x$. Hence $c_z,c_t\ne0$. Dividing by the scalars
proves exactly the two conditions of §19, a contradiction.
See [TracePower.lean](../../KorasRussell/Cylinders/Separated/TracePower.lean),
[TraceProjection.lean](../../KorasRussell/Cylinders/Separated/TraceProjection.lean)
and [Vertical.lean](../../KorasRussell/Cylinders/Separated/Vertical.lean).

Thus the projection cannot be vertical, even for monic $P$ over $T$.
The [low-degree verticality theorem](../../KorasRussell/CyclicCovers/Verticality.lean)
forces $n>p$. In degree two, $c=au$ would give
$P=w^2+uw$, proving the last assertion of §18.

## 23. Nonvertical projection for a scalar argument

It remains to exclude $P\in k[U]$ in the nonvertical case.
The [height calculation](../../KorasRussell/CyclicCovers/Projection.lean)
gives $I\cap T=(f)$ principal. We have $a\notin I$. Otherwise $b\in I$
and $x$ lies in the extension of this principal prime, impossible
because $x$ is prime of positive degree. Now $aP'(w)\in I$ and
$P'\ne0$. Thus $w$ reduces to a scalar $c$ on the plane.
Put $G=P-P(c)$ and $b_0=b+aP(c)$. Evaluation at $w=c$ sends $I$
into $(f)$, so $x\in I^2$ implies $b_0=f^2 h$.
See [Horizontal.lean](../../KorasRussell/Cylinders/Separated/Horizontal.lean).

If $G$ has another root $c'$, then $(a,f)=T$. Indeed a maximal ideal
containing $a,f$ together with $w-c'$ would give a prime whose square
contains $x$. It would therefore contain $w-c$ by §18. Thus $a$
is a unit modulo $I$ and $a=r+fv$ for a nonzero scalar $r$, since
$B/I=k[y,s]$. This gives
$$
 x=rG(w)+f(vG(w)+fh).
$$
Both factors in the product and $rG'(w)$ lie in $I$. This contradicts
the [contact obstruction](../../KorasRussell/CyclicCovers/Contact.lean)
for a scalar polynomial of degree at least two.
See [AnotherRoot.lean](../../KorasRussell/Cylinders/Separated/AnotherRoot.lean).

## 24. A power centred on the plane

Otherwise $G=(U-c)^n$. Rotate $L=w-c$ by a nonidentity $n$th root of
unity, fixing $T$. The resulting automorphism $\sigma$ fixes $x$ and
preserves $I$ since it induces the identity modulo $(L)$.
Apply the argument of §22 to $\eta=\rho$ and $\xi=\rho\sigma$ in $N$.
It follows that $\rho\sigma(t)$ is a scalar multiple of $\rho(t)$.
The same holds for $z$ by the cusp equation and unique factorization.

At least one multiplier differs from one. Otherwise $\sigma$ fixes
$z,t$ modulo $(x)\subseteq I^2$ and therefore acts trivially on
$I/I^2$, contradicting the nontrivial rotation of $L$. Its class is
nonzero because $\partial_w L=1$. Evaluating at $w=c$ for a changed
generator gives $b_0\mid z(c)$ or $b_0\mid t(c)$. In the first case
the specialized equation reads
$$
 t(c)^q=-b_0(1+b_0 u)
$$
for some $u\in T$. The factors are coprime. Unique factorization and
the existence of scalar roots of units imply $b_0=H^q$ in $T$.
The other case yields a $p$th power. Thus $x=H^m+(aL^{n-1})L$ with
$m,n\ge2$ and $H,L\in I$, again contradicting the contact obstruction.
See [RotationAction.lean](../../KorasRussell/Cylinders/Separated/RotationAction.lean),
[PowerObstruction.lean](../../KorasRussell/Cylinders/Separated/PowerObstruction.lean)
and [Monic.lean](../../KorasRussell/Cylinders/Separated/Monic.lean).

## 25. Coordinates of degree zero in the original direction

**Theorem.** Under the hypotheses of §12 no element of $A=R_d$ is
one of four free polynomial generators of $B=A[s]$ over $k$.
A free generator can be put in position zero by permutation, which
explains the index in
[baseNotCoordinate](../../KorasRussell/Cylinders/Coordinates/BaseObstruction.lean#L31).
The proof below addresses the degree-zero part of the coordinate
obstruction of the seventh cycle, *Jacobian criterion and degree along
the affine line*, §§7–10. It avoids cancellation for surfaces.

There are two preliminary results, both over every field of characteristic
zero. First, for any finite type integral $k$-algebra $A$, if $F$ is a
coordinate in $A[s]\simeq k^{[4]}$, its leading coefficient in $s$
lies in the kernel of a nonzero locally nilpotent derivation of $A$.
Indeed choose two other partial derivatives. They cannot both vanish
on $A$, since then both would be multiples of $\partial_s$, contrary
to their values on the two corresponding coordinates. Apply the leading
derivation of §19 to one moving $A$. The same leading field kills the
leading coefficient of every invariant of the chosen partial derivative.
See [coordinateLeading](../../KorasRussell/Cylinders/Coordinates/Leading.lean#L67).

Second, every nonzero locally nilpotent derivation $\delta$ on $R_d$ has
a kernel freely generated by $x$ and one other element $u$. Indeed
$$
 k[x]\subseteq\ker\delta\subseteq k[x,z,t]
$$
by §§5–10. The local slice theorem gives transcendence degree two for
the kernel, hence one over $k[x]$. The kernel is factorially closed,
so the [relative line theorem](RelativeLine.md) applies in
$k[x][z,t]$. This proves
[kernelAxis](../../KorasRussell/Cylinders/Coordinates/KernelAxis.lean#L67)
with the prescribed image of the first generator.

Suppose now that $f\in A$ is a coordinate of $A[s]$.
By these two results, $f\in\ker\delta=k[x,u]$ for some $\delta,u$.
The differential of $x$ vanishes at the origin by the equation of $A$.
Consequently $f$ cannot be a scalar modulo $x$.
In §13 notation write $\rho(u)=U(\lambda)$ and
$$
 f=P(u)+xv,\qquad v\in k[x,u],\qquad \rho(f)=G(\lambda),
 \qquad G=P\circ U.
$$
Such a polynomial $U$ exists since $u\in k[x,z,t]$.
The polynomial $G$ is nonconstant, and $\deg U\ge2$ by the gap at
order one. See [Origin.lean](../../KorasRussell/Cylinders/Coordinates/Origin.lean)
and [KernelResidue.lean](../../KorasRussell/Cylinders/Coordinates/KernelResidue.lean).

## 26. Two points of a scalar level

Take $s_0\in A$ with $h=\delta s_0\ne0$ and $\delta h=0$.
Choose $c\in k$ such that $f-c\nmid h$ and $c$ is not a critical
value of $G$. In polynomial coordinates with first coordinate $f$,
the first exclusion removes only finitely many scalars. Choose $a$
with $G(a)=c$. Then $P'(U(a))\ne0$ and $U'(a)\ne0$, so $U-U(a)$
has a simple root at $a$ and another root $b\ne a$.
See [Choice.lean](../../KorasRussell/Cylinders/Coordinates/Choice.lean).

Set $R=A/(f-c)$ and denote residues by the original letters. Since
$R[s]\simeq k^{[3]}$, $R$ is a factorial domain. The residue of $x$
is nonzero since otherwise the prime $f-c$ would divide the prime $x$,
contradicting nonconstancy on the exceptional fibre. The points
$\lambda=a,b$ with $y=0$ define evaluations $\epsilon,\eta:R\to k$
over $x=0$ sharing $u_0=U(a)=U(b)$. Take a prime $q_1$ dividing $x$
and vanishing at $\epsilon$.

We claim that $\eta(q_1)\ne0$. Let $M$ be a conductor exponent.
For each $m\ge M$ choose $w_m\in A$ mapping to $\lambda^m$.
Its image in $R/(q_1)$ is a scalar. To see this, choose a nonzero
$Q\in k[T]$ with $G(T)-c\mid Q(T^m)$ by taking the product of
$T-\alpha^m$ over the roots $\alpha$ of $G-c$ with multiplicities.
Then $\lambda^m Q(\lambda^m)$ lies in $(G(\lambda)-c)\rho(A)$ by the
conductor. Thus $w_m Q(w_m)$ vanishes in $R/(q_1)$, proving the claim
of scalarity there. If both evaluations killed $q_1$ we would have
$a^m=b^m$ for all $m\ge M$, forcing $a=b$ by consecutive powers.
See [Fibres.lean](../../KorasRussell/Cylinders/Coordinates/Fibres.lean)
and [CuspLevels.lean](../../KorasRussell/Cylinders/Coordinates/CuspLevels.lean).

## 27. Invariant lifting and the simple branch

The induced derivation on $R$ fixes $x$, hence also $q_1$ by factorial
closure. For any lift $Q_1\in A$ write
$\delta Q_1=(f-c)r$. For some $j$, the local slice formula expresses
$h^j r$ as $L(s_0)$ for $L\in(\ker\delta)[T]$. Take $L_1'=L$.
Then
$$
 h^{j+1}Q_1-(f-c)L_1(s_0)\in\ker\delta.
$$
Thus for $S=k[x,u]\subset R$ there is some $d_0\in S\setminus\{0\}$
with $d_0 q_1\in S$. This lift uses the chosen nonvanishing of $h$
in $R$. See [InvariantLift.lean](../../KorasRussell/Cylinders/Coordinates/InvariantLift.lean).

For $P(T)-c=(T-u_0)P_1(T)$ put $B_1=P_1(u)$. We have
$B_1(u-u_0)=-xv$ and $\epsilon(B_1)=P'(u_0)\ne0$.
For every $d'\in S$ with $d'q_1\in S$, the two evaluations agree
on both elements. Since they differ on $q_1$, both $d'$ and $d'q_1$
vanish at the common base point. They therefore lie in
$(x,u-u_0)S$. Multiplying by $B_1$ and dividing by $x$ again gives
an element $d''\in S$ with $d''q_1\in S$. Iteration yields
$x^n\mid B_1^n d_0$ for all $n$. As $q_1\nmid B_1$, this would imply
infinite $q_1$-order of $d_0$, the required contradiction.
See [Branch.lean](../../KorasRussell/Cylinders/Coordinates/Branch.lean)
and [Specialization.lean](../../KorasRussell/Cylinders/Coordinates/Specialization.lean#L46).

This argument concerns degree zero in $s$. In positive degree the
leading coefficient still belongs to a marked plane kernel. The unit
slope case of degree one was addressed separately in §11.

## 28. Slopes in the original cylinder variable

Suppose $F=b+sa$ is a coordinate of $A[s]$ under the hypotheses of §12.
We have the following necessary conditions.

* The [slope](../../KorasRussell/Cylinders/Slopes/Affine.lean#L33)
  $a$ is nonzero and belongs to $k[x,z,t]$.
* It [vanishes](../../KorasRussell/Cylinders/Slopes/Vanishing.lean#L84)
  along $x=z=t=0$. This particular assertion holds over every field
  of characteristic zero.
* If $x\mid a$, the
  [residue of the constant term](../../KorasRussell/Cylinders/Slopes/Affine.lean#L43)
  modulo $x$ cannot lie in the image of $k[x,z,t]$.
* For every $r\in A$ the
  [translated constant term](../../KorasRussell/Cylinders/Slopes/Affine.lean#L51)
  $b+ar$ lies outside $k[x,z,t]$.

The first assertion follows from §25 and the inclusion of kernels in
the Derksen algebra. For the other assertions we use the cylinder of
the cone in §5 and the prime persistence argument of §15. These
conditions do not exclude every possible nonunit slope.

## 29. A weight perturbation and a translation

Give $s,x,y,z,t$ the weights
$$
 0,\quad -N,\quad dN-Mpq,\quad -Mq,\quad -Mp,
 \qquad 0\le Mpq<N.
$$
The initial equation is $x^dy+z^p+t^q=0$. Write $A_0$ for this initial
ring in the four original variables. The [transfer argument](../../KorasRussell/Cylinders/Slopes/Transfer.lean)
applies to the full cylinder $A_0[s]$. Reduction in $z$ remains valid
there since $s$ is independent. A locally nilpotent derivation of $A_0$
killing $y$ must be zero. Indeed take its leading part for the two weights
of §5 and apply §8. Consequently a locally nilpotent derivation on
$A_0[s]$ killing $y$ must vanish on all of $A_0$, since otherwise the
leading part in $s$ would give a nonzero such derivation on $A_0$.
See [ConeRigidity.lean](../../KorasRussell/Cylinders/Slopes/ConeRigidity.lean).

A coordinate system has a generator of strictly positive weight since it
generates $y$. Every monomial of strictly positive weight contains $y$.
Pick a partial derivative annihilating such a generator and the coordinate
being tested. Its initial derivation kills $y$ by factorial closure.
It is nonzero and kills $A_0$, so its kernel is $A_0$.
Thus **every initial coordinate is independent of $s$**.
See [InitialCoordinate.lean](../../KorasRussell/Cylinders/Slopes/InitialCoordinate.lean).

Take $M=1$, $N=pq+1$. If $a$ has nonzero value $c$ on $x=z=t=0$,
then $1-a/c$ has weight at most $-1$ since $a\in k[x,z,t]$.
Choose $m$ large enough that $b(1-a/c)^m$ has strictly negative weight.
This differs from $b$ by a multiple of $a$, so translation of $s$
makes the new coordinate have initial form $cs$, a contradiction.
This proves the second assertion. The order estimate is in
[Strict.lean](../../KorasRussell/Cylinders/Slopes/Strict.lean).

For $M=0$, $N=1$ all of $k[x,z,t]$ has weight at most zero. Its
component at zero has the original residue on the cusp, by setting
$x=0$ in both presentations. If also $b\in k[x,z,t]$, independence of
the initial form from $s$ implies the slope has zero residue there,
so $x\mid a$. See [PurePole.lean](../../KorasRussell/Cylinders/Slopes/PurePole.lean).

## 30. The exceptional parameter on a coordinate level

Apply the ordinary-fibre comparison of §15 with $F=as+b$ replacing
the marked function. Every level $F=c$ is a polynomial three-space,
so for general $c$ the image of the prime $x$ stays prime. If $x\mid a$
and $b$ agrees with some element of $k[x,z,t]$ modulo $x$, the residue
of $F$ at $x=0$ is a polynomial $G(\lambda)$ in the parameter of §13.
This cannot be constant since on a general level its value would make
$x$ a unit. The order-one gap gives $\deg G\ge2$.
A general level has two distinct parameters over $x=0$, contradicting
the two-power conductor test of §26 for the single prime $x$.
This proves the third assertion. Together with the unperturbed weight
calculation it excludes $b\in k[x,z,t]$, and translating $s$ by any
$r\in A$ gives the last assertion of §28.
See [FibreObstruction.lean](../../KorasRussell/Cylinders/Slopes/FibreObstruction.lean)
and [LinearFibre.lean](../../KorasRussell/Cylinders/Slopes/LinearFibre.lean).
