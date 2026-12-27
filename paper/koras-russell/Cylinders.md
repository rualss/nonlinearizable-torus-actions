# Changing the modification exponent on a one-variable cylinder

## Theorem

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

The proof works without coprimality or distinctness of $p,q$. For the
Koras–Russell family one takes $k=\mathbb C$, $p,q\ge 2$ coprime. The theorem
does not determine whether the common cylinder is affine four-space.
The question whether two of the original threefolds are isomorphic is
separate.

The formal conclusion is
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
$2$ followed by inversion and composition proves the theorem for every
pair of exponents.
