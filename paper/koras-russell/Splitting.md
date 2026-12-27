# Vertical divisors after a polynomial cover

## 1. Coprime degrees

Use the notation of [the factoriality theorem](Factorial.md). Suppose $B\simeq T[w]$ as $K$-algebras, with the marked function $x$ represented by $g(w)$ of positive degree $n$. Let $Q(u)\in K[u]$ have degree $m>0$ and put

$$
R=T[w,u]/(Q(u)-g(w)).
$$

**Theorem.** If $\gcd(m,n)=1$, every prime element $f$ of $T$ stays prime in $R$. In particular $Q(u)-g_f(w)$ is irreducible over the function field $\operatorname{Frac}(T/(f))$ of the divisor.

This is the coprime-degree assertion of the tenth-cycle manuscript on splitting of vertical divisors, §1, Theorem 1. The [Lean proof](../../KorasRussell/CyclicCovers/Splitting/Coprime.lean) and [specification](../../Statements/CoprimeSplitting.lean) work over algebraically closed fields of arbitrary characteristic. The coefficients of $Q$ have no separability condition.

## 2. A weighted degree

Every element of $R$ has a unique representative $F(w,u)$ of degree less than $m$ in $u$, since the leading coefficient $b$ of $Q$ is a unit. Substitute

$$
w=W^m,\qquad u=V W^n .
$$

Write $D(F)$ for the degree in $W$ and $H_F(V)$ for the leading coefficient. All powers of $V$ in the leading coefficient are congruent modulo $m$, since the equation $mi+nj=D(F)$ determines $j$ modulo $m$. Therefore $H_F$ is a single nonzero monomial whenever $F\ne0$. All monomials have nonnegative weight and only scalars have weight zero. These claims are proved in [Weight](../../KorasRussell/CyclicCovers/Splitting/Weight.lean) and [CoprimeDegree](../../KorasRussell/CyclicCovers/Splitting/CoprimeDegree.lean).

If $F,G$ are nonzero and $L$ is the reduced representative of their product, then $FG-L$ is a multiple of the defining equation, whose top form is $bV^m-a$ with $a$ the leading coefficient of $g$. If $D(L)>D(F)+D(G)$, the binomial would divide $H_L$ of degree less than $m$. In the opposite strict inequality it would divide the monomial $H_FH_G$, also impossible since the binomial has nonzero constant coefficient and positive degree. Thus [the degree adds on products](../../KorasRussell/CyclicCovers/Splitting/Product.lean).

## 3. Descent of factors

Every factor of a nonzero scalar in $R$ must have weight zero, so lies in $T$. Since $R$ is factorial by polynomial base change, each prime element of $T$ is prime in $R$. The [specialization and localization argument](../../KorasRussell/CyclicCovers/Splitting/Fibre.lean) identifies this primality with primality of the polynomial over $\operatorname{Frac}(T/(f))$. The converse uses monic division to reflect divisibility through the embedding of coefficient rings.

## 4. A unit-rank estimate in arbitrary degree

Let $L$ be any field of characteristic zero and $Q,g\in L[X]$ of positive degrees $m,n$. Put $d=\gcd(m,n)$, $r=m/d$, $s=n/d$ and write $b,a$ for the leading coefficients of $Q,g$. Let $h$ be the number of monic irreducible factors over $L$ of

$$
Y^d-a/b.
$$

**Theorem.** A family of units in $L[w,u]/(Q(u)-g(w))$ that is multiplicatively independent modulo $L^\times$ has at most $h-1$ members.

The [formal statement](../../Statements/UnitRank.lean) quantifies over all finite families and all integer exponent vectors. The [proof](../../KorasRussell/CyclicCovers/Splitting/UnitRank.lean) uses no smoothness hypothesis.

Use the weighted substitution of §2 with weights $r,s$. Every nonzero reduced leading coefficient $H(V)$ has degree less than $m$ and has the form $V^e H_0(V^r)$, because all exponents lie in one congruence class modulo $r$. For each monic irreducible factor $j(Y)$ of $Y^d-a/b$, take the elements for which $j(V^r)$ does not divide $H(V)$. These sets cover the nonzero elements, since otherwise the product $V^m-a/b$ would divide $H$. On its set the polynomial $j(V^r)$ is relatively prime to $H(V)$, by the compressed expression and a Bézout identity in $L[Y]$. The [factor calculation](../../KorasRussell/CyclicCovers/Splitting/Branches.lean) and [leading congruence](../../KorasRussell/CyclicCovers/Splitting/Product.lean) now show that each set is closed under multiplication and that the weighted degree is additive there.

For $\ell$ independent units, pull these sets back along the product map from $\mathbb Z^\ell$. The weighted degree is positive off the origin. On each additive submonoid, degree extends to the group of differences and then to a rational linear functional on $\mathbb Q^\ell$, using divisibility of $\mathbb Q$. At every nonzero rational point at least one of the $h$ functionals is positive, as seen by clearing denominators. Their combined linear map to $\mathbb Q^h$ is injective and misses the vector with all entries $-1$. Hence $\ell<h$. This [lattice argument](../../KorasRussell/CyclicCovers/Splitting/Cone.lean) avoids computing valuations on a projective completion.

## 5. Counting the components over a divisor

For a prime $f$ of $T$, let $r_f$ count the monic irreducible factors of the polynomial $Q(u)-g_f(w)$ in $\operatorname{Frac}(T[w]/(f))[u]$. This is the function field $\operatorname{Frac}(T/(f))(w)$ by the polynomial quotient isomorphism. The equation has invertible leading coefficient in $u$.

**Theorem.** In characteristic zero every vertical divisor is reduced in the cover. For every finite family of pairwise nonassociated prime elements of $T$,

$$
\sum_f(r_f-1)<h .
$$

See the [specifications](../../Statements/Splitting.lean), [reducedness proof](../../KorasRussell/CyclicCovers/Splitting/Reduced.lean), and [bound](../../KorasRussell/CyclicCovers/Splitting/Bound.lean).

To check reducedness, a common root of the reduced equation and $Q'$ would be a scalar since $K$ is algebraically closed. This would give $f\mid g-\alpha$ for some $\alpha\in K$, contrary to primality of the nonconstant $g-\alpha$ in $T[w]$. Thus the reduced equation is squarefree. The kernel of reduction to the generic vertical fibre is exactly $(f)$ by unit-leading division.

Each irreducible factor $j$ determines a map to a field. In the factorial ring $R$ choose a prime divisor $p_j$ of $f$ in the kernel of this map. The kernel is exactly $(p_j)$. Indeed, if $x$ maps to zero, multiply by a lift of the product of the other factors after clearing denominators. The resulting product $xy$ belongs to $(f)$, and $y$ does not belong to the kernel by squarefreeness. Thus $p_j\mid x$. This proves [the component correspondence](../../KorasRussell/CyclicCovers/Splitting/Decomposition.lean). The primes $p_j$ are distinct up to associates and contract to $(f)$ on $T$.

Omit one component in each fibre. The remaining elements give units on the generic curve. Their multiplicative independence modulo $L^\times$, for $L=\operatorname{Frac}(T)$, follows by subtracting the order at the omitted component from the order at each retained component. These differences vanish on every scalar, and recover the individual exponents after clearing denominators. This is the [independence argument](../../KorasRussell/CyclicCovers/Splitting/Independent.lean). Section 4 gives the bound.

## 6. Cyclic covers

Let $Q(u)=u^m+\alpha$, $m>0$. Now $r_f$ is the greatest divisor $j$ of $m$ such that $g_f-\alpha$ is a $j$-th power in $\operatorname{Frac}(T/(f))[w]$. Each $r_f$ divides $h$, and distinct prime divisors give pairwise coprime counts. Consequently the product of the counts over any finite set of distinct prime divisors divides $h$. See [the cyclic theorem](../../KorasRussell/CyclicCovers/Splitting/Cyclic.lean) and [the separate statements](../../Statements/CyclicSplitting.lean).

The [binomial argument](../../KorasRussell/CyclicCovers/Splitting/Binomial.lean) works in any characteristic-zero field $L$ containing $K$. For $a\in L^\times$, choose a root $\xi$ of an irreducible factor of $X^m-a$ of degree $t$. Its norm satisfies $N(\xi)^m=a^t$. Thus $\xi^t$ and $N(\xi)$ differ by a root of unity, so $\xi^t\in L$. Minimality of $t$ implies that $t$ divides every positive exponent $j$ for which $\xi^j\in L$. In particular $t\mid m$ and $a$ is an $(m/t)$-th power. Conversely, if $a=c^j$ with $j\mid m$, then $\xi^{m/j}\in L$ by the same root-of-unity argument. Hence $j\mid m/t$. All irreducible factors have the same degree, and squarefreeness gives their number as $m/t$. For the vertical equation a [denominator calculation](../../KorasRussell/CyclicCovers/Splitting/PowerResidue.lean) and integral closedness take the root in the polynomial ring.

Applied to the binomial at infinity, this calculation identifies $h$ with the greatest divisor of $\gcd(m,n)$ for which the leading coefficient of $g$ is a corresponding power in $T$. For each $f$, the smaller cover of degree $r_f$ splits completely above $f$. Therefore the upper bound in §5 forces exactly $r_f$ factors at infinity for that smaller cover. This implies $r_f\mid h$ for the original cover. Any common divisor $j>1$ of two counts would give two completely split fibres in the cover of degree $j$, contradicting §5.

## 7. The full unit group

Let $S$ contain one representative of each split prime of $T$, up to associates. The bound in §5 implies finiteness. Set

$$
N=\sum_{f\in S}(r_f-1).
$$

**Theorem.** For $L=\operatorname{Frac}(T)$ there is a group isomorphism

$$
L^\times\times\mathbb Z^N\ \simeq\
\bigl(L[w,u]/(Q(u)-g(w))\bigr)^\times
$$

whose restriction to the first factor is the natural map. Moreover $N<h$ with $h$ as in §4.

The [Lean theorem](../../KorasRussell/CyclicCovers/Splitting/UnitLattice.lean) and [specification](../../Statements/UnitLattice.lean) include the finite set of representatives, its completeness and the isomorphism on scalar units. Section 5 establishes independence of the chosen generators. For generation, [clear the denominators](../../KorasRussell/CyclicCovers/Splitting/Clearing.lean) of a generic unit and its inverse. The product of the resulting elements is a nonzero scalar in $T$, so every prime factor lies over a scalar prime. If the fibre has a single component, its prime belongs to the scalar group up to a global unit, and those units are constant. If the fibre splits, the product of its distinct prime components is associated to the scalar prime. Thus the omitted component is the inverse of the product of the retained components modulo scalars. This proves [generation](../../KorasRussell/CyclicCovers/Splitting/ScalarDivisors.lean) and the [direct product description](../../KorasRussell/CyclicCovers/Splitting/Coordinates.lean).

## 8. Smoothness and geometric integrality

**Theorem.** In characteristic zero the generic curve is smooth over $L$ and geometrically integral.

The [Lean statement](../../Statements/GenericCurve.lean) uses algebraic smoothness in Mathlib and asks for a domain after tensoring with every extension field of $L$. The [proof](../../KorasRussell/CyclicCovers/Splitting/Geometry.lean) works entirely in the coordinate algebra.

For every $c\in K$, the polynomial $g-c$ is prime of positive degree in $T[w]$. It stays prime after passage to $L[w]$, hence is separable. All the roots of $Q'$ belong to $K$. At such a root $\beta$ the polynomials $g-Q(\beta)$ and $g'$ are coprime. A Bézout identity for each linear factor shows that the two partial derivatives of $Q(u)-g(w)$ generate the unit ideal on the curve. This calculation persists after extension of the field. For [smoothness](../../KorasRussell/CyclicCovers/Splitting/Smooth.lean), lift both coordinates through an arbitrary square-zero ideal and correct their values by multiples of the error in the relation using a Bézout combination of the partial derivatives. The first-order Taylor identity gives an exact lift.

To see [connectedness](../../KorasRussell/CyclicCovers/Splitting/Connected.lean), suppose $e$ is a nonzero idempotent. Some leading-form condition of §4 holds for $e$. On that part degree is additive, so $D(e)=D(e^2)=2D(e)$ and $e$ is a scalar. The only possible nonzero idempotent is $1$. A nontrivial factorization of the equation would yield comaximal factors by the partial derivative calculation, hence a nontrivial idempotent. Thus the equation is irreducible. The [tensor product comparison](../../KorasRussell/CyclicCovers/Splitting/Curve.lean) identifies changing coefficients with extending scalars, as required for geometric integrality.
