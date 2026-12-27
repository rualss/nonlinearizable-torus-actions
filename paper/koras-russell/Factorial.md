# Factoriality under polynomial base change

## 1. Statement

Let $K$ be an algebraically closed field. Let $p,q,d,k$ be natural numbers with $p,d>0$ and $\gcd(p,q)=1$. For any nonzero $Q\in K[u]$, put

$$
A_Q=K[u,y,z,t]/(Q(u)+Q(u)^d y+z^p+t^q),
\qquad R_Q=A_Q[s_1,\ldots,s_k].
$$

**Theorem.** The ring $R_Q$ is a unique factorization domain, its group of units is $K^\times$, and $u-\alpha$ is prime for every $\alpha\in K$. The result holds with arbitrary multiplicities among the roots of $Q$.

The usual Koras–Russell hypotheses $p,q,d\ge 2$ are included. In particular $Q=(u-\alpha)^m$ is allowed for every $m\ge 1$. The formal result also covers nonzero constant $Q$.

The theorem corresponds to §2, Theorem 2 of the tenth-cycle manuscript on polynomial covers and verticality. Its [explicit quotient formulation](../../KorasRussell/CyclicCovers/Factorial.lean#L50) and [intrinsic formulation](../../KorasRussell/CyclicCovers/Intrinsic.lean#L108) have separate [Lean specifications](../../Statements/Factorial.lean).

## 2. Comparing presentations

Write $B=K[x,y,z,t,s_1,\ldots,s_k]/(x+x^d y+z^p+t^q)$. The substitution $x\mapsto Q(u)$ gives

$$
B[u]/(Q(u)-x)\ \simeq\ R_Q .
$$

In the reverse direction each generator of $R_Q$ goes to its namesake. The defining equation of $B$ and the relation $Q(u)=x$ verify that this map exists. Both composites agree with the identity on the generators. The [comparison equivalence](../../KorasRussell/CyclicCovers/BaseChange.lean#L100) records compatibility with $u$ and the free variables. For $Q=X$, the [specialization](../../KorasRussell/CyclicCovers/Comparison.lean) directly identifies the four-variable coordinate rings.

## 3. The cusp and the vertical divisors

Over any field $K$, the polynomial $Z^p+t^q$ is prime in $K[t][Z]$. To see this, work first over $L=K(t)$ and put $a=-t^q$. If a monic polynomial $f$ of positive degree $r$ divides $Z^p-a$, write $\xi$ for the class of $Z$ in the $r$-dimensional $L$-algebra $L[Z]/(f)$. The determinant of multiplication by $\xi$ satisfies

$$
N(\xi)^p=N(\xi^p)=a^r .
$$

Write $N(\xi)=c/d_0$ with $c,d_0\in K[t]$ nonzero. Taking degrees gives $p\deg c=qr+p\deg d_0$, hence $p\mid r$. This proves irreducibility over $L$, and monicity gives irreducibility over $K[t]$. The [norm proof](../../KorasRussell/CyclicCovers/Cusp.lean) works in arbitrary characteristic and allows composite $p$.

Now regard the equation of $A_Q$ as a polynomial of degree one in $y$. Its two coefficients are relatively prime. Indeed, each divisor of $Q$ in $K[u,z,t]$ belongs to $K[u]$, and the coefficient of $z^p$ in $z^p+t^q+Q$ is $1$. This proves that $A_Q$ is a domain and the coefficient ring injects into it.

At a root $\alpha$ of $Q$, specialization gives the cusp equation with $y$ free. At a nonroot the specialized equation is linear with invertible leading coefficient, so $y$ can be eliminated. Both quotients are domains. The [kernel calculation](../../KorasRussell/CyclicCovers/Specialization.lean) and [fibre proof](../../KorasRussell/CyclicCovers/Fibres.lean) apply even when specialization lowers the degree in $y$.

## 4. Inversion and descent

The equation expresses $Q^d y$ as an element of $K[u,z,t]$. Thus every element of $A_Q$ becomes a polynomial in $u,z,t$ after multiplication by a suitable power of $Q$. This gives the [localization isomorphism](../../KorasRussell/CyclicCovers/OpenSet.lean#L38)

$$
R_Q[1/Q]\ \simeq\ K[u,1/Q][z,t,s_1,\ldots,s_k].
$$

The localized ring is factorial. The nonconstant irreducibles of $K[u]$ are associates of linear factors and their images in $A_Q$ are prime by §3. Apply [Nagata's criterion](https://doi.org/10.2969/jmsj/00910143) to the Noetherian domain $A_Q$, one prime at a time. If the next prime is already a unit, inverting it has no effect. This accounts for repeated factors of $Q$. The [Lean induction](../../KorasRussell/CyclicCovers/Nagata.lean) uses Mathlib's single-prime theorem. The general criterion is also given in the [Stacks Project, Tag 0AFU](https://stacks.math.columbia.edu/tag/0AFU).

## 5. Units

If $a,b\in A_Q$ and $ab=1$, choose $m,n$ with $aQ^m=F$ and $bQ^n=G$ in the coefficient ring $K[u,z,t]$. Then $FG=Q^{m+n}$ there, hence both $F$ and $G$ belong to $K[u]$. In the equality $aQ^m=F$, each irreducible factor of the denominator must divide $F$ already in $K[u]$. Otherwise a Bézout identity in $K[u]$ would make its image a unit in $A_Q$, against §3. Cancel these factors successively. The resulting polynomial is a unit and has no nonconstant irreducible factor, so it belongs to $K^\times$. The [unit proof](../../KorasRussell/CyclicCovers/Units.lean) is independent of the conclusion that $A_Q$ is factorial.

Finally, polynomial extension of a domain preserves unique factorization and primality of the displayed elements, and it introduces no new units. This gives all assertions for $R_Q$.
