# Relative cancellation in dimension one over factorial domains

## 1. Statements

Let $R$ be a factorial domain containing $\mathbb Q$. Let $B=R[X_i:i\in I]$
be a polynomial algebra, with no finiteness hypothesis on $I$.

**Theorem 1.** Suppose $A$ is an $R$-subalgebra of $B$ of transcendence
degree one over $R$ and is factorially closed in $B$. In other words, if
$xy\ne0$ and $xy\in A$ then $x,y\in A$. There exists $t\in A$ such that
evaluation at $t$ is an isomorphism $R[T]\to A$.

**Theorem 2.** For any commutative $R$-algebra $A$ and $n\ge0$, an
$R$-algebra isomorphism

$$
A[Y_1,\ldots,Y_n]\simeq R[X_0,\ldots,X_n]
$$

implies the existence of an $R$-algebra isomorphism $R[T]\simeq A$.

The Lean proofs are
[Relative.closedLine](../../KorasRussell/RelativeCancellation/ClosedLine.lean)
and
[Relative.cancelLine](../../KorasRussell/RelativeCancellation/Line.lean).
The [independent statements](../../Statements/RelativeLine.lean) prescribe
the actual evaluation map in Theorem 1 and the base in both isomorphisms
of Theorem 2. Theorem 2 treats the relative line that arises on the open
part of the common-pair problem of cycle 7, *Relative cancellation over
the kernel of a locally nilpotent derivation*, §§4–5, and cycle 10,
*Relative cancellation for two triangular transformations over an axis*,
§3. Passing from this open part to an entire threefold requires additional
arguments.

## 2. Choosing a generator

There is a polynomial of positive total degree in $A$, since otherwise
$A=R$. Choose one of least positive total degree $n$ and subtract its
constant coefficient. This preserves $n$ by minimality. Among such elements
of degree $n$ with zero constant coefficient choose $t$ minimal under
proper divisibility in $B$. Such an element exists by unique factorization.

If a nonzero scalar $r\in R$ divides $t$, then $t/r\in A$ by factorial
closure. Its total degree is $n$ and its constant coefficient is zero,
so $r$ must be a unit. See
[MinimalElement.lean](../../KorasRussell/RelativeCancellation/MinimalElement.lean).

A nonconstant polynomial has a nonzero partial derivative, and every
nonzero partial derivative has strictly smaller total degree. Moreover, a
scalar dividing all the partials of $t$ divides $t$ itself. Indeed, for
each monomial with a nonzero exponent $e_i$, the corresponding coefficient
in $\partial_i t$ is $e_i$ times the original coefficient. The positive
integer $e_i$ is invertible in $R$. These facts are recorded in
[Gradient.lean](../../KorasRussell/RelativeCancellation/Gradient.lean).

It follows that any $q\in A$ dividing every partial derivative of $t$ is
a unit in $B$. A nonzero partial of $t$ shows that $\deg q<n$, forcing
$q\in R$ by the choice of $n$. The preceding scalar argument applies.

## 3. The relative derivative

Let $y\in A$ be nonconstant. Choose a nonzero polynomial
$G(U,V)\in R[U,V]$ of least total degree satisfying $G(t,y)=0$. Such a
relation exists by the transcendence-degree hypothesis. At least one of
$G_U(t,y),G_V(t,y)$ is nonzero. Otherwise minimality would force both
partials of $G$ to vanish identically, making $G$ constant. In fact both
values are nonzero, since

$$
G_U(t,y)\nabla t+G_V(t,y)\nabla y=0
$$

and each gradient has a nonzero component. Reduce the fraction
$-G_U(t,y)/G_V(t,y)$ to relatively prime numerator $p$ and denominator
$q$ in $B$. Both belong to $A$ by factorial closure. The identity
$p\nabla t=q\nabla y$ implies that $q$ divides every component of
$\nabla t$, hence is a unit. Thus $z=p/q\in A$, again by factorial closure.
Choosing any nonzero component of $\nabla y=z\nabla t$ gives
$\deg z<\deg y$. This is
[LeastElement.differentiate](../../KorasRussell/RelativeCancellation/RelativeDerivative.lean).

## 4. Integration and cancellation

Induct on the total degree of $y$. Constants lie in $R$, and for positive
degree the preceding calculation gives $z=H(t)$ by induction. Take
$Q\in R[T]$ with $Q'=H$. Then every partial derivative of $y-Q(t)$
vanishes, so $y\in R[t]$. To verify freeness, a nonzero relation of least
degree in $t$ would differentiate to a smaller one using a nonzero partial
derivative of $t$. This proves Theorem 1.

Under the isomorphism in Theorem 2, the coefficient algebra $A$ embeds
into $R[X_0,\ldots,X_n]$. In particular $A$ is a domain and the map
$R\to A$ is injective. Additivity of transcendence degree gives
$\operatorname{trdeg}_R A=1$. The algebra $A$ is factorially closed in
$A[Y_1,\ldots,Y_n]$ by additivity of total degree on nonzero products.
Apply Theorem 1 to its image to conclude.
