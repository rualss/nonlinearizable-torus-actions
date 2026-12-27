# Contact in the local ring of a Koras–Russell cylinder

## 1. Statement

Let $K$ be algebraically closed, $p,d>0$, $q\ge0$, $\gcd(p,q)=1$, and $B=R_{p,q,d}^{[m]}$ as in [the factoriality theorem](Factorial.md), with $m\ge0$. Fix a prime ideal $P\subset B$, and let $R=B_P$ with maximal ideal $\mathfrak m$.

**Theorem.** If $Q\in K[u]$ has degree at least two, $H,F,G\in R$, and $Q'(H),F,G\in\mathfrak m$, then

$$
x\ne Q(H)+FG .
$$

In particular, $x\ne H^m+FG$ for $m\ge2$ and $H,F,G\in\mathfrak m$. This includes every point of the singular locus of the special fibre. The ring here is the ordinary localization. No claim is made for its completion.

This strengthens the obstruction in §3 of the tenth-cycle manuscript on polynomial covers and verticality. The [Lean theorems](../../KorasRussell/CyclicCovers/Contact.lean) and [specifications](../../Statements/Contact.lean) allow every prime $P$, including nonclosed points.

## 2. A factorization argument

Set $p(U)=Q(U)-x\in R[U]$. By [localization of a monogenic cover](../../KorasRussell/CyclicCovers/LocalizedCover.lean), $A=R[U]/(p)$ is factorial. Since $p$ has degree at least two, it cannot have a root in $R$. Otherwise $U-H$ would be a proper nonunit divisor of a prime polynomial.

Suppose $p(H)=F_1G\ne0$, where $F_1=-F$. Then $U-H$ divides $F_1G$ in $A$. Unique factorization allows a decomposition in $A$

$$
U-H=ab,\qquad a\mid F_1,\qquad b\mid G .
$$

Choose polynomial representatives $a(U)$ and $b(U)$. Evaluation at $H$ defines a homomorphism $A\to R/(F_1G)$. As $U-H$ divides both $aG$ and $F_1b$ in $A$, this map gives

$$
F_1G\mid a(H)G,\qquad F_1G\mid F_1b(H).
$$

Cancellation in $R$ shows $a(H),b(H)\in\mathfrak m$. Write $U-H=a(U)b(U)+p(U)w(U)$ upstairs. Differentiating and evaluating at $H$, every term on the right belongs to $\mathfrak m$ while the derivative on the left is $1$. This contradiction proves the assertion.

The [general criterion](../../KorasRussell/CyclicCovers/ContactCriterion.lean) requires only the divisor decomposition property of the extension ring, together with $p(H)\ne0$. It applies to any proper ideal containing $F_1,G$ and $p'(H)$. The proof avoids choosing a branch of the cover above the given point.
