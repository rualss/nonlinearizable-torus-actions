# Verticality in a polynomial decomposition

## 1. Statement

Let $K$ be algebraically closed of characteristic zero, $2\le p<q$, $\gcd(p,q)=1$, $d\ge2$ and $k\ge0$. Write

$$
B=K[x,y,z,t,s_1,\ldots,s_k]/(x+x^dy+z^p+t^q).
$$

Fix an arbitrary isomorphism $B\simeq T[w]$ of $K$-algebras. Keep the names $y,z,t$ for their images, write $g$ for the image of $x$ and assume $n=\deg_w g>0$. Put $I=(g,z,t)$ and $J=I\cap T$.

**Theorem.** If $n\le p$, then $I=J[w]$. If $\partial_w z\in I$, the conclusion holds for $n\le\min(2p,q)$.

This proves the two verticality implications of the tenth-cycle manuscript on polynomial covers and verticality, §1, Theorem 1. The proof places no polynomiality hypothesis on $T$. The [Lean statements](../../Statements/Verticality.lean) and [proofs](../../KorasRussell/CyclicCovers/Verticality.lean) express equality of ideals. In particular the distinguished locus is a product with the affine line, since $T[w]/I\simeq(T/J)[w]$ by [the polynomial quotient isomorphism](../../KorasRussell/CyclicCovers/ProjectedDegree.lean).

## 2. A nonvertical projection

The [coordinate ring of the locus](../../KorasRussell/CyclicCovers/SpecialLocusPrime.lean) is $K[y,s_1,\ldots,s_k]$, so $I$ is prime. In characteristic zero the two partial derivatives of $z^p+t^q$ generate $(z^{p-1},t^{q-1})$. Together with $x$ they define the same reduced locus as $I$. It is minimal over $(z,t)$. In fact, a prime between $(z,t)$ and $I$ contains $g(1+g^{d-1}y)$, and the second factor is congruent to $1$ modulo $I$. Krull's height theorem gives $\operatorname{ht} I\le2$.

Assume $J[w]\subsetneq I$. Then $J[w]$ is prime of height at most one. Since $B$ is factorial, $J[w]$ is principal. Evaluation at zero shows that $J$ is principal as well. If $g$ were in $J[w]$, a nonunit of $T$ would divide the prime polynomial $g$ of positive degree. This is impossible. These [projection arguments](../../KorasRussell/CyclicCovers/Projection.lean) also apply to $J=(0)$.

## 3. Contact on a polynomial line

Set $L=\operatorname{Frac}(T[w]/I)$ and let $\omega$ be the image of $w$ in $L$. Map the coefficients of $T[w]$ to $L$, keeping the polynomial variable free. In $L[w]$ the polynomials $\bar g,\bar z,\bar t$ vanish at $\omega$. Set $\ell=w-\omega$.

Choose $i,j\in\{1,2\}$ so that $\ell^i\mid\bar z$ and $\ell^j\mid\bar t$. With $ip<jq$, the defining relation shows that $\ell^{ip}\mid\bar g$, since $1+\bar g^{d-1}\bar y$ is coprime to $\ell$. If $n\le ip$, the nonzero polynomial $\bar g$ must therefore be $a\ell^{ip}$. Dividing the defining relation by $\ell^{ip}$ and evaluating at $\omega$ gives

$$
a=-\left((\bar z/\ell^i)(\omega)\right)^p .
$$

The [calculation](../../KorasRussell/CyclicCovers/LinearBranch.lean) with $ip>jq$ follows by interchanging $z,p$ and $t,q$. The two largest coefficients of the pure power are $a$ and $-ip\,a\omega$. Thus $\omega$ lifts to an element $\Omega$ of $S=T_J$.

## 4. Contradiction by a cyclic cover

The map $S\to L$ has principal kernel $(f)$, and one can lift $(\bar z/\ell^i)(\omega)$ to $b\in S$ by monic polynomial division and evaluation at $\Omega$. Put $H=b(w-\Omega)^i$. The preceding calculation gives $g=-H^p+fG$ in $S[w]$. At $w=\Omega$, each of $g,z,t$ vanishes modulo $f$. Since $d,p,q\ge2$, the defining relation gives $f^2\mid g(\Omega)$. It follows that $G(\Omega)$ is divisible by $f$. If $f=0$, take $G=0$.

By [universal factoriality](Factorial.md), adjoining a root of $-U^p-g$ gives a factorial ring, even after localizing the coefficients at $J$. The [contact criterion](Contact.md) applied to the proper ideal of polynomials vanishing at $\Omega$ modulo $f$ contradicts this factorization of $g$. See [the residue calculation](../../KorasRussell/CyclicCovers/ResiduePower.lean) and [the lift](../../KorasRussell/CyclicCovers/ResidueLift.lean).

For $i=j=1$ the smaller contact order is $p$. If $\partial_w z\in I$ one can take $i=2$, $j=1$. The equality $2p=q$ is excluded by coprimality. This proves both implications.
