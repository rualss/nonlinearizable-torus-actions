# Finite-order gluing across a principal divisor

## Statement

Let $k$ be a field, $B=k[X_1,\ldots,X_s]$, $R$ a commutative $k$-algebra and $C=R[u_1,\ldots,u_n]$. Let $x\in B$ be a nonzero nonunit and let multiplication by $t\in R$ be injective on $C$. Write $v$ for $n$ indeterminates over $B$. Suppose a $k$-algebra map $f:B\to C$ with $f(x)=t$ and a tuple $\xi\in C^n$ have these properties.

1. For each $a\in B$, the difference $f(a)-f(a)|_{u=0}$ lies in $tC$.
2. The map $F:B[v]\to C$ extending $f$ by $v_i\mapsto u_i$ induces an isomorphism modulo $(x)$ and $(t)$.
3. For each $b\in C$ there is some $m\ge0$ such that $t^m b\in f(B)[\xi]$.

Then there is a $k$-algebra isomorphism $E:B[v]\to C$ carrying $x$ to $t$ with $E(a)\equiv f(a)\pmod{tC}$ for all $a\in B$.

See [the theorem](../../KorasRussell/Gluing/Polynomial.lean#L77), [the open and closed conditions](../../KorasRussell/Gluing/Divisor.lean) and [the comparison statements](../../Statements/Gluing.lean). The hypotheses require actual functions generating off the divisor. Applying this result to a specific family requires constructing those functions. The proof gives a finite-order alternative to the completed Jacobian argument of cycle 7, §§20–21.

## The finite inverse calculation

Choose a common $m$ and polynomials $H_i$ over $B$ with $H_i(\xi)=t^m u_i$, where coefficients are evaluated via $f$. Choose $l>m$ and set $N=m+l+1$. The isomorphism on the divisor lifts to an isomorphism modulo every power by [regularity and successive approximation](../../ComplexityTwo/Gluing.lean). Thus there is a tuple $P$ of polynomials in $B[v]$ such that

$$
F(P_i)\equiv\xi_i\pmod{t^N C},\qquad
H_i(P)\equiv x^m v_i\pmod{x^N B[v]} .
$$

Write $J$ for the matrix whose columns are the gradients of the $P_i$ at zero. The gradient at zero of every polynomial in $P$ belongs to the column span of $J$, by the product rule. Applying this to each $H_i$ gives matrices $U,D$ with $JU=x^mD$ and $D\equiv 1\pmod{x}$. See [approximation](../../KorasRussell/Gluing/Approximation.lean) and [first-order formulas](../../KorasRussell/Gluing/FirstOrder.lean).

## A basis of the integral lattice

Multiplication by the adjugate of $D$ gives $JK=KJ=x^m r\,1$ with $r=\det D\equiv1\pmod{x}$. To exchange the factors, multiply the equality $J(KJ)=J(x^m r\,1)$ by the adjugate of $J$ and use $\det J\ne0$.

Set $M=\{v\in B^n:Jv\in x^m B^n\}$ and let $q(v)=Jv/x^m$. The lattice contains $x^m B^n$. The map $q$ is surjective modulo $x$ since $q(Kv)=rv$. If $q(v)\equiv0\pmod{x}$, then $rv=Kq(v)\equiv0\pmod{x}$. Hence $v=xw$, and cancellation shows $w\in M$. Thus the kernel of reduction of $q$ is $xM$.

The [projectivity criterion](../../ComplexityTwo/Projective.lean) now applies. Quillen–Suslin gives a free module, and the two inclusions up to multiplication by $x^m$ give rank $n$. Choose a basis matrix $V$ of columns in $M$ and form $W$ by applying $q$ to each column. Then $JV=x^mW$, the column span of $V$ contains $x^m B^n$, and the reduction of $W$ is surjective. These are precisely the conclusions of [polynomial_lattice](../../KorasRussell/Gluing/FiniteLattice.lean#L159).

The [Quillen–Suslin proof](../../KorasRussell/Gluing/Atlas/QuillenSuslin.lean) is adapted from [Atlas Lean at commit 035e180](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Algebra/Module/QuillenSuslin.lean). The original copyright notice and [license](../../KorasRussell/Gluing/Atlas/LICENSE) accompany the source. The changes update three Mathlib APIs. The same strict compilation and kernel checks cover this proof.

## Dilation and saturation

Dilate the variables of $C$ by $u\mapsto t^l u$. Denote this map by $\sigma$ and put $g=\sigma f$. For a column $v$ of $V$, write $w=q(v)$ and $p=\sum_i v_iP_i$. Then

$$
\sum_i g(v_i)\sigma(\xi_i)-g(p(0))
\equiv t^{m+l}\sum_i g(w_i)u_i\pmod{t^N C}.
$$

Indeed the quadratic remainder in Taylor's formula has order at least $2l\ge N$. The [normalized coordinate](../../KorasRussell/Gluing/Dilate.lean) is the left side divided by $t^{m+l}$. These coordinates, with base map $g$, generate after inversion of $t$ by the spanning property of $V$. They induce a surjection on the special fibre by the spanning property of $W$. This is an isomorphism there since the source fibre is Noetherian and already isomorphic to the target fibre. See [the coordinate tests](../../KorasRussell/Gluing/Coordinates.lean).

Injectivity on each infinitesimal thickening implies global injectivity, since a nonzero polynomial cannot be divisible by every power of the nonunit $x$. A preimage of $t^i b$ is divisible by $x^i$ by the same injectivity on the thickening of order $i$. Cancellation of $t^i$ gives a preimage of $b$. This proves the theorem.
