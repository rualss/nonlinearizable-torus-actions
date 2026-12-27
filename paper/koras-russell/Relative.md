# Locally nilpotent derivations and polynomial slices

Let $k$ be a field of characteristic zero and $B$ a commutative $k$-algebra. Fix
a $k$-derivation $D$ of $B$ and write $A=\ker D$. The Lean implementation uses
Mathlib's derivations and the
[subalgebra of constants](../../KorasRussell/Derivations/Definitions.lean).
Local nilpotence means that each $x\in B$ satisfies $D^n x=0$ for some
$n\ge 0$ depending on $x$.

## 1. Slices

**Slice criterion.** Suppose $Ds=1$. Then $D$ is locally nilpotent if and only
if evaluation at $s$ gives a bijection $A[X]\to B$. The induced $A$-algebra
isomorphism carries $d/dX$ to $D$.

**Local slice theorem.** Suppose $D$ is locally nilpotent, $f=Ds$, $Df=0$
and multiplication by $f$ is injective on $B$. Then the $k$-algebra isomorphism

$$
A[1/f][X]\simeq B[1/f]
$$

sending $X$ to $s$ and extending the inclusion of $A$ exists. Both statements
hold without a domain hypothesis.

To see injectivity before localization, assume $p(s)=0$. Then $f p'(s)=0$.
If $p$ has positive degree, this gives a relation of smaller degree by
regularity of $f$. Induction reduces to $p'=0$, so $p$ is constant, and
evaluation on constants is the inclusion.

For surjectivity one has a quantitative assertion. Whenever $D^n x=0$, there
exists $p\in A[X]$ such that $p(s)=f^n x$. For $n=0$, take $p=0$. Given the
assertion at $n$, suppose $D^{n+1}x=0$. Write $f^n Dx=p(s)$ and choose an
antiderivative $q$ of $p$ over $A$. Then $D(f^{n+1}x-q(s))=0$. Thus $q$
plus a constant of $D$ represents $f^{n+1}x$. Localizing gives the claimed
isomorphism. If $f=1$, this argument gives surjectivity directly. Conversely,
every polynomial in the slice is annihilated by sufficiently many derivatives.

The formal declarations are
[LND.sliceCriterion and LND.sliceEquiv_conjugates](../../KorasRussell/Derivations/Slice.lean)
and
[LND.clearSlice and LND.localSlice](../../KorasRussell/Derivations/LocalSlice.lean).
The proof refines the slice argument of cycle 7, *Relative cancellation over
the kernel of a locally nilpotent derivation*, §§4 and 20.

## 2. Polynomial flows

Assume $D$ locally nilpotent. For each $x\in B$ there is a unique polynomial
$P_x(T)$ over $B$ whose $i$th derivative at zero equals $D^i x$ for every
$i\ge 0$. Existence follows by integrating $P_{Dx}$ and fixing the constant
term, with termination from local nilpotence. Uniqueness follows because
$i!$ is invertible. This gives $P'_x=P_{Dx}$. Inducting on the nilpotence
bounds of $x$ and $y$, the two polynomials $P_{xy}$ and $P_x P_y$ have the
same derivative and constant term. This proves multiplicativity. Additivity
and the action on scalars follow from the prescribed derivatives.

Write $\phi_t(x)=P_x(t)$ for $t\in k$. Applying $\phi_s$ coefficientwise
to $P_x(T)$ gives $P_x(T+s)$ by another induction on the nilpotence bound.
Hence $\phi_s\phi_t=\phi_{s+t}$ and $\phi_{-t}$ is inverse to $\phi_t$.

## 3. Factorial closure

Suppose now that $B$ is a domain. For a nonzero product $xy$, the degree of
$P_{xy}$ is the sum of the degrees of $P_x$ and $P_y$. The degree is zero
exactly on constants of $D$, which proves factorial closure of $A$. Also
$x\mid Dx$ implies $P_x\mid P'_x$ and therefore $P'_x=0$, giving $Dx=0$.

The proof of these facts used in cycle 7, §9 and cycle 9, *A common pair, the
rank of brackets and speed factors*, §3 appears in
[Flow.lean](../../KorasRussell/Derivations/Flow.lean). The main declarations
are LND.LocallyNilpotent.flow, LND.LocallyNilpotent.timeEquiv,
LND.factorialClosure and LND.noLogDerivative.

## 4. Scope

The [independent statements](../../Statements/Relative.lean) prescribe the
evaluation map and the action of the local isomorphism on generators.
The slice criterion yields a decomposition $B=A[s]$. In a relative
cancellation problem with prescribed functions $u,v$, the conditions
$Du=Dv=0$ are exactly $u,v\in A$. A polynomial presentation of the
original algebra alone gives no such conditions. The assertions above do
not determine whether $A$ itself is a polynomial algebra over $k$.
