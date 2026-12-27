# Global relative cancellation for a homogeneous pair

## 1. Statement

Let $k$ be an algebraically closed field of characteristic zero. Fix
$m,r\ge 2$ and let $A=k[x,y,z]$. Define

$$
u=xz-y^m,\qquad S=x^r+uy,\qquad xv=S^m+u^{m+1}.
$$

The last equation defines a polynomial, as follows from the
[divided-difference formula](PolynomialPair.md). Set $f=uv$ and
$d=mr-1$. The case $m=2$, $r=3$ gives
$v=u^2z+2x^2uy+x^5$.

**Theorem.** Suppose
$B=A[l_1,\ldots,l_n]=C[s_1,\ldots,s_n]$
is a polynomial extension in both presentations, and $u,v\in C$.
There exists an isomorphism of $k$-algebras $A\to C$ preserving
both $u$ and $v$.

Equivalently, if an isomorphism of the two cylinders sends $u,v$ to
the images of given elements $a,b\in C$, there is an isomorphism
$A\to C$ sending $u,v$ to $a,b$. This is the formulation of
[Relative.homogeneousCancellation](../../KorasRussell/RelativeCancellation/Homogeneous.lean),
with an [independent specification](../../Statements/HomogeneousCancellation.lean).
The theorem does not require the given cylinder isomorphism to restrict to
the new isomorphism of the bases.

This is the homogeneous case $F(U)=U$, $P(X,U)=X^r$ of the relative
program in cycle 7, *Relative cancellation over the kernel of a locally
nilpotent derivation*, Theorem 2, and cycle 10, *Pairs*, §1. The proof
below uses polynomial paths and divisibility. It applies for arbitrary
$n$, including $n=0$.

## 2. Two open presentations and a fixed residue

Write $R=k[u,v]$. The [open chart and cancellation theorem](PolynomialPair.md)
gives

$$
B_f=R_f[S,l_1,\ldots,l_n],\qquad C_f=R_f[T].
$$

Multiplying $T$ by a power of $f$, we may assume $T\in C$. We use this
description in the form that every $c\in C$ satisfies
$f^N c\in R[T]$ for some $N\ge0$. If an element of $B$ belongs to $C_f$
it belongs to $C$, by comparing degrees in the variables $s_i$.

There is some $c\in C$ with $c-S\in fB$. Indeed, let $E$ be any derivative
with respect to $s_i$. It kills both marked functions, so

$$
v Ex=mS^{m-1}ES,\qquad
ES=r x^{r-1}Ex+uEy .
$$

Since $u$ is relatively prime to $x$, it is also relatively prime to
$S$ and $v$. Any common factor of $S,v$ divides $u^{m+1}$, so the first
equality gives $v\mid ES$. Eliminating $Ex$ shows that
$u\mid (1-mr)S^m ES$, hence $u\mid ES$. Thus $f\mid ES$.
As every positive integer is invertible, all nonconstant coefficients of
$S$ in the second polynomial presentation are divisible by $f$. Take the
constant coefficient for $c$.

The implementation is in
[OpenGenerator](../../KorasRussell/RelativeCancellation/Homogeneous/OpenGenerator.lean),
[Coprime](../../KorasRussell/RelativeCancellation/Homogeneous/Coprime.lean)
and [Congruence](../../KorasRussell/RelativeCancellation/Homogeneous/Congruence.lean).

## 3. Normalizing the initial form of the open generator

Assign $x,y,z,l_i$ the respective positive weights $m+1,r,mr-m-1,1$.
Then $u,v,S$ have weights $mr,(m+1)d,(m+1)r$, and
$\mathrm{wt}(S)<\mathrm{wt}(f)$. In particular $c$ has initial form $S$,
where initial means the part of least weight.

Let $\widetilde R=B\cap R_f$. Taking a homogeneous component preserves
$\widetilde R$. To see this, multiply by a power of $f$ that clears the
denominator and then take the corresponding component in $R$.
Moreover $\widetilde R\subset C$. The generator $T$ cannot lie in
$\widetilde R$, as then $c$ and its initial form $S$ would lie there.
Subtract all the homogeneous components of $T$ below the first one
outside $\widetilde R$. Denote this remaining initial form by $\tau$.
In the first open chart $\tau$ has positive polynomial degree in
$S,l_1,\ldots,l_n$, so it is transcendental over $R$.

Write $f^N c=\sum a_i T^i$, with $a_i\in R$. The group of terms of
least weight cannot cancel, by transcendence of $\tau$. Hence
$f^N S=Q(\tau)$ for a nonzero polynomial $Q$ over $R$ whose terms have
the same weight. In the first open chart, specializing the extra
variables to zero gives a univariate composition of degree one.
It follows that $Q(Z)=aZ+b$. Evaluating at $S=1$ and $S=0$ and
subtracting shows that $a$ divides $f^N$ in $R_f$, so it is a unit
there. Consequently

$$
W=aT+b\in C,\qquad C_f=R_f[W],\qquad
\operatorname{in}(W)=f^N S .
$$

In particular $f^M c\in R[W]$ for some $M$.

See [Weights](../../KorasRussell/RelativeCancellation/Homogeneous/Weights.lean),
[InitialPolynomial](../../KorasRussell/RelativeCancellation/Homogeneous/InitialPolynomial.lean),
[OpenDegree](../../KorasRussell/RelativeCancellation/Homogeneous/OpenDegree.lean)
and [Normalization](../../KorasRussell/RelativeCancellation/Homogeneous/Normalization.lean).

## 4. A divisibility comparison

Take two polynomial paths over an extension field $L/k$, with parameter
$h$. Require the same values of $u,v$ on the two paths and suppose that
$f$ is a nonzero scalar times $h$. Write $\delta$ for the difference
between path evaluations, and suppose $\delta S$ is nonzero at $h=0$.

Introduce a separate scaling parameter $e$ and multiply each coordinate
by $e$ to the power of its weight. Let $s_0=\mathrm{wt}(S)$,
$f_0=\mathrm{wt}(f)$ and $w_0=Nf_0+s_0$. Write $\delta_e$ for the
difference on the scaled paths. The two polynomials

$$
A(e)=e^{-w_0}\delta_e W,\qquad
G(e)=e^{-s_0}\delta_e c
$$

belong to $L[h][e]$ by the initial-form calculation. They satisfy
$A(0)=f^N\delta S$ and $G(e)\equiv\delta S\pmod{f}$,
the latter because $c-S\in fB$. As the two scaled paths have identical
marks, $f^Mc\in R[W]$ implies that $A(e)$ divides $f^MG(e)$ after one
clears a power of $e$. This power can be cancelled because $A(0)\ne0$.

Remove the maximal common power of $f$ from the coefficients of $A$.
The resulting primitive factor divides $G$. On reduction modulo $f$ it
must be a nonzero constant since $G$ has nonzero constant residue.
Its value at $e=0$ then shows that the removed power was precisely $f^N$.
In particular $f^{N+1}\mid A(1)-A(0)$. Equivalently,

$$
h^{N+1}\mid\delta(W-f^N S).
$$

The formal argument appears in
[Gauss](../../KorasRussell/RelativeCancellation/Homogeneous/Gauss.lean),
[Secant](../../KorasRussell/RelativeCancellation/Homogeneous/Secant.lean)
and [Contact](../../KorasRussell/RelativeCancellation/Homogeneous/Contact.lean).

## 5. Descending the two residues

We explain how to remove one power at a time. Suppose $p\in B$ has
$\delta p$ divisible by $h$ on all pairs of paths just described.

On $u=0$, $v\ne0$, one has $x\ne0$, $S=x^r$ and $v=x^d$.
A point with first two coordinates $X,Y$ lifts to a polynomial path
with $u=h$, $v=X^d$ and $S=X^r-hY/d$. Set

$$
x(h)=\frac{S^m+h^{m+1}}{X^d},\quad
y(h)=\frac{S-x(h)^r}{h},\quad
z(h)=\frac{h+y(h)^m}{x(h)}.
$$

The second quotient is polynomial with constant term $Y$, as differentiation
at zero shows. The last is polynomial because $x(h)$ divides
$h^m(h+y(h)^m)$ and is prime to $h$. Keep the free variables constant.
Compare this point with the one having $x=\zeta X$ and every other
coordinate zero, for $\zeta$ a primitive $d$th root of unity.
The two $S$-values differ since $0<r<d$. The comparison shows that the
restriction to the $x$-axis is invariant under $\zeta$ and that its value
determines $p$ on the whole fibre. Thus $p$ reduces to a polynomial in
$v$ modulo $u$.

On $v=0$, $u\ne0$, write $\lambda=S/u$. Then $\lambda^m=-u$.
A point with $x=X$ and $S=S_0$ lifts with $u$ fixed, $v=h$ and
$S=S_0+hX/(mS_0^{m-1})$. Now $x(h)=(S^m+u^{m+1})/h$ has constant term
$X$. The formulas of the marked chart recover $y,z$ using only the unit
$u$. Compare with $x=z=l_i=0,\ y=\xi\lambda$ for $\xi$ a primitive
$m$th root. The same argument gives a polynomial in $u$ modulo $v$.

For these residue conclusions it suffices to test over the fraction
fields of the prime components. Both divisors are reduced. Indeed
$\partial_z u=x$ is relatively prime to $u$. The derivation fixing $x$
and sending $y,z$ to $x,my^{m-1}$ respectively kills $u$ and sends $v$
to $muS^{m-1}$, relatively prime to $v$. A repeated prime factor would
divide the corresponding derivative. Relative primality of $u,v$
permits omission of the other divisor in the tests.

The two residue polynomials agree at the origin. Their sum minus their
common constant gives $a\in R$ with $f\mid p-a$. Replacing $p$ by
$(p-a)/f$ preserves the difference bound with one fewer power of $h$.
Apply this step $N+1$ times to §4. For some $a\in R$ the result is

$$
W-f^N S-a\in f^{N+1}B,\qquad
\sigma=(W-a)/f^N\in C,\qquad \sigma-S\in fB .
$$

We still have $C_f=R_f[\sigma]$.
See [Paths](../../KorasRussell/RelativeCancellation/Homogeneous/Paths.lean),
[Divisors](../../KorasRussell/RelativeCancellation/Homogeneous/Divisors.lean),
[Residues](../../KorasRussell/RelativeCancellation/Homogeneous/Residues.lean),
[Descent](../../KorasRussell/RelativeCancellation/Homogeneous/Descent.lean)
and [Matching](../../KorasRussell/RelativeCancellation/Homogeneous/Matching.lean).

## 6. Recovery and saturation

Write $\sigma=S+uvH$. With the divided difference of §1 set

$$
x'=x+uH\Delta_m(\sigma,S),\quad
y'=\frac{\sigma-(x')^r}{u},\quad z'=\frac{u+(y')^m}{x'}.
$$

Then $x'v=\sigma^m+u^{m+1}$. The first quotient is exact because
$x'\equiv x\pmod u$. For the second, $x'$ is relatively prime to $u$
and divides $u^m(u+(y')^m)$ by the same polynomial identity used in §1.
Each recovered element belongs to $C$, by the cleared equations and
factorial closure of the coefficient algebra in $C[s_1,\ldots,s_n]$.

These elements have initial forms $x,y,z$, respectively. For the first
use $x'v=\sigma^m+u^{m+1}$ and the initial form $S$ of $\sigma$. For the
other two use the equations for $uy'$ and $x'z'$ in turn. Thus substitution
by the new triple, fixing the added variables, has identity initial terms.
It is injective. Moreover if the substituted polynomial is divisible by
$f$, its first homogeneous part is divisible by $f$ since $f$ is
homogeneous. Subtract that component and repeat. The substitution fixes
$f$, so the original polynomial is divisible by $f$.

Consequently $k[x',y',z']$ is saturated in $B$ with respect to $f$.
It contains $u,v,\sigma$ and lies in $C$. Its localization therefore
equals $C_f$. Saturation gives $k[x',y',z']=C$, and injectivity supplies
the required algebraic independence. See
[Recovery](../../KorasRussell/RelativeCancellation/Homogeneous/Recovery.lean),
[Filtered](../../KorasRussell/RelativeCancellation/Homogeneous/Filtered.lean)
and [Extension](../../KorasRussell/RelativeCancellation/Homogeneous/Extension.lean).

## 7. A monomial residue and a global slice

In the theorem one can replace $S=x^r+uy$ by $S=xG(x,u)+uy$ for any
$G$ with $G(X,0)=X^{r-1}$. The isomorphism still preserves $u,v$ with
the given $G$. Indeed write $G(X,U)=X^{r-1}+UH(X,U)$. The shear

$$
y'=y+xH(x,u),\qquad z'=z+H(x,u)\Delta_m(y',y)
$$

fixes $x,u$ and carries the old middle coordinate to the new one. Its
inverse uses $-H$. The identity for $xv$ then shows that the second mark
also transforms as asserted. Transfer the homogeneous theorem by this
automorphism. See [Shear](../../KorasRussell/RelativeCancellation/Shear.lean)
and [Relative.monomialResidue](../../KorasRussell/RelativeCancellation/MonomialResidue.lean).

For $B=A[l]$ let $D$ be a locally nilpotent derivation with $Ds=1$
and $Du=Dv=0$. By the [slice theorem](Relative.md), $B=(\ker D)[s]$.
The marked comparison above therefore gives an automorphism $\phi$ of
$B$ fixing $u,v$ such that $\phi(l)=s$ and
$D\phi(p)=\phi(\partial_l p)$ for every polynomial $p$. No condition
about $s$ already being a coordinate is used. This is
[Relative.monomialSlice](../../KorasRussell/RelativeCancellation/MonomialResidue.lean).
The explicit case

$$
u=xz-y^2,\qquad v=zu^2+2x^2yu+x^5
$$

is [Relative.freudenburgSlice](../../KorasRussell/RelativeCancellation/Freudenburg.lean).
The [monomial-residue specifications](../../Statements/MonomialResidue.lean)
and the [four-variable specialization](../../Statements/Freudenburg.lean)
include the exact conjugacy equation on the whole coordinate algebra.
