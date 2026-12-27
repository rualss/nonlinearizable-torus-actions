# Koras–Russell cylinders and polynomial covers

Let $R_{p,q,d}=K[x,y,z,t]/(x+x^dy+z^p+t^q)$ and write $R^{[m]}$ for a polynomial extension by $m$ independent variables. The [Lean presentation](../../KorasRussell/Basic/CoordinateRing.lean) uses indices $0,1,2,3$ for $x,y,z,t$. A $K$-algebra equivalence induces an isomorphism of affine schemes in the opposite direction. Equality of the images of a marked coordinate is precisely compatibility with the structural homomorphisms from the polynomial algebra of the line.

## Theorems and proofs

**[Complexity two](Actions.md).** For each $n\ge5$, infinitely many effective actions of $\mathbb G_m^{n-2}$ on affine $n$-space over $\mathbb C$ have pairwise nonconjugate images. Each is regular, generically free and nonlinearizable with a unique fixed point. Each has a cyclic subgroup with disconnected fixed scheme. The proof classifies the images for all pairs $(q,d)$ in the construction by the set $\{1,2,q,2q(d-1)\}$ of periods of tangent stabilizers. It uses the affine-space charts provided by the next result.

**[Two stabilizations](DoubleCylinder.md).** For a field of characteristic zero and $q\ge1$ odd there is a $K[t]$-algebra isomorphism

$$
R_{2,1,2}^{[2]}\simeq R_{2,q,2}^{[2]}
$$

preserving the three functions $x,y,z$ modulo $t$ in the full double cylinder. The proof uses a quadric chart over the punctured line, two successive perturbations of its coordinates, polynomial approximation and finite-order gluing. The source is polynomial over $K$ by elimination of $t$. In particular, over the complex numbers the Russell cubic times the affine plane is affine five-space.

For every $d\ge2$, $R_{2,q,d}^{[2]}$ is polynomial over $K$. When $q\ge3$ is odd there is a number $s_q\in\{1,2\}$ such that $R_{2,q,d}^{[m]}\simeq K^{[m+3]}$ if and only if $m\ge s_q$, for every $d\ge2$. The proof uses the following comparison of modifications.

**Cylinders over the line.** Over any field of characteristic zero, for $p,q>0$ and $d,e\ge 2$,

$$
R_{p,q,d}^{[1]} \simeq R_{p,q,e}^{[1]} \quad\text{over } K[x].
$$

The [proof](Cylinders.md) uses polynomial shears, interpolation over a quotient by a power of $x$ and exact cancellation. It constructs inverse morphisms on the whole cylinder. This includes the singular cusp case with $p,q\ge2$ relatively prime. For every $m>0$, the two rings with $m$ free variables are likewise isomorphic over the line. Consequently the sets of positive levels at which they are polynomial algebras in $m+3$ variables coincide. For $p,q\ge2$ coprime the rings themselves are nonpolynomial and pairwise nonisomorphic for distinct $d$. Their Derksen and Makar-Limanov invariants are $K[x,z,t]$ and $K[x]$, respectively. Thus the sets of stabilization levels agree even at zero. This assertion leaves open whether the common cylinder is affine four-space.

**[Perturbed cylinders](Deformations.md).** Replace the term $x$ by $xQ(x,z,t)$ with $Q(0,0,0)\ne0$. For $K$ algebraically closed of characteristic zero, $p,q\ge2$ coprime and $d,e\ge2$, two such rings for $Q,P$ become isomorphic over $K[x]$ after adjoining a single variable if and only if

$$
P(0,c^q z,c^p t)\equiv c^{pq}Q(0,z,t)\pmod{(z^{p-1},t^{q-1})}
$$

for some $c\in K^\times$. The same criterion holds at every positive level. Necessity includes level zero.

**Polynomial base change.** Over an algebraically closed field of any characteristic, let $p,d>0$, $q\ge0$, $\gcd(p,q)=1$, $m\ge0$, and $0\ne Q\in K[u]$. The algebra

$$
R_{p,q,d}^{[m]}[u]/(Q(u)-x)
\simeq
\big(K[u,y,z,t]/(Q(u)+Q(u)^d y+z^p+t^q)\big)^{[m]}
$$

is a domain with unique factorization. Its units are exactly $K^\times$, and $u-\alpha$ is prime for each $\alpha\in K$. Thus every fibre of the parameter is integral, including the fibres over multiple roots of $Q$. The [proof](Factorial.md) uses a norm calculation for the cusp and descends unique factorization from the complement of the zero locus of $Q$.

**Locally nilpotent derivations.** The [slice and flow results](Relative.md) apply to derivations of commutative algebras over a field of characteristic zero. Inverting the regular invariant derivative of a local slice gives a polynomial presentation over the localized kernel. Factorial closure and the logarithmic derivative test assume the algebra is a domain.

**Local contact and verticality.** In every ordinary local ring $B_P$ of $B=R_{p,q,d}^{[m]}$ under the polynomial base change hypotheses, $x=Q(H)+FG$ is impossible if $\deg Q\ge2$ and $Q'(H),F,G$ are in the maximal ideal. In characteristic zero, suppose $2\le p<q$, $d\ge2$ and $B=T[w]$ as $K$-algebras. Set $I=(x,z,t)$. If $0<\deg_w x\le p$ then $I=(I\cap T)[w]$. With $\partial_w z\in I$ the upper bound can be raised to $\min(2p,q)$. See [local contact](Contact.md) and [verticality](Verticality.md).

**Quadratic discriminants.** Under the base change hypotheses in characteristic zero, suppose $x=A^2w^2+cw+b$ in $T[w]$ with $A\ne0$. After dividing $A,c$ by their gcd, write the resulting pair as $A_0,c_0$. Every $c_0^2-4A_0^2(b-\alpha)$ for $\alpha\in K$ is prime in $T$. Distinct members are relatively prime. The [norm descent](Discriminant.md) works without assuming $T$ polynomial.

**Common invariants.** Let $D,E$ be nonzero locally nilpotent derivations with distinct kernels on a factorial domain of transcendence degree four over a field of characteristic zero. The transcendence degree of their common kernel plus the rank of the five fields $D,E,[D,E],[D,[D,E]],[E,[D,E]]$ equals four. A common algebraically independent pair exists exactly when the three fields $D,E,[D,E]$ are dependent. See the [bracket criterion](BracketRank.md) and [explicit direction schemes](Directions.md), including polynomial kernels with no admissible direction or a unique projective direction in the given coordinates.

**The first function in a one-variable cylinder.** For an algebraically closed field of characteristic zero, $p,q\ge2$ coprime and $d\ge2$, let $R_{p,q,d}[s]=T[w]$. Then $x$ cannot equal $aP(w-r)+b$ for any $a,b,r\in T$, $a\ne0$ and any nonconstant $P\in K[w]$. For a monic polynomial of degree at most $\min(p,q)$ one may even allow coefficients in $T$. The [proof](Cylinders.md#18-separated-polynomial-expressions) requires no polynomiality of $T$. For any locally nilpotent derivation $E$ with a global slice one obtains $E^2 x=0\Rightarrow Ex=0$. In the original variable $s$ there is also a [degree-zero coordinate obstruction](Cylinders.md#25-coordinates-of-degree-zero-in-the-original-direction) and restrictions on slopes of affine-linear coordinates.

**Splitting in polynomial covers.** In characteristic zero under the polynomial base change hypotheses, put $B=R_{p,q,d}^{[m]}=T[w]$ and $x=g(w)$, with $g,Q$ nonconstant. Set $L=\operatorname{Frac}(T)$. The generic curve $Q(u)=g(w)$ over $L$ is smooth and geometrically integral. For each prime element $f$ of $T$, let $r_f$ count irreducible factors over the function field of the divisor. Put $s$ equal to the number of irreducible factors over $L$ of $Y^{\gcd(\deg Q,\deg g)}-\operatorname{lc}(g)/\operatorname{lc}(Q)$. Then

$$
\big(L[w,u]/(Q(u)-g(w))\big)^\times\simeq L^\times\times\mathbb Z^N,
\qquad N=\sum_{f\,/\,\sim}(r_f-1)<s.
$$

Only finitely many terms are nonzero. The [splitting theorems](Splitting.md) cover arbitrary polynomial base changes and give additional divisibility results for cyclic covers. For double covers the [norm and Pell tests](Discriminant.md#4-the-split-divisor-and-the-pell-equation) characterize the possible split prime, up to association, including the case of nonsquare leading coefficient.

**[Algebraic parts of function fields](Curves.md).** Let $f$ be a prime element of $T$ and let $x_f$ denote the residue of $g$ on this divisor. In $\operatorname{Frac}(T[w]/(f))$, the relative algebraic closure of $K(x_f)$ has finite degree dividing $\deg g$, even if the degree in $w$ drops to zero on the divisor. When $g=aw^2+cw+b$, $a\ne0$, the extension is trivial except when $a$ is a square and $f$ is associated to a primitive discriminant at some $\alpha\in K$. In that case it is generated by $\sqrt{x_f-\alpha}$ and has degree two.

**Relative cancellation.** Write $A=K[x,y,z]$, $u=xz-y^m$, $S=xG(x,u)+F(u)y$, and $xv=S^m+uF(u)^m$. The [divided difference](PolynomialPair.md) gives $v$ as an actual polynomial. If $K$ has characteristic zero, $m\ge2$, $F\ne0$, $A^{[n]}=C^{[n]}$ and $u,v\in C$, then after inverting $F(u)v$ the algebra $C$ becomes a polynomial line over the corresponding open part of the marked plane. The proof uses [relative line cancellation](RelativeLine.md) over factorial domains containing $\mathbb Q$.

For $K$ algebraically closed of characteristic zero, $F(U)=U$ and $G(X,0)=X^{r-1}$ with $r\ge2$, the [global theorem](HomogeneousCancellation.md) gives an equivalence $A\simeq C$ preserving both marks. The theorem includes all numbers of free variables. Its slice version gives an automorphism conjugating a locally nilpotent derivation with $Du=Dv=0$ and $D(s)=1$ on $A[l]$ to $\partial_l$ while preserving the marks.

**Gluing over a principal divisor.** The [finite-order theorem](Gluing.md) starts with integral functions that generate off the divisor and reduce to a prescribed isomorphism on the divisor. It produces an equivalence between the polynomial extensions, with the same base functions modulo the parameter. Constructing the input functions is a separate step for each application.

### Correspondence with the research manuscripts

| Source and scope | Lean entry points |
|---|---|
| Cycle 6, *Cylinders over Koras–Russell threefolds of the first kind*, Theorem G, cylinder assertion, §§20–23 | [Equivalence and marked coordinate](../../KorasRussell/Cylinders/Equivalence.lean#L120), [line-algebra version](../../KorasRussell/Cylinders/Stabilization.lean#L96) |
| Cycle 6, *Cylinders*, Theorem H, §§5–9 | [Criterion over the line](../../KorasRussell/Deformations/Classification.lean#L51), [positive levels](../../KorasRussell/Deformations/Classification.lean#L40), [necessity](../../KorasRussell/Deformations/FirstOrder.lean#L126), [sufficiency](../../KorasRussell/Deformations/Isomorphism.lean#L92), [cubic pencil](../../KorasRussell/Deformations/CubicPencil.lean#L51) |
| Cycle 7, *Two stabilizations of the Russell cubic*, §1, elimination for exponent one | [Equivalence and the value of the parameter](../../KorasRussell/Stabilization/Elimination.lean#L26) |
| Cycle 7, §§1–4, 18–21, Theorem 1 | [Marked isomorphism](../../KorasRussell/Stabilization/Family.lean#L26), [over the line](../../KorasRussell/Stabilization/Family.lean#L36), [punctured comparison](../../KorasRussell/Stabilization/Family.lean#L47), [Russell cubic](../../KorasRussell/Stabilization/Family.lean#L77) |
| Cycle 7, §§5–18, two perturbations | [Input density](../../KorasRussell/Transport/InputDensity.lean#L95), [quartic](../../KorasRussell/Transport/Quartic.lean#L24), [output density](../../KorasRussell/Transport/OutputDensity.lean#L59), [prediction](../../KorasRussell/Transport/Predictor.lean#L74), [transition](../../KorasRussell/Transport/Transition.lean#L43) |
| Cycle 7, §§22–26, all modification exponents | [Two stabilizations](../../KorasRussell/Stabilization/Family.lean#L71), [higher levels](../../KorasRussell/Stabilization/Family.lean#L82), [common threshold](../../KorasRussell/Stabilization/Family.lean#L117) |
| Cycle 7, §§22–23 and §26, comparison at positive levels | [Extension by free variables](../../KorasRussell/Cylinders/Stabilization.lean#L88), [equality of levels](../../KorasRussell/Cylinders/Stabilization.lean#L113) |
| Cycle 7, §29, Corollary 9 | [Affine-space actions](../../KorasRussell/Actions/Main.lean#L96), [fixed odd exponent](../../KorasRussell/Actions/Main.lean#L86), [exact threshold](../../KorasRussell/Actions/Main.lean#L111) |
| Cycle 7, §29, geometry of the action | [Orbit dimension](../../KorasRussell/Actions/Orbit.lean#L58), [fixed spectrum](../../KorasRussell/Actions/FixedScheme.lean#L49), [linearization obstruction](../../KorasRussell/Actions/Line.lean#L21) |
| Cycle 7, §29, tangent characters and separation | [Weights](../../KorasRussell/Actions/Tangent.lean#L69), [periods](../../KorasRussell/Actions/Periods.lean#L119), [two-parameter classification](../../KorasRussell/Actions/Classification.lean#L48) |
| Cycle 10, *Polynomial covers and verticality of the singular locus*, §2, Theorem 2 | [Explicit equation](../../KorasRussell/CyclicCovers/Factorial.lean#L50), [base change](../../KorasRussell/CyclicCovers/BaseChange.lean#L100), [intrinsic theorem](../../KorasRussell/CyclicCovers/Intrinsic.lean#L108), [open chart](../../KorasRussell/CyclicCovers/OpenSet.lean#L38) |
| Cycle 7, §24, and cycle 9, *A common pair, bracket rank and speed factors*, §3, derivation tools | [Slice criterion](../../KorasRussell/Derivations/Slice.lean#L106), [local slice](../../KorasRussell/Derivations/LocalSlice.lean#L71), [factorial closure](../../KorasRussell/Derivations/Flow.lean#L209) |
| Cycle 7, §§24–26, original rings | [Derksen invariant](../../KorasRussell/Cylinders/Bases/Derksen.lean#L98), [Makar-Limanov invariant](../../KorasRussell/Cylinders/Bases/MakarLimanov.lean#L163), [nonpolynomiality](../../KorasRussell/Cylinders/Bases/Nonpolynomial.lean#L68), [cancellation for the pair](../../KorasRussell/Cylinders/Cancellation.lean#L19) |
| Cycle 10, *Polynomial covers*, §§3–6 | [Contact](../../KorasRussell/CyclicCovers/Contact.lean#L76), [verticality](../../KorasRussell/CyclicCovers/Verticality.lean#L82), [tangency](../../KorasRussell/CyclicCovers/Verticality.lean#L94) |
| Cycle 10, *Primitive discriminant*, §1, square leading term | [Primality](../../KorasRussell/Discriminant/Primitive.lean#L68), [pencil](../../KorasRussell/Discriminant/Pencil.lean#L77) |
| Cycle 9, *A common pair*, Theorem 1 | [Rank](../../KorasRussell/Derivations/Rank.lean#L158), [matrix test](../../KorasRussell/Derivations/Generators.lean#L121), [restrictions to kernels](../../KorasRussell/Derivations/CommonKernel.lean#L124) |
| Cycle 9, *Two direction schemes*, §§1–3, and cycle 10, *The direction scheme*, §7 | [Quadrics](../../KorasRussell/Derivations/Directions/Quadrics.lean#L87), [ideals](../../KorasRussell/Derivations/Directions/Ideals.lean#L52), [examples](../../KorasRussell/Derivations/Directions/Interpretation.lean#L111) |
| Cycle 7, §§20–21, polynomial target | [Lattice normalization](../../KorasRussell/Gluing/FiniteLattice.lean#L159), [global equivalence](../../KorasRussell/Gluing/Polynomial.lean#L77) |
| Cycle 9, *A common pair*, Theorem 2, case $Ex\ne0$ | [Bracket rank on the cylinder](../../KorasRussell/Cylinders/MovingRank.lean#L67) |
| Cycle 9, *The first function of the cylinder cannot be linear in a slice*, §§1–6 | [Degree-one obstruction](../../KorasRussell/Cylinders/Linear/AxisObstruction.lean#L91), [slice form](../../KorasRussell/Cylinders/Linear/AxisObstruction.lean#L107), [descent](../../KorasRussell/Cylinders/Linear/PolynomialDescent.lean#L59) |
| Cycle 9, *Separated polynomial expressions*, §§1–8 | [Scalar polynomials](../../KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L31), [translation](../../KorasRussell/Cylinders/Separated/Translation.lean#L14), [independent coefficients](../../KorasRussell/Cylinders/Separated/Independent.lean#L52), [low degrees](../../KorasRussell/Cylinders/Separated/LowDegree.lean#L60) |
| Cycle 7, *Jacobian criterion and degree along the affine line*, coordinate tests | [Plane kernels](../../KorasRussell/Cylinders/Coordinates/KernelAxis.lean#L67), [constant case](../../KorasRussell/Cylinders/Coordinates/BaseObstruction.lean#L31), [necessary slope conditions](../../KorasRussell/Cylinders/Slopes/Affine.lean#L33) |
| Cycle 10, *Polynomial covers*, §§3–5 | [Jacobian radical](../../KorasRussell/CyclicCovers/Jacobian.lean#L51), [projection degree](../../KorasRussell/CyclicCovers/Projection/Bound.lean#L69), [cubic case](../../KorasRussell/CyclicCovers/Projection/Cubic.lean#L55) |
| Cycle 10, *Vertical components*, Theorem 1 | [Generic curve](../../KorasRussell/CyclicCovers/Splitting/Geometry.lean#L54), [generic units](../../KorasRussell/CyclicCovers/Splitting/UnitLattice.lean#L63), [cyclic splitting](../../KorasRussell/CyclicCovers/Splitting/Cyclic.lean#L56), [factor count](../../KorasRussell/CyclicCovers/Splitting/Infinity.lean#L69) |
| Cycle 10, *Primitive discriminant*, §§1–4 | [Double covers](../../KorasRussell/Discriminant/Splitting.lean#L27), [quadratic case](../../KorasRussell/Discriminant/Splitting.lean#L58) |
| Cycle 10, *Primitive discriminant*, Theorem 2, and *Finite covers*, Theorem 1 | [Norm-one generator](../../KorasRussell/Discriminant/PellGenerator.lean#L19), [degree](../../KorasRussell/CyclicCovers/Curves/AlgebraicDegree.lean#L120), [quadratic algebraic closure](../../KorasRussell/CyclicCovers/Curves/QuadraticPart.lean#L120) |
| Cycles 7, 9 and 10, common-pair arguments on the open chart | [Relative line](../../KorasRussell/RelativeCancellation/Line.lean#L90), [polynomial identity](../../KorasRussell/RelativeCancellation/PolynomialPair.lean#L37), [open cancellation](../../KorasRussell/RelativeCancellation/OpenCancellation.lean#L63) |
| Common-pair reconstruction for $F(U)=U$ and monomial residue | [Homogeneous case](../../KorasRussell/RelativeCancellation/Homogeneous.lean#L25), [monomial residue](../../KorasRussell/RelativeCancellation/MonomialResidue.lean#L28), [Freudenburg pair](../../KorasRussell/RelativeCancellation/Freudenburg.lean#L20) |

Cylinder comparison changes $d$ and fixes $x$. Double-cylinder comparison changes the odd exponent $q$ and fixes $t$ when $p=d=2$. Elimination at $q=1$ sends $t$ to $-x-x^d y-z^p$.

## Verification

The [solution root](../../KorasRussell.lean) and [reference library](../../Statements/) compile separately. Both contain proofs and use the same underlying construction modules. Independently written reference types check the selected conclusions. [Presentation checks](../../verification/Presentations.lean) further unfold the shared definitions against the actual polynomial rings, relations, parameter maps and kernels. Comparator compares Lean statements. Interpreting a statement against a manuscript remains a mathematical task.

With Git, Elan, Python 3 and the build tools for Lean installed, run the following from the repository root.

```sh
python3 verification/koras-russell.py
lake build Torus Challenge ComplexityTwo KorasRussell Statements
```

For sandboxed replay on Linux, install Bubblewrap and run as a non-root user with unprivileged user namespaces available. From a fresh checkout use

```sh
python3 verification/koras-russell.py --kernels
```

The script fetches the pinned Mathlib cache and checks package revisions. With a prepared cache, add `--skip-download`. On trusted local sources without Bubblewrap, the explicit option `--kernels --local` runs the same checkers without sandboxing. Reports are written under `.lake/verification/koras-russell/`.

| Check | Recorded outcome |
|---|---|
| Lean 4.37.1, strict elaboration in a temporary module tree | [392 solution modules, 37 reference modules and 19 earlier dependencies](../../verification/reports/koras-russell/summary.json), plus the presentation tests |
| Editor index and compiled constants | [3,097 indexed names, 4,825 constants](../../verification/reports/koras-russell/modules.tsv) including generated and private declarations |
| Axioms | [2,862 public queries](../../verification/reports/koras-russell/axioms.txt) and [the entire export](../../verification/reports/koras-russell/audit.txt) use only `propext`, `Classical.choice`, `Quot.sound` |
| Lake Comparator | [124 statements accepted](../../verification/reports/koras-russell/comparator.json) |
| Indexed replay, including 74,018 declarations with dependencies | [Six checks accepted](../../verification/reports/koras-russell/indexed.json) on Linux with Bubblewrap |

The [Atlas Lean source and attribution](Gluing.md#a-basis-of-the-integral-lattice) accompany the Quillen–Suslin proof used in the lattice argument.

The six checks use Lean in default and paranoid modes, lean4lean, Nanoda, con-ron and con-leche. A separate Nanoda run rejects any unpermitted axiom. The report includes SHA-256 digests of the checked sources, configuration and audit scripts.

## Limits

The present results leave the following questions for separate arguments.

- Polynomiality after one stabilization for $p=2$ and odd $q\ge3$.
- Existence of a nonlinearizable complexity-two torus action on affine four-space.
- Global reconstruction for arbitrary $F,G$ under the same common-pair hypotheses.
- The higher total-degree bounds and the separate degree obstruction on Model III.
- The full restrictions on the normalization parameter in a quadratic presentation.

The double-cylinder theorem gives no cancellation of a free variable. The relative results require the stated common invariants.
