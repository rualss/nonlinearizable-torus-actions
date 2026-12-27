# Koras–Russell cylinders and polynomial covers

Let $R_{p,q,d}=K[x,y,z,t]/(x+x^dy+z^p+t^q)$ and write $R^{[m]}$ for a polynomial extension by $m$ independent variables. The [Lean presentation](../../KorasRussell/Basic/CoordinateRing.lean) uses indices $0,1,2,3$ for $x,y,z,t$. A $K$-algebra equivalence induces an isomorphism of affine schemes in the opposite direction. Equality of the images of a marked coordinate is precisely compatibility with the structural homomorphisms from the polynomial algebra of the line.

## Theorems and proofs

**Cylinders over the line.** Over any field of characteristic zero, for $p,q>0$ and $d,e\ge 2$,

$$
R_{p,q,d}^{[1]} \simeq R_{p,q,e}^{[1]} \quad\text{over } K[x].
$$

The [proof](Cylinders.md) uses polynomial shears, interpolation over a quotient by a power of $x$ and exact cancellation. It constructs inverse morphisms on the whole cylinder. This includes the singular cusp case with $p,q\ge2$ relatively prime. For every $m>0$, the two rings with $m$ free variables are likewise isomorphic over the line. Consequently the sets of positive levels at which they are polynomial algebras in $m+3$ variables coincide. For $p,q\ge2$ coprime the rings themselves are nonpolynomial and pairwise nonisomorphic for distinct $d$. Their Derksen and Makar-Limanov invariants are $K[x,z,t]$ and $K[x]$, respectively. Thus the sets of stabilization levels agree even at zero. This assertion leaves open whether the common cylinder is affine four-space.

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

### Correspondence with the research manuscripts

| Source and scope | Lean entry points |
|---|---|
| Cycle 6, *Cylinders over Koras–Russell threefolds of the first kind*, Theorem G, cylinder assertion, §§20–23 | [Equivalence and marked coordinate](../../KorasRussell/Cylinders/Equivalence.lean#L120), [line-algebra version](../../KorasRussell/Cylinders/Stabilization.lean#L96) |
| Cycle 7, *Two stabilizations of the Russell cubic*, §1, elimination for exponent one | [Equivalence and the value of the parameter](../../KorasRussell/Stabilization/Elimination.lean#L26) |
| Cycle 7, §§22–23 and §26, comparison at positive levels | [Extension by free variables](../../KorasRussell/Cylinders/Stabilization.lean#L88), [equality of levels](../../KorasRussell/Cylinders/Stabilization.lean#L113) |
| Cycle 10, *Polynomial covers and verticality of the singular locus*, §2, Theorem 2 | [Explicit equation](../../KorasRussell/CyclicCovers/Factorial.lean#L50), [base change](../../KorasRussell/CyclicCovers/BaseChange.lean#L100), [intrinsic theorem](../../KorasRussell/CyclicCovers/Intrinsic.lean#L108), [open chart](../../KorasRussell/CyclicCovers/OpenSet.lean#L38) |
| Cycle 7, §24, and cycle 9, *A common pair, bracket rank and speed factors*, §3, derivation tools | [Slice criterion](../../KorasRussell/Derivations/Slice.lean#L106), [local slice](../../KorasRussell/Derivations/LocalSlice.lean#L71), [factorial closure](../../KorasRussell/Derivations/Flow.lean#L209) |
| Cycle 7, §§24–26, original rings | [Derksen invariant](../../KorasRussell/Cylinders/Bases/Derksen.lean#L98), [Makar-Limanov invariant](../../KorasRussell/Cylinders/Bases/MakarLimanov.lean#L163), [nonpolynomiality](../../KorasRussell/Cylinders/Bases/Nonpolynomial.lean#L68), [cancellation for the pair](../../KorasRussell/Cylinders/Cancellation.lean#L19) |
| Cycle 10, *Polynomial covers*, §§3–6 | [Contact](../../KorasRussell/CyclicCovers/Contact.lean#L76), [verticality](../../KorasRussell/CyclicCovers/Verticality.lean#L82), [tangency](../../KorasRussell/CyclicCovers/Verticality.lean#L94) |
| Cycle 10, *Primitive discriminant*, §1, square leading term | [Primality](../../KorasRussell/Discriminant/Primitive.lean#L68), [pencil](../../KorasRussell/Discriminant/Pencil.lean#L77) |
| Cycle 9, *A common pair*, Theorem 1 | [Rank](../../KorasRussell/Derivations/Rank.lean#L158), [matrix test](../../KorasRussell/Derivations/Generators.lean#L121), [restrictions to kernels](../../KorasRussell/Derivations/CommonKernel.lean#L124) |
| Cycle 9, *Two direction schemes*, §§1–3, and cycle 10, *The direction scheme*, §7 | [Quadrics](../../KorasRussell/Derivations/Directions/Quadrics.lean#L87), [ideals](../../KorasRussell/Derivations/Directions/Ideals.lean#L52), [examples](../../KorasRussell/Derivations/Directions/Interpretation.lean#L111) |

The two modifications of the equation play different roles. Cylinder comparison changes $d$ and fixes $x$. Elimination uses $q=1$ and sends $t$ to $-x-x^d y-z^p$. It does not change $q$.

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
| Lean 4.37.1, strict elaboration in a temporary module tree | [89 solution modules and 13 reference modules](../../verification/reports/koras-russell/summary.json), plus the presentation tests |
| Editor index and compiled constants | [738 indexed names, 1,134 constants](../../verification/reports/koras-russell/modules.tsv) including generated and private declarations |
| Axioms | [696 public queries](../../verification/reports/koras-russell/axioms.txt) and [the entire export](../../verification/reports/koras-russell/audit.txt) use only `propext`, `Classical.choice`, `Quot.sound` |
| Lake Comparator | [41 statements accepted](../../verification/reports/koras-russell/comparator.json) |
| Indexed replay, including 32,393 declarations with dependencies | [Six checks accepted](../../verification/reports/koras-russell/indexed.json) on Linux with Bubblewrap |

The six checks use Lean in default and paranoid modes, lean4lean, Nanoda, con-ron and con-leche. A separate Nanoda run rejects any unpermitted axiom. The report includes SHA-256 digests of the checked sources, configuration and audit scripts.

## Limits

The present results leave the following questions for separate arguments.

- Polynomiality after one or two stabilizations for $p=2$ and odd $q\ge3$.
- Cylinder classification with a general perturbation $xQ(x,z,t)$.
- Transport to affine space of the complexity-two actions in dimensions five through seven.
- Reconstruction of a polynomial kernel under additional common-invariant hypotheses, and the proposed coordinate degree obstructions.

A polynomial presentation after two stabilizations would leave the one-stabilization question open. A relative reconstruction theorem would require its stated invariants.
