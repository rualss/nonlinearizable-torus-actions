# Nonlinearizable torus actions on affine space

## Manuscripts · Рукописи

| English (PDF) | Русский (PDF) |
| --- | --- |
| **[All three papers in one volume (56 pages)](paper/manuscripts/read-en.pdf)** | **[Все три статьи в одном сборнике (63 страницы)](paper/manuscripts/read-ru.pdf)** |
| [I. Nonlinearizable torus actions of complexity two and three](paper/manuscripts/I/en/main.pdf)<br>Russell cubic · §4, Theorem 4.1, pp. 5–13 | [I. Нелинеаризуемые действия торов сложности два и три](paper/manuscripts/I/ru/main.pdf)<br>Кубика Рассела · §4, теорема 4.1, с. 6–15 |
| [IV. What a cylinder remembers over a line](paper/manuscripts/IV/en/main.pdf)<br>Koras–Russell cylinders and polynomial covers | [IV. Что сохраняет цилиндр над прямой](paper/manuscripts/IV/ru/main.pdf)<br>Цилиндры Кораса — Рассела и полиномиальные накрытия |
| [VIIa. Common invariants and the choice of a cylinder variable](paper/manuscripts/VIIa/en/main.pdf)<br>Coordinate degrees and cancellation with two marked functions | [VIIa. Общие инварианты и выбор переменной цилиндра](paper/manuscripts/VIIa/ru/main.pdf)<br>Степени координат и сокращение с двумя отмеченными функциями |

[LaTeX sources and reading guide · Исходники LaTeX и путеводитель по статьям](paper/manuscripts/)

## Results and formalization

Which torus actions on complex affine space become linear in polynomial coordinates? Write $\mathbb{G}_m$ for the multiplicative group. Complexity is the codimension of a general orbit.

### Complexity two in every dimension at least five

[Paper I, §§1–4](paper/manuscripts/I/en/main.pdf) and [Paper IV, §1](paper/manuscripts/IV/en/main.pdf) · [Статья I, §§1–4](paper/manuscripts/I/ru/main.pdf) и [статья IV, §1](paper/manuscripts/IV/ru/main.pdf) · [Proof guide](paper/koras-russell/Actions.md)

**[Theorem](KorasRussell/Actions/Main.lean#L96).** For every $n\ge5$ there are infinitely many regular effective actions of $\mathbb G_m^{n-2}$ on $\mathbb A^n_{\mathbb C}$ with pairwise nonconjugate images. Each action is free on a nonempty principal open, has a unique fixed point and admits no polynomial linearization. The [general orbit closure](KorasRussell/Actions/Orbit.lean#L58) has Krull dimension $n-2$. A [finite cyclic subgroup](KorasRussell/Actions/FixedScheme.lean#L49) has disconnected fixed scheme.

Use the hypersurface $x+x^dy+z^2+t^q=0$ with $q\ge3$ odd and $d\ge2$, and give its four coordinates weights $2q,-2q(d-1),q,2$. Scale the $n-3$ free variables independently. The [classification](KorasRussell/Actions/Classification.lean#L48) recovers both $q$ and $d$ from the action, even allowing abstract automorphisms of the torus of complex points. Thus one may fix either parameter and vary the other. The affine-space chart is supplied by the following theorem.

### Two stabilizations of the Russell cubic

[Paper I, §4, pp. 5–13 (PDF)](paper/manuscripts/I/en/main.pdf) · [Статья I, §4, с. 6–15 (PDF)](paper/manuscripts/I/ru/main.pdf) · [Proof guide](paper/koras-russell/DoubleCylinder.md)

For the Russell cubic $X=\{x+x^2y+z^2+t^3=0\}$ over $\mathbb C$, the [Lean theorem](KorasRussell/Stabilization/Family.lean#L77) proves

$$
X\times\mathbb A^2\simeq\mathbb A^5.
$$

More generally, put $R_{q,d}=K[t,x,y,z]/(x+x^dy+z^2+t^q)$ over a field of characteristic zero. For every odd $q\ge1$ there is an [isomorphism over the parameter line](KorasRussell/Stabilization/Family.lean#L36)

$$
R_{1,2}[u,v]\simeq R_{q,2}[u,v]
$$

carrying $x,y,z$ to their namesakes modulo $t$, independently of $u,v$. For [every $d\ge2$](KorasRussell/Stabilization/Family.lean#L71), $R_{q,d}[u,v]$ is a polynomial algebra in five variables over $K$. When $q\ge3$ is odd, the [least number of stabilizations](KorasRussell/Stabilization/Family.lean#L117) is independent of $d$ and belongs to $\{1,2\}$. Whether $X\times\mathbb A^1\simeq\mathbb A^4$ remains open.

### Koras–Russell cylinders and polynomial covers

[Paper IV (PDF)](paper/manuscripts/IV/en/main.pdf) · [Статья IV (PDF)](paper/manuscripts/IV/ru/main.pdf) · [Proof guides](paper/koras-russell/)

Write $R_d=K[x,y,z,t]/(x+x^d y+z^p+t^q)$. The new [Lean library](KorasRussell.lean) proves the following results.

- **[Cylinder isomorphisms](KorasRussell/Cylinders/Equivalence.lean#L120).** In characteristic zero, for $p,q>0$ and $d,e\ge2$, there is an isomorphism $R_d[s]\simeq R_e[s]$ over $K[x]$. The [positive stabilization levels](KorasRussell/Cylinders/Stabilization.lean#L113) at which the rings become polynomial coincide.
- **[Perturbed cylinders](KorasRussell/Complex.lean#L23).** Replace $x$ in the first term by $xQ(x,z,t)$ with $Q(0,0,0)\ne0$. For $p,q\ge2$ coprime and $d\ge2$, the [relative classification](paper/koras-russell/Deformations.md) over $\mathbb C[x]$ is the class of $Q(0,z,t)$ modulo $(z^{p-1},t^{q-1})$ up to weighted scaling. One free variable suffices. Further common stabilization preserves this invariant.
- **[Separation of the bases](KorasRussell/Cylinders/Cancellation.lean#L19).** If $p,q\ge2$ are coprime, the original threefolds for distinct $d$ are nonisomorphic, even with no condition on $x$. Each is [nonpolynomial](KorasRussell/Cylinders/Bases/Nonpolynomial.lean#L68). The [Derksen](KorasRussell/Cylinders/Bases/Derksen.lean#L98) and [Makar-Limanov](KorasRussell/Cylinders/Bases/MakarLimanov.lean#L163) invariants are $K[x,z,t]$ and $K[x]$.
- **[Factoriality after base change](KorasRussell/CyclicCovers/Intrinsic.lean#L108).** Over an algebraically closed field, for $p,d>0$, $q\ge0$, $\gcd(p,q)=1$ and every nonzero $Q\in K[u]$, the algebra $R_d[u]/(Q(u)-x)$ is a unique factorization domain with only scalar units and integral parameter fibres. These properties persist under any finite polynomial extension.
- **[Locally nilpotent derivations](paper/koras-russell/Relative.md).** The library constructs polynomial flows and proves the slice criterion, local slice theorem, factorial closure and a [finite bracket test for common invariants](paper/koras-russell/BracketRank.md).
- **[The first function in a cylinder](KorasRussell/Cylinders/Separated/ScalarObstruction.lean#L31).** For coprime $p,q\ge2$ and $d\ge2$ over an algebraically closed field of characteristic zero, $R_d[s]=T[w]$ excludes $x=aP(w)+b$ with $a,b\in T$, $a\ne0$ and $P\in K[w]$ nonconstant. The algebra $T$ can be arbitrary. For $x=aw^2+cw+b$, $a\ne0$, one has [$a\nmid c$](KorasRussell/Cylinders/Separated/LowDegree.lean#L69).
- **[Function fields of vertical divisors](paper/koras-russell/Curves.md).** For a quadratic representation of $x$, the relative algebraic closure of $K(x)$ on each vertical divisor is determined by the primitive discriminants. The result applies after any number of stabilizations.

#### Relative cancellation with two marked polynomials

[Paper VIIa, §4 (PDF)](paper/manuscripts/VIIa/en/main.pdf) · [Статья VIIa, §4 (PDF)](paper/manuscripts/VIIa/ru/main.pdf) · [Proof guide](paper/koras-russell/HomogeneousCancellation.md)

Let $K$ be algebraically closed of characteristic zero, $m,r\ge2$ and $A=K[x,y,z]$. Define

$$
u=xz-y^m,\qquad S=xG(x,u)+uy,\qquad xv=S^m+u^{m+1},
\qquad G(X,0)=X^{r-1}.
$$

If $A^{[n]}=C^{[n]}$ with $u,v\in C$, there is an [isomorphism of bases preserving both marks](KorasRussell/RelativeCancellation/MonomialResidue.lean#L28). This holds for every finite $n$. The [general polynomial pair](paper/koras-russell/PolynomialPair.md) has a separate theorem on the open chart where $F(u)v$ is invertible.

The [proof guide and verification matrix](paper/koras-russell/) also cover [vertical components and generic units](paper/koras-russell/Splitting.md), [quadratic discriminants](paper/koras-russell/Discriminant.md), [direction schemes](paper/koras-russell/Directions.md) and [finite-order gluing](paper/koras-russell/Gluing.md).

## Earlier manuscripts · Первоначальные рукописи

### [Nonlinearizable torus actions of complexity two on affine space](paper/complexity-two/torus.pdf)

**Theorem 1.** For every $n\ge 8$ there are infinitely many effective regular actions of $\mathbb{G}_m^{n-2}$ on $\mathbb{A}^n$ whose images are pairwise nonconjugate. Each action has a unique fixed point, yet a finite cyclic subgroup has disconnected fixed locus. This rules out linearization. This paper gave eight as an upper bound on the least dimension of a counterexample in complexity two and left $4\le n\le 7$ open. The [double-cylinder construction](paper/koras-russell/Actions.md) now covers dimensions five through seven as well. Dimension four remains open.

**Theorem 2.** For coprime $p,q\ge 2$ and $d\ge 2$, the fourfold

$$
M=\lbrace x+wt^q+yz^p+wyx^d=0\rbrace\subset\mathbb{A}^5
$$

satisfies $M\times\mathbb{A}^4\simeq\mathbb{A}^8$ over the $x$-line, with $x=-WT^q-YZ^p$ on the target. Whether $M$ itself is isomorphic to $\mathbb{A}^4$ is left open.

**Formalization of the original construction.** The [18 modules](ComplexityTwo/) cover row comparison, matrix approximation, chart identities, parts of the gluing argument and a conditional retraction theorem. The original construction and Theorem 2 remain partially formalized. The assertion of Theorem 1 follows from the [stronger theorem for $n\ge5$](KorasRussell/Actions/Main.lean#L96). See the [section guide and hypotheses](paper/complexity-two/verification.md), [43 axiom queries](verification/reports/complexity-two/lean.txt) and [six kernel checks on 228 declarations and their dependencies](verification/reports/complexity-two/indexed.json).

[English source](paper/complexity-two/torus.tex) · [Russian original](paper/complexity-two/torus-ru.tex) · [Lean imports](ComplexityTwo.lean)

### [Nonlinearizable torus actions of complexity three on affine space](paper/torus.pdf)

**[Theorem 1](Torus.lean#L23).** For every $n\ge 4$ there are infinitely many pairwise nonconjugate effective regular actions of $\mathbb{G}_m^{n-3}$ on $\mathbb{A}^n$ of complexity three. Each has exactly one fixed point, is free on a nonempty open set and admits no linearization. The actions remain pairwise nonconjugate even allowing an automorphism of the torus.

**[Theorem 2](Torus.lean#L40).** For every $n\ge 5$ there is an effective regular action of $\mathbb{G}_m^{n-3}$ on $\mathbb{A}^n$ with a unique fixed point. A subtorus of dimension $n-4$ has fixed locus $X$ satisfying

$$
X \not\simeq \mathbb{A}^4, \qquad X \times \mathbb{A}^1 \simeq \mathbb{A}^5.
$$

In this [counterexample to cancellation](Torus.lean#L33), $X$ is a triple cover of $\mathbb{A}^4$. Its nonpolynomial coordinate ring becomes a polynomial ring after adjoining one variable.

**Full Lean formalization.** [Both main theorems](Torus.lean) assume only the stated bounds on $n$. All 38 proof files passed strict elaboration. The [axiom audit](verification/reports/axioms.txt) checks transitive dependencies. Comparator matched 12 statements against a separately compiled [reference](Challenge.lean) sharing the definitions.

| Lean and Mathlib | Comparator | Indexed declarations | Kernel checks | Full imports |
|---|---|---|---|---|
| 4.37.1 | [12/12](verification/reports/4.37.1/comparator.json) | [711/711](verification/reports/4.37.1/strict.txt) | [6/6](verification/reports/4.37.1/indexed.json) | [Accepted](verification/reports/4.37.1/check.json) |
| 4.38.0-rc2 | [12/12](verification/reports/4.38.0-rc2/comparator.json) | [711/711](verification/reports/4.38.0-rc2/strict.txt) | [4/4](verification/reports/4.38.0-rc2/indexed.json) | [Accepted](verification/reports/4.38.0-rc2/check.json) |

Both releases used Lean in default and paranoid modes, con-ron and con-leche. The stable release also used lean4lean and Nanoda. Nanoda skipped the built-in `sorryAx` in the full imported environment. The indexed export contains no such axiom and passed Nanoda with unapproved axioms treated as errors.

[English source](paper/torus.tex) · [Russian original](paper/torus-ru.tex) · [Lean modules](Torus/)

## Reproducing the checks

[Lean 4.37.1](lean-toolchain) and [Mathlib](lake-manifest.json), the [sole direct dependency](lakefile.toml), are pinned. All three proof libraries pass `--trust=0 -DwarningAsError=true`. The indexed proof exports use only `propext`, `Quot.sound` and `Classical.choice`. The proofs use no `sorry`, `admit` or `native_decide`. Matching Lean statements to the papers requires mathematical review.

- **Koras–Russell.** Run `python3 verification/koras-russell.py` or add `--kernels` on Linux with Bubblewrap. The [recorded sandboxed replay](verification/reports/koras-russell/indexed.json) covers all 4,825 compiled constants and their dependencies.
- **Complexity two.** With Elan, run `bash verification/complexity-two.sh` for a clean build and axiom audit. Add `--kernels` on Linux with Bubblewrap for independent replay.
- **Complexity three.** The recorded checks ran on Linux with Bubblewrap. Run `sh verification/verify.sh` for the stable release or `sh verification/verify.sh --rc` for the release candidate. The [per-file check](verification/elaborate.sh) runs after `lake build Torus Challenge`.
