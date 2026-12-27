# Nonlinearizable torus actions on affine space

Which torus actions on complex affine space become linear in polynomial coordinates? Write $\mathbb{G}_m$ for the multiplicative group. Complexity is the codimension of a general orbit.

## [Nonlinearizable torus actions of complexity two on affine space](paper/complexity-two/torus.pdf)

**Theorem 1.** For every $n\ge 8$ there are infinitely many effective regular actions of $\mathbb{G}_m^{n-2}$ on $\mathbb{A}^n$ whose images are pairwise nonconjugate. Each action has a unique fixed point, yet a finite cyclic subgroup has disconnected fixed locus. This rules out linearization. Eight is an upper bound on the least dimension of a counterexample in complexity two. The paper leaves $4\le n\le 7$ open.

**Theorem 2.** For coprime $p,q\ge 2$ and $d\ge 2$, the fourfold

$$
M=\lbrace x+wt^q+yz^p+wyx^d=0\rbrace\subset\mathbb{A}^5
$$

satisfies $M\times\mathbb{A}^4\simeq\mathbb{A}^8$ over the $x$-line, with $x=-WT^q-YZ^p$ on the target. Whether $M$ itself is isomorphic to $\mathbb{A}^4$ is left open.

**Partial Lean formalization.** The [18 modules](ComplexityTwo/) cover row comparison, matrix approximation, chart identities, parts of the gluing argument and a conditional retraction theorem. Neither Theorem 1 nor Theorem 2 has an end-to-end Lean proof here. See the [section guide and hypotheses](paper/complexity-two/verification.md), [43 axiom queries](verification/reports/complexity-two/lean.txt) and [six kernel checks on 228 declarations and their dependencies](verification/reports/complexity-two/indexed.json).

[English source](paper/complexity-two/torus.tex) · [Russian original](paper/complexity-two/torus-ru.tex) · [Lean imports](ComplexityTwo.lean)

## [Nonlinearizable torus actions of complexity three on affine space](paper/torus.pdf)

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

[Lean 4.37.1](lean-toolchain) and [Mathlib](lake-manifest.json), the [sole direct dependency](lakefile.toml), are pinned. Both projects pass `--trust=0 -DwarningAsError=true`. The indexed proof exports use only `propext`, `Quot.sound` and `Classical.choice`. The proofs use no `sorry`, `admit` or `native_decide`. Matching Lean statements to the papers requires mathematical review.

- **Complexity two.** With Elan, run `bash verification/complexity-two.sh` for a clean build and axiom audit. Add `--kernels` on Linux with Bubblewrap for independent replay.
- **Complexity three.** The recorded checks ran on Linux with Bubblewrap. Run `sh verification/verify.sh` for the stable release or `sh verification/verify.sh --rc` for the release candidate. The [per-file check](verification/elaborate.sh) runs after `lake build Torus Challenge`.
