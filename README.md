# [Nonlinearizable torus actions of complexity three on affine space](paper/torus.pdf)

## Main results

Work over $\mathbb{C}$. Write $\mathbb{G}_m$ for the multiplicative group. The complexity of an action is the codimension of a general orbit.

**[Theorem 1](Torus.lean#L23).** For every $n \ge 4$, there are infinitely many pairwise nonconjugate effective regular actions of $\mathbb{G}_m^{n-3}$ on $\mathbb{A}^n$ of complexity three. Each has exactly one fixed point and is free on a nonempty open set. No polynomial change of coordinates makes it linear. The actions remain pairwise nonconjugate even if one allows an automorphism of the torus.

**[Theorem 2](Torus.lean#L40).** For every $n \ge 5$, there is an effective regular action of $\mathbb{G}_m^{n-3}$ on $\mathbb{A}^n$ of complexity three with exactly one fixed point. For this action, a subtorus of dimension $n-4$ has fixed locus $X$ satisfying

$$
X \not\simeq \mathbb{A}^4, \qquad X \times \mathbb{A}^1 \simeq \mathbb{A}^5.
$$

This rules out linearization. In the [explicit counterexample to cancellation](Torus.lean#L33), $X$ is a triple cover of $\mathbb{A}^4$. Its coordinate ring becomes a polynomial ring over $\mathbb{C}$ in five variables after adjoining one indeterminate, although it is not itself a polynomial ring.

## Verification

[Mathlib](lakefile.toml) is the sole direct dependency. Both main theorems assume only the stated lower bound on $n$. All 38 proof files passed with `--trust=0 -DwarningAsError=true`. The proofs use no `sorry`, `admit`, `native_decide` or additional axioms. The [axiom audit](verification/reports/axioms.txt) and the export of all 711 indexed declarations with their transitive dependencies found only `propext`, `Quot.sound` and `Classical.choice`.

Lake Comparator matched 12 theorem statements against a separately compiled [reference](Challenge.lean). Both modules contain proofs and share the same definitions. Checking that the Lean statements capture the [English paper](paper/torus.tex) and the [Russian original](paper/torus-ru.tex) requires mathematical review.

| Lean and Mathlib | Comparator | Coverage | Kernel checks | Full imports |
|---|---|---|---|---|
| 4.37.1 | [12/12](verification/reports/4.37.1/comparator.json) | [711/711](verification/reports/4.37.1/strict.txt) | [6/6](verification/reports/4.37.1/indexed.json) | [Accepted](verification/reports/4.37.1/check.json) |
| 4.38.0-rc2 | [12/12](verification/reports/4.38.0-rc2/comparator.json) | [711/711](verification/reports/4.38.0-rc2/strict.txt) | [4/4](verification/reports/4.38.0-rc2/indexed.json) | [Accepted](verification/reports/4.38.0-rc2/check.json) |

Both releases ran Lean in default and paranoid modes, con-ron and con-leche. The stable release also ran lean4lean and Nanoda. Nanoda skipped Lean’s built-in `sorryAx` when checking the entire imported environment. The project export contains no such axiom and passed Nanoda with unapproved axioms treated as hard errors.

The recorded Comparator and Lake checks ran in a Linux sandbox with Bubblewrap. To reproduce them with Elan, run `sh verification/verify.sh` for the pinned stable release or `sh verification/verify.sh --rc` for the release candidate. The [per-file check](verification/elaborate.sh) runs after `lake build Torus Challenge`.
