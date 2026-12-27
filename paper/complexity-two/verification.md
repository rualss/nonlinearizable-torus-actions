# Lean guide to [Nonlinearizable torus actions of complexity two on affine space](torus.pdf)

The [English source](torus.tex) and [Russian original](torus-ru.tex) use the same section and equation numbers. [ComplexityTwo.lean](../../ComplexityTwo.lean) imports the 18 modules below. All declaration names are relative to `ComplexityTwo`.

**Scope.** The paper proves Theorems 1 and 2. Lean proves algebraic components of the construction. In particular, [`Bridge.model`](../../ComplexityTwo/Bridge.lean#L50) reaches the approximation in (3). There is no Lean theorem here asserting the global isomorphism (1) or the resulting existence of nonlinearizable torus actions.

## From the equation to the approximating matrix

| Sections | Declarations | What the proof supplies |
|---|---|---|
| 4–5 | [`Rows.path`](../../ComplexityTwo/Paths.lean#L157), [`Rows.row_path` and row operations](../../ComplexityTwo/Rows.lean#L107) | Equality of endpoint classes for paths over a localization of a presenting domain. The element inverted maps to one in the quotient. |
| 5 | [`Rows.power_left` and `power_right`](../../ComplexityTwo/Power.lean#L172) | Both identities in (2) for every positive exponent, written as `j + 1`. |
| 6 | [`bezout_indices`](../../ComplexityTwo/Bezout.lean), [`Rows.compare_rows`](../../ComplexityTwo/Compare.lean#L85) | Positive indices with $qi=pj+1$, parity and comparison under the four divisibility conditions. |
| 6–7, 13 | [`Rows.series_change` and `basic_change`](../../ComplexityTwo/Universal.lean#L145) | A determinant-one matrix in finitely many independent variables for the family and for the unscaled row at $(2,3,5)$. |
| 6–7 | [`Roots.inverse_root`](../../ComplexityTwo/Roots.lean#L59), [`Approx.matrix_approximation`](../../ComplexityTwo/Approx.lean#L140) | Inverse roots in the adic completion and one bound on the poles of a matrix and its inverse, valid at every requested precision. |
| 6–7 | [`Bridge.model`](../../ComplexityTwo/Bridge.lean#L50) | Starting from the hypersurface equation, constructs the rescaled target row and the scalar $\rho$, proves coprimality and approximates the change between any completions of the specified rows. |

Lean uses the [normal core](../../ComplexityTwo/Paths.lean#L37) of the image of the special linear group of a presenting domain. Equality in the quotient by this core puts the relative matrix in the image. This suffices for the polynomial lift without invoking normality of the entire subgroup of polynomial values in §4.

In `Bridge.model` the paper's exponent $d$ is written `d + 2`. One supplies a surjection onto the ring, a lift of $x$, a coefficient domain with a square root of $-1$ mapping into the localization, and the Bézout relation. The theorem requires a nontrivial localized completion and invertibility of $2p,2q$. For (3) the presentation is the polynomial ring in $x,y,w,z,t$ mapping to $R$. Inverting its variable $x$ leaves four free polynomial variables over $\mathbb C[x^{\pm1}]$.

## Charts, gluing and retractions

| Sections | Declarations | What the proof supplies |
|---|---|---|
| 8–9, 13 | [`Source.forward`, `backward`, `forward_unique`, `backward_unique`](../../ComplexityTwo/Source.lean#L105) | Exact divisions and existence in both directions for the normalized chart relation. Uniqueness requires that $b$ be a nonzerodivisor. Here $p=n+1$, $b=\rho U$ and the input entries for $V,a$ are $V/\rho,a/\rho$. |
| 9–10, 14 | [`Target.split_identity`, `difference`, `recover_y`, `cancellation`](../../ComplexityTwo/Target.lean#L30), [`Target.coordinateEquiv`](../../ComplexityTwo/Target.lean#L211) | Binomial splitting, parametrization of solutions, recovery of $y$, cancellation of poles and inverse functions on triples at fixed $Z,T$ and invertible $x$. The equivalence uses exponents `p + 1` and `q + 1` and a supplied shift. |
| 10–12 | [`Gluing.completion_regular`, `completion_intersection`, `completion_equiv`, `completion_density`](../../ComplexityTwo/Gluing.lean#L157) | Regularity in the completion, the intersection test, extension of a given map through the finite quotients and approximation by ring elements. |
| 11–12 | [`Dilation.finite_first`, `taylor`, `normalized_row`](../../ComplexityTwo/Dilation.lean) | Clearing poles in a finite family with regular constant terms, Taylor divisibility and the second dilation estimate for finite representatives with $n>2c$. |
| 12 | [`Projective.certificate`](../../ComplexityTwo/Projective.lean), [`Lattice.lattice_certificate`](../../ComplexityTwo/Lattice.lean#L141) | Finiteness, reduction and projectivity via a splitting into two copies of a free module over a Noetherian domain. The lattice is scaled by $x^c$. |
| 12 | [`FiniteSplit.approximation`, `finite_description`, `product_error`, `split`, `projective`](../../ComplexityTwo/FiniteSplit.lean#L43) | An alternative proof from finite residues. The two operators on completed vectors must compose in both orders to multiplication by $x^m$ with $m=2c$ in the application. This proof requires regularity of $x$ and works without Noetherianity. |
| 12 | [`FiniteSplit.idempotent`, `matrixBasis`, `basis_iff`](../../ComplexityTwo/FiniteSplit.lean#L141) | A basis is equivalent to a factorization of the splitting idempotent by rectangular matrices whose reverse product is the identity. Existence of those matrices for the particular lattice is a separate step. |
| 12 | [`Gluing.saturation` and `global_bijective`](../../ComplexityTwo/Gluing.lean#L91) | A given map is bijective under regularity on both sides, injectivity on the special fiber and bijectivity after inverting $x$. |
| 18–19 | [`Retract.theta`, `theta_section`, `four`](../../ComplexityTwo/Retract.lean), [`stable_section`](../../ComplexityTwo/Transfer.lean#L20), [`stable_implies_retract` and `polynomial_retract`](../../ComplexityTwo/Transfer.lean#L219) | From a **supplied** stable polynomial isomorphism fixing the coefficient field, Lean proves the existence of a section of the specified quotient map for the threefold. The characteristic-zero statement writes the exponent as `d + 1`. |

The formal argument stops short of assembling the charts as an isomorphism of the specific localized coordinate rings and proving the required zero-section residues for their composite. The construction of the derivative matrix from that composite, the application of Quillen–Suslin to choose a basis and the assembly of the global map remain in the paper. Neither the transfer of the action nor the fixed scheme and the weight invariant in §§2–3 are formalized. The three-variable arguments beyond the identities above, the deformation extension, the embeddings and the obstructions in Theorems 7–9 also remain outside the formalization.

## Reproducing the checks

Use Elan in the repository root. The [toolchain](../../lean-toolchain) selects Lean 4.37.1 and the [manifest](../../lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

```sh
bash verification/complexity-two.sh
lake build ComplexityTwo
```

The [script](../../verification/complexity-two.sh) fetches the required Mathlib cache and compiles the modules and import file into an empty temporary directory with `--trust=0 -DwarningAsError=true`. To reuse prebuilt dependencies, set `MATHLIB_PACKAGES` to their `.lake/packages` directory. The [43 axiom queries](../../verification/ComplexityTwoAxioms.lean) inspect transitive dependencies.

For independent replay use `bash verification/complexity-two.sh --kernels` on Linux with Bubblewrap. On a host without Bubblewrap, `--kernels --local` disables sandboxing and is suitable only for trusted sources. The recorded complexity-two checks ran locally on macOS without Bubblewrap.

- The [build and audit](../../verification/reports/complexity-two/lean.txt) combine the 222 names in Lean's declaration index with explicitly named declarations in the sources. Six additional theorems in `Target` bring the total to 228. The export contains 18,210 declarations including dependencies. Its only axioms are `propext`, `Quot.sound` and `Classical.choice`. Nanoda also checked it with unapproved axioms treated as errors.
- [Lake's paranoid check](../../verification/reports/complexity-two/indexed.json) replayed that export through Lean in default and paranoid modes, lean4lean, Nanoda, con-ron and con-leche. The script writes the new result to `.lake/verification/complexity-two.json`.
- The [Comparator report](../../verification/reports/complexity-two/comparator.json) records a one-time comparison of all 161 theorem statements against a separate build of the supplied proofs with the same namespace, imports and module headers. The two exports were generated before invoking Comparator, so its build and export steps are marked as skipped. This checks preservation of the formal statements during packaging. The reference uses the same mathematics and does not independently validate the translation from the paper.
- The [full import check](../../verification/reports/complexity-two/check.json) also includes unrelated declarations from Lean and Mathlib. Nanoda skipped the built-in `sorryAx` in that environment. The narrower export above contains no `sorryAx` and was checked with the stricter axiom policy.

To replay the full imports after `lake build ComplexityTwo`, use the commands below. On a trusted local checkout without Bubblewrap, the final command also needs `--inadvisably-no-sandbox`. The [checksums](../../verification/sources.sha256) cover the project sources, pinned configurations and the new paper.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake env leanexport ComplexityTwo > .lake/complexity-two.ndjson
lake check --from-export .lake/complexity-two.ndjson --paranoid
```
