# oeis-a097913

Lean 4 formalization resolving the conjecture in OEIS sequence A097913, *G.f.:
(1+x^18)/((1-x)\*(1-x^8)\*(1-x^12)\*(1-x^24)).*, by N. J. A. Sloane (<https://oeis.org/A097913>),
on the Poincare series of genus 2 Siegel theta series of positive definite integral unimodular
lattices.

## Main Results

For each integer `n >= 0`, let `thetaSpace n` be the `Q`-subspace of `Z x Z x Z -> Q` spanned by
the genus 2 Siegel theta coefficient functions `genus2Theta G` of all positive definite symmetric
integral `n x n` Gram matrices `G` with `det G = 1`, let `strictlyOddThetaSpace n` be the subspace
spanned by strictly odd (Type I) unimodular lattices, and set
`H_n = {(e, b, c, d) in {0, 1} x N^3 : 18 * e + 8 * b + 12 * c + 24 * d <= n}` (`OeisA097913.lean`):

- `oeis_a097913_poincare_gf` and `oeis_a097913`: `thetaSpace n` is finite-dimensional over `Q` for
  every `n`, its dimension sequence `poincareSeq n = Module.finrank Q (thetaSpace n)` equals `|H_n|`
  and satisfies `(1 - X) * (1 - X^8) * (1 - X^12) * (1 - X^24) * sum_{n >= 0} poincareSeq n * X^n =
  1 + X^18` in `PowerSeries Q`, `poincareSeq (2 * m + 1) = poincareSeq (2 * m)` for every `m`, and
  `(poincareSeq n : R) / (n : R)^3 -> 1 / 6912` as `n -> infinity`.
- `oeis_a097913_generators_unimodular` and `oeis_a097913_five_lattice_basis`: the five explicit
  integral Gram matrices `gramZ`, `gramE8`, `gramD12Plus`, `gramA17A1`, and `gramD24Plus` of `Z`,
  `E_8`, `D_12^+`, `(A_17 + A_1)^+`, and `D_24^+` (ranks `1, 8, 12, 18, 24`) are unimodular with
  respective parities odd, even, odd, odd, even, and their convolution monomials indexed by `H_n`
  form a `Q`-basis of `thetaSpace n` in every rank `n >= 0`.
- `oeis_a097913_odd_rank_factorization`: every unimodular lattice of odd rank `2 * m + 1` is
  strictly odd and its genus 2 theta series factors as `genus2Conv (genus2Theta gramZ) F` with
  `F in thetaSpace (2 * m)`, giving a `Q`-linear isomorphism
  `thetaSpace (2 * m) -> thetaSpace (2 * m + 1)`.
- `oeis_a097913_strictly_odd`: `strictlyOddThetaSpace n` is finite-dimensional over `Q` with
  `strictlyOddPoincareSeq n + |{(b, d) in N^2 : 8 * b + 24 * d = n}| = poincareSeq n` (so
  `strictlyOddThetaSpace n = thetaSpace n` whenever `8` does not divide `n`), with formal power
  series `(1 + X^18) / ((1 - X)(1 - X^8)(1 - X^12)(1 - X^24)) - 1 / ((1 - X^8)(1 - X^24))`.

## Repository Layout

- `OeisA097913.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/oeis_a097913.tex` and `paper/oeis_a097913.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
