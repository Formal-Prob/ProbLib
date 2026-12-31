# Release notes

## 0.1.0

The first version of ProbLib, a Lean 4 library designed to sit between Mathlib and projects that build on probability theory. The [README](../README.md) explains this aim.

This version covers one area, random matrix theory, and the analysis, linear algebra and probability that it needs.

### Included

- **General results**, in `ProbLib.Analysis`, `ProbLib.LinearAlgebra`, `ProbLib.Operator` and `ProbLib.Probability`: 217 of the 492 modules. They import nothing from the random matrix part. Topics: Stieltjes transforms, ordered eigenvalues and singular values, Green functions, integral operators, concentration inequalities, stochastic domination, Gaussian comparison, Brownian motion, equations with additive noise.
- **The quadratic vector equation**, in `ProbLib.QVE`: existence and uniqueness, boundedness, regularity, stability, and the shape of the density.
- **Random matrices**, in `ProbLib.RandomMatrix`: matrices of Wigner type, sample covariance matrices, Dyson Brownian motion.
- Short applications in [ProbLibTest](../ProbLibTest), and a blueprint with a mathematical statement for every public definition and result.

The main theorems are listed with their assumptions: [random matrices](RMT/main-theorems.md), [general results](main-theorems.md#general-results).

### Known limits

- Areas of probability other than random matrix theory are present only as far as it needs them.
- Not proved, among others: universality at internal edges, the Painlevé and Airy kernel formulas for the Tracy–Widom laws, and results for matrices with correlated entries.
- Some theorems differ from the papers that they follow, and some printed statements needed a correction. See [the full list](RMT/limitations.md).

### Checks

On 31 December 2026 the full build had no errors or warnings, and the tests, both linters and the blueprint build passed. The axiom audit passed for 8,262 declarations: they use no axioms other than `propext`, `Classical.choice` and `Quot.sound`. See [how to repeat these checks](../CONTRIBUTING.md#build-and-check).

### Requirements

| Package | Version |
| --- | --- |
| Lean | `v4.37.1` |
| Mathlib | `v4.37.1` |
| LeanArchitect | `v4.37.0` |

A project that uses ProbLib needs the same versions of Lean and Mathlib.

### Stability

Names, statements and the division into files may change in later versions. To keep this version, use `rev = "v0.1.0"` in your `lakefile.toml`.
