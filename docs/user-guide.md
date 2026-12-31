# User guide

## Install

The library uses Lean `v4.37.1`, Mathlib `v4.37.1` and [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `v4.37.0`, which provides the tags for the [blueprint](#read-the-blueprint). Use the same versions of Lean and Mathlib in your project, and add to its `lakefile.toml`

```toml
[[require]]
name = "ProbLib"
git = "https://github.com/Formal-Prob/ProbLib.git"
rev = "v0.1.0"
```

Then run `lake update ProbLib` and `lake exe cache get`. The second command downloads the compiled Mathlib. There is no such download for ProbLib: Lake compiles the modules that you import.

For example, this file uses only the part on Stieltjes transforms:

```lean
import ProbLib.Analysis.Stieltjes

open MeasureTheory

example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = resolventTransform ν z) : μ = ν :=
  Measure.ext_of_resolventTransform_eq h
```

## Import one topic

Every folder has a module of the same name that imports the folder and says what it contains and where to start. A single file works too, for example `import ProbLib.Probability.Concentration.HansonWright`, and `import ProbLib` gives everything.

**General topics.** These modules do not depend on any of the areas below.

| To use | Import |
| --- | --- |
| Stieltjes transforms: inversion, uniqueness, weak convergence | `ProbLib.Analysis.Stieltjes` |
| Eigenvalues, singular values, Davis–Kahan, Lieb's theorem, Sinkhorn's theorem | `ProbLib.LinearAlgebra` |
| Green functions (resolvents) of matrices | `ProbLib.LinearAlgebra.Resolvent` |
| Integral operators: Schur test, Perron eigenfunction, spectral gap | `ProbLib.Operator` |
| Concentration: Bernstein, McDiarmid, Efron–Stein, Hanson–Wright, matrix Bernstein | `ProbLib.Probability.Concentration` |
| Gaussian vectors: integration by parts, Lipschitz functions, Slepian, Gordon, Sudakov–Fernique | `ProbLib.Probability.Gaussian` |
| Brownian motion, equations with additive noise, definition of the Tracy–Widom laws | `ProbLib.Probability.Diffusion` |
| Stochastic domination, `X ≤ N^ε Y` with high probability | `ProbLib.Probability.StochasticDomination` |
| Asymptotic equality of random measures | `ProbLib.Probability.WeaklyAsymptotic` |
| Finite and Markov kernels, primitivity, reversibility | `ProbLib.Probability.Kernel` |
| Semicircle distribution; method of moments | `ProbLib.Probability.Semicircle`; `ProbLib.Probability.MomentConvergence` |

**Areas.** The modules of each area are listed in its overview: [random matrices](RMT/README.md#what-to-import).

The files in [ProbLibTest](../ProbLibTest) are short applications. Some use a single topic, such as [Stieltjes](../ProbLibTest/Stieltjes.lean), [Concentration](../ProbLibTest/Concentration.lean) and [Gaussian](../ProbLibTest/Gaussian.lean), and others combine several.

## Read the blueprint

The text of the blueprint contains an ordinary mathematical statement, and mostly a proof idea, for every public definition and result, and for many private lemmas. It is written in the Lean files, in tags of [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect), and [the chapter index](../blueprint/src/content.tex) arranges it in chapters.

- With [LeanBrowse](https://github.com/KevHH/LeanBrowse): download it, open its `index.html` in a browser, and choose the folder of this repository. It shows the chapters, the statements next to the code, and a map of the dependencies. No build is needed.
- `lake build :blueprint` writes the blueprint as LaTeX, for use with [leanblueprint](https://github.com/PatrickMassot/leanblueprint).

[The bibliography](references.bib) lists the literature that the files cite.
