# ProbLib

ProbLib is a [Lean 4](https://lean-lang.org) library of probability theory that is not, or not yet, in [Mathlib](https://github.com/leanprover-community/mathlib4). It is designed to sit between Mathlib and projects that build on such results, for example in statistics and learning theory. Its results are stated with Mathlib's objects, in general form, so that other projects can import the part they need.

| Layer | Role |
| --- | --- |
| Projects on statistics, learning theory and other applications | Can import single files or folders of ProbLib. [StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) is an example of a project at this level. It does not depend on ProbLib at present. |
| **ProbLib** | General results in probability, with the analysis and linear algebra they need, and larger theories built on them. |
| Mathlib | The foundation, and the only mathematical dependency. |

Version 0.1.0 contains general results, for example on Stieltjes transforms, concentration inequalities and Brownian motion, which [can be imported by topic](docs/user-guide.md#import-one-topic). It also contains one larger theory, with its own overview:

| Area | About |
| --- | --- |
| [Random matrices](docs/RMT/README.md) | The eigenvalues of large random matrices |

The [release notes](docs/release-notes.md) say more about this version. The [website](https://formal-prob.github.io/ProbLib/) is a map of all results.

## Use it

With Lean `v4.37.1` and Mathlib `v4.37.1`, add to the `lakefile.toml` of your project

```toml
[[require]]
name = "ProbLib"
git = "https://github.com/Formal-Prob/ProbLib.git"
rev = "v0.1.0"
```

and run `lake update ProbLib` and `lake exe cache get`. Then import what you need, for example `import ProbLib.Analysis.Stieltjes`. The [user guide](docs/user-guide.md) lists the module for each topic.

## Documentation

| Document | Read it to … |
| --- | --- |
| [User guide](docs/user-guide.md) | install the library, find the module for a topic, read the blueprint |
| [Main theorems](docs/main-theorems.md) | see the results with their Lean names |
| [Limitations](docs/limitations.md) | know what is missing, and what differs from the papers |
| [Release notes](docs/release-notes.md) | see what a version contains |
| [Contributing](CONTRIBUTING.md) | add a result, build and check the library |

## Licence

Apache License 2.0, see [LICENSE](LICENSE). Some files contain material adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), [StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) and [cliquefree](https://github.com/ed359/cliquefree) under the same licence. [NOTICE](NOTICE) lists them, and each of these files names its source in its header.
