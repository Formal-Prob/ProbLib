# ProbLib documentation

| If you want to … | read |
| --- | --- |
| know what ProbLib is for | [README](../README.md) |
| use it in your project | [User guide: install](user-guide.md#install) |
| find the module for one topic | [User guide: import one topic](user-guide.md#import-one-topic) |
| learn about one area | [Random matrices](RMT/README.md) |
| see what is proved | [Main theorems](main-theorems.md) |
| read the mathematics without Lean | [User guide: read the blueprint](user-guide.md#read-the-blueprint) |
| know what is missing, or differs from the papers | [Limitations](limitations.md) |
| see what a version contains | [Release notes](release-notes.md) |
| build and check the library, or add a result | [Contributing](../CONTRIBUTING.md) |

## About this folder

The Markdown files are written by hand, for people who read them on GitHub or in an editor. Lean does not use them.

Each area has a folder, such as [RMT](RMT/README.md) for random matrices, with an overview, its main theorems and its limitations. The files outside these folders are about the whole library, and only link to the areas.

[references.bib](references.bib) is the bibliography of the library. Most Lean files cite its entries by their keys. It is here because Mathlib keeps its own in the same place.

The blueprint is not in this folder. Its statements are in the Lean files, in the `@[blueprint]` tags of [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect), and its chapters are in [blueprint/src/content.tex](../blueprint/src/content.tex).
