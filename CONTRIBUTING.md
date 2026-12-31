# Contributing

Contributions are made by pull request. Fork the repository, make the change on a branch of your fork, and open a pull request to `main`. For a larger addition, open an issue first, so that its place and its form can be discussed.

GitHub runs the [checks](#build-and-check) below on every pull request. A maintainer reviews and merges it.

## Add a result

1. Search Mathlib and this library first.
2. State the result with Mathlib's objects, and in the generality that Mathlib would want. Choose constants before the objects in which they are uniform.
3. Put it into the most general folder that has what it needs. General results do not import a larger theory. The docstring of a folder's module, for example `ProbLib/Probability.lean`, says what the folder contains.
4. Give every definition and result a `@[blueprint]` tag with a label, a title and a statement. `ProbLib/QVE/Defs.lean` is a model.
5. Import a new module in the module of its folder, and place it in `blueprint/src/content.tex`. Other files import the single files they need, not the module of a folder.
6. If you adapt code from another project, name the source in the header of the file and in [NOTICE](NOTICE).

## Build and check

In a clone of the repository:

| Command | What it does |
| --- | --- |
| `lake exe cache get` | Downloads the compiled Mathlib. |
| `lake build` | Builds the library. |
| `lake build ProbLib.QVE.Defs` | Builds one module and what it needs. |
| `lake test` | Builds `ProbLibTest/`: short applications that import single topics, as another project would. |
| `lake lint` | Runs the linters that Mathlib uses, from Batteries: unused hypotheses, bad `simp` lemmas and so on. |
| `python3 scripts/lint.py` | Checks this project's own rules for the source files. |
| `lake env lean Audit/Axioms.lean` | Fails if a declaration in `ProbLib/` depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. |
| `lake build :blueprint` | Builds the blueprint from the tags in the Lean files. |

The axiom check and `lake lint` read the compiled files, so run `lake build` first.

### The source rules

`scripts/lint.py` was written for this library. It reads the files as text, takes a few seconds and does not need Lean. It checks what the Lean linters do not know about:

- which folders may import which, as listed in `LAYERS` at the top of the script, and that each folder's module imports exactly what is in the folder;
- that every public declaration has a `@[blueprint]` tag, with a unique label and references that exist, and that every file is placed in `blueprint/src/content.tex`;
- the copyright header, the `module` keyword, docstrings, and the length of lines and files;
- that no file uses `sorry`, `axiom`, `native_decide`, new notation or `import Mathlib`.

It prints one line for each problem, as `file:line: message`, and `0 problems` if there are none. Give it file names to see only their problems.

### The axiom check

A proof with `sorry` still compiles, with only a warning. `#print axioms` shows this for one theorem; `Audit/Axioms.lean` checks every declaration in `ProbLib/`, private ones too. It also finds `native_decide` and new axioms, also when they come from a lemma that a proof uses. Such checks are common in Lean projects, but there is no standard file for them; this one is adapted from [cliquefree](https://github.com/ed359/cliquefree).

It is not part of the library, so `lake build` does not run it. A pass ends with `Axiom audit passed for … declarations.` A failure is the error `… depends on forbidden axioms: …`, for the first declaration found. It does not check `ProbLibTest/`, or whether a statement says what it should.
