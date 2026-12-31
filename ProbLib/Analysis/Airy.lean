/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Approximation
public import ProbLib.Analysis.Airy.Defs
public import ProbLib.Analysis.Airy.Forms
public import ProbLib.Analysis.Airy.Grid
public import ProbLib.Analysis.Airy.Levels
public import ProbLib.Analysis.Airy.Noise
public import ProbLib.Analysis.Airy.Polygon
public import ProbLib.Analysis.Airy.SmoothCore

/-!
# The stochastic Airy form

For a continuous path `Y` on the half-line, the form `∫ (f'² + x f² - 2 Y f f') dx` on functions
with `f 0 = 0`. If `Y` is a Brownian path this is the stochastic Airy operator, with the white noise
integrated by parts. There is no probability in this folder: the path is fixed.

Start with `Defs`, which defines the form on piecewise linear functions and its variational levels
`Airy.level`.

* `Polygon`, `Grid`, `Forms`: calculus of piecewise linear functions.
* `Noise`: for a path of controlled growth the noise is small compared with the rest of the form, so
  that the levels are finite.
* `Approximation`, `SmoothCore`: smooth functions give the same levels.
* `Levels`: the levels are ordered and depend measurably on the path.
-/
