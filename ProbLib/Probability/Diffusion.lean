/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.AdditiveNoise
public import ProbLib.Probability.Diffusion.BrownianGrowth
public import ProbLib.Probability.Diffusion.BrownianMotion
public import ProbLib.Probability.Diffusion.BrownianReal
public import ProbLib.Probability.Diffusion.KolmogorovChentsov
public import ProbLib.Probability.Diffusion.OneStep
public import ProbLib.Probability.Diffusion.Telescoping
public import ProbLib.Probability.Diffusion.TracyWidom
public import ProbLib.Probability.Diffusion.WienerReal

/-!
# Diffusions with additive noise

Differential equations `dX = b(X) dt + c dB` with constant `c`, solved path by path. No stochastic
integral is needed. The construction of the driving noise starts from Gaussian laws.

* `KolmogorovChentsov`: a locally Hölder modification on the half-line.
* `BrownianReal`, `BrownianMotion`: independent real Brownian motions and an adapted vector Brownian
  motion in every finite dimension.
* `AdditiveNoise`: existence and uniqueness of adapted solutions.
* `OneStep`, `Telescoping`: the generator, and expectations over a finite time.
* `WienerReal`, `BrownianGrowth`: Wiener measure on the half-line, and the growth of Brownian paths.
* `TracyWidom`: the Tracy–Widom laws, defined through the stochastic Airy form of a Brownian path.
-/
