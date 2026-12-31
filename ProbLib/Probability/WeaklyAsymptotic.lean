/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.WeaklyAsymptotic.Basic
public import ProbLib.Probability.WeaklyAsymptotic.Stieltjes

/-!
# Weak asymptotics of random measures

Two sequences of random measures are weakly asymptotic in probability if the integrals of every
bounded continuous function become equal. Neither sequence needs a limit.

* `Basic`: the definition `ProbabilityTheory.WeaklyAsymptoticInProb` and its rules.
* `Stieltjes`: a criterion in terms of Stieltjes transforms.
-/
