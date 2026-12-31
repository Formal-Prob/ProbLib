/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Semicircle
public import ProbLib.QVE.Measure

import Architect
import Mathlib.Probability.Kernel.Composition.MeasureComp
import ProbLib.Analysis.CompactMoments
import ProbLib.Probability.MomentConvergence
import ProbLib.QVE.Moments

/-!
# The semicircle distribution and the quadratic vector equation

If the kernel of the quadratic vector equation is a Markov kernel and there is no shift, then all
generated measures are the semicircle distribution. In terms of random matrices the condition says
that every row of the variance matrix has sum `1`. The proof compares moments: both sides have the
Catalan numbers as moments of even order.

## Main statements

* `QVE.spectralMeasure_eq_semicircle`: the generated measures.
* `QVE.densityOfStates_eq_semicircle`: the density of states.

## Tags

semicircle law, quadratic vector equation, Catalan numbers
-/

public section

open MeasureTheory ProbabilityTheory

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ]

/-- **The semicircle distribution solves the quadratic vector equation** for every Markov kernel
without shift. -/
@[blueprint "thm:qve-semicircle"
  (title := /-- The semicircle distribution as a generated measure -/)
  (statement := /-- If $\kappa$ is a Markov kernel and $a=0$, then every measure $\rho_x$ of \cref{def:qve-spectral-measure} is the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- The moments of $\rho_x$ are $\mu_k(x)$ by \cref{thm:qve-moments}. By \cref{thm:qve-moments-catalan,lem:qve-moment-odd} and \cref{thm:semicircle-even-moments,lem:semicircle-odd-moments} they agree with those of the semicircle distribution. Its support is bounded by \cref{lem:semicircle-support}, so \cref{cor:moment-determinacy} applies. The moments of $\rho_x$ are finite by \cref{thm:qve-support} and \cref{lem:moment-compact-integrable}. -/)
  (latexEnv := "theorem")]
theorem spectralMeasure_eq_semicircle (x : X) : spectralMeasure κ 0 x = semicircle 0 1 := by
  have hs := spectralMeasure_compl_Icc (κ := κ) (a := 0) (A := 0) (M := 1) measurable_zero
    (by simp) (by simp) x
  refine Measure.ext_of_integral_pow_eq (S := 2) (by simpa using semicircle_compl_Icc 0 1)
    (fun k ↦ integrable_pow_of_compl_Icc hs k) fun k ↦ ?_
  rw [integral_pow_spectralMeasure measurable_zero ⟨0, by simp⟩]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [moment_two_mul_eq_catalan]
    simpa using (integral_sub_pow_two_mul_semicircle 0 1 j).symm
  · rw [moment_eq_zero_of_odd (odd_two_mul_add_one j)]
    simpa using (integral_sub_pow_semicircle_of_odd 0 1 (odd_two_mul_add_one j)).symm

/-- The density of states is the semicircle distribution for every Markov kernel without shift. -/
@[blueprint "cor:qve-semicircle-averaged"
  (title := /-- The semicircle distribution as density of states -/)
  (statement := /-- If $\kappa$ is a Markov kernel, $a=0$ and $\pi$ is a probability measure on $X$, then the density of states of \cref{def:density-of-states} is the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- All measures in the average agree by \cref{thm:qve-semicircle}. -/)
  (latexEnv := "corollary")]
theorem densityOfStates_eq_semicircle (π : Measure X) [IsProbabilityMeasure π] :
    densityOfStates κ 0 π = semicircle 0 1 := by
  have h : spectralMeasure κ 0 = Kernel.const X (semicircle 0 1) := by
    ext1 x
    rw [spectralMeasure_eq_semicircle, Kernel.const_apply]
  rw [densityOfStates, h, Measure.const_comp, measure_univ, one_smul]

end QVE

end
