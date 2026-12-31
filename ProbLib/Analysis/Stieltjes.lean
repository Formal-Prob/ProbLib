/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.Basic
public import ProbLib.Analysis.Stieltjes.Boundary
public import ProbLib.Analysis.Stieltjes.Comparison
public import ProbLib.Analysis.Stieltjes.Convergence
public import ProbLib.Analysis.Stieltjes.DensityBound
public import ProbLib.Analysis.Stieltjes.ExteriorComparison
public import ProbLib.Analysis.Stieltjes.ExteriorReal
public import ProbLib.Analysis.Stieltjes.Holder
public import ProbLib.Analysis.Stieltjes.HorizontalPairing
public import ProbLib.Analysis.Stieltjes.IntervalMass
public import ProbLib.Analysis.Stieltjes.Inversion
public import ProbLib.Analysis.Stieltjes.Moments
public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.Analysis.Stieltjes.Representation
public import ProbLib.Analysis.Stieltjes.Square
public import ProbLib.Analysis.Stieltjes.Uniqueness
public import ProbLib.Analysis.Stieltjes.VerticalBound
public import ProbLib.Analysis.Stieltjes.VerticalLine

/-!
# Stieltjes transforms

The transform `∫ (x - z)⁻¹ dμ(x)` of a finite measure on the real line, and how it determines the
measure. There are no random matrices in this folder.

Start with `Basic`.

* `MeasureTheory.Measure.ext_of_resolventTransform_eq`: the transform determines the measure.
* `MeasureTheory.tendsto_intervalIntegral_im_resolventTransform`: Stieltjes inversion.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform`: weak convergence is
  convergence of the transforms.
* `MeasureTheory.exists_isFiniteMeasure_resolventTransform_eq`: which functions are transforms.
* `MeasureTheory.exists_abs_measureReal_Icc_sub_le`: masses of intervals from a comparison of the
  transforms close to the real line.
-/
