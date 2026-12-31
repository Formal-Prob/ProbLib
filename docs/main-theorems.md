# Main theorems

The Lean names link to the files containing the statements and proofs. The descriptions are summaries; the Lean statement is the exact one.

## By area

- [Random matrices](RMT/main-theorems.md)

## General results

This is a selection. The modules in the table of [general topics](user-guide.md#import-one-topic) list more.

| Lean name | Content |
| --- | --- |
| [`MeasureTheory.Measure.ext_of_resolventTransform_eq`](../ProbLib/Analysis/Stieltjes/Uniqueness.lean) | A finite measure on the real line is determined by its Stieltjes transform on the upper half-plane. |
| [`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform`](../ProbLib/Analysis/Stieltjes/Convergence.lean) | Probability measures on the real line converge weakly if and only if their Stieltjes transforms converge at every point of the upper half-plane. |
| [`Matrix.IsHermitian.eigenvalues₀_eq_iSup_iInf`](../ProbLib/LinearAlgebra/CourantFischer.lean) | The Courant–Fischer theorem for real and complex Hermitian matrices. |
| [`Matrix.lipschitzWith_sortedEigenvalues`](../ProbLib/LinearAlgebra/Weyl.lean) | Each ordered eigenvalue changes by at most the operator norm of the perturbation. [`Matrix.lipschitzWith_singularValues`](../ProbLib/LinearAlgebra/SingularValues.lean) is the same for singular values. |
| [`LinearMap.IsSymmetric.sqrt_one_sub_sq_norm_inner_le`](../ProbLib/LinearAlgebra/DavisKahan.lean) | The Davis–Kahan theorem for the eigenvector of an isolated eigenvalue. |
| [`Matrix.IsHermitian.concaveOn_re_trace_exp_add_log`](../ProbLib/LinearAlgebra/Lieb.lean) | Lieb's theorem: `A ↦ tr exp(H + log A)` is concave on positive definite matrices, for Hermitian `H`. |
| [`ProbabilityTheory.iIndepFun.measureReal_le_abs_quadraticForm_sub_le`](../ProbLib/Probability/Concentration/HansonWright.lean) | The Hanson–Wright inequality for quadratic forms in independent sub-Gaussian variables, with an explicit constant. |
| [`ProbabilityTheory.iIndepFun.measureReal_le_l2_opNorm_sum_le`](../ProbLib/Probability/Concentration/MatrixBernstein.lean) | The matrix Bernstein inequality for independent, centred, bounded Hermitian matrices. |
| [`ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences`](../ProbLib/Probability/Concentration/BoundedDifferences.lean) | McDiarmid's inequality. |
| [`ProbabilityTheory.iIndepFun.lintegral_eNorm_sub_integral_sq_le`](../ProbLib/Probability/Concentration/EfronStein.lean) | The Efron–Stein inequality for functions with values in a real Hilbert space. |
| [`ProbabilityTheory.HasGaussianLaw.hasSubgaussianMGF_of_lipschitzWith`](../ProbLib/Probability/Gaussian/Poincare.lean) | Lipschitz functions of a centred Gaussian vector in a finite-dimensional normed space are sub-Gaussian around their mean. |
| [`ProbabilityTheory.HasGaussianLaw.integral_iSup_le_integral_iSup`](../ProbLib/Probability/Gaussian/SudakovFernique.lean) | The Sudakov–Fernique inequality for finite index sets. [`ProbabilityTheory.HasGaussianLaw.measureReal_forall_exists_le`](../ProbLib/Probability/Gaussian/Gordon.lean) is Gordon's inequality, which contains Slepian's. |
| [`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_moments`](../ProbLib/Probability/MomentConvergence.lean) | The method of moments, for a limit with bounded support. |
| [`ProbabilityTheory.IsAEKolmogorovProcess.exists_continuous_modification`](../ProbLib/Probability/Diffusion/KolmogorovChentsov.lean) | Kolmogorov–Chentsov on the half-line: if `E d(X_s, X_t)^p` is at most a constant times `dist(s, t)^q`, with `p > 0` and `q > 1`, one modification has continuous paths that are locally Hölder of every positive order below `(q − 1) / p`. |
| [`ProbabilityTheory.exists_iIndepFun_isBrownianReal`](../ProbLib/Probability/Diffusion/BrownianReal.lean) | Independent real Brownian motions exist for every index type. In finite dimension [`ProbabilityTheory.exists_filtration_isAdaptedBrownian`](../ProbLib/Probability/Diffusion/BrownianMotion.lean) supplies a filtration and an adapted vector Brownian motion. |
| [`ProbabilityTheory.exists_adapted_eq_add_integral`](../ProbLib/Probability/Diffusion/AdditiveNoise.lean) | Adapted solutions of `X_t = W_t + ∫₀ᵗ b(X_s) ds` for a Lipschitz drift `b` and an adapted process `W` with continuous paths, for every path. |
