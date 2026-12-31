# Random matrices

Hermitian matrices with independent entries of different variances (Wigner-type matrices): global and local laws, universality in the bulk and at the largest eigenvalues, the Tracy–Widom limit. Sample covariance matrices: the Marchenko–Pastur law and ridge regression. Dyson Brownian motion.

- [Main theorems](main-theorems.md), with their assumptions and Lean names
- [Limitations](limitations.md): what is not proved, and what differs from the papers

## Some of the main results

The assumptions are shortened here.

| Result | Lean name |
| --- | --- |
| The quadratic vector equation has exactly one solution | [`QVE.existsUnique_isSolution`](../../ProbLib/QVE/Existence.lean) |
| Local law in the bulk | [`RandomMatrix.exists_forall_localLaw_of_isBulkPoint`](../../ProbLib/RandomMatrix/LocalLaw/Bulk.lean) |
| Universality of the gaps between eigenvalues in the bulk | [`RandomMatrix.exists_forall_abs_integral_gap_sub_le`](../../ProbLib/RandomMatrix/Universality/BulkUniversality.lean) |
| Tracy–Widom limit of the largest eigenvalues, if the solution is bounded at the right edge | [`RandomMatrix.tendstoInDistribution_wigner_edge`](../../ProbLib/RandomMatrix/TracyWidom/WignerLimit.lean) |

## What to import

| To use | Import |
| --- | --- |
| The quadratic vector equation | `ProbLib.QVE` |
| Random matrix models; explicit bounds for matrices with independent rows | `ProbLib.RandomMatrix.Model` |
| Global laws | `ProbLib.RandomMatrix.GlobalLaw` |
| The method of moments: moments of the eigenvalue distribution, a bound for the norm | `ProbLib.RandomMatrix.MomentMethod` |
| Sample covariance matrices, ridge regression | `ProbLib.RandomMatrix.DeterministicEquivalent` |
| Dyson Brownian motion | `ProbLib.RandomMatrix.DysonBrownian` |
| Local laws, rigidity, delocalisation | `ProbLib.RandomMatrix.LocalLaw` |
| Bulk universality | `ProbLib.RandomMatrix.Universality` |
| Universality of the largest eigenvalues | `ProbLib.RandomMatrix.EdgeUniversality` |
| Tracy–Widom limit | `ProbLib.RandomMatrix.TracyWidom` |

## Examples

- [LocalLaw/Examples.lean](../../ProbLib/RandomMatrix/LocalLaw/Examples.lean) applies the theorems: the semicircle law for random signs and for the GOE, a local law for the GUE, and delocalisation for the GOE.
- [ProbLibTest/Assumptions.lean](../../ProbLibTest/Assumptions.lean) shows that a GUE matrix satisfies the assumptions of the local laws and of bulk universality, with the same constants in every dimension.
