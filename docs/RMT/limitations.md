# Random matrices: limitations

The labels [M] and [W] and the notation are those of the [main theorems](main-theorems.md).

## What is not proved, and what differs from the papers

**Different from the printed statements.**

- Some printed statements need a correction, and the corrected version is proved. In the bound for the solution [M, Theorem 6.1 (i)] the constant also depends on the largest row sum. The density need not have interior minima [M, Theorem 2.6], and some conditions are stated for non-empty proper subsets. In the universality theorem [W, Theorem 1.16] the semicircle density at zero is `1/π`, not `1/(2π)`, and the condition on the diagonal entries is a lower bound for their variance. In [M, Theorem 2.12 (ii)] the two weights are said to depend only on `S` and `z`; they also depend on the shift `a`, as [M, Proposition 10.1] states correctly.
- The equation is solved for operators that are given by kernels, not for abstract positive operators.
- The error in the local law is expressed by the length of an interval that does not meet the support, instead of the quantity `Δ` of [W]. The bounds hold for each spectral parameter with a common threshold for the dimension. For the bulk, a version that is uniform in the spectral parameter is included.
- Outside the bulk, most results assume that the solution is bounded at all spectral parameters. The local law [`RandomMatrix.exists_forall_localLaw`](../../ProbLib/RandomMatrix/LocalLaw/WholeSpectrum.lean), for entries and averages, needs the bound only above the energy in question, for spectral parameters in a bounded set. Universality of the largest eigenvalues and the Tracy–Widom limit need it only at the right edge. If the variances are at least `p/N` and have equal row sums, no assumption on the solution is needed. The remark in [W] is that a bound near an interval suffices for results in this interval.
- The dimension from which the bounds hold may depend on the bounds for all moments. In [W] (remark after Definition 1.6) finitely many of them suffice, their number depending on the exponents and the model parameters; this is not proved here.
- Rigidity at internal gaps [W, (1.36)] is stated for gaps whose margin `N^γ min(N^(-3/5), Δ^(-1/9) N^(-2/3))` is smaller than a constant. Here `Δ` is the gap length capped at one. For `γ < 3/5` and large `N` these are all gaps. The paper has no such condition, but its argument uses that the margin is small.
- The comparison with Gaussian matrices in the proofs of universality does not follow the literature. It uses a coupling at one fixed time that was written for this library.

**Not treated.**

- Universality at internal edges of the density of states.
- The limiting law of the gaps in the bulk. The theorems compare with the GOE and the GUE.
- The formulas for the Tracy–Widom laws with the Painlevé function or the Airy kernel. The laws are defined through the stochastic Airy operator of Ramírez, Rider and Virág.
- A deterministic shift of the diagonal in the local laws outside the bulk, in rigidity and in universality.
- From [M], positive operators without a kernel.
- Correlated entries (the matrix Dyson equation).
- Almost sure deterministic equivalents, and the smaller error `O(1/N)` for normalised traces.
- Dyson Brownian motion from coinciding starting points, or driven by a given matrix-valued Brownian motion.
