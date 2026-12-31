/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

import Architect
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import ProbLib.LinearAlgebra.Trace

/-!
# The operator norm and the traces of even powers

The operator norm of a Hermitian matrix is the largest absolute value of an eigenvalue. Hence its
power of order `2 k` is at most the trace of the power `2 k` of the matrix, which is the sum over
all eigenvalues.

## Main statements

* `Matrix.IsHermitian.l2_opNorm_pow_le_trace`: the inequality.

## Tags

operator norm, trace, moment method
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- **The operator norm is bounded by traces of even powers.** The case `k = 0` is excluded because
of matrices of dimension `0`. -/
@[blueprint "lem:norm-trace-power"
  (title := /-- Operator norm and traces of even powers -/)
  (statement := /-- If $A$ is a real symmetric or complex Hermitian matrix and $k\ge1$, then $\|A\|^{2k}\le\operatorname{tr}A^{2k}$. -/)
  (proof := /-- By the spectral theorem $\|A\|$ is the maximum of $|\lambda|$ over the eigenvalues, and $\operatorname{tr}A^{2k}$ is the sum, \cref{lem:trace-cfc}. -/)
  (latexEnv := "lemma")]
theorem l2_opNorm_pow_le_trace (hA : A.IsHermitian) {k : ℕ} (hk : k ≠ 0) :
    ‖A‖ ^ (2 * k) ≤ RCLike.re (A ^ (2 * k)).trace := by
  have h0 (i : n) : 0 ≤ hA.eigenvalues i ^ (2 * k) := (even_two_mul k).pow_nonneg _
  have ht : RCLike.re (A ^ (2 * k)).trace = ∑ i, hA.eigenvalues i ^ (2 * k) := by
    rw [← cfc_pow_id (R := ℝ) A (2 * k) hA.isSelfAdjoint, hA.trace_cfc]
    simp
  have hn : ‖A‖ = ‖fun i ↦ (hA.eigenvalues i : 𝕜)‖ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      l2_opNorm_diagonal]
    rfl
  rw [ht, hn]
  cases isEmpty_or_nonempty n
  · simp [Subsingleton.elim (fun i ↦ (hA.eigenvalues i : 𝕜)) 0, hk]
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖(hA.eigenvalues i : 𝕜)‖
    refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
      _).trans ?_
    rw [RCLike.norm_ofReal, pow_mul, sq_abs, ← pow_mul]
    exact Finset.single_le_sum (f := fun i ↦ hA.eigenvalues i ^ (2 * k)) (fun i _ ↦ h0 i)
      (Finset.mem_univ i)

end Matrix.IsHermitian

end
