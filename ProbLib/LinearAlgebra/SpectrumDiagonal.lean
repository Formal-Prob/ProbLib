/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Data.Fintype.Sort
public import ProbLib.LinearAlgebra.Weyl

import Architect
import ProbLib.LinearAlgebra.PowerSum
import ProbLib.LinearAlgebra.Trace

/-!
# Diagonal matrices and ordered eigenvalues

A Hermitian matrix is unitarily equivalent to the diagonal matrix of its ordered eigenvalues, and
the unitary matrix can be chosen real if the matrix is real.

## Main definitions

* `Matrix.spectrumDiagonal`: the diagonal matrix with entries indexed by `Fin (Fintype.card n)`.

## Main statements

* `Matrix.IsHermitian.exists_eq_conj_spectrumDiagonal`: diagonalisation.
* `Matrix.sortedEigenvalues_diagonal_ofReal`: the eigenvalues of a decreasing diagonal matrix.

## Tags

eigenvalues, diagonal matrix, power sum
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix

/-- Power sums of the ordered eigenvalues. -/
@[blueprint "lem:eigenvalue-power-sums"
  (title := /-- Power sums of the eigenvalues -/)
  (statement := /-- If $A$ is Hermitian, then $\sum_i\lambda_i(A)^k=\operatorname{Re}\operatorname{tr}A^k$. The ordered eigenvalues are those of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- \cref{lem:trace-cfc} for $f(x)=x^k$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_sortedEigenvalues_pow {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    ∑ i, A.sortedEigenvalues i ^ k = (A ^ k).trace.re := by
  have h := hA.trace_cfc fun x ↦ x ^ k
  rw [cfc_pow_id A k hA.isSelfAdjoint] at h
  rw [h, re_sum, hA.sortedEigenvalues_eq]
  simp only [IsHermitian.eigenvalues, RCLike.ofReal_eq_complex_ofReal, ofReal_re]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    fun i ↦ hA.eigenvalues₀ i ^ k).symm

/-- The diagonal matrix with given entries, indexed by `Fin (Fintype.card n)`. -/
@[blueprint "def:diagonal-spectrum"
  (title := /-- The diagonal matrix of a spectrum -/)
  (statement := /-- For $v\in\mathbb R^N$ let $\operatorname{diag}(v)$ be the diagonal matrix with entries $v_1,\dots,v_N$, for a fixed enumeration of the index set. -/)]
noncomputable def spectrumDiagonal (n : Type*) [Fintype n] [DecidableEq n]
    (v : Fin (Fintype.card n) → ℝ) : Matrix n n ℂ :=
  diagonal fun i ↦ (v ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) : ℂ)

/-- The ordered eigenvalues of a diagonal matrix with decreasing entries. -/
@[blueprint "lem:diagonal-spectrum-eigenvalues"
  (title := /-- Eigenvalues of a diagonal matrix -/)
  (statement := /-- If $v_1\ge\dots\ge v_N$, then the ordered eigenvalues of the matrix of \cref{def:diagonal-spectrum} are $v$. The ordered eigenvalues are those of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- Both vectors are decreasing and have the same power sums by \cref{lem:eigenvalue-power-sums}. Use \cref{lem:power-sums-determine}. -/)
  (latexEnv := "lemma")]
theorem sortedEigenvalues_spectrumDiagonal {v : Fin (Fintype.card n) → ℝ} (hv : Antitone v) :
    (spectrumDiagonal n v).sortedEigenvalues = v := by
  refine (sortedEigenvalues_antitone _).eq_of_forall_sum_pow_eq hv fun k _ ↦ ?_
  have hD : (spectrumDiagonal n v).IsHermitian :=
    isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
  rw [hD.sum_sortedEigenvalues_pow, spectrumDiagonal, diagonal_pow, trace_diagonal, re_sum]
  simp only [Pi.pow_apply, ← ofReal_pow, ofReal_re]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i ↦ v i ^ k

/-- The ordered eigenvalues of a diagonal matrix with decreasing entries, for a linearly ordered
index set. The entries are enumerated in the order of the index set. -/
@[blueprint "lem:diagonal-eigenvalues-decreasing"
  (title := /-- Eigenvalues of a decreasing diagonal matrix -/)
  (statement := /-- If $y_1\ge\dots\ge y_N$, then the ordered eigenvalues, \cref{def:sorted-eigenvalues}, of $\operatorname{diag}(y)$ are $y_1,\dots,y_N$. -/)
  (proof := /-- Both vectors are decreasing and have the same power sums by \cref{lem:eigenvalue-power-sums}. Use \cref{lem:power-sums-determine}. -/)
  (latexEnv := "lemma")]
theorem sortedEigenvalues_diagonal_ofReal [LinearOrder n] {y : n → ℝ} (hy : Antitone y) :
    (diagonal fun i ↦ (y i : ℂ)).sortedEigenvalues =
      fun k ↦ y (monoEquivOfFin n rfl k) := by
  refine (sortedEigenvalues_antitone _).eq_of_forall_sum_pow_eq
    (hy.comp_monotone (monoEquivOfFin n rfl).monotone) fun k _ ↦ ?_
  have hD : (diagonal fun i ↦ (y i : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
  rw [hD.sum_sortedEigenvalues_pow, diagonal_pow, trace_diagonal, re_sum]
  simp only [Pi.pow_apply, ← ofReal_pow, ofReal_re]
  exact (Equiv.sum_comp (monoEquivOfFin n rfl).toEquiv fun i ↦ y i ^ k).symm

/-- Diagonalisation of a Hermitian matrix by a unitary matrix, which can be chosen real if the
matrix is real. -/
@[blueprint "lem:diagonalize-real-or-complex"
  (title := /-- Diagonalisation -/)
  (statement := /-- Let $A$ be Hermitian. There is a unitary $V$ with $A=V\operatorname{diag}(\lambda(A))V^*$, \cref{def:diagonal-spectrum}. If $A$ is real, $V$ can be chosen real. -/)
  (proof := /-- The spectral theorem over $\mathbb C$ and over $\mathbb R$. In the real case the entries of the diagonal matrix are the ordered eigenvalues of $A$ by \cref{lem:diagonal-spectrum-eigenvalues,lem:sorted-eigenvalues-conjugation}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.exists_eq_conj_spectrumDiagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ V ∈ unitaryGroup n ℂ, ((∀ i j, (A i j).im = 0) → ∀ i j, (V i j).im = 0) ∧
      A = V * spectrumDiagonal n A.sortedEigenvalues * Vᴴ := by
  by_cases hr : ∀ i j, (A i j).im = 0
  · set B : Matrix n n ℝ := A.map re
    have hBA : B.map ofReal = A := by
      ext i j
      simp only [B, map_apply]
      exact Complex.ext rfl (by rw [ofReal_im, hr])
    have hB : B.IsHermitian := by
      ext i j
      have := congrArg re (hA.apply i j)
      simpa [B] using this
    set O : Matrix n n ℝ := hB.eigenvectorUnitary.val
    have hO : O * Oᵀ = 1 := mem_unitaryGroup_iff.1 hB.eigenvectorUnitary.property
    have hBO : B = O * diagonal hB.eigenvalues * Oᵀ := hB.spectral_theorem
    have hmul (M N : Matrix n n ℝ) : (M * N).map ofReal = M.map ofReal * N.map ofReal :=
      Matrix.map_mul (f := ofRealHom)
    have hstar : (O.map ofReal)ᴴ = Oᵀ.map ofReal := by ext i j; simp
    have hV : O.map ofReal ∈ unitaryGroup n ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hstar, ← hmul, hO]
      ext i j; simp [Matrix.one_apply, apply_ite ofReal]
    have hdiag : (diagonal hB.eigenvalues).map ofReal = spectrumDiagonal n hB.eigenvalues₀ := by
      ext i j
      simp only [spectrumDiagonal, map_apply, diagonal_apply]
      split_ifs <;> simp [IsHermitian.eigenvalues]
    have hAO : A = O.map ofReal * spectrumDiagonal n hB.eigenvalues₀ * (O.map ofReal)ᴴ := by
      rw [hstar, ← hdiag, ← hmul, ← hmul, ← hBO, hBA]
    have hspec : A.sortedEigenvalues = hB.eigenvalues₀ := by
      have hD : (spectrumDiagonal n hB.eigenvalues₀).IsHermitian :=
        isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
      rw [hAO, sortedEigenvalues_conj (mem_unitaryGroup_iff'.1 hV) hD,
        sortedEigenvalues_spectrumDiagonal hB.eigenvalues₀_antitone]
    exact ⟨_, hV, fun _ i j ↦ by simp, by rw [hspec]; exact hAO⟩
  · refine ⟨hA.eigenvectorUnitary.val, hA.eigenvectorUnitary.property, fun h ↦ absurd h hr, ?_⟩
    rw [hA.sortedEigenvalues_eq]
    exact hA.spectral_theorem

/-- The ordered eigenvalues of a diagonal matrix with decreasing entries, for the index set `Fin N`. -/
-- leanbrowse: supporting = eigenvalues of a decreasing diagonal matrix
@[blueprint "lem:diagonal-decreasing-eigenvalues"
  (title := /-- Ordered eigenvalues of a decreasing diagonal -/)
  (statement := /-- If $v_0\ge v_1\ge\dots\ge v_{N-1}$, then $\lambda_k(\operatorname{diag}(v))=v_k$ for the numbers of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- \cref{lem:diagonal-eigenvalues-decreasing}. There is only one increasing enumeration of $\{0,\dots,N-1\}$. -/)
  (latexEnv := "lemma")]
theorem sortedEigenvalues_diagonal_fin {N : ℕ} {v : Fin N → ℝ} (hv : Antitone v) :
    (diagonal fun j ↦ (v j : ℂ)).sortedEigenvalues =
      fun k ↦ v (Fin.cast (Fintype.card_fin N) k) := by
  have h : monoEquivOfFin (Fin N) rfl = Fin.castOrderIso (Fintype.card_fin N) :=
    Subsingleton.elim _ _
  rw [sortedEigenvalues_diagonal_ofReal hv, h]
  rfl

end Matrix

end
