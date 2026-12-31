/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Tridiagonal.Coordinates
public import ProbLib.RandomMatrix.Tridiagonal.Defs

import Architect
import ProbLib.LinearAlgebra.AffineSpectrum

/-!
# Tridiagonal reduction of the GOE and the GUE

We induct on the size of a principal block, keeping the original variance scale.
The induction tests the block against any nonnegative measurable function invariant under
unitaries fixing the first vector. Rotating the first column inside the tail integral leaves
a coupling along the first axis, so the smaller test has the same invariance. Applying this to
the ordered spectrum gives the Dumitriu–Edelman law without choosing a measurable rotation.

## Main statements

* `RandomMatrix.IsGaussianEnsemble.lintegral_submatrix_eq_jacobi_of_invariant` applies to blocks.
* `RandomMatrix.IsGaussianEnsemble.hasLaw_sortedEigenvalues` gives the full ordered spectrum.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory

open scoped ENNReal Matrix

namespace RandomMatrix

namespace Tridiagonal

variable {r : ℕ}

/-! ### Splitting off a row -/

/-- Each pair law has mass one, including the terminal pair. -/
@[blueprint "lem:tw-pair-mass"
  (title := /-- Mass of a row -/)
  (statement := /-- The law in \cref{def:tw-pair} has mass one. -/)
  (proof := /-- Unfold the product of Gaussian measures in \cref{def:tw-chi}. -/)
  (latexEnv := "lemma")]
private instance pair_probability (β : ℝ) (N r : ℕ) :
    IsProbabilityMeasure (pairLaw β N r) := by
  unfold pairLaw chiLaw
  infer_instance

/-- Prepending a Jacobi row gives exactly the axial border. -/
@[blueprint "lem:tw-jacobi-cons"
  (title := /-- Jacobi recursion -/)
  (statement := /-- Prepending \cref{def:tw-row} to \cref{def:tw-jacobi} gives the axial border of \cref{def:tw-border,def:tw-axis}. -/)
  (proof := /-- Check the diagonal, the two adjacent entries and the trailing block. -/)
  (latexEnv := "lemma")]
private theorem jacobi_cons (x : ℝ × ℝ) (y : JacobiRow r) :
    (jacobi (Fin.cons x y)).map Complex.ofReal =
      border x.1 (axis x.2) ((jacobi y).map Complex.ofReal) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [jacobi, border, axis, apply_ite Complex.ofReal, Ne.symm (Fin.succ_ne_zero _)]

/-- Split the first site from a product of Jacobi row laws at fixed ambient size. -/
@[blueprint "lem:tw-rows-step"
  (title := /-- Splitting the product -/)
  (statement := /-- In a product of \cref{def:tw-pair} for $r+1$ sites split off the first row of \cref{def:tw-jacobi} as \cref{def:tw-border,def:tw-axis}. -/)
  (proof := /-- Split \cref{def:tw-row} at zero by \cref{lem:tw-pair-mass} and apply Fubini using \cref{lem:tw-jacobi-meas,lem:tw-jacobi-cons}. -/)
  (latexEnv := "lemma")]
private theorem lintegral_rows (β : ℝ) (N : ℕ)
    {f : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ x, f ((jacobi x).map Complex.ofReal)
      ∂Measure.pi fun i : Fin (r + 1) ↦ pairLaw β N (r + 1 - (i.val + 1))) =
      ∫⁻ x, ∫⁻ y, f (border x.1 (axis x.2) ((jacobi y).map Complex.ofReal))
        ∂Measure.pi (fun i : Fin r ↦ pairLaw β N (r - (i.val + 1))) ∂pairLaw β N r := by
  let μ (i : Fin (r + 1)) := pairLaw β N (r + 1 - (i.val + 1))
  let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ × ℝ) 0
  have hp : MeasurePreserving a.symm
      ((pairLaw β N r).prod (Measure.pi fun i : Fin r ↦ pairLaw β N (r - (i.val + 1))))
      (Measure.pi μ) := by
    simpa [μ, a, Fin.succAbove_zero] using (measurePreserving_piFinSuccAbove μ 0).symm
  have hj : Measurable (fun x : JacobiRow (r + 1) ↦ (jacobi x).map Complex.ofReal) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact Complex.ofRealCLM.measurable.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_jacobi))
  have hf := hm.comp hj
  refine (hp.lintegral_comp hf).symm.trans ?_
  refine (lintegral_prod _ (hf.comp a.symm.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  change f ((jacobi (Fin.insertNth 0 x y)).map Complex.ofReal) = _
  rw [Fin.insertNth_zero', jacobi_cons]

/-! ### Induction on the size of a principal block -/

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
  {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ}

omit [Fintype n] [DecidableEq n] in
/-- A Hermitian principal block is determined by its first column and its tail. -/
@[blueprint "lem:tw-recover"
  (title := /-- Reading the first column -/)
  (statement := /-- Write a Hermitian block in the form \cref{def:tw-border}. -/)
  (proof := /-- Use symmetry in the first row and reality on the diagonal. -/)
  (latexEnv := "lemma")]
private theorem recover {A : Matrix n n ℂ} (h : A.IsHermitian) (e : Fin (r + 1) → n) :
    A.submatrix e e = border (A (e 0) (e 0)).re (fun i ↦ A (e i.succ) (e 0))
      (A.submatrix (e ∘ Fin.succ) (e ∘ Fin.succ)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [submatrix_apply, border, of_apply, Fin.cons_zero, Fin.cons_succ,
      Pi.star_apply, Function.comp_apply]
  · exact (h.coe_re_apply_self _).symm
  · exact (h.apply _ _).symm

end Tridiagonal

open Tridiagonal

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
  {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ} {r : ℕ}

/-- A principal block and its Jacobi model give the same integral for every nonnegative
measurable test invariant under unitaries fixing the first coordinate vector. -/
@[blueprint "lem:tw-induct"
  (title := /-- Reduction at a fixed endpoint -/)
  (statement := /-- For any injectively indexed principal block of \cref{def:gaussian-ensemble-beta}, a measurable nonnegative test invariant under unitaries fixing the first vector (\cref{def:tw-conj-invariant}) has the same integral on the block and on \cref{def:tw-jacobi} with independent rows from \cref{def:tw-pair} at the original scale. -/)
  (proof := /-- At zero use \cref{lem:gaussian-ensemble-probability,lem:tw-pair-mass}. Split both integrals by \cref{lem:gaussian-ensemble-hermitian,lem:tw-recover,lem:tw-step,lem:tw-rows-step}. The coupling in \cref{def:tw-border,def:tw-axis} allows induction by \cref{lem:tw-border-conj-invariant,lem:tw-border-meas}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.lintegral_submatrix_eq_jacobi_of_invariant
    (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) {f : Matrix (Fin r) (Fin r) ℂ → ℝ≥0∞}
    (hf : IsConjInvariantFixingFirst f) (hm : Measurable f) :
    (∫⁻ ω, f ((G ω).submatrix e e) ∂P) =
      ∫⁻ x, f ((jacobi x).map Complex.ofReal)
        ∂Measure.pi fun i : Fin r ↦ pairLaw β (Fintype.card n) (r - (i.val + 1)) := by
  induction r with
  | zero =>
    have := hG.isProbabilityMeasure
    have h (A : Matrix (Fin 0) (Fin 0) ℂ) : f A = f 0 := congrArg f (Subsingleton.elim _ _)
    simp [h]
  | succ r ih =>
    have ht := he.comp (Fin.succ_injective r)
    have hj (i : Fin r) : (e ∘ Fin.succ) i ≠ e 0 := fun h ↦ i.succ_ne_zero (he h)
    simp_rw [fun ω ↦ recover (hG.isHermitian ω) e]
    refine (lintegral_step hG ht hj hf hm).trans ?_
    rw [lintegral_rows β _ hm]
    refine lintegral_congr fun x ↦ ih ht (hf.tail x.1 x.2) ?_
    exact hm.comp (measurable_border measurable_const measurable_const measurable_id)

/-! ### The joint law of the ordered spectrum -/

/-- Complexification preserves the ordered eigenvalues of a real symmetric matrix. -/
@[blueprint "lem:tw-top-real"
  (title := /-- Complexification -/)
  (statement := /-- A real symmetric matrix and its complexification have the same \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- Map the split characteristic polynomial and compare roots by \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
private theorem sortedEigenvalues_ofReal {A : Matrix n n ℝ} (h : A.IsHermitian) :
    (A.map Complex.ofReal).sortedEigenvalues = A.sortedEigenvalues := by
  have hc := h.map Complex.ofRealHom (by intro z; simp)
  change (A.map Complex.ofRealHom).sortedEigenvalues = _
  rw [hc.sortedEigenvalues_eq, h.sortedEigenvalues_eq]
  apply List.ofFn_injective
  rw [← hc.sort_roots_charpoly_eq_eigenvalues₀, ← h.sort_roots_charpoly_eq_eigenvalues₀,
    charpoly_map, h.splits_charpoly.roots_map, Multiset.map_map]
  rfl

/-- **Dumitriu–Edelman reduction.** All eigenvalues in descending order, with multiplicities,
have the joint law of the ordered eigenvalues of the real Hermite tridiagonal model. -/
@[blueprint "lem:tw-reduction"
  (title := /-- Gaussian tridiagonal reduction -/)
  (statement := /-- The joint law of \cref{def:sorted-eigenvalues} for \cref{def:gaussian-ensemble-beta} equals its law on \cref{def:tw-jacobi} with \cref{def:tw-row} sampled from \cref{def:tw-rows}. -/)
  (proof := /-- By \cref{lem:sorted-eigenvalues-conjugation}, spectral tests satisfy \cref{def:tw-conj-invariant,def:tw-axis}. Apply \cref{lem:tw-induct,def:tw-pair} using \cref{lem:gaussian-ensemble-measurable,lem:tw-jacobi-meas,cor:sorted-eigenvalues-measurable}. Reindex by \cref{lem:gaussian-ensemble-hermitian,lem:sorted-eigenvalues-reindex} and complexify by \cref{lem:tw-hermitian-jacobi,lem:tw-top-real}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.hasLaw_sortedEigenvalues (hG : IsGaussianEnsemble G P β) :
    HasLaw (fun ω ↦ (G ω).sortedEigenvalues)
      ((hermiteRows β (Fintype.card n)).map fun x j ↦
        (jacobi x).sortedEigenvalues (Fin.cast (Fintype.card_fin _).symm j)) P := by
  let N := Fintype.card n
  let e := (Fintype.equivFin n).symm
  let read (v : Fin (Fintype.card (Fin N)) → ℝ) (j : Fin N) :=
    v (Fin.cast (Fintype.card_fin N).symm j)
  have hr : Measurable read := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hspec : Measurable (fun ω ↦ (G ω).sortedEigenvalues) :=
    measurable_sortedEigenvalues.comp hG.measurable
  have hj : Measurable (fun x : JacobiRow N ↦ read (jacobi x).sortedEigenvalues) :=
    hr.comp (measurable_sortedEigenvalues.comp measurable_jacobi)
  refine ⟨hspec.aemeasurable, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg hspec, lintegral_map hg hj]
  let f (A : Matrix (Fin N) (Fin N) ℂ) := g (read A.sortedEigenvalues)
  have hf : IsConjInvariantFixingFirst f := by
    intro U hU _ A hA
    unfold f
    rw [sortedEigenvalues_conj (mem_unitaryGroup_iff'.mp hU) hA]
  have h := hG.lintegral_submatrix_eq_jacobi_of_invariant e.injective hf
    (hg.comp (hr.comp measurable_sortedEigenvalues))
  refine Eq.trans ?_ (h.trans ?_)
  · refine lintegral_congr fun ω ↦ congrArg g (funext fun j ↦ ?_)
    exact ((hG.isHermitian ω).sortedEigenvalues_submatrix_equiv e
      (Fin.cast (Fintype.card_fin N).symm j)).symm
  · exact lintegral_congr fun x ↦ congrArg (g ∘ read)
      (sortedEigenvalues_ofReal (isHermitian_jacobi x))

end RandomMatrix

end

end
