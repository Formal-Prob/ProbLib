/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Existence
public import ProbLib.QVE.Finite
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.RandomMatrix.LocalLaw.IsotropicDelocalization

/-!
# Delocalization of eigenvectors

A normalised eigenvector `u` of a Wigner-type matrix of dimension `N` has no large entries:
`|u k| ^ 2 ≤ N ^ (-1 + ε)` for all `k`, with overwhelming probability. This holds for all
eigenvectors if the solution of the quadratic vector equation is bounded, and in the bulk without
this hypothesis. It is the delocalization in the directions of the coordinate vectors.

## Main statements

* `RandomMatrix.exists_forall_norm_sq_eigenvector_le_of_bounded_solution`: delocalization on the
  whole spectrum, for one matrix, with a threshold for `N` that is chosen before the matrix.
* `RandomMatrix.exists_forall_norm_sq_eigenvector_le_of_isBulkPoint`: the same in the bulk.
* `RandomMatrix.overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_bounded_solution`,
  `RandomMatrix.overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_isBulkPoint`: the versions for
  families.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, eigenvector, delocalization, local law
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

universe u v

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)]
  {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {I : ι → Set ℝ}
  {C p Φ r δ ε : ℝ} {L : ℕ} {μ : ℕ → ℝ}

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- From the directions of the coordinate vectors to all coordinates. -/
@[blueprint "lem:delocalization-coordinates"
  (title := /-- From coordinate directions to all coordinates -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ and sets $I\subset\mathbb R$. Suppose that, uniformly in the index $k$, with overwhelming probability, \cref{def:overwhelming}, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in I$ satisfies $|\langle e_k,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$, where $e_k$ is the coordinate vector. Then, with overwhelming probability, every such $u$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Intersect the $N$ events, \cref{lem:overwhelming-iInter}. -/)
  (latexEnv := "lemma")]
private theorem forall_apply_of_dotProduct
    (h : OverwhelminglyLikely (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1)) fun q ↦
      {ω | ∀ (u : n q.1 → ℂ) (E : ℝ), H q.1 ω *ᵥ u = (E : ℂ) • u → E ∈ I q.1 →
        ‖star (Pi.single q.2 1 : n q.1 → ℂ) ⬝ᵥ u‖ ^ 2 ≤
          (Fintype.card (n q.1) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u → E ∈ I i →
      ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} := by
  refine (OverwhelminglyLikely.iInter (C := 1) (A := fun i k ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
    H i ω *ᵥ u = (E : ℂ) • u → E ∈ I i → ‖star (Pi.single k 1 : n i → ℂ) ⬝ᵥ u‖ ^ 2 ≤
      (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2})
    (.of_forall fun i ↦ (Real.rpow_one _).ge) h).mono fun i ω hω u E hu hE k ↦ ?_
  simpa [← Pi.single_star] using Set.mem_iInter.1 hω k u E hu hE

/-- The coordinate vectors have norm one. -/
@[blueprint "lem:coordinate-vector-norm"
  (title := /-- Coordinate vectors -/)
  (statement := /-- The coordinate vectors $e_k\in\mathbb C^N$ satisfy $\|e_k\|\le1$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_sq_single_le {n : Type*} [Fintype n] [DecidableEq n] (k : n) :
    ∑ a, ‖(Pi.single k 1 : n → ℂ) a‖ ^ 2 ≤ 1 := by
  rw [sum_eq_single_of_mem k (mem_univ k) fun j _ hj ↦ by simp [hj]]
  simp

/-- **Delocalization of eigenvectors, for families.** Consider Wigner-type matrices of dimension `N`
with flat and uniformly primitive variance matrices, uniform relative moment bounds and bounded
solutions. Then, with overwhelming probability, every eigenvector `u` satisfies
`|u k| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2` for all `k`. The bound is trivial for `u = 0`. -/
@[blueprint "thm:delocalization-family"
  (title := /-- Delocalization of eigenvectors, for families -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions for the variance matrices are bounded by $\Phi$, \cref{def:matrix-solution-bounded}, and let $\varepsilon>0$. Then, with overwhelming probability, \cref{def:overwhelming}, every eigenvector $u$ of $H$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Apply \cref{thm:delocalization-directions-family} to the coordinate vectors, \cref{lem:coordinate-vector-norm,lem:delocalization-coordinates}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_bounded_solution
    [∀ i, Nonempty (n i)] (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ)
    (hΦ : ∀ i, SolutionBoundedBy (varianceMatrix (H i) (P i)) Φ) (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u →
      ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} :=
  (forall_apply_of_dotProduct (I := fun _ ↦ Set.univ)
    ((overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_bounded_solution
      (ι := Σ i, n i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
      (b := fun q ↦ Pi.single q.2 1) (fun q ↦ hH q.1) (fun q ↦ hΦ q.1)
      (fun q ↦ sum_norm_sq_single_le q.2) hε).mono fun _ _ hω u E hu _ ↦ hω u E hu)).mono
    fun _ _ hω u E hu ↦ hω u E hu (Set.mem_univ E)

/-- **Delocalization of eigenvectors in the bulk.** Consider Wigner-type matrices of dimension `N`
with flat and uniformly primitive variance matrices and uniform relative moment bounds, and sets `I`
of points of the bulk. Then, with overwhelming probability, every eigenvector `u` with an eigenvalue
in `I` satisfies `|u k| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2` for all `k`. The bound is trivial for
`u = 0`. -/
@[blueprint "thm:delocalization-bulk"
  (title := /-- Delocalization of eigenvectors in the bulk -/)
  (statement := /-- Let $\varepsilon>0$. Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, let $r,\delta>0$, and let $I\subset\mathbb R$ be sets of points in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Then, with overwhelming probability, \cref{def:overwhelming}, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in I$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Apply \cref{thm:delocalization-directions-bulk-family} to the coordinate vectors, \cref{lem:coordinate-vector-norm,lem:delocalization-coordinates}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_isBulkPoint
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hr : 0 < r) (hδ : 0 < δ)
    (hbulk : ∀ i, ∀ τ ∈ I i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L τ)
    (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u → E ∈ I i →
      ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} :=
  forall_apply_of_dotProduct
    (overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_isBulkPoint
      (ι := Σ i, n i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
      (J := fun q ↦ I q.1) (b := fun q ↦ Pi.single q.2 1) (fun q ↦ hH q.1) hr hδ
      (fun q ↦ hbulk q.1) (fun q ↦ sum_norm_sq_single_le q.2) hε)

/-- **Delocalization of eigenvectors.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with a
flat and uniformly primitive variance matrix and relative moment bounds, such that the solution is
bounded by `Φ` on the upper half-plane. Then with probability at least `1 - N ^ (-D)` every
eigenvector `u` of `H` satisfies `|u k| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2` for all `k`. The
threshold `N₀` depends only on the constants. -/
@[blueprint "cor:delocalization-matrix"
  (title := /-- Delocalization of eigenvectors -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$, $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Then, with probability at least $1-N^{-D}$, every eigenvector $u$ of $H$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Apply \cref{thm:delocalization-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_sq_eigenvector_le_of_bounded_solution (C p Φ : ℝ) (L : ℕ) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let J := {d : PrimitiveWignerIndex.{u, v} C p L μ // Nonempty d.n ∧
    SolutionBoundedBy (varianceMatrix d.H d.P) Φ}
  have (i : J) : Nonempty i.val.n := i.property.1
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_bounded_solution
    (ι := J) (P := fun i ↦ i.val.P) (H := fun i ↦ i.val.H) (fun i ↦ i.val.prop)
    (fun i ↦ i.property.2) hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hΦ hN ↦ h ⟨⟨n, Ω, P, H, hH⟩,
    Fintype.card_pos_iff.1 (le_sup_right.trans hN), hΦ⟩ (le_sup_left.trans hN)⟩

/-- **Delocalization in the bulk for one matrix.** Let `H` be a Wigner-type matrix of dimension `N`
with a flat and uniformly primitive variance matrix and relative moment bounds, and let `I` be a set
of points of the bulk. Then with probability at least `1 - N ^ (-D)` every eigenvector `u` with an
eigenvalue in `I` satisfies `|u k| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2` for all `k`. The threshold
`N₀` depends only on the constants. -/
@[blueprint "cor:delocalization-bulk-matrix"
  (title := /-- Delocalization of eigenvectors in the bulk, one matrix -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, and let $I\subset\mathbb R$ be a set of points in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. Then, with probability at least $1-N^{-D}$, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in I$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Apply \cref{thm:delocalization-bulk} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_sq_eigenvector_le_of_isBulkPoint (C p : ℝ) (L : ℕ) {r δ ε D : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {I : Set ℝ}, (∀ τ ∈ I, QVE.IsBulkPoint (varianceMatrix H P) r δ L τ) →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u → E ∈ I →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_forall_norm_sq_eigenvector_le_of_isBulkPoint
    (ι := Σ d : PrimitiveWignerIndex.{u, v} C p L μ,
      {I : Set ℝ // ∀ τ ∈ I, QVE.IsBulkPoint (varianceMatrix d.H d.P) r δ L τ})
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (I := fun i ↦ i.2.val) (fun i ↦ i.1.prop) hr hδ
    (fun i ↦ i.2.property) hε D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {I} hI ↦ h ⟨⟨n, Ω, P, H, hH⟩, I, hI⟩ hN⟩

end RandomMatrix

end
