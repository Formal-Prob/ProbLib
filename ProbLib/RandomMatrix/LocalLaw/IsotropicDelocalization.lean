/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Finite
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.LinearAlgebra.Resolvent.Eigenvector
import ProbLib.Probability.StochasticDomination.Net
import ProbLib.QVE.MatrixStability
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.IsotropicLaw

/-!
# Delocalization of eigenvectors in every direction

Let `b` be a deterministic vector of norm at most one. Every normalised eigenvector `u` of a
Wigner-type matrix of dimension `N` satisfies `|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε)` with overwhelming
probability. This holds on the whole spectrum if the solution of the quadratic vector equation is
bounded, and in the bulk without this hypothesis. The event contains all eigenvectors at once, not
only those of a chosen basis.

The proof uses `|⟨b, u⟩| ^ 2 ≤ 2 η Im ⟨b, G (E + i η) b⟩` for an eigenvalue within `η` of `E`, a net
of energies `E`, and the bound for the forms of the Green function that comes with the isotropic
law.

## Main statements

* `RandomMatrix.overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le`: from bounds for
  `Im ⟨b, G b⟩` at single energies to all eigenvectors.
* `RandomMatrix.exists_forall_norm_sq_dotProduct_eigenvector_le_of_bounded_solution`: all
  eigenvectors, for a bounded solution.
* `RandomMatrix.exists_forall_norm_sq_dotProduct_eigenvector_le_of_isBulkPoint`: eigenvectors with
  eigenvalues in the bulk.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, eigenvector, delocalization, isotropic local law
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

universe u v

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {J : ι → Set ℝ} {b : ∀ i, n i → ℂ} {ε : ℝ}

/-- **From the Green function to the eigenvectors.** Consider Hermitian random matrices of dimension
`N`, vectors `b`, and sets `J` of energies in a fixed bounded interval. Suppose that
`Im ⟨b, G (E + i N ^ (-1 + γ)) b⟩ ≺ 1` uniformly in `E ∈ J`, for all small `γ > 0`. Then, with
overwhelming probability, every `u` with `H u = E u` for some `E ∈ J` satisfies
`|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2`. The bound is trivial for `u = 0`. -/
@[blueprint "thm:eigenvectors-from-green"
  (title := /-- From the Green function to the eigenvectors -/)
  (statement := /-- Consider a family of Hermitian random matrices $H$ of dimension $N$ with Green functions $G$, \cref{def:green-function}, vectors $b\in\mathbb C^N$ and sets $J\subset[-R,R]$. Suppose that $\operatorname{Im}\langle b,G(E+iN^{-1+\gamma})b\rangle\prec1$ uniformly in $E\in J$ for every $\gamma\in(0,1)$, \cref{def:stoch-dominated}. Let $\varepsilon>0$. Then, with overwhelming probability, \cref{def:overwhelming}, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in J$ satisfies $|\langle b,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$. -/)
  (proof := /-- Let $\gamma=\frac13\min\{\varepsilon,1\}$ and $\eta=N^{-1+\gamma}$. By \cref{lem:complex-net-size} there is a net of $J$ of mesh $\frac1N\le\eta$ with at most $N^5$ points, and by \cref{lem:stoch-dominated-forall,lem:stoch-dominated-comp} $\operatorname{Im}\langle b,G(E+i\eta)b\rangle\le N^\gamma$ for all points $E$ of the net, with overwhelming probability. For an eigenvalue $\lambda\in J$ choose $E$ with $|\lambda-E|\le\eta$. By \cref{cor:eigenvector-direction} $|\langle b,u\rangle|^2\le2\eta N^\gamma\|u\|^2$, and $2N^{-1+2\gamma}\le N^{-1+\varepsilon}$ for large $N$, \cref{lem:size-absorb-const}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le {R : ℝ}
    (hH : ∀ i ω, (H i ω).IsHermitian) (hJ : ∀ i, ∀ E ∈ J i, |E| ≤ R)
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 → StochDominated (fun q : Σ i, J i ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ (star (b q.1) ⬝ᵥ greenFunction (H q.1 ω)
        ((q.2 : ℝ) + ((Fintype.card (n q.1) : ℝ) ^ (-1 + γ) : ℝ) * Complex.I) *ᵥ b q.1).im)
      fun _ _ ↦ 1) (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u → E ∈ J i →
      ‖star (b i) ⬝ᵥ u‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} := by
  obtain ⟨γ, hγ, hγε, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ 2 * γ < ε ∧ γ < 1 :=
    ⟨min ε 1 / 3, by positivity, by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1]⟩
  obtain ⟨S, hS, hnet⟩ := Complex.exists_finset_card_le_rpow (fun i ↦ Fintype.card (n i))
    (D := fun i ↦ Complex.ofReal '' J i) (R := |R|) (a := 1) (abs_nonneg R) zero_le_one (by
      rintro i _ ⟨E, hE, rfl⟩
      rw [Complex.norm_real]
      exact (hJ i E hE).trans (le_abs_self R))
  have hmem (i : ι) (s : Complex.ofReal '' J i) : (s : ℂ).re ∈ J i := by
    obtain ⟨_, E, hE, rfl⟩ := s
    exact hE
  refine (StochDominated.forall_le (κ := fun i ↦ S i) (C := 2 * 1 + 3)
    (U := fun i s ω ↦ (star (b i) ⬝ᵥ greenFunction (H i ω) (((s : ℂ).re : ℝ) +
      ((Fintype.card (n i) : ℝ) ^ (-1 + γ) : ℝ) * Complex.I) *ᵥ b i).im) (V := fun _ _ _ ↦ 1)
    (by simpa only [Fintype.card_coe] using hS)
    ((h γ hγ hγ1).comp fun q : Σ i, S i ↦ (⟨q.1, ⟨_, hmem q.1 q.2⟩⟩ : Σ i, J i))
    hγ).mono_eventually ?_
  filter_upwards [hnet, eventually_le_size (fun i ↦ Fintype.card (n i)) 1,
    eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) 2
      (show -1 + 2 * γ < -1 + ε by linarith)] with i hi hN hc ω hω u E hu hE
  have h0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  obtain ⟨s, hs, hsE⟩ := hi ⟨E, E, hE, rfl⟩
  have h3 : (Fintype.card (n i) : ℝ) ^ (-1 : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ (-1 + γ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h1 : |E - (s : ℂ).re| ≤ (Fintype.card (n i) : ℝ) ^ (-1 + γ) := by
    have h2 := Complex.abs_re_le_norm ((E : ℂ) - s)
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    rw [Subtype.dist_eq, dist_eq_norm] at hsE
    exact h2.trans (hsE.trans h3)
  have h2 := (hH i ω).norm_sq_dotProduct_eigenvector_le_of_abs_sub_le
    (Real.rpow_pos_of_pos h0 _) hu h1 (b i)
  rw [star_dotProduct, norm_star]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (hω ⟨s, hs⟩) (by positivity)).trans (le_trans (le_of_eq ?_) hc)
  rw [mul_one, mul_assoc, ← Real.rpow_add h0]
  ring_nf

/-- The eigenvalue of an eigenvector is in the real spectrum. -/
private theorem mem_spectrum_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {u : n → ℂ} {E : ℝ} (hu : A *ᵥ u = (E : ℂ) • u) (hu0 : u ≠ 0) : E ∈ spectrum ℝ A := by
  refine fun h ↦ hu0 (mulVec_injective_of_isUnit h ?_)
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, hu, mulVec_zero]
  exact sub_self _

variable [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] {C p Φ r δ : ℝ} {L : ℕ}
  {μ : ℕ → ℝ}

/-- From bounds for all forms to a bound for the forms in one direction. -/
@[blueprint "lem:im-form-of-forms"
  (title := /-- One direction -/)
  (statement := /-- If $|\langle x,G(z)y\rangle|\prec1$ uniformly over the vectors $x,y$ of \cref{def:iso-unit-ball}, then $\operatorname{Im}\langle b,G(z)b\rangle\prec1$ for deterministic vectors $b$ of norm at most one. Here $\prec$ is the relation of \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{lem:stoch-dominated-comp}. -/)
  (latexEnv := "lemma")]
private theorem im_form_of_forms {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {b : ∀ i, n i → ℂ} {z : ι → ℂ}
    (hb : ∀ i, ∑ a, ‖b i a‖ ^ 2 ≤ 1)
    (h : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖star q.2.1.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.2.val‖) fun _ _ ↦ 1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ (star (b i) ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ b i).im) fun _ _ ↦ 1 :=
  (h.comp fun i ↦ (⟨i, ⟨b i, hb i⟩, ⟨b i, hb i⟩⟩ :
    Σ i, UnitClosedBall (n i) × UnitClosedBall (n i))).mono
      (fun _ _ ↦ (Complex.im_le_norm _)) fun _ _ ↦ le_rfl

/-- The spectral parameters of the net argument. -/
@[blueprint "lem:net-parameters-bounded"
  (title := /-- The spectral parameters of the net -/)
  (statement := /-- If $N\ge1$, $\gamma<1$ and $|E|\le K$, then $|E+iN^{-1+\gamma}|\le K+1$. -/)
  (proof := /-- $N^{-1+\gamma}\le1$. -/)
  (latexEnv := "lemma")]
private theorem norm_add_rpow_mul_I_le {n : Type*} [Fintype n] [Nonempty n] {γ E K : ℝ}
    (hγ : γ < 1) (hE : |E| ≤ K) :
    ‖(E : ℂ) + ((Fintype.card n : ℝ) ^ (-1 + γ) : ℝ) * Complex.I‖ ≤ K + 1 := by
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  refine (norm_add_le _ _).trans (add_le_add (by simpa using hE) ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)

open scoped Matrix.Norms.L2Operator in
/-- **Delocalization in every direction, for families.** Consider Wigner-type matrices of dimension
`N` with flat and uniformly primitive variance matrices, uniform relative moment bounds and bounded
solutions, and deterministic vectors `b` of norm at most one. Then, with overwhelming probability,
every eigenvector `u` satisfies `|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2`. -/
@[blueprint "thm:delocalization-directions-family"
  (title := /-- Delocalization in every direction, for families -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $b\in\mathbb C^N$ be deterministic with $\|b\|\le1$, and $\varepsilon>0$. Then, with overwhelming probability, \cref{def:overwhelming}, every eigenvector $u$ of $H$ satisfies $|\langle b,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$. -/)
  (proof := /-- By \cref{thm:norm-constant,lem:eigenvalue-le-opnorm} all eigenvalues are in $J=[-2\sqrt C-1,2\sqrt C+1]$ with overwhelming probability. Apply \cref{thm:eigenvectors-from-green}, whose hypothesis holds by \cref{thm:forms-bounded-solution,lem:im-form-of-forms,lem:net-parameters-bounded}. The two events are intersected, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_bounded_solution
    [∀ i, Nonempty (n i)] (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ)
    (hΦ : ∀ i, SolutionBoundedBy (varianceMatrix (H i) (P i)) Φ)
    (hb : ∀ i, ∑ a, ‖b i a‖ ^ 2 ≤ 1) (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u →
      ‖star (b i) ⬝ᵥ u‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} := by
  have h1 := overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le (P := P) (H := H) (b := b)
    (J := fun _ ↦ {E | |E| ≤ 2 * √C + 1}) (R := 2 * √C + 1)
    (fun i ω ↦ (hH i).isWignerType.isHermitian ω) (fun i E hE ↦ hE) (fun γ hγ hγ1 ↦ ?_) hε
  · refine (h1.inter (overwhelminglyLikely_norm_le_two_mul_sqrt_add
      (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments) one_pos)).mono
        fun i ω hω u E hu ↦ ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact hω.1 u E hu ((abs_le_l2_opNorm_of_mem_spectrum (mem_spectrum_of_mulVec_eq hu hu0)).trans
        hω.2)
  · exact im_form_of_forms (ι := Σ i, {E : ℝ | |E| ≤ 2 * √C + 1}) (P := fun q ↦ P q.1)
      (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (fun q ↦ hb q.1)
      (stochDominated_form_of_bounded_solution (ι := Σ i, {E : ℝ | |E| ≤ 2 * √C + 1})
        (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
        (z := fun q ↦ (q.2 : ℝ) + ((Fintype.card (n q.1) : ℝ) ^ (-1 + γ) : ℝ) * Complex.I)
        (fun q ↦ hH q.1) hγ (fun q ↦ by simp) (fun q ↦ hΦ q.1)
        fun q ↦ norm_add_rpow_mul_I_le hγ1 q.2.property)

/-- **Delocalization in every direction in the bulk, for families.** Consider Wigner-type matrices
of dimension `N` with flat and uniformly primitive variance matrices and uniform relative moment
bounds, sets `J` of points of the bulk, and deterministic vectors `b` of norm at most one. Then,
with overwhelming probability, every eigenvector `u` with an eigenvalue in `J` satisfies
`|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2`. -/
@[blueprint "thm:delocalization-directions-bulk-family"
  (title := /-- Delocalization in every direction in the bulk, for families -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$. Let $r,\delta,\varepsilon>0$, let $J\subset\mathbb R$ be sets of points in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}, and let $b\in\mathbb C^N$ be deterministic with $\|b\|\le1$. Then, with overwhelming probability, \cref{def:overwhelming}, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in J$ satisfies $|\langle b,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$. -/)
  (proof := /-- By \cref{lem:bulk-energy-bound,lem:flat-row-sum} $J\subset[-2\sqrt C,2\sqrt C]$. Apply \cref{thm:eigenvectors-from-green}, whose hypothesis holds by \cref{thm:forms-bulk,lem:im-form-of-forms,lem:net-parameters-bounded}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_isBulkPoint
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hr : 0 < r) (hδ : 0 < δ)
    (hbulk : ∀ i, ∀ τ ∈ J i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L τ)
    (hb : ∀ i, ∑ a, ‖b i a‖ ^ 2 ≤ 1) (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ (u : n i → ℂ) (E : ℝ),
      H i ω *ᵥ u = (E : ℂ) • u → E ∈ J i →
      ‖star (b i) ⬝ᵥ u‖ ^ 2 ≤ (Fintype.card (n i) : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2} := by
  have hJ (i : ι) (E : ℝ) (hE : E ∈ J i) : |E| ≤ 2 * √C :=
    (hbulk i E hE).abs_le hr (varianceMatrix_nonneg _ _) (hH i).isFlat.sum_le
  refine overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le (R := 2 * √C)
    (fun i ω ↦ (hH i).isWignerType.isHermitian ω) hJ (fun γ hγ hγ1 ↦ ?_) hε
  refine im_form_of_forms (ι := Σ i, J i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1)
    (H := fun q ↦ H q.1) (fun q ↦ hb q.1)
    (stochDominated_form_of_bulk (ι := Σ i, J i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1)
      (H := fun q ↦ H q.1)
      (z := fun q ↦ (q.2 : ℝ) + ((Fintype.card (n q.1) : ℝ) ^ (-1 + γ) : ℝ) * Complex.I)
      (fun q ↦ hH q.1) hγ (fun q ↦ by simp) hr hδ
      (fun q ↦ by simpa using hbulk q.1 q.2 q.2.property) (R := 2 * √C + 1) fun q ↦ ?_)
  have := (hbulk q.1 q.2 q.2.property).nonempty hr
  exact norm_add_rpow_mul_I_le hγ1 (hJ q.1 q.2 q.2.property)

end Family

/-- **Delocalization in every direction.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀`
with a flat and uniformly primitive variance matrix and relative moment bounds, such that the
solution is bounded by `Φ` on the upper half-plane, and let `b` be a deterministic vector of norm at
most one. Then with probability at least `1 - N ^ (-D)` every eigenvector `u` of `H` satisfies
`|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2`. The threshold `N₀` depends only on the constants. -/
@[blueprint "thm:delocalization-directions"
  (title := /-- Delocalization in every direction -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$, $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $b\in\mathbb C^N$ be deterministic with $\|b\|\le1$. Then, with probability at least $1-N^{-D}$, every eigenvector $u$ of $H$ satisfies $|\langle b,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$. -/)
  (proof := /-- Apply \cref{thm:delocalization-directions-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sq_dotProduct_eigenvector_le_of_bounded_solution (C p Φ : ℝ) (L : ℕ)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {b : n → ℂ}, ∑ k, ‖b k‖ ^ 2 ≤ 1 →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u →
        ‖star b ⬝ᵥ u‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {b : d.n → ℂ // Nonempty d.n ∧
    SolutionBoundedBy (varianceMatrix d.H d.P) Φ ∧
      ∑ k, ‖b k‖ ^ 2 ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hne, hbound, hvector⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_bounded_solution
    (ι := I) (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (b := fun i ↦ i.2.val) (fun i ↦ i.1.prop)
    hbound hvector hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hΦ hN {b} hb ↦ h ⟨⟨n, Ω, P, H, hH⟩, b,
    Fintype.card_pos_iff.1 (le_sup_right.trans hN), hΦ, hb⟩ (le_sup_left.trans hN)⟩

/-- **Delocalization in every direction in the bulk.** Let `H` be a Wigner-type matrix of dimension
`N ≥ N₀` with a flat and uniformly primitive variance matrix and relative moment bounds, let `J` be
a set of points of the bulk, and let `b` be a deterministic vector of norm at most one. Then with
probability at least `1 - N ^ (-D)` every eigenvector `u` with an eigenvalue in `J` satisfies
`|⟨b, u⟩| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2`. No bound for the solution is assumed. -/
@[blueprint "thm:delocalization-directions-bulk"
  (title := /-- Delocalization in every direction in the bulk -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, let $J\subset\mathbb R$ be a set of points in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}, and let $b\in\mathbb C^N$ be deterministic with $\|b\|\le1$. Then, with probability at least $1-N^{-D}$, every $u\in\mathbb C^N$ with $Hu=\lambda u$ for some $\lambda\in J$ satisfies $|\langle b,u\rangle|^2\le N^{-1+\varepsilon}\|u\|^2$. -/)
  (proof := /-- Apply \cref{thm:delocalization-directions-bulk-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sq_dotProduct_eigenvector_le_of_isBulkPoint (C p : ℝ) (L : ℕ)
    {r δ ε D : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {J : Set ℝ}, (∀ τ ∈ J, QVE.IsBulkPoint (varianceMatrix H P) r δ L τ) →
      ∀ {b : n → ℂ}, ∑ k, ‖b k‖ ^ 2 ≤ 1 →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u → E ∈ J →
        ‖star b ⬝ᵥ u‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : Set ℝ × (d.n → ℂ) //
      (∀ τ ∈ x.1, QVE.IsBulkPoint (varianceMatrix d.H d.P) r δ L τ) ∧ ∑ k, ‖x.2 k‖ ^ 2 ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hbulk, hvector⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_norm_sq_dotProduct_eigenvector_le_of_isBulkPoint
    (ι := I)
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (J := fun i ↦ i.2.val.1) (b := fun i ↦ i.2.val.2)
    (fun i ↦ i.1.prop) hr hδ hbulk hvector hε D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {J} hJ {b} hb ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (J, b), hJ, hb⟩ hN⟩

end RandomMatrix
