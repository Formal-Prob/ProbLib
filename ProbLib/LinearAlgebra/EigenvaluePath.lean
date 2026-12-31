/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ProbLib.LinearAlgebra.Weyl

import Architect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import ProbLib.LinearAlgebra.HellmannFeynman

/-!
# Eigenvalue differences of a random matrix along a deterministic path

Let `X` be a random Hermitian matrix and let `D ν`, `0 ≤ ν ≤ 1`, be a `C¹` path of deterministic
Hermitian matrices. By the Hellmann–Feynman formula the difference of two ordered eigenvalues of
`D ν + X` changes with the velocity `⟨v, D' ν v⟩ - ⟨v', D' ν v'⟩`, where `v` and `v'` are unit
eigenvectors. So a bound for the expectation of this velocity for each fixed `ν` bounds the expected
change along the path. The bound must hold for all unit eigenvectors, and then neither simple
eigenvalues nor a measurable choice of eigenvectors is needed.

## Main statements

* `Matrix.integral_abs_sub_sortedEigenvalues_path_le`: the bound.

## Tags

random matrix, eigenvalue, Hellmann–Feynman, coupling
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Matrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {D D' : ℝ → Matrix n n ℂ} {A : Matrix n n ℂ} {k k' : Fin (Fintype.card n)}

/-- The quadratic form of a real diagonal matrix. -/
-- leanbrowse: supporting = real diagonal paths
@[blueprint "lem:real-diagonal-form"
  (title := /-- Quadratic form of a real diagonal matrix -/)
  (statement := /-- $\operatorname{Re}v^*\operatorname{diag}(w)v=\sum_aw_a|v_a|^2$ for $w\in\mathbb R^n$ and $v\in\mathbb C^n$. -/)
  (proof := /-- Expand. -/)
  (latexEnv := "lemma")]
theorem re_star_dotProduct_diagonal_mulVec (w : n → ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ diagonal (fun a ↦ (w a : ℂ)) *ᵥ v).re = ∑ a, w a * ‖v a‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [Fintype n] in
/-- A path of real diagonal matrices has the derivative of the entries. -/
-- leanbrowse: supporting = real diagonal paths
@[blueprint "lem:diagonal-path-derivative"
  (title := /-- Derivative of a path of diagonal matrices -/)
  (statement := /-- If $Z_s\in\mathbb R^n$ has the derivative $W_\nu$ at $\nu$, then $\operatorname{diag}(Z_s)$ has the derivative $\operatorname{diag}(W_\nu)$. -/)
  (proof := /-- Entry by entry. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_diagonal_ofReal [Finite n] {Z : ℝ → n → ℝ} {W : n → ℝ} {ν : ℝ}
    (h : HasDerivAt Z W ν) : HasDerivAt (fun s ↦ diagonal fun a ↦ (Z s a : ℂ))
      (diagonal fun a ↦ (W a : ℂ)) ν := by
  have := Fintype.ofFinite n
  refine (hasDerivAt_pi (E' := fun _ ↦ n → ℂ)).2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simpa only [diagonal_apply_eq] using (hasDerivAt_pi.1 h i).ofReal_comp
  · simpa only [diagonal_apply_ne _ hij] using hasDerivAt_const ν (0 : ℂ)

omit [Fintype n] [DecidableEq n] in
/-- A path of matrices is differentiable entry by entry. -/
@[blueprint "lem:matrix-path-entry-derivative"
  (title := /-- Derivative of an entry of a path -/)
  (statement := /-- If a path of matrices $D_s$ has the derivative $D_\nu^\prime$ at $\nu$, then the entries have the derivatives $(D_\nu^\prime)_{ij}$. -/)
  (proof := /-- The space of matrices is a product. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_apply [Finite n] {ν : ℝ} (hd : HasDerivAt D (D' ν) ν) (i j : n) :
    HasDerivAt (fun s ↦ D s i j) (D' ν i j) ν := by
  let _ := Fintype.ofFinite n
  exact hasDerivAt_pi.1 ((hasDerivAt_pi (E' := fun _ ↦ n → ℂ)).1 hd i) j

omit [Fintype n] [DecidableEq n] in
/-- Adding a constant matrix does not change the derivative. -/
@[blueprint "lem:matrix-path-add-const"
  (title := /-- Derivative of a shifted path -/)
  (statement := /-- If a path of matrices $D_s$ has the derivative $D_\nu^\prime$ at $\nu$, so has $D_s+A$. -/)
  (proof := /-- Entry by entry, \cref{lem:matrix-path-entry-derivative}. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_add_const [Finite n] {ν : ℝ} (hd : HasDerivAt D (D' ν) ν)
    (A : Matrix n n ℂ) :
    HasDerivAt (fun s ↦ D s + A) (D' ν) ν := by
  let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (E' := fun _ ↦ n → ℂ)).2 fun i ↦ hasDerivAt_pi.2 fun j ↦
    (hasDerivAt_apply hd i j).add_const (A i j)

/-- The derivative of an ordered eigenvalue is the quadratic form of a unit eigenvector. -/
@[blueprint "lem:eigenvalue-derivative-path"
  (title := /-- Derivative of an ordered eigenvalue -/)
  (statement := /-- Let $D_\nu$, $0\le\nu\le1$, be a path of Hermitian matrices with derivative $D_\nu^\prime$ and let $A$ be Hermitian. If $0<\nu<1$ and $s\mapsto\lambda_k(D_s+A)$, \cref{def:sorted-eigenvalues}, is differentiable at $\nu$, then its derivative is $\operatorname{Re}v^*D_\nu^\prime v$ for a unit vector $v$ with $(D_\nu+A)v=\lambda_k(D_\nu+A)v$. -/)
  (proof := /-- \cref{thm:hellmann-feynman,lem:matrix-path-add-const}. -/)
  (latexEnv := "lemma")]
private theorem exists_eigenvector_deriv_eq {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (hA : A.IsHermitian)
    (hD : ∀ ν ∈ Icc (0 : ℝ) 1, (D ν).IsHermitian) (hd : HasDerivAt D (D' ν) ν)
    (h : DifferentiableAt ℝ (fun s ↦ (D s + A).sortedEigenvalues k) ν) :
    ∃ v : n → ℂ, (D ν + A) *ᵥ v = ((D ν + A).sortedEigenvalues k : ℂ) • v ∧
      ∑ a, ‖v a‖ ^ 2 = 1 ∧
      deriv (fun s ↦ (D s + A).sortedEigenvalues k) ν = (star v ⬝ᵥ D' ν *ᵥ v).re := by
  obtain ⟨v, hv, hv', hv''⟩ := exists_eigenvector_of_hasDerivAt
    (Filter.eventually_of_mem (Ioo_mem_nhds hν.1 hν.2) fun s hs ↦
      (hD s (Ioo_subset_Icc_self hs)).add hA) (hasDerivAt_add_const hd A) h.hasDerivAt
  refine ⟨v, congrArg WithLp.ofLp hv', ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  · have e : ⟪v, toEuclideanLin (D' ν) v⟫_ℂ = star v.ofLp ⬝ᵥ D' ν *ᵥ v.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [← e, hv'']
    simp

/-- The change of the difference of two ordered eigenvalues is bounded by the integral of the
derivative. -/
@[blueprint "lem:eigenvalue-difference-integral"
  (title := /-- Change of an eigenvalue difference -/)
  (statement := /-- Let $D_\nu$, $0\le\nu\le1$, be a path of Hermitian matrices with derivative $D_\nu^\prime$ and let $A$ be Hermitian. Let $D^\prime$ be continuous on $[0,1]$. Then $s\mapsto\lambda_k(D_s+A)$ and $s\mapsto\lambda_{k^\prime}(D_s+A)$ are differentiable almost everywhere on $(0,1)$, and the change of $\lambda_k-\lambda_{k^\prime}$ from $s=0$ to $s=1$ is at most the integral of the modulus of its derivative. -/)
  (proof := /-- \cref{cor:hellmann-feynman-integrated-smooth,lem:matrix-path-add-const,lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
private theorem enorm_sub_le_lintegral (hA : A.IsHermitian)
    (hD : ∀ ν ∈ Icc (0 : ℝ) 1, (D ν).IsHermitian) (hd : ∀ ν ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' ν) ν)
    (hc : ContinuousOn D' (Icc 0 1)) (k k' : Fin (Fintype.card n)) :
    (∀ᵐ ν ∂volume.restrict (Ioo (0 : ℝ) 1),
      DifferentiableAt ℝ (fun s ↦ (D s + A).sortedEigenvalues k) ν ∧
        DifferentiableAt ℝ (fun s ↦ (D s + A).sortedEigenvalues k') ν) ∧
    ‖((D 1 + A).sortedEigenvalues k - (D 1 + A).sortedEigenvalues k') -
      ((D 0 + A).sortedEigenvalues k - (D 0 + A).sortedEigenvalues k')‖ₑ ≤
        ∫⁻ ν in Ioo (0 : ℝ) 1, ‖deriv (fun s ↦ (D s + A).sortedEigenvalues k) ν -
          deriv (fun s ↦ (D s + A).sortedEigenvalues k') ν‖ₑ := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hH (ν : ℝ) (hν : ν ∈ uIcc (0 : ℝ) 1) : (D ν + A).IsHermitian := (hD ν (h01 ▸ hν)).add hA
  have key (j : Fin (Fintype.card n)) :
      (∀ᵐ ν ∂volume.restrict (Ioo (0 : ℝ) 1),
        DifferentiableAt ℝ (fun s ↦ (D s + A).sortedEigenvalues j) ν) ∧
      IntervalIntegrable (deriv fun s ↦ (D s + A).sortedEigenvalues j) volume 0 1 ∧
      ∫ ν in (0 : ℝ)..1, deriv (fun s ↦ (D s + A).sortedEigenvalues j) ν =
        (D 1 + A).sortedEigenvalues j - (D 0 + A).sortedEigenvalues j := by
    obtain ⟨v, -, h₁, h₂, h₃⟩ := IsHermitian.exists_eigenvector_integral_eq_sub_of_hasDerivAt
      (A := fun ν ↦ D ν + A) (a := 0) (b := 1) hH
      (fun ν hν ↦ hasDerivAt_add_const (hd ν (h01 ▸ hν)) A)
      (h01 ▸ hc) j
    have h₄ : ∀ᵐ ν, ν ∈ uIoc (0 : ℝ) 1 → RCLike.re ⟪v ν, toEuclideanLin (D' ν) (v ν)⟫_ℂ =
        deriv (fun s ↦ (D s + A).sortedEigenvalues j) ν := by
      filter_upwards [h₁] with ν h hν using (h hν).deriv.symm
    refine ⟨(ae_restrict_iff' measurableSet_Ioo).2 ?_, h₂.congr_ae ?_, ?_⟩
    · filter_upwards [h₁] with ν h hν
      exact (h (by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self hν)).differentiableAt
    · exact (ae_restrict_iff' measurableSet_uIoc).2 h₄
    · rw [← intervalIntegral.integral_congr_ae h₄, h₃,
        (hH 1 Set.right_mem_uIcc).sortedEigenvalues_eq,
        (hH 0 Set.left_mem_uIcc).sortedEigenvalues_eq]
  obtain ⟨a₁, i₁, e₁⟩ := key k
  obtain ⟨a₂, i₂, e₂⟩ := key k'
  refine ⟨a₁.and a₂, ?_⟩
  rw [sub_sub_sub_comm, ← e₁, ← e₂, ← intervalIntegral.integral_sub i₁ i₂,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The expected modulus of the derivative of an eigenvalue difference at a fixed time. -/
@[blueprint "lem:eigenvalue-velocity-expectation"
  (title := /-- Expected velocity at a fixed time -/)
  (statement := /-- In the situation of \cref{lem:eigenvalue-derivative-path} let $A=X$ be random, let the two eigenvalues be almost surely differentiable at $\nu$, and let $\Psi$ be integrable with $E\Psi\le B$ and almost surely $|\operatorname{Re}v^*D_\nu^\prime v-\operatorname{Re}v^{\prime*}D_\nu^\prime v^\prime|\le\Psi$ for all unit eigenvectors $v,v^\prime$ for the labels $k,k^\prime$. Then the expected modulus of the derivative of $\lambda_k-\lambda_{k^\prime}$ at $\nu$ is at most $B$. -/)
  (proof := /-- Insert the eigenvectors of \cref{lem:eigenvalue-derivative-path}. -/)
  (latexEnv := "lemma")]
private theorem lintegral_deriv_le {X : Ω → Matrix n n ℂ} {B ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ ω, (X ω).IsHermitian) (hD : ∀ ν ∈ Icc (0 : ℝ) 1, (D ν).IsHermitian)
    (hd : HasDerivAt D (D' ν) ν) {Ψ : Ω → ℝ} (hΨ : Integrable Ψ P) (hΨB : ∫ ω, Ψ ω ∂P ≤ B)
    (h : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun s ↦ (D s + X ω).sortedEigenvalues k) ν ∧
      DifferentiableAt ℝ (fun s ↦ (D s + X ω).sortedEigenvalues k') ν)
    (h' : ∀ᵐ ω ∂P, ∀ v v' : n → ℂ,
      (D ν + X ω) *ᵥ v = ((D ν + X ω).sortedEigenvalues k : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
      (D ν + X ω) *ᵥ v' = ((D ν + X ω).sortedEigenvalues k' : ℂ) • v' → ∑ a, ‖v' a‖ ^ 2 = 1 →
      |(star v ⬝ᵥ D' ν *ᵥ v).re - (star v' ⬝ᵥ D' ν *ᵥ v').re| ≤ Ψ ω) :
    ∫⁻ ω, ‖deriv (fun s ↦ (D s + X ω).sortedEigenvalues k) ν -
      deriv (fun s ↦ (D s + X ω).sortedEigenvalues k') ν‖ₑ ∂P ≤ ENNReal.ofReal B := by
  have h₄ : ∀ᵐ ω ∂P, |deriv (fun s ↦ (D s + X ω).sortedEigenvalues k) ν -
      deriv (fun s ↦ (D s + X ω).sortedEigenvalues k') ν| ≤ Ψ ω := by
    filter_upwards [h, h'] with ω hω hω'
    obtain ⟨v, hv, hv1, e⟩ := exists_eigenvector_deriv_eq hν (hX ω) hD hd hω.1
    obtain ⟨v', hv', hv1', e'⟩ := exists_eigenvector_deriv_eq hν (hX ω) hD hd hω.2
    rw [e, e']
    exact hω' v v' hv hv1 hv' hv1'
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Ψ ω) ∂P := by
        refine lintegral_mono_ae (h₄.mono fun ω hω ↦ ?_)
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal hω
    _ = ENNReal.ofReal (∫ ω, Ψ ω ∂P) := (ofReal_integral_eq_lintegral_ofReal hΨ
        (h₄.mono fun ω hω ↦ (abs_nonneg _).trans hω)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hΨB

/-- **Expected change of an eigenvalue difference along a path.** Let `X` be a random Hermitian
matrix and `D ν` a `C¹` path of Hermitian matrices on `[0, 1]`. If for each `ν` the difference of
the forms of `D' ν` at unit eigenvectors for the labels `k` and `k'` is bounded by a random variable
of expectation at most `B`, then the expected change of `λ_k - λ_k'` along the path is at most `B`.
The bound is needed for all unit eigenvectors, so eigenvalues need not be simple. -/
@[blueprint "thm:eigenvalue-difference-path"
  (title := /-- Expected change of an eigenvalue difference along a path -/)
  (statement := /-- Let $X$ be a random Hermitian matrix and let $D_\nu$, $0\le\nu\le1$, be a path of deterministic Hermitian matrices with a derivative $D_\nu^\prime$ that is continuous in $\nu$. Let $B\ge0$, and for every $0<\nu<1$ let there be an integrable $\Psi_\nu$ with $E\Psi_\nu\le B$ such that almost surely $|\operatorname{Re}v^*D_\nu^\prime v-\operatorname{Re}v^{\prime*}D_\nu^\prime v^\prime|\le\Psi_\nu$ for all unit eigenvectors $v$ and $v^\prime$ of $D_\nu+X$ for the eigenvalues $\lambda_k$ and $\lambda_{k^\prime}$, \cref{def:sorted-eigenvalues}. Then $\Delta=(\lambda_k-\lambda_{k^\prime})(D_1+X)-(\lambda_k-\lambda_{k^\prime})(D_0+X)$ is integrable and $E|\Delta|\le B$. -/)
  (proof := /-- By \cref{lem:eigenvalue-difference-integral} $|\Delta|$ is at most the integral of the modulus of the derivative. The derivative is jointly measurable in the matrix and in $\nu$, because ordered eigenvalues are continuous, \cref{cor:sorted-eigenvalues-continuous,cor:sorted-eigenvalues-measurable,lem:matrix-path-entry-derivative}. Exchange the two integrals and use \cref{lem:eigenvalue-velocity-expectation} for each $\nu$. -/)
  (latexEnv := "theorem")]
theorem integral_abs_sub_sortedEigenvalues_path_le [SFinite P] {X : Ω → Matrix n n ℂ} {B : ℝ}
    (hXm : Measurable X) (hX : ∀ ω, (X ω).IsHermitian)
    (hD : ∀ ν ∈ Icc (0 : ℝ) 1, (D ν).IsHermitian) (hd : ∀ ν ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' ν) ν)
    (hc : ContinuousOn D' (Icc 0 1)) (hB : 0 ≤ B)
    (h : ∀ ν ∈ Ioo (0 : ℝ) 1, ∃ Ψ : Ω → ℝ, Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ B ∧
      ∀ᵐ ω ∂P, ∀ v v' : n → ℂ,
        (D ν + X ω) *ᵥ v = ((D ν + X ω).sortedEigenvalues k : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
        (D ν + X ω) *ᵥ v' = ((D ν + X ω).sortedEigenvalues k' : ℂ) • v' → ∑ a, ‖v' a‖ ^ 2 = 1 →
        |(star v ⬝ᵥ D' ν *ᵥ v).re - (star v' ⬝ᵥ D' ν *ᵥ v').re| ≤ Ψ ω) :
    let gap := fun ν ω ↦ (D ν + X ω).sortedEigenvalues k - (D ν + X ω).sortedEigenvalues k'
    Integrable (fun ω ↦ gap 1 ω - gap 0 ω) P ∧ ∫ ω, |gap 1 ω - gap 0 ω| ∂P ≤ B := by
  intro gap
  -- The path, extended by constants.
  let Dc : ℝ → Matrix n n ℂ := fun ν ↦ D (projIcc 0 1 zero_le_one ν)
  have hDc : Continuous Dc := continuous_matrix fun i j ↦
    (continuousOn_iff_continuous_domRestrict.1 fun ν hν ↦
      (hasDerivAt_apply (hd ν hν) i j).continuousAt.continuousWithinAt).comp continuous_projIcc
  have hDD {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (j : Fin (Fintype.card n)) (A : Matrix n n ℂ) :
      (fun s ↦ (Dc s + A).sortedEigenvalues j) =ᶠ[nhds ν]
        fun s ↦ (D s + A).sortedEigenvalues j := by
    filter_upwards [Ioo_mem_nhds hν.1 hν.2] with s hs
    simp only [Dc, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
  have hcont (j : Fin (Fintype.card n)) : Continuous
      (Function.uncurry fun (A : Matrix n n ℂ) (s : ℝ) ↦ (Dc s + A).sortedEigenvalues j) :=
    (continuous_apply j).comp (continuous_sortedEigenvalues.comp
      ((hDc.comp continuous_snd).add continuous_fst))
  have hm : Measurable fun p : Ω × ℝ ↦ (X p.1, p.2) := by fun_prop
  let f : Ω → ℝ → ℝ≥0∞ := fun ω ν ↦ ‖deriv (fun s ↦ (Dc s + X ω).sortedEigenvalues k) ν -
    deriv (fun s ↦ (Dc s + X ω).sortedEigenvalues k') ν‖ₑ
  have hf : Measurable (Function.uncurry f) :=
    (((measurable_deriv_with_param (hcont k)).comp hm).sub
      ((measurable_deriv_with_param (hcont k')).comp hm)).eNorm
  have hms : MeasurableSet {p : Ω × ℝ |
      DifferentiableAt ℝ (fun s ↦ (Dc s + X p.1).sortedEigenvalues k) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ (Dc s + X p.1).sortedEigenvalues k') p.2} :=
    (hm (measurableSet_of_differentiableAt_with_param ℝ (hcont k))).inter
      (hm (measurableSet_of_differentiableAt_with_param ℝ (hcont k')))
  have h₁ (ω : Ω) := enorm_sub_le_lintegral (hX ω) hD hd hc k k'
  have h₂ : ∀ᵐ ν ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun s ↦ (Dc s + X ω).sortedEigenvalues k) ν ∧
        DifferentiableAt ℝ (fun s ↦ (Dc s + X ω).sortedEigenvalues k') ν := by
    refine (Measure.ae_ae_comm hms).1 (.of_forall fun ω ↦ ?_)
    filter_upwards [(h₁ ω).1, ae_restrict_mem measurableSet_Ioo] with ν hν hν'
    exact ⟨(hDD hν' k _).differentiableAt_iff.2 hν.1, (hDD hν' k' _).differentiableAt_iff.2 hν.2⟩
  have h₃ : ∀ᵐ ν ∂volume.restrict (Ioo (0 : ℝ) 1), ∫⁻ ω, f ω ν ∂P ≤ ENNReal.ofReal B := by
    filter_upwards [h₂, ae_restrict_mem measurableSet_Ioo] with ν hν hν'
    simp only [f, (hDD hν' k _).deriv_eq, (hDD hν' k' _).deriv_eq]
    obtain ⟨Ψ, hΨ, hΨB, hΨω⟩ := h ν hν'
    exact lintegral_deriv_le hν' hX hD (hd ν (Ioo_subset_Icc_self hν')) hΨ hΨB
      (hν.mono fun ω hω ↦ ⟨(hDD hν' k _).differentiableAt_iff.1 hω.1,
        (hDD hν' k' _).differentiableAt_iff.1 hω.2⟩) hΨω
  have h₅ : ∫⁻ ω, ‖gap 1 ω - gap 0 ω‖ₑ ∂P ≤ ENNReal.ofReal B := by
    calc _ ≤ ∫⁻ ω, (∫⁻ ν in Ioo (0 : ℝ) 1, f ω ν) ∂P := by
          refine lintegral_mono fun ω ↦ (h₁ ω).2.trans_eq
            (setLIntegral_congr_fun measurableSet_Ioo fun ν hν ↦ ?_)
          simp only [f, (hDD hν k _).deriv_eq, (hDD hν k' _).deriv_eq]
      _ = ∫⁻ ν in Ioo (0 : ℝ) 1, ∫⁻ ω, f ω ν ∂P := lintegral_lintegral_swap hf.aemeasurable
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal B := lintegral_mono_ae h₃
      _ = ENNReal.ofReal B := by simp
  have hg (ν : ℝ) : Measurable (gap ν) := by
    have := measurable_sortedEigenvalues.comp (hXm.const_add (D ν))
    exact ((measurable_pi_apply k).comp this).sub ((measurable_pi_apply k').comp this)
  have hi : Integrable (fun ω ↦ gap 1 ω - gap 0 ω) P :=
    ⟨((hg 1).sub (hg 0)).aestronglyMeasurable, h₅.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  simp only [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hi.1]
  exact ENNReal.toReal_le_of_le_ofReal hB h₅

end Matrix

end
