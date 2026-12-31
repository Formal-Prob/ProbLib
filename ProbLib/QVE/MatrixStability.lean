/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.FlatMatrix
public import ProbLib.Probability.Kernel.UniformlyPrimitive
public import ProbLib.QVE.Cubic.UpperHalfPlane
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Finite
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.QVE.VerticalGrid

import Architect
import ProbLib.Probability.Kernel.MatrixReversible

/-!
# Stability of the quadratic vector equation for matrices, without bulk assumption

A bound for the solution above a set of energies gives uniform cubic stability there.
We apply the kernel estimates to the profile `N * s` and express the integrals as sums.
The diagonal of a Green function solves the perturbed equation. Its component in the
bad direction stays controlled down a vertical grid since the real part is fixed.

## Main definitions

* `RandomMatrix.IsVarianceProfile` records flatness, symmetry and primitivity.
* `RandomMatrix.IsVarianceProfileWithBoundedSolution`: the assumptions on the variance matrix.
* `RandomMatrix.averageIm`, `RandomMatrix.quadraticScale`, `RandomMatrix.linearScale`,
  `RandomMatrix.criticalScale`: the scales `v`, `v + |σ|`, `A` and `ω` for a variance matrix.
* `RandomMatrix.badSize`: the size of the bad component of `diag G - m`.
* `RandomMatrix.IsCubicStable`: stability with one constant.

## Main statements

* `RandomMatrix.exists_forall_isCubicStable_of_solutionBoundedOn` gives uniform stability
  on the chosen lines.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Sections 3 and 4

## Tags

random matrix, local law, quadratic vector equation, stability, cubic equation
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open QVE (gridPoint gridPoint_re gridPoint_im_mem gridPoint_im_anti norm_gridPoint_le
  norm_greenFunction_sub_solution_sub_le diagonalError isPerturbedSolution_greenFunction)
open scoped NNReal

namespace RandomMatrix

universe u

/-- A symmetric nonnegative variance matrix with entries at most `C / N` and entries of
its `L`-th power at least `p / N`. In positive dimension this forces `C > 0`.
In dimension zero only `p > 0` and `L ≠ 0` remain, so `C` may be negative. -/
@[blueprint "def:variance-profile"
  (title := /-- Primitive variance matrices -/)
  (statement := /-- A symmetric $N\times N$ matrix $s$ is a primitive variance matrix with constants $C,p,L$ if $0\le s_{ij}\le C/N$ and $s$ is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}. -/)]
structure IsVarianceProfile {n : Type*} [Fintype n] [DecidableEq n] (s : Matrix n n ℝ) (C p : ℝ)
    (L : ℕ) : Prop where
  /-- Variances are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ s i j
  /-- The entries are at most `C / N`. -/
  isFlat : IsFlat s C
  /-- The `L`-th power has a positive entry floor. -/
  isUniformlyPrimitive : s.IsUniformlyPrimitive p L
  /-- Exchanging indices preserves the variance. -/
  symm : ∀ i j, s i j = s j i

/-- A primitive variance profile whose solution is bounded by `Φ` on the upper half-plane.
In positive dimension both `C` and `Φ` must be positive. In dimension zero only `p > 0`
and `L ≠ 0` remain, so both bounds may be negative. -/
@[blueprint "def:matrix-bounded-solution"
  (title := /-- Variance matrices with bounded solution -/)
  (statement := /-- A primitive variance matrix $s$ with constants $C,p,L$, \cref{def:variance-profile}, has a bounded solution with constant $\Phi$ if the solution of \cref{def:qve-the-solution} for the kernel of $s$ satisfies $|m_i(z)|\le\Phi$ for all $i$ and all $z$ with $\operatorname{Im}z>0$. -/)]
structure IsVarianceProfileWithBoundedSolution {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] (s : Matrix n n ℝ) (C p : ℝ) (L : ℕ) (Φ : ℝ) :
    Prop extends IsVarianceProfile s C p L where
  /-- The bound holds above every energy. -/
  norm_solution_le : ∀ z : ℂ, 0 < z.im → ∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ

section Def

variable {n : Type*} [Fintype n] [MeasurableSpace n]

/-- The average `v` of the imaginary part of the solution for a variance matrix. In the upper
half-plane it is `N⁻¹ * ∑ i, Im (m i)`, `RandomMatrix.averageIm_eq`. -/
@[blueprint "def:matrix-average-im"
  (title := /-- The average of the imaginary part for a variance matrix -/)
  (statement := /-- For an $N\times N$ matrix $s$ let $v(z)$ be the number of \cref{def:qve-average-im} for the profile $Ns$, the uniform measure on the index set (zero if $N=0$) and $a=0$. -/)]
def averageIm (s : Matrix n n ℝ) (z : ℂ) : ℝ :=
  QVE.averageIm (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z

/-- The scale `v + |σ|` of the quadratic coefficient for a variance matrix. -/
@[blueprint "def:matrix-quadratic-scale"
  (title := /-- The quadratic scale for a variance matrix -/)
  (statement := /-- For an $N\times N$ matrix $s$ let $B(z)=v(z)+|\sigma(z)|$, \cref{def:matrix-average-im,def:shape-sigma}, for the profile $Ns$, the uniform measure on the index set (zero if $N=0$) and $a=0$. -/)]
def quadraticScale (s : Matrix n n ℝ) (z : ℂ) : ℝ :=
  averageIm s z + |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z|

/-- The scale `A = Im z / v + v (v + |σ|)` of the linear coefficient for a variance matrix. -/
@[blueprint "def:matrix-linear-scale"
  (title := /-- The linear scale for a variance matrix -/)
  (statement := /-- For an $N\times N$ matrix $s$ let $A(z)$ be the number of \cref{def:qve-linear-scale} for the profile $Ns$, the uniform measure on the index set (zero if $N=0$) and $a=0$. -/)]
def linearScale (s : Matrix n n ℝ) (z : ℂ) : ℝ :=
  QVE.linearScale (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z

/-- The critical scale `ω = √(Im z / v) + v + |σ|` for a variance matrix. Above a gap of length `Δ`
in the density of states it is at least a constant times the cubic root of `Δ`. -/
@[blueprint "def:matrix-critical-scale"
  (title := /-- The critical scale for a variance matrix -/)
  (statement := /-- For an $N\times N$ matrix $s$ let $\omega(z)$ be the number of \cref{def:qve-critical-scale} for the profile $Ns$, the uniform measure on the index set (zero if $N=0$) and $a=0$. -/)]
def criticalScale (s : Matrix n n ℝ) (z : ℂ) : ℝ :=
  QVE.criticalScale (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z

/-- The size of the bad component of `diag G - m`, for the Green function `G` of `A`. -/
@[blueprint "def:matrix-bad-size"
  (title := /-- The bad component of the diagonal of a Green function -/)
  (statement := /-- Let $A$ be a complex $N\times N$ matrix with Green function $G$, and let $s$ be a real $N\times N$ matrix. Let $\theta(z)=|\Theta(\operatorname{diag}G(z)-\hat m(z))|$, where $\hat m$ is the extended solution for the kernel of $s$, \cref{def:qve-extended-solution}, and $\Theta$ is the bad component, \cref{def:qve-bad-component}, for the profile $Ns$, the uniform measure on the index set (zero if $N=0$), $a=0$ and the function $f_z$ of \cref{def:saturated-perron}. -/)]
def badSize [DecidableEq n] [DiscreteMeasurableSpace n] (s : Matrix n n ℝ) (A : Matrix n n ℂ)
    (z : ℂ) : ℝ :=
  ‖QVE.badComponent (uniformOn Set.univ) (QVE.extendedSolution s.toKernel 0 z)
    (QVE.saturatedPerron (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z)
    ((fun i ↦ greenFunction A z i i) - QVE.extendedSolution s.toKernel 0 z)‖

end Def

/-- **Stability for a variance matrix with one constant.** The parameters are the radius `R` of the
domain of the spectral parameter `z`, the largest distance `r` of `diag G` and `m` for which the
equation is stable, the constant `K`, and three functions of `z` with values in the weights on the
index set. All points have real part in `J`, positive height and norm at most `R`. For empty `J` the
fields are vacuous. The continuity argument in the field `continuity` is deterministic and concerns
one Hermitian matrix. -/
@[blueprint "def:matrix-cubic-stable"
  (title := /-- Stability for a variance matrix -/)
  (statement := /-- Let $s$ be a real $N\times N$ matrix, let $v,B,A,\omega$ be its scales, \cref{def:matrix-average-im,def:matrix-quadratic-scale,def:matrix-linear-scale,def:matrix-critical-scale}, $m$ the solution of \cref{def:qve-the-solution}. It is stable above $J$ with constants $R,r,K$ and weights $w_z,t_z,t'_z\colon\{1,\dots,N\}\to\mathbb C$ if the following holds for points $z,z'$ with real parts in $J$, positive heights and moduli at most $R$ and every Hermitian matrix with Green function $G$, errors $d$, \cref{def:diagonal-error}, and $\theta$ as in \cref{def:matrix-bad-size}. (1) The weights are bounded by $K$, $\operatorname{Im}z\le Kv$, $0<v\le K$ and $\omega\le K$. (2) $v$, $A$, $\omega$ and $A/\omega$ are increasing on vertical lines up to the factor $K$, and $v/\operatorname{Im}z$ is decreasing. (3) $\theta(z)=|\frac1N\sum_kw_z(k)(G_{kk}-m_k)|$. (4) $\theta(z)\le\theta(z')+K\big(\frac2h|z-z'|^{1/3}+\frac2{h^2}|z-z'|\big)$ if $\operatorname{Im}z,\operatorname{Im}z'\ge h>0$. (5) If $|d_k|\le D\le1$ and $|G_{kk}-m_k|\le r$ for all $k$, then $|G_{kk}-m_k|\le K(\theta+D)$, and for all weights $|w_k|\le W$ there are weights $|w'_k|\le KW$, not depending on the Hermitian matrix, with $|\frac1N\sum_kw_k(G_{kk}-m_k)|\le KW(\theta+D^2)+|\frac1N\sum_kw'_kd_k|$. (6) The continuity argument of \cref{thm:qve-continuity-vertical} holds along the grid of \cref{def:vertical-grid}, for $\operatorname{Im}z\le1$, $|z|+1\le R$ and $u\ge2K^3$. -/)]
structure IsCubicStable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (s : Matrix n n ℝ) (J : Set ℝ) (R r K : ℝ)
    (w t t' : ℂ → n → ℂ) : Prop where
  norm_weight_le : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R →
    ∀ k, ‖w z k‖ ≤ K ∧ ‖t z k‖ ≤ K ∧ ‖t' z k‖ ≤ K
  bounds : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R →
    z.im ≤ K * averageIm s z ∧ 0 < averageIm s z ∧ averageIm s z ≤ K ∧ criticalScale s z ≤ K
  scales_le : ∀ z z' : ℂ, z.re ∈ J → 0 < z.im → z.re = z'.re → z.im ≤ z'.im → ‖z'‖ ≤ R →
    averageIm s z ≤ K * averageIm s z' ∧ linearScale s z ≤ K * linearScale s z' ∧
      criticalScale s z ≤ K * criticalScale s z' ∧
      linearScale s z / criticalScale s z ≤ K * (linearScale s z' / criticalScale s z') ∧
      averageIm s z' * z.im ≤ averageIm s z * z'.im
  badSize_eq : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → ∀ A : Matrix n n ℂ, badSize s A z =
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w z k * (greenFunction A z k k -
      QVE.solution s.toKernel 0 z k)‖
  badSize_le_add : ∀ (z z' : ℂ) (h : ℝ), z.re ∈ J → z'.re ∈ J → 0 < h → h ≤ z.im → h ≤ z'.im →
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
    ∀ A : Matrix n n ℂ, A.IsHermitian →
      badSize s A z ≤ badSize s A z' + K * (2 / h * ‖z - z'‖ ^ (3⁻¹ : ℝ) + 2 / h ^ 2 * ‖z - z'‖)
  norm_sub_le : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R →
    ∀ (A : Matrix n n ℂ) (D : ℝ), A.IsHermitian →
    D ≤ 1 → (∀ k, ‖diagonalError s 0 A z k‖ ≤ D) →
    (∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel 0 z k‖ ≤ r) →
    ∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel 0 z k‖ ≤ K * (badSize s A z + D)
  average : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R →
    ∀ (x : n → ℂ) (W : ℝ), (∀ k, ‖x k‖ ≤ W) →
    ∃ x' : n → ℂ, (∀ k, ‖x' k‖ ≤ K * W) ∧ ∀ (A : Matrix n n ℂ) (D : ℝ), A.IsHermitian → D ≤ 1 →
      (∀ k, ‖diagonalError s 0 A z k‖ ≤ D) →
      (∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel 0 z k‖ ≤ r) →
      ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, x k * (greenFunction A z k k -
          QVE.solution s.toKernel 0 z k)‖ ≤
        K * W * (badSize s A z + D ^ 2) +
          ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, x' k * diagonalError s 0 A z k‖
  continuity : ∀ (z : ℂ) (M : ℕ), z.re ∈ J → 0 < z.im → z.im ≤ 1 → ‖z‖ + 1 ≤ R →
    ∀ (A : Matrix n n ℂ) (P u : ℝ) (D : ℕ → ℝ), A.IsHermitian → 0 ≤ P → P ≤ 1 → 2 * K ^ 3 ≤ u →
    badSize s A (gridPoint z M 0) ≤ P / u ^ 5 →
    (∀ j < M, badSize s A (gridPoint z M (j + 1)) ≤ badSize s A (gridPoint z M j) + P / u ^ 5) →
    (∀ j ≤ M, (∀ i < j, badSize s A (gridPoint z M i) ≤ P / u) →
      (∀ k, ‖greenFunction A (gridPoint z M j) k k -
        QVE.solution s.toKernel 0 (gridPoint z M j) k‖ ≤ r) ∧ D j ≤ 1 ∧
      (∀ k, ‖diagonalError s 0 A (gridPoint z M j) k‖ ≤ D j) ∧
      K * (D j ^ 2 + ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, t (gridPoint z M j) k *
            diagonalError s 0 A (gridPoint z M j) k‖ +
          ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, t' (gridPoint z M j) k *
            diagonalError s 0 A (gridPoint z M j) k‖) * u ^ 15 <
        P ^ 3 + quadraticScale s (gridPoint z M j) * P ^ 2 + linearScale s (gridPoint z M j) * P) →
    ∀ j ≤ M, badSize s A (gridPoint z M j) ≤ P / u

section Translation

variable {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {C p Φ : ℝ} {L : ℕ} {z : ℂ}

omit [DecidableEq n] in
/-- The average of the imaginary part as an integral. -/
-- leanbrowse: supporting = change from a matrix to a kernel
@[blueprint "lem:matrix-average-im-integral"
  (title := /-- The average as an integral -/)
  (statement := /-- For $\operatorname{Im}z>0$, the number in \cref{def:matrix-average-im} is the integral of $\operatorname{Im}m$ against the uniform measure. -/)
  (proof := /-- Use \cref{lem:qve-extended-solution-eq} for the kernel of the matrix. -/)
  (latexEnv := "lemma")]
theorem averageIm_eq_integral (s : Matrix n n ℝ) (hz : 0 < z.im) :
    averageIm s z = ∫ x, (QVE.solution s.toKernel 0 z x).im ∂uniformOn Set.univ := by
  rw [averageIm, QVE.averageIm, QVE.profileKernel_uniformOn,
    QVE.extendedSolution_of_im_pos measurable_zero hz]

omit [DecidableEq n] in
/-- In the upper half-plane `v` is the average of the imaginary part of the solution. -/
@[blueprint "lem:matrix-average-im-eq"
  (title := /-- The average of the imaginary part as a sum -/)
  (statement := /-- If $\operatorname{Im}z>0$, then the number of \cref{def:matrix-average-im} is $v(z)=\frac1N\sum_i\operatorname{Im}m_i(z)$ for the solution of \cref{def:qve-the-solution}, with value zero when $N=0$. -/)
  (proof := /-- Evaluate the integral in \cref{lem:matrix-average-im-integral} as a finite sum. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = the integral as a sum
theorem averageIm_eq (s : Matrix n n ℝ) (hz : 0 < z.im) :
    averageIm s z = (Fintype.card n : ℝ)⁻¹ * ∑ i, (QVE.solution s.toKernel 0 z i).im := by
  rw [averageIm_eq_integral s hz, integral_uniformOn_univ, smul_eq_mul]

omit [DecidableEq n] in
/-- The norm of a uniform integral. -/
@[blueprint "lem:matrix-uniform-average"
  (title := /-- The norm of a uniform integral -/)
  (statement := /-- For complex $f$ on $N$ indices, $\left\Vert \int f\,d\pi\right\Vert =\left\Vert N^{-1}\sum_k f_k\right\Vert $ for uniform $\pi$. -/)
  (proof := /-- Use \cref{lem:integral-uniform} and convert the scalar action to complex multiplication. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_eq (f : n → ℂ) :
    ‖∫ x, f x ∂uniformOn Set.univ‖ = ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, f k‖ := by
  simp only [integral_uniformOn_univ, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- The uniform profile transfers a solution bound on the same set of energies. -/
@[blueprint "lem:matrix-bounded-solution-profile"
  (title := /-- The profile of a variance matrix -/)
  (statement := /-- Under \cref{def:variance-profile,def:matrix-solution-bounded-on}, the profile $Ns$ with uniform measure and zero shift satisfies \cref{def:qve-bounded-lines} with row bound $\max(C,0)$ and the same $p,L,\Phi,J$. -/)
  (proof := /-- Flatness gives the row bound by \cref{lem:flat-matrix-profile}. The kernels agree by \cref{lem:profile-finite}, so primitivity transfers by \cref{lem:uniformly-primitive-iff} and the solution bound is unchanged. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = translation from matrices to profiles
theorem IsVarianceProfile.hasBoundedSolutionOn_profile {J : Set ℝ} (h : IsVarianceProfile s C p L)
    (hb : SolutionBoundedOn s J Φ) :
    QVE.HasBoundedSolutionOn (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0
      C.toNNReal 0 (ENNReal.ofReal p) L Φ J where
  isProfile := QVE.isProfile_card_mul_of_le_div_card h.nonneg h.isFlat h.symm
  isUniformlyPrimitive := by
    rw [QVE.profileKernel_uniformOn]
    exact (Matrix.isUniformlyPrimitive_toKernel_iff h.nonneg).2 h.isUniformlyPrimitive
  measurable := measurable_zero
  abs_le := by simp
  norm_solution_le := by
    rw [QVE.profileKernel_uniformOn]
    exact hb

/-- The bundled matrix assumptions give the global kernel assumptions. -/
@[blueprint "lem:matrix-global-profile"
  (title := /-- The profile of a variance matrix -/)
  (statement := /-- If $s$ has a bounded solution with constants $C,p,L,\Phi$, \cref{def:matrix-bounded-solution}, then $(\pi,Ns,0)$ has a bounded solution with constants $C^+,0,p^+,L,\Phi$, \cref{def:qve-bounded-model}, where $\pi$ is uniform on the indices and $u^+=\max(u,0)$. -/)
  (proof := /-- Apply \cref{lem:matrix-bounded-solution-profile} with $J=\mathbb R$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = translation from matrices to profiles
theorem IsVarianceProfileWithBoundedSolution.hasBoundedSolution_profile
    (h : IsVarianceProfileWithBoundedSolution s C p L Φ) :
    QVE.HasBoundedSolution (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0
      C.toNNReal 0 (ENNReal.ofReal p) L Φ :=
  h.toIsVarianceProfile.hasBoundedSolutionOn_profile (fun z _ ↦ h.norm_solution_le z)

/-- The bounds of `z`-dependent quantities with separate constants. -/
@[blueprint "lem:matrix-scales-lines"
  (title := /-- Uniform bounds and vertical comparisons -/)
  (statement := /-- For fixed $C,p,L,\Phi,R$ there is $K\ge1$ such that (1) for the scales and (2) of \cref{def:matrix-cubic-stable} hold above $J$ for every nonempty matrix satisfying \cref{def:variance-profile,def:matrix-solution-bounded-on}. -/)
  (proof := /-- Apply \cref{lem:matrix-bounded-solution-profile,lem:qve-average-im-bounds,lem:shape-sigma-bounded,lem:qve-average-im-div,thm:qve-average-im-vertical,thm:qve-scales-vertical} and enlarge the constants together. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_scales (C p : ℝ) (L : ℕ) (Φ R : ℝ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ} {J : Set ℝ}, IsVarianceProfile s C p L →
    SolutionBoundedOn s J Φ →
    (∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → z.im ≤ K * averageIm s z ∧ 0 < averageIm s z ∧
      averageIm s z ≤ K ∧ criticalScale s z ≤ K) ∧
    ∀ z z' : ℂ, z.re ∈ J → 0 < z.im → z.re = z'.re → z.im ≤ z'.im → ‖z'‖ ≤ R →
      averageIm s z ≤ K * averageIm s z' ∧ linearScale s z ≤ K * linearScale s z' ∧
        criticalScale s z ≤ K * criticalScale s z' ∧
        linearScale s z / criticalScale s z ≤ K * (linearScale s z' / criticalScale s z') ∧
        averageIm s z' * z.im ≤ averageIm s z * z'.im := by
  obtain ⟨K₁, hK₁, h₁⟩ := QVE.exists_forall_im_le_mul_averageIm.{u} C.toNNReal 0 Φ R
    (ENNReal.ofReal p) L
  obtain ⟨K₂, hK₂, h₂⟩ :=
    QVE.exists_forall_averageIm_le.{u} C.toNNReal 0 Φ R (ENNReal.ofReal p) L
  obtain ⟨K₃, hK₃, h₃⟩ := QVE.exists_forall_scales_le.{u} C.toNNReal 0 Φ R (ENNReal.ofReal p) L
  obtain ⟨K₄, hK₄, h₄⟩ := QVE.exists_forall_abs_shapeSigma_le.{u} C.toNNReal 0 Φ R
    (ENNReal.ofReal p) L
  have e1 := Real.sqrt_nonneg K₁
  refine ⟨√K₁ + K₁ + K₂ + K₃ + K₄, by linarith, fun {n _ _ _ _ _ s J} hs hb ↦ ?_⟩
  have hQ := hs.hasBoundedSolutionOn_profile hb
  have g₁ := h₁ hQ
  have g₂ := h₂ hQ
  have g₃ := h₃ hQ
  have g₄ := h₄ hQ
  have hpos (z : ℂ) (hj : z.re ∈ J) (hz : 0 < z.im) (hR : ‖z‖ ≤ R) : 0 < averageIm s z :=
    pos_of_mul_pos_right (hz.trans_le (g₁ z hj hz.le hR).1) (by linarith)
  refine ⟨fun z hj hz hR ↦ ?_, fun z z' hj hz hre him hR ↦ ?_⟩
  · have hv := hpos z hj hz hR
    obtain ⟨i1, -, i3⟩ := g₁ z hj hz.le hR
    refine ⟨i1.trans (mul_le_mul_of_nonneg_right (by linarith) hv.le), hv,
      i3.trans (by linarith), ?_⟩
    have i4 := g₄ z hj hz.le hR
    have i5 : √(z.im / averageIm s z) ≤ √K₁ := Real.sqrt_le_sqrt ((div_le_iff₀ hv).2 i1)
    change √(z.im / averageIm s z) + averageIm s z + |_| ≤ _
    change averageIm s z ≤ _ at i3
    linarith
  · obtain ⟨j1, j2, j3⟩ := g₃ z z' hj hz hre him hR
    have hv := hpos z' (hre ▸ hj) (hz.trans_le him) hR
    have hA : 0 ≤ linearScale s z' := by
      have := hz.trans_le him
      have hv' : 0 < QVE.averageIm (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z' :=
        hv
      simp only [linearScale, QVE.linearScale, CubicEquation.linearSize]; positivity
    have hω : 0 ≤ criticalScale s z' := by
      have hv' : 0 < QVE.averageIm (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z' :=
        hv
      simp only [criticalScale, QVE.criticalScale, CubicEquation.criticalSize]; positivity
    exact ⟨(g₂ z z' hj hz.le hre him hR).trans (mul_le_mul_of_nonneg_right (by linarith) hv.le),
      j1.trans (mul_le_mul_of_nonneg_right (by linarith) hA),
      j2.trans (mul_le_mul_of_nonneg_right (by linarith) hω),
      j3.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hA hω)),
      (div_le_div_iff₀ (hz.trans_le him) hz).1
        (QVE.averageIm_div_im_le hQ.isProfile hQ.measurable hz hre him)⟩

omit [DecidableEq n] [DiscreteMeasurableSpace n] in
/-- The scales are positive in the upper half-plane. -/
@[blueprint "lem:matrix-scales-pos"
  (title := /-- The scales are positive -/)
  (statement := /-- If $\operatorname{Im}z>0$ and $v(z)>0$, then the scales $B$, $A$ and $\omega$ of \cref{def:matrix-quadratic-scale,def:matrix-linear-scale,def:matrix-critical-scale} are positive at $z$. -/)
  (proof := /-- $B\ge v$, $A\ge v^2$ and $\omega\ge v$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = positivity
theorem scales_pos (hz : 0 < z.im) (hv : 0 < averageIm s z) :
    0 < quadraticScale s z ∧ 0 < linearScale s z ∧ 0 < criticalScale s z := by
  have hv' : 0 < QVE.averageIm (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z := hv
  simp only [quadraticScale, averageIm, criticalScale, QVE.criticalScale,
    CubicEquation.criticalSize, linearScale, QVE.linearScale, CubicEquation.linearSize]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

/-- The bad component as an average with weights. -/
@[blueprint "lem:matrix-projection-sum"
  (title := /-- The projection as a weighted sum -/)
  (statement := /-- For $\operatorname{Im}z>0$, \cref{def:matrix-bad-size} equals the norm of the average of $G_{kk}-m_k$ with weights $f_z(k)/\lvert\hat m_k\rvert$. -/)
  (proof := /-- Expand \cref{def:qve-bad-component} and apply \cref{lem:matrix-uniform-average,lem:qve-extended-solution-eq}. -/)
  (latexEnv := "lemma")]
private theorem badSize_eq_norm_sum (s : Matrix n n ℝ) (A : Matrix n n ℂ)
    (hz : 0 < z.im) : badSize s A z = ‖(Fintype.card n : ℂ)⁻¹ * ∑ k,
      ((QVE.saturatedPerron (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z k /
        ‖QVE.extendedSolution s.toKernel 0 z k‖ : ℝ) : ℂ) *
        (greenFunction A z k k - QVE.solution s.toKernel 0 z k)‖ := by
  rw [badSize, QVE.badComponent, norm_integral_eq]
  simp only [Pi.sub_apply, QVE.extendedSolution_of_im_pos measurable_zero hz]

/-- The continuity argument for one Hermitian matrix. -/
@[blueprint "lem:matrix-grid-stability"
  (title := /-- Propagation on an allowed vertical grid -/)
  (statement := /-- For nonempty nonnegative $s$, assume \cref{def:qve-scale-stable} with weights $t,t'$, $K\ge1$, $v>0$ and vertical comparisons of $\omega,A/\omega$ with constant $K$ above $J$ inside radius $R$. Then (6) of \cref{def:matrix-cubic-stable} holds there. -/)
  (proof := /-- By \cref{lem:vertical-grid-re,lem:vertical-grid-im-mem,lem:vertical-grid-norm,lem:vertical-grid-antitone} the estimates hold along the grid. Apply \cref{thm:qve-continuity-vertical} using \cref{lem:profile-finite,lem:green-diagonal-perturbed,lem:qve-extended-solution-eq,lem:matrix-uniform-average}. -/)
  (latexEnv := "lemma")]
private theorem forall_badSize_le [Nonempty n] {R r K : ℝ} (hK : 1 ≤ K) (hs : ∀ i j, 0 ≤ s i j)
    {J : Set ℝ} (hjz : z.re ∈ J) {t t' : ℂ → n → ℂ}
    (hst : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → QVE.IsScaleStable (uniformOn Set.univ)
      (fun i j ↦ Fintype.card n * s i j) 0 z r K (t z) (t' z))
    (hv : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → 0 < averageIm s z)
    (hmono : ∀ z z' : ℂ, z.re ∈ J → 0 < z.im → z.re = z'.re → z.im ≤ z'.im → ‖z'‖ ≤ R →
      criticalScale s z ≤ K * criticalScale s z' ∧
      linearScale s z / criticalScale s z ≤ K * (linearScale s z' / criticalScale s z'))
    {M : ℕ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hR : ‖z‖ + 1 ≤ R) {A : Matrix n n ℂ} {P u : ℝ}
    {D : ℕ → ℝ} (hA : A.IsHermitian) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hu : 2 * K ^ 3 ≤ u)
    (h0 : badSize s A (gridPoint z M 0) ≤ P / u ^ 5)
    (hstep : ∀ j < M,
      badSize s A (gridPoint z M (j + 1)) ≤ badSize s A (gridPoint z M j) + P / u ^ 5)
    (h : ∀ j ≤ M, (∀ i < j, badSize s A (gridPoint z M i) ≤ P / u) →
      (∀ k, ‖greenFunction A (gridPoint z M j) k k -
        QVE.solution s.toKernel 0 (gridPoint z M j) k‖ ≤ r) ∧ D j ≤ 1 ∧
      (∀ k, ‖diagonalError s 0 A (gridPoint z M j) k‖ ≤ D j) ∧
      K * (D j ^ 2 + ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, t (gridPoint z M j) k *
            diagonalError s 0 A (gridPoint z M j) k‖ +
          ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, t' (gridPoint z M j) k *
            diagonalError s 0 A (gridPoint z M j) k‖) * u ^ 15 <
        P ^ 3 + quadraticScale s (gridPoint z M j) * P ^ 2 + linearScale s (gridPoint z M j) * P) :
    ∀ j ≤ M, badSize s A (gridPoint z M j) ≤ P / u := by
  have mem (j : ℕ) : (gridPoint z M j).re ∈ J := by rw [gridPoint_re]; exact hjz
  have him (j : ℕ) (hj : j ≤ M) : 0 < (gridPoint z M j).im :=
    hz.trans_le (gridPoint_im_mem hz1 hj).1
  have hnR (j : ℕ) (hj : j ≤ M) : ‖gridPoint z M j‖ ≤ R := (norm_gridPoint_le hz hz1 hj).trans hR
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ M) := hmono (gridPoint z M j) (gridPoint z M i)
    (mem j) (him j hj)
    (by rw [gridPoint_re, gridPoint_re]) (gridPoint_im_anti hz1 M hij) (hnR i (hij.trans hj))
  refine QVE.forall_norm_badComponent_le_of_isScaleStable (π := uniformOn Set.univ)
    (S := fun i j ↦ Fintype.card n * s i j) (a := 0) (Z := gridPoint z M)
    (g := fun j i ↦ greenFunction A (gridPoint z M j) i i)
    (d := fun j ↦ diagonalError s 0 A (gridPoint z M j)) (t₁ := fun j ↦ t (gridPoint z M j))
    (t₂ := fun j ↦ t' (gridPoint z M j)) (r := r) (D := D) hK hK (by linarith) hP0 hP1
    (fun j hj ↦ hst _ (mem j) (him j hj) (hnR j hj)) him
    (fun j hj ↦ hv _ (mem j) (him j hj) (hnR j hj))
    (fun i j hij hj ↦ (hm i j hij hj).2) (fun i j hij hj ↦ (hm i j hij hj).1) (fun j hj ↦ ?_)
    (fun j ↦ ?_) h0 hstep fun j hj hprev ↦ ?_
  · rw [QVE.profileKernel_uniformOn]
    exact isPerturbedSolution_greenFunction hs hA (him j hj)
  · rw [QVE.profileKernel_uniformOn]; rfl
  · rw [QVE.profileKernel_uniformOn, QVE.extendedSolution_of_im_pos measurable_zero (him j hj),
      norm_integral_eq, norm_integral_eq]
    exact h j hj hprev

/-- The dependence of the bad component on the spectral parameter, with its constant. -/
@[blueprint "lem:matrix-projection-difference"
  (title := /-- Change in the projection between two points -/)
  (statement := /-- For Hermitian matrices, (4) of \cref{def:matrix-cubic-stable} follows from the two-point projection estimate of \cref{prop:qve-bad-component-continuous} with constant $K$. -/)
  (proof := /-- Bound the diagonal difference by $2/h$ using \cref{lem:qve-extended-solution-eq,lem:green-entry-norm,thm:qve-solution-spec,prop:qve-solution-norm} and its increment by \cref{lem:green-sub-solution-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem badSize_le_add_of_forall {K : ℝ} {z z' : ℂ}
    (h₃ : ∀ {h h' : n → ℂ} {B δ : ℝ}, Measurable h → Measurable h' →
      (∀ x, ‖h x‖ ≤ B) → (∀ x, ‖h x - h' x‖ ≤ δ) →
      ‖QVE.badComponent (uniformOn Set.univ) (QVE.extendedSolution s.toKernel 0 z)
          (QVE.saturatedPerron (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z) h -
        QVE.badComponent (uniformOn Set.univ) (QVE.extendedSolution s.toKernel 0 z')
          (QVE.saturatedPerron (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z') h'‖ ≤
        K * (B * ‖z - z'‖ ^ (3⁻¹ : ℝ) + δ))
    {h : ℝ} (hh : 0 < h) (hz : h ≤ z.im) (hz' : h ≤ z'.im) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    badSize s A z ≤
      badSize s A z' + K * (2 / h * ‖z - z'‖ ^ (3⁻¹ : ℝ) + 2 / h ^ 2 * ‖z - z'‖) := by
  have hz0 := hh.trans_le hz
  have hz0' := hh.trans_le hz'
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right (h₃ .of_discrete .of_discrete
    (fun k ↦ ?_) fun k ↦ ?_) _)
  · rw [Pi.sub_apply, QVE.extendedSolution_of_im_pos measurable_zero hz0]
    have h1 := hA.norm_greenFunction_apply_le hz0.ne' k k
    have h2 := (QVE.isSolution_solution s.toKernel measurable_zero hz0).norm_le hz0 k
    rw [abs_of_pos hz0] at h1
    have h3 : z.im⁻¹ ≤ h⁻¹ := inv_anti₀ hh hz
    refine (norm_sub_le _ _).trans ?_
    rw [div_eq_mul_inv]
    linarith
  · rw [Pi.sub_apply, Pi.sub_apply, QVE.extendedSolution_of_im_pos measurable_zero hz0,
      QVE.extendedSolution_of_im_pos measurable_zero hz0']
    have h1 := norm_greenFunction_sub_solution_sub_le s 0 hA hz0 hz0' k k
    simp only [Matrix.sub_apply, diagonal_apply_eq] at h1
    refine h1.trans ?_
    calc 2 * (‖z - z'‖ / (z.im * z'.im)) ≤ 2 * (‖z - z'‖ / (h * h)) := by gcongr
      _ = _ := by ring

/-- **Cubic stability above a set of energies.** The constants are uniform in the set,
the dimension and the variance matrix. -/
@[blueprint "thm:matrix-cubic-stable"
  (title := /-- Stability for variance matrices with bounded solution -/)
  (statement := /-- For all $C,p,\Phi,R\in\mathbb R$ and $L\in\mathbb N$ there are $r>0$ and $K\ge1$ such that every matrix $s$ of dimension $N\ge1$ satisfying \cref{def:variance-profile} with $C,p,L$ and \cref{def:matrix-solution-bounded-on} with $\Phi$ above any $J$ is stable above $J$ with constants $R,r,K$ and some weights, \cref{def:matrix-cubic-stable}. -/)
  (proof := /-- Use \cref{lem:matrix-bounded-solution-profile,lem:matrix-scales-lines,lem:matrix-scales-pos}. Choose weights by \cref{thm:qve-stability-upper-half-plane,lem:qve-scale-stable-mono}. The projection and its variation follow from \cref{lem:matrix-projection-sum,prop:qve-bad-component-continuous,lem:matrix-projection-difference}. Translate the perturbation bounds by \cref{lem:profile-finite,lem:qve-extended-solution-eq,lem:green-diagonal-perturbed,lem:matrix-uniform-average} and use \cref{lem:matrix-grid-stability}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isCubicStable_of_solutionBoundedOn (C p : ℝ) (L : ℕ) (Φ R : ℝ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ} {J : Set ℝ},
      IsVarianceProfile s C p L → SolutionBoundedOn s J Φ →
      ∃ w t t' : ℂ → n → ℂ, IsCubicStable s J R r K w t t' := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_forall_scales.{u} C p L Φ R
  obtain ⟨r, K₂, hr, hK₂, h₂⟩ := QVE.exists_forall_isScaleStable.{u} C.toNNReal 0 Φ R
    (ENNReal.ofReal p) L
  obtain ⟨K₃, hK₃, h₃⟩ := QVE.exists_forall_norm_badComponent_sub_le.{u} C.toNNReal 0 Φ R
    (ENNReal.ofReal p) L
  refine ⟨r, K₁ + K₂ + K₃, hr, by linarith, fun {n _ _ _ _ _ s J} hs hbound ↦ ?_⟩
  have hQ := hs.hasBoundedSolutionOn_profile hbound
  obtain ⟨hb, hmono⟩ := h₁ hs hbound
  -- Translate both continuum estimates to the uniform measure on the index set.
  have g₂ := h₂ hQ
  have g₃ := h₃ hQ
  simp only [QVE.profileKernel_uniformOn] at g₃
  set K := K₁ + K₂ + K₃
  have hK₁K : K₁ ≤ K := by simp only [K]; linarith
  have hK₂K : K₂ ≤ K := by simp only [K]; linarith
  have hK₃K : K₃ ≤ K := by simp only [K]; linarith
  have hK1 : 1 ≤ K := hK₁.trans hK₁K
  choose! t t' ht using g₂
  have hst (z : ℂ) (hj : z.re ∈ J) (hz : 0 < z.im) (hR : ‖z‖ ≤ R) :=
    (ht z hj hz hR).mono hz.le (hb z hj hz hR).2.1.le le_rfl hK₂K
  -- Enlarge the constant once for all four comparisons along a vertical line.
  have hmono' (z z' : ℂ) (hj : z.re ∈ J) (hz : 0 < z.im) (hre : z.re = z'.re)
      (him : z.im ≤ z'.im) (hR : ‖z'‖ ≤ R) :
      averageIm s z ≤ K * averageIm s z' ∧ linearScale s z ≤ K * linearScale s z' ∧
        criticalScale s z ≤ K * criticalScale s z' ∧
        linearScale s z / criticalScale s z ≤ K * (linearScale s z' / criticalScale s z') ∧
        averageIm s z' * z.im ≤ averageIm s z * z'.im := by
    obtain ⟨i1, i2, i3, i4, i5⟩ := hmono z z' hj hz hre him hR
    have hv := (hb z' (hre ▸ hj) (hz.trans_le him) hR).2.1
    obtain ⟨-, hlin, hcrit⟩ := scales_pos (hz.trans_le him) hv
    exact ⟨i1.trans (by gcongr), i2.trans (by gcongr), i3.trans (by gcongr),
      i4.trans (mul_le_mul_of_nonneg_right hK₁K (div_nonneg hlin.le hcrit.le)), i5⟩
  exact ⟨fun z k ↦ ((QVE.saturatedPerron (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j)
    0 z k / ‖QVE.extendedSolution s.toKernel 0 z k‖ : ℝ) : ℂ), t, t', {
      scales_le := hmono'
      badSize_eq z _ hz _ A := badSize_eq_norm_sum s A hz
      norm_weight_le z hj hz hR k := by
        refine ⟨?_, (hst z hj hz hR).norm_left_le k, (hst z hj hz hR).norm_right_le k⟩
        rw [Complex.norm_real]
        exact ((g₃ z hj hz.le hR).1 k).trans hK₃K
      bounds z hj hz hR := by
        obtain ⟨i1, i2, i3, i4⟩ := hb z hj hz hR
        exact ⟨i1.trans (mul_le_mul_of_nonneg_right hK₁K i2.le), i2, i3.trans hK₁K, i4.trans hK₁K⟩
      badSize_le_add z z' h hj hk hh hz hz' hR hR' A hA := by
        refine (badSize_le_add_of_forall ((g₃ z hj (hh.le.trans hz) hR).2 z' hk (hh.le.trans hz')
          hR') hh hz hz' hA).trans ?_
        gcongr
      norm_sub_le z hj hz hR A D hA hD hd hcl := by
        have h := (hst z hj hz hR).norm_sub_le (fun i ↦ greenFunction A z i i)
          (diagonalError s 0 A z) D
        rw [QVE.profileKernel_uniformOn, QVE.extendedSolution_of_im_pos measurable_zero hz] at h
        rw [badSize, QVE.extendedSolution_of_im_pos measurable_zero hz]
        exact h (isPerturbedSolution_greenFunction hs.nonneg hA hz) hD hd hcl
      average z hj hz hR x W hx := by
        obtain ⟨x', -, hx', h⟩ := (hst z hj hz hR).average x W .of_discrete hx
        refine ⟨x', hx', fun A D hA hD hd hcl ↦ ?_⟩
        have h1 := h (fun i ↦ greenFunction A z i i) (diagonalError s 0 A z) D
        rw [QVE.profileKernel_uniformOn, QVE.extendedSolution_of_im_pos measurable_zero hz] at h1
        have h' := h1 (isPerturbedSolution_greenFunction hs.nonneg hA hz) hD hd hcl
        rw [norm_integral_eq, norm_integral_eq] at h'
        rw [badSize, QVE.extendedSolution_of_im_pos measurable_zero hz]
        exact h'
      continuity z M hjz hz hz1 hR A P u D hA hP0 hP1 hu h0 hstep h := by
        exact forall_badSize_le hK1 hs.nonneg hjz hst (fun z hj hz hR ↦ (hb z hj hz hR).2.1)
          (fun z z' hj hz hre him hR ↦ ⟨(hmono' z z' hj hz hre him hR).2.2.1,
            (hmono' z z' hj hz hre him hR).2.2.2.1⟩) hz hz1 hR hA hP0 hP1 hu h0 hstep h
    }⟩

end Translation

/-! ### A bound in fixed dimension -/

/-- The diagonal gives a bound which can grow with the dimension. -/
-- leanbrowse: supporting = qualitative regularity in finite dimension
@[blueprint "lem:variance-profile-finite-bound"
  (title := /-- Bound in fixed dimension -/)
  (statement := /-- A matrix as in \cref{def:variance-profile} with $L=1$ satisfies \cref{def:matrix-bounded-solution} with $\Phi=\sqrt{N/p}$. -/)
  (proof := /-- In positive dimension apply \cref{lem:solution-bound-diagonal} with the entry floor $p/N$. In dimension zero the bound is vacuous. -/)
  (latexEnv := "lemma")]
theorem IsVarianceProfile.isVarianceProfileWithBoundedSolution {n : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C p : ℝ}
    (hs : IsVarianceProfile s C p 1) :
    IsVarianceProfileWithBoundedSolution s C p 1 √(Fintype.card n / p) := by
  refine ⟨hs, fun z hz i ↦ ?_⟩
  have : Nonempty n := ⟨i⟩
  have hp := hs.isUniformlyPrimitive.pos
  apply solutionBoundedBy_of_le_diagonal (by positivity) hs.nonneg _ z hz i
  intro j
  simpa [one_div] using hs.isUniformlyPrimitive.div_card_le_pow j j

end RandomMatrix

end

end
