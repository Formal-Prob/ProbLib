/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Analysis.FiniteApproximation
import ProbLib.LinearAlgebra.SingularValues
import ProbLib.LinearAlgebra.TraceNorm
import ProbLib.Probability.Gaussian.Gordon
import ProbLib.Probability.Gaussian.LinearProcess
import ProbLib.Probability.Gaussian.NormMean
import ProbLib.Probability.Gaussian.Poincare
import ProbLib.Probability.Gaussian.SudakovFernique

/-!
# Extreme singular values of Gaussian matrices

Let `G` be a real `m × n` matrix with independent standard Gaussian entries. The expected operator
norm is at most `√m + √n` by Chevet's inequality, proved here using Sudakov–Fernique. For `n ≥ 1`,
Gordon's min-max inequality gives `√m - √n` as a lower bound on the expected smallest singular
value. Gaussian concentration gives the upper tail of the norm and, for `n ≥ 1`, the lower tail
of the smallest singular value. We use the Euclidean operator norm throughout.

## Main results

* `RandomMatrix.integral_norm_mul_gaussian_mul_le`: Chevet's inequality.
* `RandomMatrix.integrable_norm_mul_gaussian_mul`: integrability of `‖A * G * B‖`.
* `RandomMatrix.integral_norm_gaussian_le`: `𝔼 ‖G‖ ≤ √m + √n`.
* `RandomMatrix.sqrt_sub_sqrt_le_integral_singularValues_gaussian`: for `n ≥ 1`, the lower
  bound for the mean of the last singular value.
* `RandomMatrix.hasSubgaussianMGF_of_lipschitz_entries`: concentration of Lipschitz functions of the
  entries.
* `RandomMatrix.measureReal_norm_mul_gaussian_mul_ge_le`,
  `RandomMatrix.measureReal_norm_gaussian_ge_le`,
  `RandomMatrix.measureReal_singularValues_gaussian_le_le`: the tails.

## References

* [Y. Gordon, *Some inequalities for Gaussian processes and applications*]
* [K. R. Davidson, S. J. Szarek, *Local operator theory, random matrices and Banach spaces*]
* [R. Vershynin, *High-dimensional probability*, Sections 7.3 and 8.7]

## Tags

Gaussian matrix, singular value, Chevet's inequality, Gordon's inequality
-/

public section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology NNReal

namespace RandomMatrix

/-! ### Matrices as vectors -/

section Matrices

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- The matrix with the entries of a vector over `m × n`. -/
@[blueprint "def:entries-matrix"
  (title := /-- Reshaping the entries -/)
  (statement := /-- Identify the vector $x$ indexed by pairs with the real matrix $M(x)_{ij}=x_{(i,j)}$. -/)]
private def toMat (x : EuclideanSpace ℝ (m × n)) : Matrix m n ℝ := .of fun i j ↦ x (i, j)

/-- The vector with the entries `s i * t j`. -/
@[blueprint "def:entries-tensor"
  (title := /-- Elementary tensors -/)
  (statement := /-- For real vectors $s,t$ put $(s\otimes t)_{ij}=s_i t_j$. -/)]
private noncomputable def tensor (s : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (m × n) :=
  toLp 2 fun p ↦ s p.1 * t p.2

/-- Inner products of elementary tensors factor. -/
@[blueprint "lem:entries-tensor-inner"
  (title := /-- Inner product of elementary tensors -/)
  (statement := /-- With \cref{def:entries-tensor}, $\langle s\otimes t,s'\otimes t'\rangle=\langle s,s'\rangle\langle t,t'\rangle$. -/)
  (proof := /-- Factor the double sum. -/)
  (latexEnv := "lemma")]
private theorem inner_tensor (s s' : EuclideanSpace ℝ m) (t t' : EuclideanSpace ℝ n) :
    ⟪tensor s t, tensor s' t'⟫ = ⟪s, s'⟫ * ⟪t, t'⟫ := by
  simp only [tensor, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp
  ring

/-- The norm of an elementary tensor is the product of the two norms. -/
@[blueprint "lem:entries-tensor-norm"
  (title := /-- Norm of an elementary tensor -/)
  (statement := /-- With \cref{def:entries-tensor}, $\|s\otimes t\|=\|s\|\|t\|$. -/)
  (proof := /-- Apply \cref{lem:entries-tensor-inner} to the same tensor twice and take square roots. -/)
  (latexEnv := "lemma")]
private theorem norm_tensor (s : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n) :
    ‖tensor s t‖ = ‖s‖ * ‖t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  simp only [← real_inner_self_eq_norm_sq, inner_tensor]

variable [DecidableEq n]

/-- The form `⟪s, M t⟫` as an inner product with the vector of the entries of `M`. -/
@[blueprint "lem:entries-pairing"
  (title := /-- Bilinear forms as linear functionals -/)
  (statement := /-- For \cref{def:entries-tensor,def:entries-matrix}, $\langle s\otimes t,x\rangle=\langle s,M(x)t\rangle$. -/)
  (proof := /-- Both expressions sum $s_ix_{ij}t_j$ over the two indices. -/)
  (latexEnv := "lemma")]
private theorem inner_tensor_eq (s : EuclideanSpace ℝ m) (t : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ (m × n)) : ⟪tensor s t, x⟫ = ⟪s, toEuclideanLin (toMat x) t⟫ := by
  simp only [tensor, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [toLpLin_apply, mulVec, dotProduct, toMat, of_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The operator norm is bounded by the Euclidean norm of the entries. -/
@[blueprint "lem:entries-op-norm"
  (title := /-- Operator norm of the reshaped matrix -/)
  (statement := /-- For \cref{def:entries-matrix}, $\|M(x)\|\le\|x\|_2$. -/)
  (proof := /-- Use \cref{lem:opnorm-le-hs} and sum over pairs. -/)
  (latexEnv := "lemma")]
private theorem norm_toMat_le (x : EuclideanSpace ℝ (m × n)) : ‖toMat x‖ ≤ ‖x‖ := by
  simpa [toMat, EuclideanSpace.norm_eq, Fintype.sum_prod_type] using
    l2_opNorm_le_sqrt_sum_norm_sq (toMat x)

/-- The same entry bound applied to one vector. -/
private theorem norm_toMat_apply_le (x : EuclideanSpace ℝ (m × n)) (t : EuclideanSpace ℝ n) :
    ‖toEuclideanLin (toMat x) t‖ ≤ ‖x‖ * ‖t‖ :=
  (l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (norm_toMat_le x) (norm_nonneg _))

/-- Move a real matrix across an inner product by transposing it. -/
private theorem inner_apply_eq [DecidableEq m] (A : Matrix m n ℝ) (s : EuclideanSpace ℝ m)
    (t : EuclideanSpace ℝ n) : ⟪s, toEuclideanLin A t⟫ = ⟪toEuclideanLin Aᵀ s, t⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

omit [Fintype l] in
/-- A matrix product acts by composition. -/
private theorem apply_mul_mul [DecidableEq m] [DecidableEq p] (A : Matrix l m ℝ)
    (M : Matrix m n ℝ) (B : Matrix n p ℝ)
    (v : EuclideanSpace ℝ p) : toEuclideanLin (A * M * B) v =
      toEuclideanLin A (toEuclideanLin M (toEuclideanLin B v)) := by
  simp [toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc]

/-- The operator norm as a supremum over two spheres. -/
@[blueprint "lem:entries-norm-spheres"
  (title := /-- Operator norm over two spheres -/)
  (statement := /-- For a real matrix $A$ with positive dimensions, $\|A\|=\sup_{\|u\|=\|v\|=1}\langle u,Av\rangle$. -/)
  (proof := /-- Use Cauchy--Schwarz for the upper bound and \cref{lem:norm-sphere-sup} for each $Av$ for the lower bound. -/)
  (latexEnv := "lemma")]
private theorem norm_eq_iSup [Nonempty (sphere (0 : EuclideanSpace ℝ m) 1)]
    [Nonempty (sphere (0 : EuclideanSpace ℝ n) 1)] (A : Matrix m n ℝ) :
    ‖A‖ = ⨆ z : sphere (0 : EuclideanSpace ℝ m) 1 × sphere (0 : EuclideanSpace ℝ n) 1,
      ⟪(z.1 : EuclideanSpace ℝ m), toEuclideanLin A z.2⟫ := by
  have h (z : sphere (0 : EuclideanSpace ℝ m) 1 × sphere (0 : EuclideanSpace ℝ n) 1) :
      ⟪(z.1 : EuclideanSpace ℝ m), toEuclideanLin A z.2⟫ ≤ ‖A‖ := by
    have h₁ := real_inner_le_norm (z.1 : EuclideanSpace ℝ m) (toEuclideanLin A z.2)
    have h₂ := l2_opNorm_mulVec A z.2
    simp only [WithLp.toLp_ofLp, norm_eq_of_mem_sphere, one_mul, mul_one] at h₁ h₂
    exact h₁.trans h₂
  have hb := (⟨‖A‖, forall_mem_range.2 h⟩ : BddAbove (range fun z :
    sphere (0 : EuclideanSpace ℝ m) 1 × sphere (0 : EuclideanSpace ℝ n) 1 ↦
      ⟪(z.1 : EuclideanSpace ℝ m), toEuclideanLin A z.2⟫))
  refine le_antisymm ?_ (ciSup_le h)
  have key (v : EuclideanSpace ℝ n) (hv : ‖v‖ = 1) : ‖toEuclideanLin A v‖ ≤
      ⨆ z : sphere (0 : EuclideanSpace ℝ m) 1 × sphere (0 : EuclideanSpace ℝ n) 1,
        ⟪(z.1 : EuclideanSpace ℝ m), toEuclideanLin A z.2⟫ := by
    rw [← iSup_sphere_inner]
    exact ciSup_le fun u ↦ le_ciSup hb (u, ⟨v, by simpa using hv⟩)
  obtain ⟨v⟩ := ‹Nonempty (sphere (0 : EuclideanSpace ℝ n) 1)›
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm
    ((norm_nonneg _).trans (key v (norm_eq_of_mem_sphere v))) key

/-- The mean norm of `A g` is at most the Hilbert–Schmidt norm of `A`. -/
@[blueprint "lem:entries-linear-mean"
  (title := /-- Mean norm of a Gaussian matrix-vector product -/)
  (statement := /-- For fixed real $A$ and standard Gaussian $g$, $\mathbb E\|Ag\|\le(\sum_{ij}A_{ij}^2)^{1/2}$. -/)
  (proof := /-- Apply \cref{lem:gaussian-linear-mean} in the coordinate basis. The resulting functionals are the rows. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_apply_le (A : Matrix m n ℝ) :
    ∫ x, ‖toEuclideanLin A x‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      √(∑ i, ∑ j, A i j ^ 2) := by
  classical
  refine (integral_norm_clm_stdGaussian_le (toEuclideanLin A).toContinuousLinearMap
    (EuclideanSpace.basisFun m ℝ)).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : (innerSL ℝ (EuclideanSpace.basisFun m ℝ i)).comp
      (toEuclideanLin A).toContinuousLinearMap = innerSL ℝ (toLp 2 (A i)) := by
    ext x
    simp [toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  rw [e, innerSL_apply_norm, EuclideanSpace.norm_sq_eq]
  simp

end Matrices

/-! ### Bounds for the standard Gaussian measure -/

section Core

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- The norm of a linear image of a standard Gaussian is integrable. -/
private theorem integrable_norm_apply [DecidableEq n] (C : Matrix m n ℝ) :
    Integrable (fun x ↦ ‖toEuclideanLin C x‖) (stdGaussian (EuclideanSpace ℝ n)) :=
  ((toEuclideanLin C).toContinuousLinearMap.integrable_comp IsGaussian.integrable_id).norm

/-- The comparison process dominates the squared increments of the tensor process. -/
@[blueprint "lem:chevet-increments"
  (title := /-- Tensor increments -/)
  (statement := /-- If $\|t\|,\|t'\|\le b$, then $\|s\otimes t-s'\otimes t'\|^2\le\|bs-bs'\|^2+\|\|s\|t-\|s'\|t'\|^2$. -/)
  (proof := /-- Expand using \cref{lem:entries-tensor-inner,lem:entries-tensor-norm}. The difference is $b^2(\|s\|-\|s'\|)^2+2(b^2-\langle t,t'\rangle)(\|s\|\|s'\|-\langle s,s'\rangle)$. -/)
  (latexEnv := "lemma")]
private theorem tensor_increment_le {s s' : EuclideanSpace ℝ m} {t t' : EuclideanSpace ℝ n}
    {b : ℝ} (ht : ‖t‖ ≤ b) (ht' : ‖t'‖ ≤ b) :
    ‖tensor s t - tensor s' t'‖ ^ 2 ≤
      ‖b • s - b • s'‖ ^ 2 + ‖‖s‖ • t - ‖s'‖ • t'‖ ^ 2 := by
  have hb := (norm_nonneg _).trans ht
  simp only [norm_sub_sq_real, inner_tensor, real_inner_smul_left, real_inner_smul_right,
    norm_tensor, norm_smul, norm_norm, Real.norm_of_nonneg hb]
  have h₁ := (real_inner_le_norm t t').trans (mul_le_mul ht ht' (norm_nonneg _) hb)
  have h₂ := real_inner_le_norm s s'
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂),
    mul_nonneg (sq_nonneg b) (sq_nonneg (‖s‖ - ‖s'‖))]

/-- Move the two outer matrices onto the test vectors in the Gaussian process. -/
@[blueprint "lem:chevet-process"
  (title := /-- Identifying the tensor process -/)
  (statement := /-- For standard Gaussian $x$ and an independent standard normal $z$, the expected supremum of $\langle A^{\mathsf T}u_k\otimes Bv_k,x\rangle+0z$ equals that of $\langle u_k,AM(x)Bv_k\rangle$ for fixed compatible real matrices and vectors. -/)
  (proof := /-- Apply \cref{lem:entries-pairing}, transpose $A$ and integrate out $z$. -/)
  (latexEnv := "lemma")]
private theorem inner_tensor_mul {ι : Type*} [DecidableEq l] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) (u : ι → EuclideanSpace ℝ l)
    (v : ι → EuclideanSpace ℝ p) :
    ∫ q : EuclideanSpace ℝ (m × n) × ℝ, ⨆ k,
        (⟪tensor (toEuclideanLin Aᵀ (u k)) (toEuclideanLin B (v k)), q.1⟫ + ⟪(0 : ℝ), q.2⟫)
        ∂(stdGaussian _).prod (stdGaussian ℝ) =
      ∫ x, ⨆ k, ⟪u k, toEuclideanLin (A * toMat x * B) (v k)⟫ ∂stdGaussian _ := by
  classical
  simp only [inner_zero_left, add_zero, inner_tensor_eq, apply_mul_mul, ← inner_apply_eq]
  rw [integral_fun_fst (fun x ↦ ⨆ k, ⟪u k, toEuclideanLin A
    (toEuclideanLin (toMat x) (toEuclideanLin B (v k)))⟫)]
  simp

/-- A deterministic bound independent of the two test vectors. -/
@[blueprint "lem:chevet-majorant"
  (title := /-- A uniform bound on the comparison process -/)
  (statement := /-- For unit $u,v$, $s=A^{\mathsf T}u$, $t=Bv$ and arbitrary $g,h$, $\|B\|\langle s,g\rangle+\|s\|\langle t,h\rangle\le\|B\|\|Ag\|+\|A\|\|B^{\mathsf T}h\|$. -/)
  (proof := /-- Transpose the matrices in both inner products and use Cauchy--Schwarz and $\|s\|\le\|A\|$. -/)
  (latexEnv := "lemma")]
private theorem chevet_inner_le [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) {u : EuclideanSpace ℝ l} {v : EuclideanSpace ℝ p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (g : EuclideanSpace ℝ m) (h : EuclideanSpace ℝ n) :
    ⟪‖B‖ • toEuclideanLin Aᵀ u, g⟫ + ⟪‖toEuclideanLin Aᵀ u‖ • toEuclideanLin B v, h⟫ ≤
      ‖B‖ * ‖toEuclideanLin A g‖ + ‖A‖ * ‖toEuclideanLin Bᵀ h‖ := by
  have hs : ‖toEuclideanLin Aᵀ u‖ ≤ ‖A‖ := by
    have bound := l2_opNorm_mulVec Aᵀ u
    rwa [hu, mul_one, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] at bound
  simp only [real_inner_smul_left]
  have h₁ := real_inner_le_norm u (toEuclideanLin A g)
  have h₂ := real_inner_le_norm v (toEuclideanLin Bᵀ h)
  rw [hu, one_mul, inner_apply_eq] at h₁
  rw [hv, one_mul, inner_apply_eq, transpose_transpose] at h₂
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))

/-- Chevet's inequality for finitely many pairs of unit vectors. -/
@[blueprint "lem:chevet-finite"
  (title := /-- Chevet's inequality for finite sets -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries and $(u_k,v_k)$ finitely many pairs of unit vectors. Then $\mathbb E\max_k\langle u_k,AGBv_k\rangle\le\|A\|\,\|B\|_{\mathrm{HS}}+\|A\|_{\mathrm{HS}}\|B\|$. -/)
  (proof := /-- By \cref{lem:chevet-process} take $s_k=A^{\mathsf T}u_k$, $t_k=Bv_k$. Compare the tensor process with $\|B\|\langle s_k,g\rangle+\|s_k\|\langle t_k,h\rangle$ for independent standard Gaussian $g,h$. Use \cref{lem:linear-process,lem:linear-process-mean,lem:linear-process-increment,lem:chevet-increments} to apply \cref{thm:sudakov-fernique}, then \cref{lem:chevet-majorant,lem:entries-linear-mean,lem:gaussian-max-integrable}. The empty supremum is zero. -/)
  (latexEnv := "lemma")]
private theorem integral_iSup_inner_le {ι : Type*} [Finite ι] [DecidableEq m] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ)
    (u : ι → EuclideanSpace ℝ l) (v : ι → EuclideanSpace ℝ p) (hu : ∀ k, ‖u k‖ = 1)
    (hv : ∀ k, ‖v k‖ = 1) :
    ∫ x, ⨆ k, ⟪u k, toEuclideanLin (A * toMat x * B) (v k)⟫
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      ‖A‖ * √(∑ i, ∑ j, B i j ^ 2) + √(∑ i, ∑ j, A i j ^ 2) * ‖B‖ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [Real.iSup_of_isEmpty, integral_zero]; positivity
  have := Fintype.ofFinite ι
  set s : ι → EuclideanSpace ℝ m := fun k ↦ toEuclideanLin Aᵀ (u k)
  set t : ι → EuclideanSpace ℝ n := fun k ↦ toEuclideanLin B (v k)
  have ht (k : ι) : ‖t k‖ ≤ ‖B‖ := by
    exact (l2_opNorm_mulVec B (v k)).trans_eq (by rw [hv, mul_one])
  let ν := (stdGaussian (EuclideanSpace ℝ m)).prod (stdGaussian (EuclideanSpace ℝ n))
  -- The two processes.
  have hX := hasGaussianLaw_inner_add_inner (E := EuclideanSpace ℝ (m × n)) (F := ℝ)
    (fun k ↦ tensor (s k) (t k)) fun _ ↦ 0
  have hY := hasGaussianLaw_inner_add_inner (fun k ↦ ‖B‖ • s k) fun k ↦ ‖s k‖ • t k
  have hXY := hX.integral_iSup_le_integral_iSup hY
    (fun k ↦ (integral_inner_add_inner _ _).trans (integral_inner_add_inner _ _).symm) fun i j ↦ by
      rw [integral_inner_add_inner_sub_sq, integral_inner_add_inner_sub_sq, sub_self,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact tensor_increment_le (ht i) (ht j)
  rw [← inner_tensor_mul A B u v]
  refine hXY.trans ?_
  have hA := integral_norm_apply_le A
  have hB : ∫ x, ‖toEuclideanLin Bᵀ x‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      √(∑ i, ∑ j, B i j ^ 2) := by
    rw [Finset.sum_comm]
    exact integral_norm_apply_le Bᵀ
  have iA := integrable_norm_apply A
  have iB := integrable_norm_apply Bᵀ
  calc ∫ q, ⨆ k, (⟪‖B‖ • s k, q.1⟫ + ⟪‖s k‖ • t k, q.2⟫) ∂ν
      ≤ ∫ q, (‖B‖ * ‖toEuclideanLin A q.1‖ + ‖A‖ * ‖toEuclideanLin Bᵀ q.2‖) ∂ν := by
        refine integral_mono hY.integrable_iSup (((iA.comp_fst _).const_mul _).add
          ((iB.comp_snd _).const_mul _)) fun q ↦ ciSup_le fun k ↦ ?_
        exact chevet_inner_le A B (hu k) (hv k) q.1 q.2
    _ = ‖B‖ * ∫ x, ‖toEuclideanLin A x‖ ∂stdGaussian (EuclideanSpace ℝ m) +
        ‖A‖ * ∫ x, ‖toEuclideanLin Bᵀ x‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
        rw [integral_add ((iA.comp_fst _).const_mul _) ((iB.comp_snd _).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_fun_fst (fun x ↦ ‖toEuclideanLin A x‖),
          integral_fun_snd (fun x ↦ ‖toEuclideanLin Bᵀ x‖)]
        simp
    _ ≤ _ := by
        rw [add_comm, mul_comm ‖B‖]
        gcongr

/-- A nonempty coordinate set gives a unit vector. -/
private theorem nonempty_sphere [Nonempty n] : Nonempty (sphere (0 : EuclideanSpace ℝ n) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

omit [Fintype m] [Fintype n] in
/-- Reshaping the entries is continuous in the product topology. -/
private theorem continuous_toMat :
    Continuous (toMat : EuclideanSpace ℝ (m × n) → Matrix m n ℝ) :=
  continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (i, j)

/-- Chevet's inequality for the standard Gaussian measure on the space of matrices. -/
@[blueprint "lem:chevet-standard"
  (title := /-- Passing to both spheres -/)
  (statement := /-- For standard Gaussian $x$ and compatible real matrices $A,B$, $\mathbb E\|AM(x)B\|\le\|A\|\|B\|_{\mathrm{HS}}+\|A\|_{\mathrm{HS}}\|B\|$ with \cref{def:entries-matrix}. -/)
  (proof := /-- The product vanishes for empty outer dimensions. Otherwise use \cref{lem:entries-norm-spheres,lem:finite-maxima} to pass from \cref{lem:chevet-finite} to both spheres, dominated by $\|A\|\|x\|\|B\|$ by \cref{lem:entries-op-norm}. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_mul_toMat_mul_le [DecidableEq m] [DecidableEq p] (A : Matrix l m ℝ)
    (B : Matrix n p ℝ) :
    ∫ x, ‖A * toMat x * B‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      ‖A‖ * √(∑ i, ∑ j, B i j ^ 2) + √(∑ i, ∑ j, A i j ^ 2) * ‖B‖ := by
  classical
  cases isEmpty_or_nonempty l
  · simp only [Subsingleton.elim (A * toMat _ * B) 0, norm_zero, integral_zero]; positivity
  cases isEmpty_or_nonempty p
  · simp only [Subsingleton.elim (A * toMat _ * B) 0, norm_zero, integral_zero]; positivity
  have := nonempty_sphere (n := l)
  have := nonempty_sphere (n := p)
  obtain ⟨z, hz⟩ := exists_seq_tendsto_integral_iSup
    (sphere (0 : EuclideanSpace ℝ l) 1 × sphere (0 : EuclideanSpace ℝ p) 1)
  have hle (x : EuclideanSpace ℝ (m × n)) (w : sphere (0 : EuclideanSpace ℝ l) 1 ×
      sphere (0 : EuclideanSpace ℝ p) 1) :
      |⟪(w.1 : EuclideanSpace ℝ l), toEuclideanLin (A * toMat x * B) w.2⟫| ≤
        ‖A‖ * ‖x‖ * ‖B‖ := by
    have h₁ := abs_real_inner_le_norm (w.1 : EuclideanSpace ℝ l)
      (toEuclideanLin (A * toMat x * B) w.2)
    have h₂ := l2_opNorm_mulVec (A * toMat x * B) w.2
    simp only [WithLp.toLp_ofLp, norm_eq_of_mem_sphere, one_mul, mul_one] at h₁ h₂
    refine h₁.trans (h₂.trans ((l2_opNorm_mul _ _).trans ?_))
    gcongr
    exact (l2_opNorm_mul _ _).trans (by gcongr; exact norm_toMat_le x)
  have h := hz (P := stdGaussian (EuclideanSpace ℝ (m × n)))
    (F := fun x w ↦ ⟪(w.1 : EuclideanSpace ℝ l), toEuclideanLin (A * toMat x * B) w.2⟫)
    (B := fun x ↦ ‖A‖ * ‖x‖ * ‖B‖) (fun x ↦ ?_) (fun w ↦ ?_)
    ((IsGaussian.integrable_id.norm.const_mul _).mul_const _) hle
  · simp only [← norm_eq_iSup] at h
    exact le_of_tendsto' h fun N ↦ integral_iSup_inner_le A B (fun k : Fin (N + 1) ↦ (z k).1)
      (fun k ↦ (z k).2) (fun k ↦ norm_eq_of_mem_sphere _) fun k ↦ norm_eq_of_mem_sphere _
  · exact (continuous_subtypeVal.comp continuous_fst).inner
      ((toEuclideanLin (A * toMat x * B)).continuous_of_finiteDimensional.comp
        (continuous_subtypeVal.comp continuous_snd))
  · simp only [apply_mul_mul, inner_apply_eq A, ← inner_tensor_eq]
    fun_prop

/-- The infimum of `‖M v‖` over a set of unit vectors is Lipschitz in the entries of `M`. -/
@[blueprint "lem:gordon-inf-lipschitz"
  (title := /-- Infima of image norms -/)
  (statement := /-- For a nonempty family of unit vectors $v_j$, $x\mapsto\inf_j\|M(x)v_j\|$ is $1$-Lipschitz in the Euclidean norm of the entries. -/)
  (proof := /-- By \cref{lem:entries-op-norm} each image norm changes by at most $\|x-y\|$. Take infima. -/)
  (latexEnv := "lemma")]
private theorem lipschitzWith_iInf [DecidableEq n] {T : Type*} [Nonempty T]
    (v : T → EuclideanSpace ℝ n) (hv : ∀ j, ‖v j‖ = 1) :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (m × n) ↦ ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖ := by
  refine LipschitzWith.of_le_add fun x y ↦ sub_le_iff_le_add.1 (le_ciInf fun j ↦ ?_)
  refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ j).trans ?_)
  have h := norm_toMat_apply_le (x - y) (v j)
  rw [show toMat (x - y) = toMat x - toMat y by ext; simp [toMat], map_sub,
    LinearMap.sub_apply, hv, mul_one] at h
  rw [dist_eq_norm]
  linarith [norm_le_norm_add_norm_sub' (toEuclideanLin (toMat x) (v j))
    (toEuclideanLin (toMat y) (v j))]

/-- The infimum over a nonempty family of unit vectors is Gaussian integrable. -/
@[blueprint "lem:gordon-inf-integrable"
  (title := /-- Integrability of the infimum -/)
  (statement := /-- The infimum of \cref{lem:gordon-inf-lipschitz} is integrable for standard Gaussian $x$. -/)
  (proof := /-- It is continuous by \cref{lem:gordon-inf-lipschitz} and bounded by $\|x\|$ by \cref{lem:entries-op-norm}. -/)
  (latexEnv := "lemma")]
private theorem integrable_iInf [DecidableEq n] {T : Type*} [Nonempty T]
    (v : T → EuclideanSpace ℝ n) (hv : ∀ j, ‖v j‖ = 1) :
    Integrable (fun x : EuclideanSpace ℝ (m × n) ↦ ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖)
      (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  refine IsGaussian.integrable_id.norm.mono'
    (lipschitzWith_iInf v hv).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j⟩ := ‹Nonempty T›
  rw [Real.norm_of_nonneg (Real.iInf_nonneg fun _ ↦ norm_nonneg _)]
  refine (ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ j).trans ?_
  simpa [hv] using norm_toMat_apply_le x (v j)

/-- Gordon's inequality for the two families in the bound for the smallest singular value. -/
@[blueprint "lem:gordon-matrix-families"
  (title := /-- The families for the smallest singular value -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries, $\gamma$ a standard Gaussian variable, and $g,h$ standard Gaussian vectors, where $G,\gamma$ are independent and $g,h$ are independent. For finitely many unit vectors $u_k,v_j$, $\mathbb E\min_j\max_k(\langle u_k,g\rangle+\langle v_j,h\rangle)\le\mathbb E\min_j\max_k(\langle u_k,Gv_j\rangle+\gamma)$. -/)
  (proof := /-- Both families are Gaussian with mean zero, \cref{lem:linear-process,lem:linear-process-mean}. By \cref{lem:linear-process-covariance,lem:entries-tensor-inner} their covariances are $\langle u_k,u_l\rangle+\langle v_i,v_j\rangle$ and $\langle u_k,u_l\rangle\langle v_i,v_j\rangle+1$. The difference is $(1-\langle u_k,u_l\rangle)(1-\langle v_i,v_j\rangle)\ge0$, and it vanishes for $i=j$. Apply \cref{thm:gordon}. -/)
  (latexEnv := "lemma")]
private theorem integral_iInf_iSup_le {S T : Type*} [Finite S] [Finite T]
    (u : T → EuclideanSpace ℝ m) (v : S → EuclideanSpace ℝ n)
    (hu : ∀ k, ‖u k‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∫ q, ⨅ j, ⨆ k, (⟪u k, q.1⟫ + ⟪v j, q.2⟫)
        ∂(stdGaussian (EuclideanSpace ℝ m)).prod (stdGaussian (EuclideanSpace ℝ n)) ≤
      ∫ q, ⨅ j, ⨆ k, (⟪tensor (u k) (v j), q.1⟫ + ⟪(1 : ℝ), q.2⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (m × n))).prod (stdGaussian ℝ) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  have hY := hasGaussianLaw_inner_add_inner (fun i : S × T ↦ u i.2) fun i ↦ v i.1
  have hX := hasGaussianLaw_inner_add_inner (fun i : S × T ↦ tensor (u i.2) (v i.1))
    fun _ ↦ (1 : ℝ)
  have hu' (k : T) : ⟪u k, u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv' (j : S) : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h1 : ⟪(1 : ℝ), 1⟫ = 1 := by simp
  exact hY.integral_iInf_iSup_le_integral_iInf_iSup hX
    (fun i ↦ (integral_inner_add_inner _ _).trans (integral_inner_add_inner _ _).symm)
    (fun i ↦ by
      rw [← covariance_self (hY.eval i).aemeasurable, ← covariance_self (hX.eval i).aemeasurable,
        covariance_inner_add_inner, covariance_inner_add_inner, inner_tensor, hu', hv', h1,
        one_mul])
    (fun j k k' _ ↦ by
      rw [covariance_inner_add_inner, covariance_inner_add_inner, inner_tensor, hv', h1, mul_one])
    (fun j j' k k' _ ↦ by
      rw [covariance_inner_add_inner, covariance_inner_add_inner, inner_tensor, h1]
      have h₁ := real_inner_le_norm (u k) (u k')
      have h₂ := real_inner_le_norm (v j) (v j')
      rw [hu, hu, one_mul] at h₁
      rw [hv, hv, one_mul] at h₂
      nlinarith)

/-- The bound for the smallest singular value for finitely many unit vectors. -/
@[blueprint "lem:gordon-finite-directions"
  (title := /-- Finite sets of directions -/)
  (statement := /-- For the standard Gaussians of \cref{lem:gordon-matrix-families} and nonempty finite families of unit vectors, $\mathbb E\max_k\langle u_k,g\rangle-\mathbb E\|h\|\le\mathbb E\min_j\|Gv_j\|$. -/)
  (proof := /-- In \cref{lem:gordon-matrix-families}, use $\langle v_j,h\rangle\ge-\|h\|$, \cref{lem:entries-pairing} and $\langle u_k,Gv_j\rangle\le\|Gv_j\|$. The added scalar has mean zero. Use \cref{lem:gordon-inf-integrable,lem:gaussian-minmax-integrable} for integrability. -/)
  (latexEnv := "lemma")]
private theorem integral_sub_integral_norm_le [DecidableEq n] {S T : Type*} [Finite S] [Finite T]
    [Nonempty S] [Nonempty T] (u : T → EuclideanSpace ℝ m) (v : S → EuclideanSpace ℝ n)
    (hu : ∀ k, ‖u k‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∫ g, ⨆ k, ⟪u k, g⟫ ∂stdGaussian (EuclideanSpace ℝ m) -
        ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ x, ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  let μ := (stdGaussian (EuclideanSpace ℝ m)).prod (stdGaussian (EuclideanSpace ℝ n))
  let ν := (stdGaussian (EuclideanSpace ℝ (m × n))).prod (stdGaussian ℝ)
  have hY := hasGaussianLaw_inner_add_inner (fun i : S × T ↦ u i.2) fun i ↦ v i.1
  have hX := hasGaussianLaw_inner_add_inner (fun i : S × T ↦ tensor (u i.2) (v i.1)) fun _ ↦ (1 : ℝ)
  have hYX := integral_iInf_iSup_le u v hu hv
  have hiu : Integrable (fun g ↦ ⨆ k, ⟪u k, g⟫) (stdGaussian (EuclideanSpace ℝ m)) := by
    have h := (hasGaussianLaw_inner_add_inner u fun _ ↦ (0 : ℝ)).integrable_iSup
    simp only [inner_zero_left, add_zero] at h
    exact h.of_comp_fst (IsProbabilityMeasure.ne_zero _)
  have hih : Integrable (fun h ↦ ‖h‖) (stdGaussian (EuclideanSpace ℝ n)) :=
    IsGaussian.integrable_id.norm
  have hiv : Integrable (fun x ↦ ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖)
      (stdGaussian (EuclideanSpace ℝ (m × n))) := integrable_iInf v hv
  have hic : Integrable (fun c : ℝ ↦ c) (stdGaussian ℝ) := IsGaussian.integrable_id
  have hl : ∫ g, ⨆ k, ⟪u k, g⟫ ∂stdGaussian (EuclideanSpace ℝ m) -
      ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ n) =
        ∫ q, ((⨆ k, ⟪u k, q.1⟫) - ‖q.2‖) ∂μ := by
    rw [integral_sub (hiu.comp_fst _) (hih.comp_snd _),
      integral_fun_fst (fun g ↦ ⨆ k, ⟪u k, g⟫), integral_fun_snd (fun h ↦ ‖h‖)]
    simp
  have hr : ∫ x, ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖
      ∂stdGaussian (EuclideanSpace ℝ (m × n)) =
        ∫ q, ((⨅ j, ‖toEuclideanLin (toMat q.1) (v j)‖) + q.2) ∂ν := by
    rw [integral_add (hiv.comp_fst _) (hic.comp_snd _),
      integral_fun_fst (fun x ↦ ⨅ j, ‖toEuclideanLin (toMat x) (v j)‖),
      integral_fun_snd (fun c ↦ c), show ∫ c : ℝ, c ∂stdGaussian ℝ = 0 from
        integral_id_stdGaussian]
    simp
  rw [hl, hr]
  refine (integral_mono ((hiu.comp_fst _).sub (hih.comp_snd _)) hY.integrable_iInf_iSup
    fun q ↦ ?_).trans (hYX.trans (integral_mono hX.integrable_iInf_iSup
      ((hiv.comp_fst _).add (hic.comp_snd _)) fun q ↦ ?_))
  · refine le_ciInf fun j ↦ sub_le_iff_le_add.2 (ciSup_le fun k ↦ ?_)
    have h₁ := le_ciSup (f := fun k ↦ ⟪u k, q.1⟫ + ⟪v j, q.2⟫) (Set.finite_range _).bddAbove k
    have h₂ := neg_le_of_abs_le (abs_real_inner_le_norm (v j) q.2)
    rw [hv, one_mul] at h₂
    simp only at h₁ ⊢
    linarith
  · refine sub_le_iff_le_add.1 (le_ciInf fun j ↦ sub_le_iff_le_add.2 ?_)
    refine (ciInf_le (Set.finite_range _).bddBelow j).trans (ciSup_le fun k ↦ ?_)
    have h := real_inner_le_norm (u k) (toEuclideanLin (toMat q.1) (v j))
    rw [hu, one_mul] at h
    simpa [inner_tensor_eq] using h

/-- Negation exchanges the real supremum and infimum, including empty families. -/
private theorem iSup_neg_eq {ι : Type*} (f : ι → ℝ) : ⨆ i, -f i = -⨅ i, f i := by
  rw [iSup, iInf, ← Real.sSup_neg]
  congr 1
  ext x
  simp [neg_eq_iff_eq_neg]

/-- The bound for the smallest singular value under the standard Gaussian measure on the space of
matrices. -/
@[blueprint "lem:gordon-spheres"
  (title := /-- Gordon comparison on the spheres -/)
  (statement := /-- For standard Gaussian $x$ indexed by $m\times n$ with $n\ge1$, $\sqrt m-\sqrt n\le\mathbb E\inf_{\|v\|=1}\|M(x)v\|$. -/)
  (proof := /-- For $m\le n$ use nonnegativity. Otherwise pass to the spheres in \cref{lem:gordon-finite-directions} by \cref{lem:finite-maxima,lem:gordon-inf-lipschitz,lem:entries-op-norm}. Apply \cref{lem:norm-sphere-sup,prop:gaussian-norm-growth}. -/)
  (latexEnv := "lemma")]
private theorem sqrt_sub_sqrt_le_integral_iInf [DecidableEq n] [Nonempty n] :
    √(Fintype.card m) - √(Fintype.card n) ≤
      ∫ x, ⨅ v : sphere (0 : EuclideanSpace ℝ n) 1, ‖toEuclideanLin (toMat x) v‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hmn
  · refine (sub_nonpos.2 (Real.sqrt_le_sqrt (by exact_mod_cast hmn))).trans
      (integral_nonneg fun x ↦ Real.iInf_nonneg fun v ↦ norm_nonneg _)
  have : Nonempty m := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le hmn)
  have := nonempty_sphere (n := m)
  have := nonempty_sphere (n := n)
  have h₀ := sqrt_finrank_sub_sqrt_finrank_le (E := EuclideanSpace ℝ n) (F := EuclideanSpace ℝ m)
    (by rw [finrank_euclideanSpace]; exact Fintype.card_pos) (by simpa using hmn)
  simp only [finrank_euclideanSpace] at h₀
  refine h₀.trans ?_
  obtain ⟨u, hu⟩ := exists_seq_tendsto_integral_iSup (sphere (0 : EuclideanSpace ℝ m) 1)
  obtain ⟨v, hv⟩ := exists_seq_tendsto_integral_iSup (sphere (0 : EuclideanSpace ℝ n) 1)
  have h₁ := hu (P := stdGaussian (EuclideanSpace ℝ m))
    (F := fun g w ↦ ⟪(w : EuclideanSpace ℝ m), g⟫)
    (B := fun g ↦ ‖g‖) (fun g ↦ by fun_prop) (fun w ↦ by fun_prop) IsGaussian.integrable_id.norm
    fun g w ↦ by simpa using abs_real_inner_le_norm (w : EuclideanSpace ℝ m) g
  have h₂ := hv (P := stdGaussian (EuclideanSpace ℝ (m × n)))
    (F := fun x w ↦ -‖toEuclideanLin (toMat x) w‖) (B := fun x ↦ ‖x‖)
    (fun x ↦ ((toEuclideanLin (toMat x)).continuous_of_finiteDimensional.comp
      continuous_subtypeVal).norm.neg) (fun w ↦ ?_) IsGaussian.integrable_id.norm
    fun x w ↦ by simpa using norm_toMat_apply_le x (w : EuclideanSpace ℝ n)
  · simp only [iSup_sphere_inner] at h₁
    simp only [iSup_neg_eq, integral_neg] at h₂
    refine ge_of_tendsto' (by simpa using h₂.neg) fun M ↦
      le_of_tendsto' (h₁.sub_const _) fun N ↦ ?_
    exact integral_sub_integral_norm_le (fun k : Fin (N + 1) ↦ (u k : EuclideanSpace ℝ m))
      (fun j : Fin (M + 1) ↦ (v j : EuclideanSpace ℝ n)) (fun k ↦ norm_eq_of_mem_sphere _)
      fun j ↦ norm_eq_of_mem_sphere _
  · have h := (lipschitzWith_iInf (m := m) (fun _ : Unit ↦ (w : EuclideanSpace ℝ n))
      fun _ ↦ norm_eq_of_mem_sphere w).continuous
    simp only [ciInf_const] at h
    exact h.neg.aemeasurable

end Core

/-! ### Random matrices with independent standard Gaussian entries -/

variable {l m n p Ω : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : Ω → Matrix m n ℝ}

/-- The entries of a matrix with independent standard Gaussian entries form a standard Gaussian
vector. -/
@[blueprint "lem:gaussian-entries-law"
  (title := /-- Joint law of Gaussian entries -/)
  (statement := /-- The vector of independent standard normal entries of a real matrix is standard Gaussian in the Euclidean space indexed by pairs. -/)
  (proof := /-- Independence gives the product law, which becomes standard Gaussian in Euclidean coordinates. -/)
  (latexEnv := "lemma")]
private theorem hasLaw_stdGaussian
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) :
    HasLaw (fun ω ↦ toLp 2 fun p : m × n ↦ G ω p.1 p.2)
      (stdGaussian (EuclideanSpace ℝ (m × n))) P := by
  have := hi.isProbabilityMeasure
  have h := hi.hasLaw_pi (μ := fun _ ↦ gaussianReal 0 1) fun p : m × n ↦ hG p.1 p.2
  refine HasLaw.fun_comp (Y := toLp 2) ⟨by fun_prop, map_pi_eq_stdGaussian⟩ h

/-- **Concentration of Lipschitz functions of a Gaussian matrix.** Let `G` have independent standard
Gaussian entries, and let `f` be a function on matrices that is `K`-Lipschitz for the
Hilbert–Schmidt norm. Then `f(G) - 𝔼 f(G)` is sub-Gaussian with variance proxy `K ^ 2`. The
condition `hf` is one-sided, but it is used for all pairs of matrices. -/
@[blueprint "lem:gaussian-matrix-lipschitz"
  (title := /-- Concentration for a Gaussian matrix -/)
  (statement := /-- Let $G$ be a real matrix with independent standard Gaussian entries and $|f(A)-f(B)|\le K\|A-B\|_{\mathrm{HS}}$ for all $A,B$. Then $\mathbb Ee^{t(f(G)-\mathbb Ef(G))}\le e^{K^2t^2/2}$ for all real $t$. -/)
  (proof := /-- By \cref{lem:gaussian-entries-law} the entries form a standard Gaussian vector in $\mathbb R^{mn}$ with the Euclidean norm $\|\cdot\|_{\mathrm{HS}}$. Apply \cref{thm:gaussian-concentration} with $\sigma=1$. -/)
  (latexEnv := "lemma")]
theorem hasSubgaussianMGF_of_lipschitz_entries
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) {f : Matrix m n ℝ → ℝ} {K : ℝ≥0}
    (hf : ∀ A B, f A - f B ≤ K * √(∑ i, ∑ j, (A i j - B i j) ^ 2)) :
    HasSubgaussianMGF (fun ω ↦ f (G ω) - ∫ ω, f (G ω) ∂P) (K ^ 2) P := by
  have hV := hasLaw_stdGaussian hG hi
  have hL : LipschitzWith K fun x : EuclideanSpace ℝ (m × n) ↦ f (toMat x) := by
    refine LipschitzWith.of_le_add_mul K fun x y ↦ ?_
    have h := hf (toMat x) (toMat y)
    rw [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
    simp only [Real.dist_eq, sq_abs]
    simp only [toMat, of_apply] at h ⊢
    linarith
  have h := IsGaussian.hasSubgaussianMGF_of_lipschitzWith (μ := stdGaussian _) (σ := 1)
    (by simp) (fun L ↦ by simp [variance_dual_stdGaussian]) hL
  have e := hV.integral_comp hL.continuous.aestronglyMeasurable
  have h' := HasSubgaussianMGF.of_map (Y := fun ω ↦ toLp 2 fun p : m × n ↦ G ω p.1 p.2)
    (X := fun x ↦ f (toMat x) - ∫ y, f (toMat y) ∂stdGaussian (EuclideanSpace ℝ (m × n)))
    hV.aemeasurable (by rw [hV.map_eq]; simpa only [one_mul] using h)
  rw [← e] at h'
  exact h'

/-- The operator norm of a Gaussian matrix between two deterministic factors is integrable. -/
@[blueprint "lem:chevet-integrable"
  (title := /-- Integrability of the Gaussian product norm -/)
  (statement := /-- For a real matrix $G$ with independent standard normal entries and compatible fixed real matrices $A,B$, $\|AGB\|$ is integrable. -/)
  (proof := /-- By \cref{lem:gaussian-entries-law,lem:entries-op-norm}, bound the integrand by $\|A\|\|B\|$ times the integrable Euclidean norm of the entries. -/)
  (latexEnv := "lemma")]
theorem integrable_norm_mul_gaussian_mul [DecidableEq p]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    Integrable (fun ω ↦ ‖A * G ω * B‖) P := by
  classical
  refine (hasLaw_stdGaussian hG hi).integrable_comp (f := fun x ↦ ‖A * toMat x * B‖) ?_
  have := continuous_toMat (m := m) (n := n)
  refine ((IsGaussian.integrable_id.norm.const_mul ‖A‖).mul_const ‖B‖).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [norm_norm]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (norm_toMat_le x) (norm_nonneg _)))
    (norm_nonneg _))

/-- **Chevet's inequality.** For a real `m × n` matrix `G` with independent standard Gaussian entries
and deterministic matrices `A` and `B`, the expected operator norm of `A * G * B` is at most
`‖A‖ * ‖B‖_HS + ‖A‖_HS * ‖B‖`. The index sets may be empty. -/
@[blueprint "thm:chevet"
  (title := /-- Chevet's inequality -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries, and $A,B$ deterministic real matrices such that $AGB$ is defined. Then $\mathbb E\|AGB\|\le\|A\|\,\|B\|_{\mathrm{HS}}+\|A\|_{\mathrm{HS}}\|B\|$. -/)
  (proof := /-- Transport \cref{lem:chevet-standard} by \cref{lem:gaussian-entries-law}. -/)
  (latexEnv := "theorem")]
theorem integral_norm_mul_gaussian_mul_le [DecidableEq m] [DecidableEq p]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    ∫ ω, ‖A * G ω * B‖ ∂P ≤ ‖A‖ * √(∑ i, ∑ j, B i j ^ 2) + √(∑ i, ∑ j, A i j ^ 2) * ‖B‖ := by
  classical
  have hc : Continuous fun x : EuclideanSpace ℝ (m × n) ↦ ‖A * toMat x * B‖ := by
    have := continuous_toMat (m := m) (n := n)
    fun_prop
  exact ((hasLaw_stdGaussian hG hi).integral_comp hc.aestronglyMeasurable).trans_le
    (integral_norm_mul_toMat_mul_le A B)

/-- **The expected norm of a Gaussian matrix** with `m` rows, `n` columns and independent standard
Gaussian entries is at most `√m + √n`. -/
@[blueprint "cor:gaussian-matrix-norm"
  (title := /-- The norm of a Gaussian matrix -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries. Then $\mathbb E\|G\|\le\sqrt m+\sqrt n$. -/)
  (proof := /-- Apply \cref{thm:chevet} with identity matrices. The identity in dimension $d$ has Hilbert--Schmidt norm $\sqrt d$ and operator norm at most one, including $d=0$. -/)
  (latexEnv := "corollary")]
theorem integral_norm_gaussian_le [DecidableEq n]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) :
    ∫ ω, ‖G ω‖ ∂P ≤ √(Fintype.card m) + √(Fintype.card n) := by
  classical
  have h := integral_norm_mul_gaussian_mul_le hG hi (1 : Matrix m m ℝ) (1 : Matrix n n ℝ)
  simp only [Matrix.one_mul, Matrix.mul_one] at h
  refine h.trans ?_
  have e (k : ℕ) : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  simp only [Matrix.one_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hm : ‖(1 : Matrix m m ℝ)‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary (one_mem _)
  have hn : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary (one_mem _)
  linarith [mul_le_mul_of_nonneg_right hm (e (Fintype.card n)),
    mul_le_mul_of_nonneg_left hn (e (Fintype.card m))]

/-- **The expected smallest singular value of a Gaussian matrix** with `m` rows, `n` columns and
independent standard Gaussian entries is at least `√m - √n`. The index set `n` is not empty.
For `m ≤ n` the bound is trivial. -/
@[blueprint "thm:gaussian-smallest-singular"
  (title := /-- The smallest singular value of a Gaussian matrix -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix, $n\ge1$, with independent standard Gaussian entries. Then $\sqrt m-\sqrt n\le\mathbb E\sigma_{n-1}(G)$. -/)
  (proof := /-- Use \cref{thm:last-singular-value} and transfer \cref{lem:gordon-spheres} by \cref{lem:gaussian-entries-law}. Measurability follows from \cref{lem:gordon-inf-lipschitz}. -/)
  (latexEnv := "theorem")]
theorem sqrt_sub_sqrt_le_integral_singularValues_gaussian [DecidableEq n] [Nonempty n]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) :
    √(Fintype.card m) - √(Fintype.card n) ≤
      ∫ ω, (toEuclideanLin (G ω)).singularValues (Fintype.card n - 1) ∂P := by
  have he (M : Matrix m n ℝ) : (toEuclideanLin M).singularValues (Fintype.card n - 1) =
      ⨅ v : sphere (0 : EuclideanSpace ℝ n) 1, ‖toEuclideanLin M v‖ := by
    rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := n),
      LinearMap.singularValues_finrank_sub_one_eq_iInf]
    exact (Equiv.subtypeEquivRight fun x ↦ mem_sphere_zero_iff_norm.symm).iInf_congr fun _ ↦ rfl
  simp_rw [he]
  have := nonempty_sphere (n := n)
  exact sqrt_sub_sqrt_le_integral_iInf.trans_eq ((hasLaw_stdGaussian hG hi).integral_comp
    (lipschitzWith_iInf (fun v : sphere (0 : EuclideanSpace ℝ n) 1 ↦ (v : EuclideanSpace ℝ n))
      fun v ↦ norm_eq_of_mem_sphere v).continuous.aestronglyMeasurable).symm

/-- **Tail in Chevet's inequality.** The norm of `A * G * B` is at least its mean bound plus
`t ≥ 0` with probability at most `exp (-t² / (2 ‖A‖² ‖B‖²))`. If `A = 0` or `B = 0`, the right-hand side
is `1` by the convention for division by zero. -/
@[blueprint "thm:chevet-tail"
  (title := /-- The tail in Chevet's inequality -/)
  (statement := /-- Under the assumptions of \cref{thm:chevet}, for $t\ge0$, $\mathbb P(\|AGB\|\ge\|A\|\,\|B\|_{\mathrm{HS}}+\|A\|_{\mathrm{HS}}\|B\|+t)\le\exp\bigl(-\frac{t^2}{2\|A\|^2\|B\|^2}\bigr)$, using $x/0=0$. -/)
  (proof := /-- The map $M\mapsto\|AMB\|$ is Lipschitz with constant $\|A\|\|B\|$, by \cref{lem:opnorm-le-hs}. Use \cref{lem:gaussian-matrix-lipschitz}, Chernoff's bound and \cref{thm:chevet}. -/)
  (latexEnv := "theorem")]
theorem measureReal_norm_mul_gaussian_mul_ge_le [DecidableEq m] [DecidableEq p]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) (A : Matrix l m ℝ) (B : Matrix n p ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖A‖ * √(∑ i, ∑ j, B i j ^ 2) + √(∑ i, ∑ j, A i j ^ 2) * ‖B‖ + t ≤
      ‖A * G ω * B‖} ≤ Real.exp (-t ^ 2 / (2 * (‖A‖ * ‖B‖) ^ 2)) := by
  classical
  have := hi.isProbabilityMeasure
  have h := (hasSubgaussianMGF_of_lipschitz_entries hG hi (f := fun M ↦ ‖A * M * B‖)
    (K := ‖A‖₊ * ‖B‖₊) fun M N ↦ ?_).measure_ge_le ht
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans_eq (by simp))
    have := integral_norm_mul_gaussian_mul_le hG hi A B
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  · have h₁ := (norm_sub_norm_le (A * M * B) (A * N * B)).trans_eq
      (by rw [← Matrix.sub_mul, ← Matrix.mul_sub])
    refine h₁.trans ((l2_opNorm_mul _ _).trans ?_)
    have h₂ := l2_opNorm_le_sqrt_sum_norm_sq (M - N)
    have h₃ := l2_opNorm_mul A (M - N)
    simp only [NNReal.coe_mul, coe_nnNorm, Matrix.sub_apply, Real.norm_eq_abs, sq_abs] at h₂ ⊢
    calc ‖A * (M - N)‖ * ‖B‖ ≤ ‖A‖ * √(∑ i, ∑ j, (M i j - N i j) ^ 2) * ‖B‖ := by
          gcongr; exact h₃.trans (by gcongr)
      _ = _ := by ring

/-- **Tail of the norm of a Gaussian matrix.** For `t ≥ 0`, `‖G‖ ≥ √m + √n + t` has probability at
most `exp (-t² / 2)`. -/
@[blueprint "thm:gaussian-matrix-norm-tail"
  (title := /-- The tail of the norm of a Gaussian matrix -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries. Then $\mathbb P(\|G\|\ge\sqrt m+\sqrt n+t)\le e^{-t^2/2}$ for $t\ge0$. -/)
  (proof := /-- The norm is Lipschitz with constant $1$ for the Hilbert--Schmidt norm, \cref{lem:opnorm-le-hs}. Use \cref{lem:gaussian-matrix-lipschitz}, Chernoff's bound and \cref{cor:gaussian-matrix-norm}. -/)
  (latexEnv := "theorem")]
theorem measureReal_norm_gaussian_ge_le [DecidableEq n]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(Fintype.card m) + √(Fintype.card n) + t ≤ ‖G ω‖} ≤ Real.exp (-t ^ 2 / 2) := by
  have := hi.isProbabilityMeasure
  have h := (hasSubgaussianMGF_of_lipschitz_entries hG hi (f := fun M ↦ ‖M‖)
    (K := 1) fun M N ↦ ?_).measure_ge_le ht
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans_eq (by simp))
    have := integral_norm_gaussian_le hG hi
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  · simpa using (norm_sub_norm_le M N).trans (l2_opNorm_le_sqrt_sum_norm_sq (M - N))

/-- **Tail of the smallest singular value of a Gaussian matrix.** For `t ≥ 0`, the event
`σₙ₋₁(G) ≤ √m - √n - t` has probability at most
`exp (-t² / 2)`. The index set `n` is not empty. -/
@[blueprint "thm:gaussian-smallest-singular-tail"
  (title := /-- The tail of the smallest singular value -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix, $n\ge1$, with independent standard Gaussian entries. Then $\mathbb P(\sigma_{n-1}(G)\le\sqrt m-\sqrt n-t)\le e^{-t^2/2}$ for $t\ge0$. -/)
  (proof := /-- By \cref{cor:matrix-singular-values-lipschitz,lem:opnorm-le-hs} the last singular value is $1$-Lipschitz in the entries. Apply \cref{lem:gaussian-matrix-lipschitz} and Chernoff to its negative, using \cref{thm:gaussian-smallest-singular}. -/)
  (latexEnv := "theorem")]
theorem measureReal_singularValues_gaussian_le_le [DecidableEq n] [Nonempty n]
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (toEuclideanLin (G ω)).singularValues (Fintype.card n - 1) ≤
      √(Fintype.card m) - √(Fintype.card n) - t} ≤ Real.exp (-t ^ 2 / 2) := by
  have := hi.isProbabilityMeasure
  let k := Fintype.card n - 1
  have h := (hasSubgaussianMGF_of_lipschitz_entries hG hi
    (f := fun M ↦ (toEuclideanLin M).singularValues k)
    (K := 1) fun M N ↦ ?_).neg.measure_ge_le ht
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans_eq (by simp))
    have := sqrt_sub_sqrt_le_integral_singularValues_gaussian hG hi
    simp only [mem_ofPred_eq, Pi.neg_apply, k] at hω ⊢
    linarith
  · have h := (Matrix.lipschitzWith_singularValues k).dist_le_mul M N
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h
    simpa using (le_abs_self _).trans (h.trans (l2_opNorm_le_sqrt_sum_norm_sq (M - N)))

end RandomMatrix

end
