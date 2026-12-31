/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import ProbLib.Analysis.LpNormBound
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.Probability.Concentration.QuadraticMoment
import ProbLib.Probability.IndependentBlocks

/-!
# Sample covariance matrices

A data matrix `X` has one row for each of the `m` observations and one column for each of the `n`
variables. Its sample covariance matrix is `(card m)⁻¹ Xᴴ X`, without subtraction of the sample mean.

The model `RandomMatrix.IsSampleMatrix X Σ K P` asks for independent rows with second moment matrix
`Σ`, and for a second moment bound on quadratic forms in one row: `x A x*` differs from `tr (A Σ)` by
at most `K` times the Hilbert–Schmidt norm of `A`, in `L²`. The rows need not have the same law, and
they need not be centred. The standard case is `X = Z T`, where the entries of `Z` are independent with
mean zero, variance one and bounded fourth moments, and `Σ = Tᴴ T`. See
`RandomMatrix.isSampleMatrix_mul` and `RandomMatrix.isSampleMatrix_mul_sqrt`.

The definition also allows rows with dependent entries, such as nonlinear features `x = σ(W z)` of
concentrated vectors `z` in random feature regression. The results on deterministic equivalents ask
for bounds of `K` and `‖Σ‖` that do not depend on the dimension. For features this requires that the
mean vector and `Σ` stay bounded, for instance after centring. Without centring the mean vector of ReLU
features has a norm of the order of the square root of the dimension, and there are no such bounds.
That a given feature map satisfies the assumptions is not proved here.

Data may be real or complex. For real data only real quadratic forms are considered.

## Main definitions

* `RandomMatrix.sampleCovariance`: the sample covariance matrix.
* `RandomMatrix.IsSampleMatrix`: the model.

## Main statements

* `RandomMatrix.IsSampleMatrix.mul_right`: linear maps of the observations.
* `RandomMatrix.isSampleMatrix_mul`: linear images of vectors with independent entries.

## References

* [Z. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*]
  [bai_silverstein2010], chapters 3 and 4
* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022],
  section 2.2

## Tags

sample covariance matrix, data matrix, quadratic form
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder

namespace RandomMatrix

variable {Ω m n q 𝕜 : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [Fintype q] [RCLike 𝕜]

/-- The sample covariance matrix `(card m)⁻¹ Xᴴ X` of a data matrix whose rows are the observations.
The sample mean is not subtracted. Without observations it is `0`. -/
@[blueprint "def:sample-covariance"
  (title := /-- Sample covariance matrix -/)
  (statement := /-- For a real or complex $N\times p$ matrix $X$ let $S=\frac1NX^*X$, a $p\times p$ matrix. If $N=0$, then $S=0$. -/)]
noncomputable def sampleCovariance (X : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  (Fintype.card m : 𝕜)⁻¹ • (Xᴴ * X)

omit [Fintype n] in
/-- The sample covariance matrix is positive semidefinite. -/
@[blueprint "lem:sample-covariance-psd"
  (title := /-- Sample covariance matrices are positive semidefinite -/)
  (statement := /-- The matrix $S$ of \cref{def:sample-covariance} is positive semidefinite. -/)
  (proof := /-- $v^*Sv=\frac1N\|Xv\|^2$. -/)
  (latexEnv := "lemma")]
theorem posSemidef_sampleCovariance (X : Matrix m n 𝕜) :
    (sampleCovariance X).PosSemidef :=
  (posSemidef_conjTranspose_mul_self X).smul (by positivity)

/-- **Data matrix with independent rows.** The rows of `X` are independent, they have the second
moment matrix `Sig`, and quadratic forms in one row concentrate with constant `K`. The rows need not
be centred or identically distributed. The conditions imply that `P` is a probability measure, that
`Sig` is positive semidefinite if there is at least one row, and that the entries have finite fourth
moments. If there are no rows, only the first of these is asserted. -/
@[blueprint "def:sample-matrix"
  (title := /-- Data matrix with independent rows -/)
  (statement := /-- Let $\Sigma$ be a real or complex $p\times p$ matrix and $K\in\mathbb R$. A random real or complex $N\times p$ matrix $X$ with rows $x_1,\dots,x_N$ is a data matrix with second moment matrix $\Sigma$ and concentration constant $K$ if the rows are independent, $\mathbb E\,\overline{x_{ij}}x_{ik}=\Sigma_{jk}$ for all $i,j,k$, and \[\|x_iAx_i^*-\operatorname{tr}A\Sigma\|_{L^2}\le K\Bigl(\sum_{j,k}|A_{jk}|^2\Bigr)^{1/2}\] for all $i$ and all deterministic matrices $A$ over the same field. -/)]
structure IsSampleMatrix (X : Ω → Matrix m n 𝕜) (Sig : Matrix n n 𝕜) (K : ℝ) (P : Measure Ω) :
    Prop where
  /-- Every entry is measurable. -/
  measurable : ∀ i j, Measurable fun ω ↦ X ω i j
  /-- The rows are independent. -/
  iIndepFun : iIndepFun (fun i ω ↦ X ω i) P
  /-- All rows have the second moment matrix `Sig`. -/
  integral_mul : ∀ i j k, ∫ ω, conj (X ω i j) * X ω i k ∂P = Sig j k
  /-- Quadratic forms in one row concentrate. -/
  eLpNorm_quadratic_le : ∀ i (A : Matrix n n 𝕜),
    eLpNorm (fun ω ↦ X ω i ⬝ᵥ A *ᵥ star (X ω i) - (A * Sig).trace) 2 P ≤
      ENNReal.ofReal (K * √(∑ j, ∑ k, ‖A j k‖ ^ 2))

variable {P : Measure Ω}

omit [Fintype m] [Fintype q] in
/-- The concentration constant may be enlarged. -/
@[blueprint "lem:sample-matrix-mono"
  (title := /-- Data matrices with larger constants -/)
  (statement := /-- If $X$ is a data matrix with constant $K$, \cref{def:sample-matrix}, and $K\le K'$, then it is one with constant $K'$. -/)
  (proof := /-- The right side of the condition on quadratic forms is monotone in $K$. -/)
  (latexEnv := "lemma")]
theorem IsSampleMatrix.mono {X : Ω → Matrix m n 𝕜} {Sig : Matrix n n 𝕜} {K K' : ℝ}
    (h : IsSampleMatrix X Sig K P) (hK : K ≤ K') : IsSampleMatrix X Sig K' P where
  measurable := h.measurable
  iIndepFun := h.iIndepFun
  integral_mul := h.integral_mul
  eLpNorm_quadratic_le i A := (h.eLpNorm_quadratic_le i A).trans (by gcongr)

omit [Fintype q] in
/-- The first two moments of the rows. -/
private theorem integral_conj_mul_eq [DecidableEq q] {Z : q → Ω → 𝕜} (hm : ∀ a, Measurable (Z a))
    (hZ : iIndepFun Z P) (h0 : ∀ a, ∫ ω, Z a ω ∂P = 0) (h1 : ∀ a, ∫ ω, ‖Z a ω‖ ^ 2 ∂P = 1)
    (a b : q) : ∫ ω, conj (Z a ω) * Z b ω ∂P = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab
    simp_rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    rw [integral_ofReal, h1, RCLike.ofReal_one]
  · have h2 : IndepFun (fun ω ↦ conj (Z a ω)) (Z b) P :=
      (hZ.indepFun hab).comp (φ := conj) (ψ := id) RCLike.continuous_conj.measurable measurable_id
    rw [h2.integral_fun_mul_eq_mul_integral
      (RCLike.continuous_conj.measurable.comp (hm a)).aestronglyMeasurable
      (hm b).aestronglyMeasurable, h0, mul_zero]

variable {X : Ω → Matrix m n 𝕜} {Sig : Matrix n n 𝕜} {K : ℝ}

omit [Fintype m] [Fintype q] in
/-- The products of two entries of one row are integrable. -/
@[blueprint "lem:sample-entries-integrable"
  (title := /-- Integrability of products -/)
  (statement := /-- If $X$ is a sample matrix, \cref{def:sample-matrix}, then $\overline{x_{ik}}x_{ij}$ is integrable for all $i,j,k$. -/)
  (proof := /-- It is the quadratic form of a matrix unit, which is square integrable. -/)
  (latexEnv := "lemma")]
theorem IsSampleMatrix.integrable_conj_mul (h : IsSampleMatrix X Sig K P) (i : m) (j k : n) :
    Integrable (fun ω ↦ conj (X ω i k) * X ω i j) P := by
  classical
  have := h.iIndepFun.isProbabilityMeasure
  have h1 := (memLp_of_eLpNorm_le two_ne_zero (h.eLpNorm_quadratic_le i (single j k 1))).add
    (memLp_const (single j k 1 * Sig).trace)
  refine (h1.integrable one_le_two).congr (.of_forall fun ω ↦ ?_)
  have h2 : single j k (1 : 𝕜) *ᵥ star (X ω i) = Pi.single j (conj (X ω i k)) := by
    rw [single_mulVec, one_mul]
    rfl
  simp [h2, dotProduct_single, mul_comm]

omit [Fintype m] in
/-- Linear maps of the observations. -/
@[blueprint "prop:sample-matrix-mul"
  (title := /-- Linear maps of the observations -/)
  (statement := /-- Let $X$ be a sample matrix with covariance matrix $\Sigma$ and constant $K\ge0$, \cref{def:sample-matrix}, and $T$ a deterministic matrix. Then $XT$ is a sample matrix with covariance matrix $T^*\Sigma T$ and constant $K\|T\|^2$. -/)
  (proof := /-- The quadratic form of $xT$ with matrix $A$ is the form of $x$ with matrix $TAT^*$. Use \cref{lem:hs-mul-left,lem:hs-mul-right,lem:sample-entries-integrable}. -/)
  (latexEnv := "proposition")]
theorem IsSampleMatrix.mul_right [DecidableEq q] (h : IsSampleMatrix X Sig K P) (hK : 0 ≤ K)
    (T : Matrix n q 𝕜) :
    IsSampleMatrix (fun ω ↦ X ω * T) (Tᴴ * Sig * T) (K * ‖T‖ ^ 2) P := by
  classical
  have hm := h.measurable
  refine ⟨fun i j ↦ ?_, ?_, fun i j k ↦ ?_, fun i A ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    fun_prop
  · exact h.iIndepFun.comp (fun _ x ↦ x ᵥ* T)
      fun _ ↦ measurable_pi_iff.2 fun j ↦ by simp only [vecMul, dotProduct]; fun_prop
  · have hI (a b : n) := (h.integrable_conj_mul i b a).const_mul (conj (T a j) * T b k)
    have h3 (ω : Ω) : conj ((X ω * T) i j) * (X ω * T) i k =
        ∑ a, ∑ b, conj (T a j) * T b k * (conj (X ω i a) * X ω i b) := by
      simp only [Matrix.mul_apply, map_sum, map_mul, sum_mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    simp_rw [h3]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hI a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hI _ b, integral_const_mul, h.integral_mul]
    simp only [Matrix.mul_apply, sum_mul, conjTranspose_apply, RCLike.star_def]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  · have h1 := h.eLpNorm_quadratic_le i (T * A * Tᴴ)
    have h2 (x : n → 𝕜) : (x ᵥ* T) ⬝ᵥ A *ᵥ star (x ᵥ* T) = x ⬝ᵥ (T * A * Tᴴ) *ᵥ star x := by
      rw [star_vecMul, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]
    have h3 : (A * (Tᴴ * Sig * T)).trace = (T * A * Tᴴ * Sig).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hrw (ω : Ω) : (X ω * T) i = X ω i ᵥ* T := rfl
    simp_rw [hrw, h2, h3]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h8 : ∑ a, ∑ b, ‖(T * A * Tᴴ) a b‖ ^ 2 ≤ (‖T‖ ^ 2) ^ 2 * ∑ j, ∑ k, ‖A j k‖ ^ 2 := by
      have h9 := sum_sum_norm_sq_mul_le_left T (A * Tᴴ)
      have h10 := sum_sum_norm_sq_mul_le_right Tᴴ A
      rw [l2_opNorm_conjTranspose] at h10
      rw [← Matrix.mul_assoc] at h9
      refine h9.trans ((mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq (by ring))
    have h11 := Real.sqrt_le_sqrt h8
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h11
    exact (mul_le_mul_of_nonneg_left h11 hK).trans_eq (by ring)

omit [Fintype m] [Fintype q] in
/-- **Independent entries.** A matrix with independent entries of mean zero, variance one and bounded
fourth moments is a data matrix with second moment matrix `1`. -/
@[blueprint "prop:sample-matrix-iid"
  (title := /-- Independent entries -/)
  (statement := /-- Let $Z$ be a random $N\times p$ matrix with independent entries of mean zero and variance one, and $\|z_{ij}\|_{L^4}\le K$. Then $Z$ is a data matrix, \cref{def:sample-matrix}, with second moment matrix $1$ and concentration constant $96K^2$. -/)
  (proof := /-- The rows are independent by \cref{lem:independent-groups}. The bound for quadratic forms is \cref{thm:quadratic-moment} with $p=1$. -/)
  (latexEnv := "proposition")]
theorem isSampleMatrix_of_iIndepFun [DecidableEq n] {Z : Ω → Matrix m n 𝕜}
    (hm : ∀ i a, Measurable fun ω ↦ Z ω i a)
    (hZ : iIndepFun (fun (p : m × n) ω ↦ Z ω p.1 p.2) P) (h0 : ∀ i a, ∫ ω, Z ω i a ∂P = 0)
    (h1 : ∀ i a, ∫ ω, ‖Z ω i a‖ ^ 2 ∂P = 1) {K : ℝ}
    (h4 : ∀ i a, eLpNorm (fun ω ↦ Z ω i a) 4 P ≤ ENNReal.ofReal K) :
    IsSampleMatrix Z 1 (96 * K ^ 2) P := by
  have := hZ.isProbabilityMeasure
  have hrow (i : m) : iIndepFun (fun a ω ↦ Z ω i a) P :=
    hZ.precomp (g := fun a ↦ (i, a)) (Prod.mk_right_injective i)
  have h2 (i : m) := integral_conj_mul_eq (hm i) (hrow i) (h0 i) (h1 i)
  refine ⟨hm, iIndepFun.curry (X := fun i a ω ↦ Z ω i a) hm
    (hZ.precomp (Equiv.sigmaEquivProd m n).injective), fun i j k ↦ by
      rw [h2 i, Matrix.one_apply], fun i A ↦ ?_⟩
  have hq := iIndepFun.eLpNorm_quadratic_sub_integral_le (p := 1)
    (X := fun a ω ↦ Z ω i a) (Y := fun a ω ↦ conj (Z ω i a)) (σ := fun _ ↦ K) (τ := fun _ ↦ K)
    ((hrow i).comp (fun _ z ↦ (z, conj z)) fun _ ↦
      measurable_id.prodMk RCLike.continuous_conj.measurable) (h0 i)
    (fun a ↦ by rw [integral_conj, h0, map_zero]) one_ne_zero (fun a ↦ by simpa using h4 i a)
    (fun a ↦ (eLpNorm_conj _ _ _).trans_le (by simpa using h4 i a)) A
  have htr : (A * 1).trace = ∑ a, A a a * ∫ ω, Z ω i a * conj (Z ω i a) ∂P := by
    simp_rw [mul_comm (Z _ i _), h2 i]
    simp [Matrix.trace]
  have hrw (ω : Ω) : Z ω i ⬝ᵥ A *ᵥ star (Z ω i) = ∑ a, ∑ b, A a b * Z ω i a * conj (Z ω i b) := by
    simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, RCLike.star_def]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  simp_rw [hrw, htr]
  refine le_trans (by exact_mod_cast hq : _ ≤ ENNReal.ofReal (6 * 16 ^ 1 *
    √(∑ a, ∑ b, ‖A a b‖ ^ 2 * K ^ 2 * K ^ 2))) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h7 : ∑ a, ∑ b, ‖A a b‖ ^ 2 * K ^ 2 * K ^ 2 = (K ^ 2) ^ 2 * ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
    simp_rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  rw [h7, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

omit [Fintype m] in
/-- **Linear images of vectors with independent entries.** If the entries of `Z` are independent with
mean zero, variance one and bounded fourth moments, then `Z T` is a data matrix with second moment
matrix `Tᴴ T`. -/
@[blueprint "thm:sample-matrix-linear"
  (title := /-- Linear images of vectors with independent entries -/)
  (statement := /-- Let $Z$ be a random $N\times q$ matrix with independent entries of mean zero and variance one, and $\|z_{ia}\|_{L^4}\le K$. For every deterministic $q\times p$ matrix $T$ the matrix $ZT$ is a data matrix, \cref{def:sample-matrix}, with second moment matrix $T^*T$ and concentration constant $96K^2\|T\|^2$. -/)
  (proof := /-- \Cref{prop:sample-matrix-iid,prop:sample-matrix-mul}. -/)
  (latexEnv := "theorem")]
theorem isSampleMatrix_mul [DecidableEq n] {Z : Ω → Matrix m q 𝕜}
    (hm : ∀ i a, Measurable fun ω ↦ Z ω i a)
    (hZ : iIndepFun (fun (p : m × q) ω ↦ Z ω p.1 p.2) P) (h0 : ∀ i a, ∫ ω, Z ω i a ∂P = 0)
    (h1 : ∀ i a, ∫ ω, ‖Z ω i a‖ ^ 2 ∂P = 1) {K : ℝ}
    (h4 : ∀ i a, eLpNorm (fun ω ↦ Z ω i a) 4 P ≤ ENNReal.ofReal K) (T : Matrix q n 𝕜) :
    IsSampleMatrix (fun ω ↦ Z ω * T) (Tᴴ * T) (96 * K ^ 2 * ‖T‖ ^ 2) P := by
  classical
  simpa using (isSampleMatrix_of_iIndepFun hm hZ h0 h1 h4).mul_right (by positivity) T

omit [Fintype m] in
/-- The standard model of a sample with population covariance matrix `Sig`: the observations are the
rows of `Z √Sig`, where the entries of `Z` are independent with mean zero, variance one and bounded
fourth moments. -/
@[blueprint "cor:sample-matrix-sqrt"
  (title := /-- Given population covariance matrix -/)
  (statement := /-- In the situation of \cref{thm:sample-matrix-linear} let $q=p$ and let $\Sigma$ be positive semidefinite. Then $Z\Sigma^{1/2}$ is a data matrix, \cref{def:sample-matrix}, with second moment matrix $\Sigma$ and concentration constant $96K^2\|\Sigma\|$. -/)
  (proof := /-- \cref{thm:sample-matrix-linear} with $T=\Sigma^{1/2}$, and $\|\Sigma^{1/2}\|^2=\|\Sigma\|$. -/)
  (latexEnv := "corollary")]
theorem isSampleMatrix_mul_sqrt [DecidableEq n] {Z : Ω → Matrix m n 𝕜}
    (hm : ∀ i a, Measurable fun ω ↦ Z ω i a)
    (hZ : iIndepFun (fun (p : m × n) ω ↦ Z ω p.1 p.2) P) (h0 : ∀ i a, ∫ ω, Z ω i a ∂P = 0)
    (h1 : ∀ i a, ∫ ω, ‖Z ω i a‖ ^ 2 ∂P = 1) {K : ℝ}
    (h4 : ∀ i a, eLpNorm (fun ω ↦ Z ω i a) 4 P ≤ ENNReal.ofReal K) {Sig : Matrix n n 𝕜}
    (hS : Sig.PosSemidef) :
    IsSampleMatrix (fun ω ↦ Z ω * CFC.sqrt Sig) Sig (96 * K ^ 2 * ‖Sig‖) P := by
  have h2 : (CFC.sqrt Sig)ᴴ * CFC.sqrt Sig = Sig := by
    rw [(CFC.sqrt_nonneg Sig).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Sig hS.nonneg]
  have h3 := isSampleMatrix_mul hm hZ h0 h1 h4 (CFC.sqrt Sig)
  rwa [h2, pow_two ‖_‖, ← l2_opNorm_conjTranspose_mul_self, h2] at h3

end RandomMatrix

end
