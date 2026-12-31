/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.OneStep
public import ProbLib.RandomMatrix.DysonBrownian.EigenvalueKernel
public import ProbLib.RandomMatrix.DysonBrownian.Path

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Analysis.TaylorBound
import ProbLib.Probability.Diffusion.Telescoping
import ProbLib.Probability.SmoothTestFunction
import ProbLib.RandomMatrix.DysonBrownian.Existence
import ProbLib.RandomMatrix.DysonBrownian.RadialPart
import ProbLib.RandomMatrix.DysonBrownian.Regularization

/-!
# The eigenvalues of a matrix-valued Brownian motion

Let `β = 1` or `β = 2` and let `X` be the Dyson Brownian motion that starts at a strictly decreasing
vector `x`, that is, the solution of

  `dX_i = √(2 / (β N)) dW_i + N⁻¹ ∑_{j ≠ i} (X_i - X_j)⁻¹ dt`.

We prove that `X` is a Markov process whose transition kernels are those of the ordered eigenvalues of
`A + √t U`, where `U` is a GOE matrix (`β = 1`) or a GUE matrix (`β = 2`). In particular `X t` has the
law of the ordered eigenvalues of `A + √t U` for every Hermitian matrix `A` with the eigenvalues `x`,
which has to be real if `β = 1`. This is Dyson's theorem.

The proof compares the two semigroups on smooth functions of the power sums of the eigenvalues. Over
one time step of length `h` they agree up to `O(h^{3/2})`, by the identity for the radial part of the
Laplacian.

## Main statements

* `RandomMatrix.map_restrict_eq_bind_eigenvalueKernel`: the Markov property with the transition
  kernels of the eigenvalues.
* `RandomMatrix.map_eq_map_sortedEigenvalues_of_isDysonPath`: **Dyson's theorem**.

## References

* F. J. Dyson, *A Brownian-motion model for the eigenvalues of a random matrix*,
  J. Math. Phys. 3 (1962).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.

## Tags

Dyson Brownian motion, eigenvalues, GOE, GUE, Markov property
-/

public section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise NNReal ProbabilityTheory

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {U : Ω' → Matrix n n ℂ} {β : ℝ}

/-! ### Test functions -/

open scoped ContDiff in
/-- Smooth functions of the power sums of the eigenvalues. -/
@[blueprint "lem:spectral-test-functions"
  (title := /-- Smooth functions of the power sums -/)
  (statement := /-- Let $\varphi\in C_c^\infty(\mathbb R\times\mathbb R^m)$ and $F(A)=\varphi\big(\sum_{i,j}|A_{ij}|^2,(\operatorname{Re}\operatorname{tr}A^k)_{k<m}\big)$. Then $F$ is bounded and has a uniform Taylor expansion, \cref{def:taylor-bound}, and $F(A)=\varphi\big(\sum_i\lambda_i^2,(\sum_i\lambda_i^k)_{k<m}\big)$ for Hermitian $A$ with ordered eigenvalues $\lambda$. -/)
  (proof := /-- $F$ is smooth, and its support is compact because of the first variable. Use \cref{lem:taylor-bound-compact,lem:eigenvalue-power-sums}. -/)
  (latexEnv := "lemma")]
private theorem exists_spectral_testFunction {m : ℕ} {φ : ℝ × (Fin m → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ (F : Matrix n n ℂ → ℝ) (F₁ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] ℝ)
      (F₂ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) (C B : ℝ),
      HasTaylorBound F F₁ F₂ C ∧ (∀ A, |F A| ≤ B) ∧ ∀ A : Matrix n n ℂ, A.IsHermitian →
        F A = φ (∑ i, A.sortedEigenvalues i ^ 2, fun k ↦ ∑ i, A.sortedEigenvalues i ^ (k : ℕ)) := by
  set Ψ : Matrix n n ℂ → ℝ × (Fin m → ℝ) := fun A ↦
    (∑ i, ∑ j, ‖A i j‖ ^ 2, fun k ↦ (A ^ (k : ℕ)).trace.re)
  have hentry (i j : n) : ContDiff ℝ ∞ fun A : Matrix n n ℂ ↦ A i j :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Matrix n n ℂ) (F' := ℂ)
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).contDiff
  have hpow (k : ℕ) : ∀ i j, ContDiff ℝ ∞ fun A : Matrix n n ℂ ↦ (A ^ k) i j := by
    induction k with
    | zero => intro i j; simp only [pow_zero]; exact contDiff_const
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact ContDiff.sum fun l _ ↦ (ih i l).mul (hentry l j)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine ContDiff.prodMk (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hentry i j).norm_sq ℝ)
      (contDiff_pi.2 fun k ↦ ?_)
    simp only [trace, diag_apply]
    exact reCLM.contDiff.comp (ContDiff.sum fun i _ ↦ hpow k i i)
  have hF : HasCompactSupport (φ ∘ Ψ) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Matrix n n ℂ) √R) fun A hA ↦ ?_
    by_contra h
    have h₁ : ‖Ψ A‖ ≤ R := hR _ (subset_tsupport _ h)
    refine hA (mem_closedBall_zero_iff.2 ((Matrix.norm_le_iff (Real.sqrt_nonneg R)).2 fun i j ↦ ?_))
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖A i j‖ ^ 2 ≤ ∑ j, ‖A i j‖ ^ 2 :=
          single_le_sum (f := fun j ↦ ‖A i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := single_le_sum (f := fun i ↦ ∑ j, ‖A i j‖ ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ‖(Ψ A).1‖ := le_abs_self _
      _ ≤ R := (norm_fst_le _).trans h₁
  have h3 : ContDiff ℝ 3 (φ ∘ Ψ) := by exact_mod_cast contDiff_infty.1 (hφ.comp hΨ) 3
  obtain ⟨C, F₂, hT⟩ := h3.exists_hasTaylorBound hF
  obtain ⟨B, hB⟩ := hF.exists_bound_of_continuous (hφ.comp hΨ).continuous
  refine ⟨_, _, F₂, C, B, hT, hB, fun A hA ↦ ?_⟩
  simp only [Function.comp_apply, Ψ]
  congr 2
  · rw [hA.sum_sortedEigenvalues_pow, sq, trace, re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, re_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply j i, RCLike.star_def, mul_conj, ofReal_re, normSq_eq_norm_sq]
  · ext k
    exact (hA.sum_sortedEigenvalues_pow k).symm

/-! ### The heat semigroup on test functions -/

section Semigroup

variable {F : Matrix n n ℂ → ℝ} {F₁ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] ℝ}
  {F₂ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ} {C B : ℝ}

/-- The heat semigroup of the matrix-valued Brownian motion applied to `F`: the average of
`F (A + √r U)`. -/
@[blueprint "def:heat-average"
  (title := /-- The heat semigroup on functions of matrices -/)
  (statement := /-- For a function $F$ of matrices and a random matrix $U$ let $G_r(A)=\mathbb EF(A+\sqrt r\,U)$, $r\ge0$. -/)]
private noncomputable def heatAverage (F : Matrix n n ℂ → ℝ) (U : Ω' → Matrix n n ℂ)
    (P' : Measure Ω') (r : ℝ≥0) (A : Matrix n n ℂ) : ℝ :=
  ∫ ω, F (A + √r • U ω) ∂P'

omit [Fintype n] [DecidableEq n] in
/-- Averages of a bounded function are bounded. -/
@[blueprint "lem:heat-average-bounded"
  (title := /-- Averages of a bounded function -/)
  (statement := /-- If $|F|\le B$, then $|G_r|\le B$ for the averages of \cref{def:heat-average}. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem abs_heatAverage_le (hB : ∀ A, |F A| ≤ B) (r : ℝ≥0) (A : Matrix n n ℂ) :
    |heatAverage F U P' r A| ≤ B := by
  simpa [heatAverage] using norm_integral_le_of_norm_le_const (μ := P')
    (f := fun ω ↦ F (A + √r • U ω)) (ae_of_all _ fun ω ↦ hB _)

omit [Fintype n] [DecidableEq n] in
/-- The average at time zero. -/
@[blueprint "lem:heat-average-zero"
  (title := /-- The average at time zero -/)
  (statement := /-- $G_0=F$ for the averages of \cref{def:heat-average}. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem heatAverage_zero (A : Matrix n n ℂ) : heatAverage F U P' 0 A = F A := by
  simp [heatAverage]

/-- The semigroup property on bounded continuous functions. -/
@[blueprint "lem:heat-average-semigroup"
  (title := /-- The semigroup property on functions -/)
  (statement := /-- Let $F$ be bounded and continuous and let $U$ be as in \cref{def:gaussian-ensemble-beta}. If $G_r$ is continuous, then $G_{r+h}(A)=\mathbb EG_r(A+\sqrt h\,U)$ for the averages of \cref{def:heat-average}. -/)
  (proof := /-- Integrate $F$ with respect to the kernels of \cref{thm:matrix-heat-semigroup}. -/)
  (latexEnv := "lemma")]
private theorem heatAverage_add (hU : IsGaussianEnsemble U P' β) (hF : Continuous F)
    (hB : ∀ A, |F A| ≤ B) (r h : ℝ≥0) (hG : Continuous (heatAverage F U P' r))
    (A : Matrix n n ℂ) :
    heatAverage F U P' (r + h) A = ∫ ω, heatAverage F U P' r (A + √h • U ω) ∂P' := by
  have hH := hU.isGaussianHermitian
  have hUm := hH.measurable_matrix
  have hint {K : Matrix n n ℂ → ℝ} (hK : Continuous K) (q : ℝ≥0) (A : Matrix n n ℂ) :
      ∫ M, K M ∂(heatKernel (P'.map U) q A) = ∫ ω, K (A + √q • U ω) ∂P' := by
    have hm : Measurable fun M : Matrix n n ℂ ↦ K (A + √q • M) :=
      hK.measurable.comp (by fun_prop)
    rw [additiveNoiseKernel_apply]
    simp only [one_smul]
    exact (integral_map (Measurable.aemeasurable (by fun_prop)) hK.aestronglyMeasurable).trans
      (integral_map hUm.aemeasurable hm.aestronglyMeasurable)
  have hi : Integrable F ((heatKernel (P'.map U) r ∘ₖ heatKernel (P'.map U) h) A) := by
    rw [hH.heatKernel_comp h r, additiveNoiseKernel_apply]
    exact .of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)
  rw [heatAverage, ← hint hF, add_comm r h, ← hH.heatKernel_comp h r, Kernel.integral_comp hi]
  simp only [hint hF]
  exact hint hG h A

/-- One time step of the matrix-valued Brownian motion. -/
@[blueprint "lem:matrix-one-step"
  (title := /-- One time step of the matrix-valued Brownian motion -/)
  (statement := /-- Let $F$ be bounded with a uniform Taylor expansion with constant $C$, \cref{def:taylor-bound}, let $U$ be as in \cref{def:gaussian-ensemble-beta} and $G_r$ as in \cref{def:heat-average}. Then $G_r$ has a uniform Taylor expansion with constant $C$ and derivatives $G_{r,1},G_{r,2}$, and $|G_{r+h}(A)-G_r(A)-\frac h2\mathbb EG_{r,2}(A)(U,U)|\le C\,\mathbb E\|U\|^3\,h^{3/2}$. -/)
  (proof := /-- The expansion of $G_r$ is \cref{lem:taylor-bound-average}. By \cref{lem:heat-average-semigroup}, $G_{r+h}(A)=\mathbb EG_r(A+\sqrt h\,U)$. Expand $G_r$ at $A$. The first order term vanishes, since $U$ is centred, \cref{lem:gaussian-hermitian-law}, and the second order term is integrable by \cref{lem:gaussian-ensemble-bilinear}. All averages are bounded, \cref{lem:heat-average-bounded}. -/)
  (latexEnv := "lemma")]
private theorem exists_heat_expansion (hU : IsGaussianEnsemble U P' β)
    (hF : HasTaylorBound F F₁ F₂ C) (hB : ∀ A, |F A| ≤ B) (r : ℝ≥0) :
    ∃ G₁ G₂, HasTaylorBound (heatAverage F U P' r) G₁ G₂ C ∧
      ∀ (h : ℝ≥0) A, |heatAverage F U P' (r + h) A - heatAverage F U P' r A -
        h * (2⁻¹ * ∫ ω, G₂ A (U ω) (U ω) ∂P')| ≤ C * (∫ ω, ‖U ω‖ ^ 3 ∂P') * (h * √h) := by
  have hG := hU.isGaussianHermitian
  have hUm := hG.measurable_matrix
  have hUg : HasGaussianLaw U P' := hG.hasGaussianLaw
  obtain ⟨G₁, G₂, hT, -, -⟩ := hF.exists_integral_add (P := P') hB (hUm.const_smul √(r : ℝ))
  replace hT : HasTaylorBound (heatAverage F U P' r) G₁ G₂ C := hT
  refine ⟨G₁, G₂, hT, fun h A ↦ ?_⟩
  rw [heatAverage_add hU hF.continuous hB r h hT.continuous]
  set G := heatAverage F U P' r
  have i₀ : Integrable (fun ω ↦ G (A + √h • U ω)) P' :=
    .of_bound (hT.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ abs_heatAverage_le hB r _)
  have i₂ := (hU.integral_bilinear (G₂ A)).1
  let L := LinearMap.toContinuousLinearMap (G₁ A)
  have hUi := hUg.integrable
  have i₁ : Integrable (fun ω ↦ G₁ A (U ω)) P' := L.integrable_comp hUi
  have z₁ : ∫ ω, G₁ A (U ω) ∂P' = 0 := by
    have h₁ : ∫ ω, U ω ∂P' = 0 := (integral_map hUm.aemeasurable aestronglyMeasurable_id).symm.trans
      hG.isGaussian_map_and_integral.2
    have h₂ : ∫ ω, L (U ω) ∂P' = L (∫ ω, U ω ∂P') := L.integral_comp_comm hUi
    rw [h₁, map_zero] at h₂
    exact h₂
  have hh : √(h : ℝ) * √(h : ℝ) = h := Real.mul_self_sqrt h.coe_nonneg
  have i₃ : Integrable (fun ω ↦ ‖U ω‖ ^ 3) P' := by
    have := hUg.isGaussian_map
    exact (hUg.memLp (p := 3) (by simp)).integrable_norm_pow (by norm_num)
  have e : ∫ ω, G (A + √h • U ω) ∂P' - G A - h * (2⁻¹ * ∫ ω, G₂ A (U ω) (U ω) ∂P') =
      ∫ ω, (G (A + √h • U ω) - G A - G₁ A (√h • U ω) - 2⁻¹ * G₂ A (√h • U ω) (√h • U ω)) ∂P' := by
    have e₁ (ω : Ω') : G₂ A (√h • U ω) (√h • U ω) = h * G₂ A (U ω) (U ω) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, hh]
    simp only [e₁]
    simp only [map_smul, smul_eq_mul]
    have j₁ : Integrable (fun ω ↦ G (A + √h • U ω) - G A) P' := i₀.sub (integrable_const _)
    have j₂ := i₁.const_mul √(h : ℝ)
    have j₁₂ : Integrable (fun ω ↦ G (A + √h • U ω) - G A - √h * G₁ A (U ω)) P' := j₁.sub j₂
    have j₃ := (i₂.const_mul (h : ℝ)).const_mul 2⁻¹
    rw [integral_sub j₁₂ j₃, integral_sub j₁ j₂, integral_sub i₀ (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, z₁, integral_const,
      probReal_univ, one_smul]
    ring
  rw [e]
  calc _ ≤ ∫ ω, C * (h * √h) * ‖U ω‖ ^ 3 ∂P' := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i₃.const_mul _) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (hT.remainder A (√h • U ω)).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_succ, sq, hh]
        ring
    _ = _ := by rw [integral_const_mul]; ring

omit [IsProbabilityMeasure P'] in
/-- Averages of invariant functions are invariant. -/
@[blueprint "lem:heat-average-invariant"
  (title := /-- Averages of invariant functions -/)
  (statement := /-- Let $F$ be continuous with $F(VAV^*)=F(A)$ for all Hermitian $A$ and all unitary $V$, and let $U$ be as in \cref{def:gaussian-ensemble-beta}. Then the averages of \cref{def:heat-average} satisfy $G_r(VAV^*)=G_r(A)$ for all Hermitian $A$ and all unitary $V$, which have to be real if $\beta=1$. -/)
  (proof := /-- $VAV^*+\sqrt r\,U$ has the same law as $V(A+\sqrt r\,U)V^*$ by \cref{lem:gaussian-ensemble-invariance}. -/)
  (latexEnv := "lemma")]
private theorem heatAverage_conj (hU : IsGaussianEnsemble U P' β) (hF : Continuous F)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian → F (V * A * Vᴴ) = F A)
    {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (hVr : β = 1 → ∀ i j, (V i j).im = 0)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ≥0) :
    heatAverage F U P' r (V * A * Vᴴ) = heatAverage F U P' r A := by
  have hG := hU.isGaussianHermitian
  have hUm := hG.measurable_matrix
  have hm : Measurable fun M : Matrix n n ℂ ↦ F (V * A * Vᴴ + √r • M) :=
    hF.measurable.comp (by fun_prop)
  calc _ = ∫ M, F (V * A * Vᴴ + √r • M) ∂(P'.map U) :=
        (integral_map hUm.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ ω, F (V * A * Vᴴ + √r • (V * U ω * Vᴴ)) ∂P' := by
        rw [← hU.map_conj hV hVr]
        exact integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have h := hinv V hV _ (hA.add ((hG.isHermitian ω).smul (.all √(r : ℝ))))
        simp only
        rw [← h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

end Semigroup

/-! ### Comparison of the two semigroups -/

section Comparison

variable [LinearOrder n]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W X Y : ℝ≥0 → Ω → n → ℝ} {x : n → ℝ}
  {F : Matrix n n ℂ → ℝ} {F₁ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] ℝ}
  {F₂ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ} {C B ε : ℝ}

omit [LinearOrder n] in
/-- The restriction of an invariant function to diagonal matrices. -/
@[blueprint "lem:heat-average-diagonal"
  (title := /-- The generators agree -/)
  (statement := /-- Let $F$ have a uniform Taylor expansion with constant $C$, \cref{def:taylor-bound}, let $|F|\le B$, and let $F(VAV^*)=F(A)$ for all Hermitian $A$ and all unitary $V$. Let $U$ be as in \cref{def:gaussian-ensemble-beta} and $g_r(x)=G_r(\operatorname{diag}x)$ with the averages of \cref{def:heat-average}. Then $g_r$ has a uniform Taylor expansion with constant $C$. If the entries of $x$ are distinct, then the generator $L$, \cref{def:additive-generator}, of $g_r$ for the drift of Dyson Brownian motion, \cref{def:dyson-drift}, and noise of strength $c$ with $\frac{c^2}2=\frac1{\beta N}$ satisfies $|g_{r+h}(x)-g_r(x)-h\,L(x)|\le C\,\mathbb E\|U\|^3\,h^{3/2}$. -/)
  (proof := /-- \cref{lem:matrix-one-step,thm:radial-part,lem:heat-average-invariant,lem:taylor-bound-affine}. -/)
  (latexEnv := "lemma")]
private theorem exists_diagonal_expansion (hU : IsGaussianEnsemble U P' β)
    (hF : HasTaylorBound F F₁ F₂ C) (hB : ∀ A, |F A| ≤ B)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian → F (V * A * Vᴴ) = F A)
    {c : ℝ} (hc : c ^ 2 / 2 = (β * Fintype.card n)⁻¹) (r : ℝ≥0) :
    ∃ g₁ g₂, HasTaylorBound
        (fun y : n → ℝ ↦ heatAverage F U P' r (diagonal fun i ↦ (y i : ℂ))) g₁ g₂ C ∧
      ∀ (h : ℝ≥0) (y : n → ℝ), Function.Injective y →
        |heatAverage F U P' (r + h) (diagonal fun i ↦ (y i : ℂ)) -
          heatAverage F U P' r (diagonal fun i ↦ (y i : ℂ)) -
            h * additiveGenerator dysonDrift c g₁ g₂ y| ≤
          C * (∫ ω, ‖U ω‖ ^ 3 ∂P') * (h * √h) := by
  obtain ⟨G₁, G₂, hT, hstep⟩ := exists_heat_expansion hU hF hB r
  let J : (n → ℝ) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun x ↦ diagonal fun i ↦ (x i : ℂ)
      map_add' := fun x y ↦ by rw [diagonal_add]; congr 1; ext i; simp
      map_smul' := fun c x ↦ by rw [← diagonal_smul]; congr 1; ext i; simp }
  have hJ (v : n → ℝ) : J v = diagonal fun i ↦ (v i : ℂ) := rfl
  have hL (v : n → ℝ) : ‖J v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    refine (Matrix.norm_le_iff (norm_nonneg v)).2 fun i j ↦ ?_
    rw [hJ, diagonal_apply]
    split_ifs
    · rw [norm_real]; exact norm_le_pi_norm v i
    · rw [norm_zero]; exact norm_nonneg v
  have hg := hT.comp_affine 0 J le_rfl hL
  simp only [zero_add, one_pow, mul_one] at hg
  refine ⟨_, _, hg, fun h y hy ↦ ?_⟩
  have hgen : additiveGenerator dysonDrift c (fun x ↦ G₁ (J x) ∘ₗ J)
      (fun x ↦ (G₂ (J x)).compl₁₂ J J) y = 2⁻¹ * ∫ ω, G₂ (J y) (U ω) (U ω) ∂P' := by
    have hrad := half_integral_eq_radial hU hT (fun V hV hVr y ↦
      heatAverage_conj hU hF.continuous hinv hV hVr
        (isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _) r) hy
    have hs (i : n) : J (Pi.single i 1) = single i i 1 := by
      ext k l
      simp only [hJ, diagonal_apply, single_apply, Pi.single_apply]
      by_cases hk : k = i
      · subst hk
        by_cases hl : k = l <;> simp [hl]
      · have : ¬(i = k ∧ i = l) := fun h ↦ hk h.1.symm
        simp [hk, this]
    have hb : J (dysonDrift y) = ∑ i, dysonDrift y i • single i i (1 : ℂ) := by
      conv_lhs => rw [show dysonDrift y = ∑ i, dysonDrift y i • Pi.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact sum_congr rfl fun i _ ↦ by rw [map_smul, hs]
    rw [hJ y, hrad, additiveGenerator, hc]
    simp only [LinearMap.comp_apply, LinearMap.compl₁₂_apply, hs, hb, map_sum, map_smul,
      smul_eq_mul]
    rw [add_comm]
    rfl
  rw [hgen]
  exact hstep h _

/-- One time step for the regularised system. -/
@[blueprint "lem:semigroup-comparison-step"
  (title := /-- Comparison over one time step -/)
  (statement := /-- Let $F$, $U$ and $g_r$ be as in \cref{lem:heat-average-diagonal}. Let $Y$ be an adapted continuous solution of the equation with the drift $b^\varepsilon$, \cref{def:regularized-drift}, and noise of strength $c$ with $\frac{c^2}2=\frac1{\beta N}$. There is a constant $D$ such that $|\mathbb E[g_r(Y_{u+h})-g_{r+h}(Y_u);S]|\le Dh^{3/2}$ for $h\le1$, $r,u\ge0$ and every event $S\in\mathcal F_u$ on which the gaps of $Y_u$ are at least $\varepsilon$. -/)
  (proof := /-- On $S$ the drift at time $u$ is the drift of \cref{def:dyson-drift} by \cref{lem:regularized-drift-agrees}. So the first order terms of $\mathbb E[g_r(Y_{u+h})-g_r(Y_u);S]$, \cref{thm:additive-noise-one-step}, and of $g_{r+h}(Y_u)-g_r(Y_u)$, \cref{lem:heat-average-diagonal}, agree. The generator is integrable by \cref{lem:additive-generator-integrable}. The other assumptions are checked in \cref{lem:heat-average-bounded,lem:regularized-drift-bounded,lem:regularized-drift-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem exists_abs_setIntegral_step_le (hU : IsGaussianEnsemble U P' β)
    (hF : HasTaylorBound F F₁ F₂ C) (hB : ∀ A, |F A| ≤ B)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian → F (V * A * Vᴴ) = F A)
    {c : ℝ} (hc : c ^ 2 / 2 = (β * Fintype.card n)⁻¹) (hW : IsAdaptedBrownian W ℱ P) (hε : 0 < ε)
    (hYc : ∀ ω, Continuous (Y · ω)) (hYm : ∀ t, Measurable[ℱ t] (Y t))
    (hY : ∀ ω t, Y t ω = Y 0 ω + c • W t ω +
      ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal ω)) :
    ∃ D, ∀ u r h : ℝ≥0, h ≤ 1 → ∀ S, MeasurableSet[ℱ u] S →
      (∀ ω ∈ S, ∀ i j, i < j → ε ≤ Y u ω i - Y u ω j) →
      |∫ ω in S, (heatAverage F U P' r (diagonal fun i ↦ (Y (u + h) ω i : ℂ)) -
        heatAverage F U P' (r + h) (diagonal fun i ↦ (Y u ω i : ℂ))) ∂P| ≤ D * (h * √h) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift hε
  obtain ⟨D, hD0, hD⟩ := exists_abs_setIntegral_sub_le (hL (ι := n))
    (norm_regularizedDrift_le hε) c C
  set m₃ := ∫ ω, ‖U ω‖ ^ 3 ∂P'
  refine ⟨D + C * m₃, fun u r h hh S hS hgap ↦ ?_⟩
  set g : ℝ≥0 → (n → ℝ) → ℝ := fun r y ↦ heatAverage F U P' r (diagonal fun i ↦ (y i : ℂ))
  obtain ⟨g₁, g₂, hg, hg'⟩ := exists_diagonal_expansion hU hF hB hinv hc r
  have h₂ := (hD hW hYc hYm hY hg u h hh).2 S hS
  have hYu : Measurable (Y u) := (hYm u).mono (ℱ.le u) le_rfl
  have hbd (r v : ℝ≥0) : Integrable (fun ω ↦ g r (Y v ω)) P := by
    obtain ⟨g₁, g₂, hg, -⟩ := exists_diagonal_expansion hU hF hB hinv hc r
    exact .of_bound (hg.continuous.measurable.comp
      ((hYm v).mono (ℱ.le v) le_rfl)).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ abs_heatAverage_le hB _ _)
  have hgi := (integrable_additiveGenerator (P := P) (c := c) (hL (ι := n)).continuous
    (norm_regularizedDrift_le hε) hg hYu).const_mul (h : ℝ)
  set R : Ω → ℝ := fun ω ↦ g (r + h) (Y u ω) - g r (Y u ω) -
    h * additiveGenerator (regularizedDrift ε) c g₁ g₂ (Y u ω)
  have hRi : Integrable R P := ((hbd (r + h) u).sub (hbd r u)).sub hgi
  have hC := hF.nonneg
  have hm₃ : 0 ≤ m₃ := integral_nonneg fun ω ↦ by positivity
  have hR : |∫ ω in S, R ω ∂P| ≤ C * m₃ * (h * √h) := by
    have h₃ := norm_setIntegral_le_of_norm_le_const (μ := P) (s := S) (f := R)
      (C := C * m₃ * (h * √h)) (measure_lt_top _ _) fun ω hω ↦ by
        have hsa : StrictAnti (Y u ω) := fun i j hij ↦ by linarith [hgap ω hω i j hij]
        have := hg' h (Y u ω) hsa.injective
        simp only [R, additiveGenerator, regularizedDrift_eq_dysonDrift hε (hgap ω hω)]
        simp only [additiveGenerator] at this
        exact this
    exact h₃.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have e : ∫ ω in S, (g r (Y (u + h) ω) - g (r + h) (Y u ω)) ∂P =
      (∫ ω in S, (g r (Y (u + h) ω) - g r (Y u ω)) ∂P -
        h * ∫ ω in S, additiveGenerator (regularizedDrift ε) c g₁ g₂ (Y u ω) ∂P) -
        ∫ ω in S, R ω ∂P := by
    have k₁ : Integrable (fun ω ↦ g r (Y (u + h) ω) - g r (Y u ω)) P :=
      (hbd r _).sub (hbd r u)
    have k₂ : Integrable (fun ω ↦ g r (Y (u + h) ω) - g r (Y u ω) -
        h * additiveGenerator (regularizedDrift ε) c g₁ g₂ (Y u ω)) P := k₁.sub hgi
    rw [← integral_const_mul, ← integral_sub k₁.integrableOn hgi.integrableOn,
      ← integral_sub k₂.integrableOn hRi.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [R]
    ring
  refine le_trans (le_of_eq (congrArg abs e)) ?_
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add h₂ hR)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
/-- The event that the gaps are large at the first points of a time grid. -/
@[blueprint "lem:grid-gap-event"
  (title := /-- Large gaps on a time grid -/)
  (statement := /-- Let $Y$ be adapted, $A\in\mathcal F_s$, and let $A_k$ be the part of $A$ where the gaps of $Y$ are at least $\varepsilon$ at the times $s,s+h,\dots,s+kh$. Then $A_k\in\mathcal F_{s+kh}$, and if $kh\le t$, then $\mathbb P(A\setminus A_k)$ is at most the probability that a gap of $Y$ is less than $\varepsilon$ at some time up to $s+t$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem measurableSet_gridGap [Finite n] [IsFiniteMeasure P]
    (hYm : ∀ t, Measurable[ℱ t] (Y t))
    {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (h : ℝ≥0) (k : ℕ) :
    MeasurableSet[ℱ (s + k * h)] {ω | ω ∈ A ∧ ∀ l ≤ k, ∀ i j, i < j →
        ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j} ∧
      ∀ t : ℝ≥0, k * h ≤ t → P.real (A \ {ω | ω ∈ A ∧ ∀ l ≤ k, ∀ i j, i < j →
          ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j}) ≤
        P.real {ω | ∃ u ≤ s + t, ∃ i j, i < j ∧ Y u ω i - Y u ω j < ε} := by
  constructor
  · have : {ω | ω ∈ A ∧ ∀ l ≤ k, ∀ i j, i < j → ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j} =
        A ∩ ⋂ l, ⋂ (_ : l ≤ k), ⋂ i, ⋂ j, ⋂ (_ : i < j),
          {ω | ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j} := by
      ext ω; simp
    rw [this]
    refine (ℱ.mono le_self_add _ hA).inter (.iInter fun l ↦ .iInter fun hl ↦ .iInter fun i ↦
      .iInter fun j ↦ .iInter fun _ ↦ ?_)
    have hYl : Measurable[ℱ (s + k * h)] (Y (s + l * h)) :=
      (hYm _).mono (ℱ.mono (by gcongr)) le_rfl
    have hd : Measurable[ℱ (s + k * h)] fun ω ↦ Y (s + l * h) ω i - Y (s + l * h) ω j :=
      ((measurable_pi_apply i).comp hYl).sub ((measurable_pi_apply j).comp hYl)
    exact hd measurableSet_Ici
  · refine fun t ht ↦ measureReal_mono fun ω hω ↦ ?_
    have h₁ : ¬ ∀ l ≤ k, ∀ i j, i < j → ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j :=
      fun h ↦ hω.2 ⟨hω.1, h⟩
    push Not at h₁
    obtain ⟨l, hl, i, j, hij, hlt⟩ := h₁
    refine ⟨s + l * h, ?_, i, j, hij, hlt⟩
    refine add_le_add le_rfl (le_trans ?_ ht)
    gcongr

omit [Fintype n] [DecidableEq n] in
/-- Adding up the time steps. -/
@[blueprint "lem:semigroup-comparison-grid"
  (title := /-- Adding up the time steps -/)
  (statement := /-- Let $Y$ be adapted, $\varepsilon>0$, and let $g_r$, $r\ge0$, be measurable functions with $|g_r|\le B$ such that $|\mathbb E[g_r(Y_{u+h})-g_{r+h}(Y_u);S]|\le Dh^{3/2}$ for $h\le1$ and every event $S\in\mathcal F_u$ on which the gaps of $Y_u$ are at least $\varepsilon$. Let $p$ be the probability that a gap of $Y$ is less than $\varepsilon$ at some time up to $s+t$. If $mh=t$ and $h\le1$, then $|\mathbb E[g_0(Y_{s+t});A]-\mathbb E[g_t(Y_s);A]|\le tD\sqrt h+4Bp$ for $A\in\mathcal F_s$. -/)
  (proof := /-- Let $Z_k=g_{t-kh}(Y_{s+kh})$ and let $A_k$ be the events of \cref{lem:grid-gap-event}. Then $|\mathbb E[Z_{k+1}-Z_k;A_k]|\le Dh^{3/2}$. Sum up with \cref{lem:stopped-telescoping}. -/)
  (latexEnv := "lemma")]
private theorem abs_setIntegral_sub_le_of_grid [Finite n] {g : ℝ≥0 → (n → ℝ) → ℝ}
    (hgm : ∀ r, Measurable (g r)) (hgB : ∀ r y, |g r y| ≤ B) (hYm : ∀ t, Measurable[ℱ t] (Y t))
    {D : ℝ} (hstep : ∀ u r h : ℝ≥0, h ≤ 1 → ∀ S, MeasurableSet[ℱ u] S →
      (∀ ω ∈ S, ∀ i j, i < j → ε ≤ Y u ω i - Y u ω j) →
        |∫ ω in S, (g r (Y (u + h) ω) - g (r + h) (Y u ω)) ∂P| ≤ D * (h * √h))
    {s t h : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {m : ℕ} (hmh : m * h = t) (h1 : h ≤ 1) :
    |∫ ω in A, g 0 (Y (s + t) ω) ∂P - ∫ ω in A, g t (Y s ω) ∂P| ≤
      t * D * √h + 4 * B * P.real {ω | ∃ u ≤ s + t, ∃ i j, i < j ∧ Y u ω i - Y u ω j < ε} := by
  set p := P.real {ω | ∃ u ≤ s + t, ∃ i j, i < j ∧ Y u ω i - Y u ω j < ε}
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB 0 0)
  set S : ℕ → Set Ω := fun k ↦
    {ω | ω ∈ A ∧ ∀ l ≤ k, ∀ i j, i < j → ε ≤ Y (s + l * h) ω i - Y (s + l * h) ω j}
  have hSm (k : ℕ) : MeasurableSet[ℱ (s + k * h)] (S k) :=
    (measurableSet_gridGap (P := P) hYm hA h k).1
  have hbad {k : ℕ} (hk : k ≤ m) : P.real (A \ S k) ≤ p :=
    (measurableSet_gridGap (P := P) hYm hA h k).2 t (by rw [← hmh]; gcongr)
  have hSa : Antitone S := fun k l hkl ω hω ↦ ⟨hω.1, fun q hq ↦ hω.2 q (hq.trans hkl)⟩
  have hS0 : S 0 ⊆ A := fun ω hω ↦ hω.1
  have hYs (u : ℝ≥0) : Measurable (Y u) := (hYm u).mono (ℱ.le u) le_rfl
  set Z : ℕ → Ω → ℝ := fun k ω ↦ g ((m - k : ℕ) * h) (Y (s + k * h) ω)
  have h₁ := abs_setIntegral_sub_le_of_steps (P := P) (Z := Z)
    (fun k ↦ (hgm _).comp (hYs _)) (B := B) (fun k ω ↦ hgB _ _) (A := S)
    (fun k ↦ ℱ.le _ _ (hSm k)) hSa (ρ := D * (h * √h)) m fun k hk ↦ by
      have e₁ : (((m - k : ℕ) : ℝ≥0)) * h = ((m - (k + 1) : ℕ) : ℝ≥0) * h + h := by
        rw [show m - k = m - (k + 1) + 1 by omega]; push_cast; ring
      have e₂ : s + ((k + 1 : ℕ) : ℝ≥0) * h = s + k * h + h := by push_cast; ring
      simp only [Z, e₁, e₂]
      exact hstep _ _ h h1 _ (hSm k) fun ω hω ↦ hω.2 k le_rfl
  have hZm : Z m = fun ω ↦ g 0 (Y (s + t) ω) := by
    ext ω; simp only [Z, Nat.sub_self, Nat.cast_zero, zero_mul, hmh]
  have hZ0 : Z 0 = fun ω ↦ g t (Y s ω) := by
    ext ω; simp only [Z, Nat.sub_zero, hmh, Nat.cast_zero, zero_mul, add_zero]
  -- replacing `A` by the first event
  have hrep (q : Ω → ℝ) (hq : Measurable q) (hqB : ∀ ω, |q ω| ≤ B) :
      |∫ ω in A, q ω ∂P - ∫ ω in S 0, q ω ∂P| ≤ B * p := by
    have hqi : Integrable q P := .of_bound hq.aestronglyMeasurable B (ae_of_all _ hqB)
    rw [← setIntegral_sdiff (ℱ.le _ _ (hSm 0)) hqi.integrableOn hS0, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (f := q) (C := B) (measure_lt_top _ _)
      fun ω _ ↦ hqB ω).trans ?_
    gcongr
    exact hbad (Nat.zero_le _)
  have h₂ := hrep (Z m) ((hgm _).comp (hYs _)) fun ω ↦ hgB _ _
  have h₃ := hrep (Z 0) ((hgm _).comp (hYs _)) fun ω ↦ hgB _ _
  have h₄ : 2 * B * P.real (S 0 \ S m) ≤ 2 * B * p := by
    gcongr
    exact (measureReal_mono (Set.sdiff_subset_sdiff_left hS0)).trans (hbad le_rfl)
  have h₅ : (m : ℝ) * (D * (h * √h)) = t * D * √h := by
    have : (m : ℝ) * h = t := by exact_mod_cast hmh
    rw [← this]; ring
  rw [h₅] at h₁
  rw [hZm] at h₁ h₂
  rw [hZ0] at h₁ h₃
  rw [abs_le] at *
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- The comparison for the regularised system. -/
@[blueprint "lem:semigroup-comparison"
  (title := /-- Comparison of the semigroups -/)
  (statement := /-- In the situation of \cref{lem:semigroup-comparison-step} let $p$ be the probability that a gap of $Y$ is less than $\varepsilon$ at some time up to $s+t$. Then $|\mathbb E[F(\operatorname{diag}Y_{s+t});A]-\mathbb E[g_t(Y_s);A]|\le4Bp$ for $A\in\mathcal F_s$. -/)
  (proof := /-- Use \cref{lem:semigroup-comparison-grid} with $h=t/m$, \cref{lem:semigroup-comparison-step}, and let $m\to\infty$. The functions $g_r$ are bounded, \cref{lem:heat-average-bounded}, and continuous, \cref{lem:heat-average-diagonal}, and $g_0(x)=F(\operatorname{diag}x)$, \cref{lem:heat-average-zero}. -/)
  (latexEnv := "lemma")]
private theorem abs_setIntegral_sub_le_of_regularized (hU : IsGaussianEnsemble U P' β)
    (hF : HasTaylorBound F F₁ F₂ C) (hB : ∀ A, |F A| ≤ B)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian → F (V * A * Vᴴ) = F A)
    {c : ℝ} (hc : c ^ 2 / 2 = (β * Fintype.card n)⁻¹) (hW : IsAdaptedBrownian W ℱ P) (hε : 0 < ε)
    (hYc : ∀ ω, Continuous (Y · ω)) (hYm : ∀ t, Measurable[ℱ t] (Y t))
    (hY : ∀ ω t, Y t ω = Y 0 ω + c • W t ω + ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal ω))
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    |∫ ω in A, F (diagonal fun i ↦ (Y (s + t) ω i : ℂ)) ∂P -
      ∫ ω in A, heatAverage F U P' t (diagonal fun i ↦ (Y s ω i : ℂ)) ∂P| ≤
      4 * B * P.real {ω | ∃ u ≤ s + t, ∃ i j, i < j ∧ Y u ω i - Y u ω j < ε} := by
  obtain ⟨D, hD⟩ := exists_abs_setIntegral_step_le hU hF hB hinv hc hW hε hYc hYm hY
  set p := P.real {ω | ∃ u ≤ s + t, ∃ i j, i < j ∧ Y u ω i - Y u ω j < ε}
  set g : ℝ≥0 → (n → ℝ) → ℝ := fun r y ↦ heatAverage F U P' r (diagonal fun i ↦ (y i : ℂ))
  have hgm (r : ℝ≥0) : Measurable (g r) := by
    obtain ⟨g₁, g₂, hg, -⟩ := exists_diagonal_expansion hU hF hB hinv hc r
    exact hg.continuous.measurable
  have h₁ : Tendsto (fun m : ℕ ↦ t / (m : ℝ≥0)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat t
  have hlim : Tendsto (fun m : ℕ ↦ t * D * √((t / m : ℝ≥0) : ℝ) + 4 * B * p) atTop
      (𝓝 (t * D * √((0 : ℝ≥0) : ℝ) + 4 * B * p)) :=
    ((((NNReal.continuous_coe.sqrt).tendsto 0).comp h₁).const_mul _).add_const _
  have hev : ∀ᶠ m : ℕ in atTop, |∫ ω in A, g 0 (Y (s + t) ω) ∂P - ∫ ω in A, g t (Y s ω) ∂P| ≤
      t * D * √((t / m : ℝ≥0) : ℝ) + 4 * B * p := by
    filter_upwards [eventually_gt_atTop 0, h₁.eventually_le_const one_pos] with m hm hm1
    have : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
    exact abs_setIntegral_sub_le_of_grid hgm (fun r y ↦ abs_heatAverage_le hB _ _) hYm
      (fun u r h hh S hS hgap ↦ hD u r h hh S hS hgap) hA (by field_simp) hm1
  have h := ge_of_tendsto hlim hev
  simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, zero_add, g, heatAverage_zero] at h
  exact h

/-- The comparison for Dyson Brownian motion. -/
@[blueprint "lem:dyson-semigroup"
  (title := /-- Dyson Brownian motion on invariant functions -/)
  (statement := /-- Let $F$, $U$ and $g_r$ be as in \cref{lem:heat-average-diagonal}. Let $x_1>\dots>x_N$, let $W$ be a Brownian motion, \cref{def:adapted-brownian}, and let $X$ be a process whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$ and noise $\sqrt{2/(\beta N)}\,W$. Then $\mathbb E[F(\operatorname{diag}X_{s+t});A]=\mathbb E[g_t(X_s);A]$ for $A\in\mathcal F_s$. -/)
  (proof := /-- Take $\varepsilon_k$ and $Y^{(k)}$ from \cref{lem:regularized-sequence}. Almost surely $Y^{(k)}=X$ on $[0,s+t]$ for large $k$ by \cref{lem:dyson-path-regularized}, and the bounds of \cref{lem:semigroup-comparison} tend to zero. Pass to the limit by dominated convergence, with \cref{lem:heat-average-bounded,lem:heat-average-zero}. -/)
  (latexEnv := "lemma")]
private theorem setIntegral_eq_of_isDysonPath (hU : IsGaussianEnsemble U P' β)
    (hF : HasTaylorBound F F₁ F₂ C) (hB : ∀ A, |F A| ≤ B)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian → F (V * A * Vᴴ) = F A)
    (hW : IsAdaptedBrownian W ℱ P) (hx : StrictAnti x)
    (hX : ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card n)) • W t ω) (X · ω))
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, F (diagonal fun i ↦ (X (s + t) ω i : ℂ)) ∂P =
      ∫ ω in A, heatAverage F U P' t (diagonal fun i ↦ (X s ω i : ℂ)) ∂P := by
  have hβ : 1 ≤ β := by rcases hU with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  set c := √(2 / (β * Fintype.card n))
  have hc : c ^ 2 / 2 = (β * Fintype.card n)⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hc' : c ^ 2 / 2 ≤ (Fintype.card n : ℝ)⁻¹ := by
    rw [hc, mul_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hβ)
  obtain ⟨ε, Y, hε, -, hεlim, hYc, hYm, hY, hp⟩ := exists_regularized_sequence hW hx hc'
  have hY0 (k : ℕ) (ω : Ω) : Y k 0 ω = x := by simp [hY k ω 0, hW.apply_zero ω]
  -- the regularised solutions agree with `X` for large `k`
  have hagree : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ u ≤ s + t, X u ω = Y k u ω := by
    filter_upwards [hX] with ω hω
    obtain ⟨δ, hδ, h⟩ := hω.exists_forall_eq_regularized hx (by simp [hW.apply_zero ω]) (s + t)
    filter_upwards [hεlim.eventually_le_const hδ] with k hk u hu
    exact (h (ε k) (hε k) hk).2 (Y k · ω) (hYc k ω) (hY k ω) u hu
  have hcomp (k : ℕ) := abs_setIntegral_sub_le_of_regularized hU hF hB hinv hc hW (hε k) (hYc k)
    (hYm k) (fun ω t ↦ by rw [hY0]; exact hY k ω t) s t hA
  -- dominated convergence
  have hdom (r : ℝ≥0) {u : ℝ≥0} (hu : u ≤ s + t) :
      Tendsto (fun k ↦ ∫ ω in A, heatAverage F U P' r (diagonal fun i ↦ (Y k u ω i : ℂ)) ∂P) atTop
        (𝓝 (∫ ω in A, heatAverage F U P' r (diagonal fun i ↦ (X u ω i : ℂ)) ∂P)) := by
    obtain ⟨g₁, g₂, hg, -⟩ := exists_diagonal_expansion hU hF hB hinv hc r
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun k ↦
      (hg.continuous.measurable.comp ((hYm k u).mono (ℱ.le u) le_rfl)).aestronglyMeasurable)
      (integrable_const B) (fun k ↦ ae_of_all _ fun ω ↦ abs_heatAverage_le hB _ _) ?_
    filter_upwards [ae_restrict_of_ae hagree] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with k hk
    rw [hk u hu]
  have h₁ := hdom 0 (le_refl (s + t))
  simp only [heatAverage_zero] at h₁
  have h₃ := le_of_tendsto_of_tendsto ((h₁.sub (hdom t (le_self_add : s ≤ s + t))).abs)
    ((hp (s + t)).const_mul (4 * B)) (.of_forall hcomp)
  rw [mul_zero] at h₃
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h₃ (abs_nonneg _)))

/-! ### Dyson's theorem -/

omit [LinearOrder n] in
/-- Integrals with respect to a mixture of the transition kernels. -/
@[blueprint "lem:eigenvalue-kernel-integral"
  (title := /-- Integrals of the transition kernels -/)
  (statement := /-- Let $U$ be as in \cref{def:gaussian-ensemble-beta}, let $Z$ be a random vector, $\rho$ the law of the ordered eigenvalues of $\operatorname{diag}(Z)$, and let $q$ be bounded and measurable. Then $\int q\,d(\rho\kappa_{1,b})=\mathbb E\,\mathbb E'q(\lambda(\operatorname{diag}(Z)+bU))$ with the kernels of \cref{def:eigenvalue-kernel}. Moreover, $\rho\kappa_{1,b}$ is supported by the decreasing vectors. Here $\lambda$ is the vector of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- \cref{thm:eigenvalue-kernel-intertwining,lem:eigenvalue-kernel-markov,lem:eigenvalue-kernel-apply}. -/)
  (latexEnv := "lemma")]
private theorem integral_bind_eigenvalueKernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : IsGaussianEnsemble U P' β) {Z : Ω → n → ℝ}
    (hZ : Measurable Z) (b : ℝ) :
    (∀ᵐ v ∂(P.map fun ω ↦ (diagonal fun i ↦ (Z ω i : ℂ)).sortedEigenvalues).bind
      (eigenvalueKernel U P' 1 b), Antitone v) ∧
    ∀ {q : (Fin (Fintype.card n) → ℝ) → ℝ} {B : ℝ}, Measurable q → (∀ v, |q v| ≤ B) →
      ∫ v, q v ∂((P.map fun ω ↦ (diagonal fun i ↦ (Z ω i : ℂ)).sortedEigenvalues).bind
        (eigenvalueKernel U P' 1 b)) =
        ∫ ω, ∫ ω', q ((diagonal fun i ↦ (Z ω i : ℂ)) + b • U ω').sortedEigenvalues ∂P' ∂P := by
  have hUm := hU.isGaussianHermitian.measurable_matrix
  have : IsMarkovKernel (eigenvalueKernel U P' 1 b) := isMarkovKernel_eigenvalueKernel hUm _ _
  have hlm : Measurable fun ω ↦ (diagonal fun i ↦ (Z ω i : ℂ)).sortedEigenvalues :=
    measurable_sortedEigenvalues.comp (measurable_diagonal_ofReal.comp hZ)
  set ρ := P.map fun ω ↦ (diagonal fun i ↦ (Z ω i : ℂ)).sortedEigenvalues
  set κ := eigenvalueKernel U P' 1 b
  constructor
  · have hS : MeasurableSet {v : Fin (Fintype.card n) → ℝ | Antitone v} :=
      isClosed_antitone.measurableSet
    rw [ae_iff]
    change (ρ.bind κ) {v | Antitone v}ᶜ = 0
    rw [Measure.bind_apply hS.compl (Kernel.aemeasurable _), lintegral_eq_zero_iff'
      (Kernel.measurable_coe _ hS.compl).aemeasurable]
    refine ae_of_all _ fun v ↦ ?_
    simp only [κ, Pi.zero_apply]
    rw [eigenvalueKernel_apply hUm]
    exact ae_iff.1 ((ae_map_iff (measurable_sortedEigenvalues.comp (by fun_prop)).aemeasurable
      hS).2 (ae_of_all _ fun ω ↦ sortedEigenvalues_antitone _))
  · intro q B hq hqB
    have hbind : ρ.bind κ = (κ ∘ₖ Kernel.const Unit ρ) () := by
      rw [Kernel.comp_apply, Kernel.const_apply]
    have hi : Integrable q ((κ ∘ₖ Kernel.const Unit ρ) ()) :=
      .of_bound hq.aestronglyMeasurable B (ae_of_all _ hqB)
    have hi' := hi.integral_comp.aestronglyMeasurable
    rw [Kernel.const_apply] at hi'
    rw [hbind, Kernel.integral_comp hi, Kernel.const_apply, integral_map hlm.aemeasurable hi']
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hker := hU.map_sortedEigenvalues_eq (A := diagonal fun i ↦ (Z ω i : ℂ))
      (isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _)
      (fun _ i j ↦ by rw [diagonal_apply]; split_ifs <;> simp) 1 b
    simp only [one_smul] at hker
    have hm : Measurable fun ω' ↦
        ((diagonal fun i ↦ (Z ω i : ℂ)) + b • U ω').sortedEigenvalues :=
      measurable_sortedEigenvalues.comp (by fun_prop)
    simp only [κ]
    rw [← hker, integral_map hm.aemeasurable hq.aestronglyMeasurable]

/-- The Markov property for the eigenvalues of the diagonal matrix with entries `X t`. -/
@[blueprint "lem:dyson-markov-diagonal"
  (title := /-- Markov property for the diagonal matrix -/)
  (statement := /-- Let $U$ be as in \cref{def:gaussian-ensemble-beta}, let $W$ be a Brownian motion, \cref{def:adapted-brownian}, let $x_1>\dots>x_N$, and let $X$ be a process whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$ and noise $\sqrt{2/(\beta N)}\,W$. Let $\Lambda_t$ be the vector of the ordered eigenvalues, \cref{def:sorted-eigenvalues}, of $\operatorname{diag}(X_t)$. Then $\mathbb P(\Lambda_{s+t}\in\cdot,A)=\int\mathbb P(\Lambda_s\in dv,A)\,\kappa_{1,\sqrt t}(v,\cdot)$ for $A\in\mathcal F_s$, with the kernels of \cref{def:eigenvalue-kernel}. -/)
  (proof := /-- By \cref{lem:law-of-power-sums,lem:smooth-functions-determine} it suffices to compare the integrals of the functions $\varphi(\sum_i\lambda_i^2,(\sum_i\lambda_i^k)_k)$ with $\varphi\in C_c^\infty$. By \cref{lem:spectral-test-functions} these are functions $F$ of matrices as in \cref{lem:dyson-semigroup}, and they are invariant by \cref{lem:sorted-eigenvalues-conjugation}. The integral with the kernel is computed in \cref{lem:eigenvalue-kernel-integral}. -/)
  (latexEnv := "lemma")]
private theorem map_restrict_sortedEigenvalues_eq_bind (hU : IsGaussianEnsemble U P' β)
    (hW : IsAdaptedBrownian W ℱ P) (hx : StrictAnti x) (hXm : ∀ t, Measurable (X t))
    (hX : ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card n)) • W t ω) (X · ω))
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω ↦ (diagonal fun i ↦ (X (s + t) ω i : ℂ)).sortedEigenvalues) =
      ((P.restrict A).map fun ω ↦ (diagonal fun i ↦ (X s ω i : ℂ)).sortedEigenvalues).bind
        (eigenvalueKernel U P' 1 √t) := by
  have hG := hU.isGaussianHermitian
  have : IsMarkovKernel (eigenvalueKernel U P' 1 √t) :=
    isMarkovKernel_eigenvalueKernel hG.measurable_matrix _ _
  have hlm (u : ℝ≥0) : Measurable fun ω ↦ (diagonal fun i ↦ (X u ω i : ℂ)).sortedEigenvalues :=
    measurable_sortedEigenvalues.comp (measurable_diagonal_ofReal.comp (hXm u))
  have hdiag (y : n → ℝ) : (diagonal fun i ↦ (y i : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
  obtain ⟨hanti, hint⟩ := integral_bind_eigenvalueKernel (P := P.restrict A) hU (hXm s) √t
  set N := Fintype.card n
  set θ : (Fin N → ℝ) → ℝ × (Fin (2 * N + 1) → ℝ) := fun v ↦
    (∑ i, v i ^ 2, fun k ↦ ∑ i, v i ^ (k : ℕ))
  have hθ : Measurable θ := by fun_prop
  set ρ := (P.restrict A).map fun ω ↦ (diagonal fun i ↦ (X s ω i : ℂ)).sortedEigenvalues
  set κ := eigenvalueKernel U P' 1 √t
  have hρfin : IsFiniteMeasure (ρ.bind κ) := by
    rw [show ρ.bind κ = (κ ∘ₖ Kernel.const Unit ρ) () by rw [Kernel.comp_apply, Kernel.const_apply]]
    infer_instance
  refine Measure.ext_of_map_sum_pow_eq ((ae_map_iff (hlm _).aemeasurable
    isClosed_antitone.measurableSet).2 (ae_of_all _ fun ω ↦ sortedEigenvalues_antitone _)) hanti ?_
  have key : ((P.restrict A).map fun ω ↦
      (diagonal fun i ↦ (X (s + t) ω i : ℂ)).sortedEigenvalues).map θ = (ρ.bind κ).map θ := by
    refine Measure.ext_of_forall_integral_contDiff ?_ fun φ hφ hc ↦ ?_
    · rw [Measure.map_apply hθ .univ, Measure.map_apply hθ .univ, Set.preimage_univ,
        Measure.map_apply (hlm _) .univ, Measure.bind_apply .univ (Kernel.aemeasurable _)]
      simp only [measure_univ, lintegral_const, one_mul, Set.preimage_univ]
      rw [Measure.map_apply (hlm _) .univ, Set.preimage_univ]
    obtain ⟨F, F₁, F₂, C, B, hF, hB, hFφ⟩ := exists_spectral_testFunction (n := n) hφ hc
    have hinv : ∀ V ∈ unitaryGroup n ℂ, ∀ A : Matrix n n ℂ, A.IsHermitian →
        F (V * A * Vᴴ) = F A := fun V hV A hA ↦ by
      rw [hFφ _ (isHermitian_mul_mul_conjTranspose V hA), hFφ A hA,
        sortedEigenvalues_conj (mem_unitaryGroup_iff'.1 hV) hA]
    have hφθ : Measurable fun v ↦ φ (θ v) := hφ.continuous.measurable.comp hθ
    obtain ⟨B', hB'⟩ := hc.exists_bound_of_continuous hφ.continuous
    rw [integral_map hθ.aemeasurable hφ.continuous.aestronglyMeasurable,
      integral_map (hlm _).aemeasurable hφθ.aestronglyMeasurable,
      integral_map hθ.aemeasurable hφ.continuous.aestronglyMeasurable,
      hint hφθ (B := B') fun v ↦ hB' _]
    refine Eq.trans ?_ ((setIntegral_eq_of_isDysonPath hU hF hB hinv hW hx hX s t hA).trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ (hFφ _ (hdiag _)).symm)
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ hFφ _
        ((hdiag _).add ((hG.isHermitian ω').smul (.all _)))))
  have h := congrArg (Measure.map Prod.snd) key
  rwa [Measure.map_map measurable_snd hθ, Measure.map_map measurable_snd hθ] at h

/-- **Dyson Brownian motion is a Markov process with the transition kernels of the eigenvalues of a
matrix-valued Brownian motion.** For every event `A` of the past of `s`, the law of `X (s + t)` on `A`
is obtained from the law of `X s` on `A` by the kernel of the eigenvalues of `diag(v) + √t U`. Here `U`
is a GOE matrix (`β = 1`) or a GUE matrix (`β = 2`), and the coordinates of `X s` and `X (s + t)` are
enumerated in the order of the index set by `monoEquivOfFin`. -/
@[blueprint "thm:dyson-markov"
  (title := /-- Markov property and transition kernels -/)
  (statement := /-- Let $U$ be a GOE matrix ($\beta=1$) or a GUE matrix ($\beta=2$), \cref{def:gaussian-ensemble-beta}. Let $W$ be a Brownian motion for $(\mathcal F_t)$, \cref{def:adapted-brownian}, let $x_1>\dots>x_N$, and let $X$ be a process whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$ and noise $\sqrt{2/(\beta N)}\,W$. Then $\mathbb P(X_{s+t}\in\cdot,A)=\int\mathbb P(X_s\in dv,A)\,\kappa_{1,\sqrt t}(v,\cdot)$ for all $s,t\ge0$ and $A\in\mathcal F_s$, where $\kappa_{1,\sqrt t}(v,\cdot)$, \cref{def:eigenvalue-kernel}, is the law of the ordered eigenvalues, \cref{def:sorted-eigenvalues}, of $\operatorname{diag}(v)+\sqrt t\,U$. -/)
  (proof := /-- Almost surely $X_t$ is strictly decreasing for all $t$, \cref{lem:dyson-path-strictly-decreasing}, so it is the vector of the ordered eigenvalues of $\operatorname{diag}(X_t)$, \cref{lem:diagonal-eigenvalues-decreasing}. Use \cref{lem:dyson-markov-diagonal}. -/)
  (latexEnv := "theorem")]
theorem map_restrict_eq_bind_eigenvalueKernel (hU : IsGaussianEnsemble U P' β)
    (hW : IsAdaptedBrownian W ℱ P) (hx : StrictAnti x) (hXm : ∀ t, Measurable (X t))
    (hX : ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card n)) • W t ω) (X · ω))
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω k ↦ X (s + t) ω (monoEquivOfFin n rfl k)) =
      ((P.restrict A).map fun ω k ↦ X s ω (monoEquivOfFin n rfl k)).bind
        (eigenvalueKernel U P' 1 √t) := by
  have h (u : ℝ≥0) : (fun ω k ↦ X u ω (monoEquivOfFin n rfl k)) =ᵐ[P.restrict A]
      fun ω ↦ (diagonal fun i ↦ (X u ω i : ℂ)).sortedEigenvalues := by
    filter_upwards [ae_restrict_of_ae hX] with ω hω
    exact (sortedEigenvalues_diagonal_ofReal
      (hω.strictAnti_apply hx (by simp [hW.apply_zero ω]) u).antitone).symm
  rw [Measure.map_congr (h _), Measure.map_congr (h _)]
  exact map_restrict_sortedEigenvalues_eq_bind hU hW hx hXm hX s t hA

/-- **Dyson's theorem.** Let `A` be a Hermitian matrix with the distinct eigenvalues `x i`, and real if
`β = 1`. The Dyson Brownian motion `X t` that starts at `x` has the law of the ordered eigenvalues of
`A + √t U`, where `U` is a GOE matrix (`β = 1`) or a GUE matrix (`β = 2`). The map `monoEquivOfFin`
enumerates the index set of `X t` in its order. -/
@[blueprint "thm:dyson"
  (title := /-- Dyson's theorem -/)
  (statement := /-- Let $U$ be a GOE matrix ($\beta=1$) or a GUE matrix ($\beta=2$), \cref{def:gaussian-ensemble-beta}, and let $A$ be Hermitian with ordered eigenvalues, \cref{def:sorted-eigenvalues}, $x_1>\dots>x_N$, and real if $\beta=1$. Let $X$ be a process whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$ and noise $\sqrt{2/(\beta N)}\,W$, where $W$ is a Brownian motion, \cref{def:adapted-brownian}. Then $X_t$ has the law of the ordered eigenvalues of $A+\sqrt t\,U$ for every $t\ge0$. -/)
  (proof := /-- \cref{thm:dyson-markov} with $s=0$ and the full event, and \cref{thm:eigenvalue-kernel-intertwining}. The initial value is \cref{lem:dyson-path-zero}. -/)
  (latexEnv := "theorem")]
theorem map_eq_map_sortedEigenvalues_of_isDysonPath (hU : IsGaussianEnsemble U P' β)
    (hW : IsAdaptedBrownian W ℱ P) (hx : StrictAnti x) (hXm : ∀ t, Measurable (X t))
    (hX : ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card n)) • W t ω) (X · ω))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hAr : β = 1 → ∀ i j, (A i j).im = 0)
    (hAx : ∀ i, x i = A.sortedEigenvalues ((monoEquivOfFin n rfl).symm i)) (t : ℝ≥0) :
    P.map (X t) = P'.map fun ω i ↦
      (A + √t • U ω).sortedEigenvalues ((monoEquivOfFin n rfl).symm i) := by
  set e := monoEquivOfFin n rfl
  have hXe : Measurable fun ω k ↦ X t ω (e k) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply _).comp (hXm t)
  have hUe : Measurable fun ω ↦ (A + √t • U ω).sortedEigenvalues :=
    have hUm := hU.isGaussianHermitian.measurable_matrix
    measurable_sortedEigenvalues.comp (by fun_prop)
  have hr : Measurable fun (v : Fin (Fintype.card n) → ℝ) i ↦ v (e.symm i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have key : P.map (fun ω k ↦ X t ω (e k)) = P'.map fun ω ↦ (A + √t • U ω).sortedEigenvalues := by
    have h := map_restrict_eq_bind_eigenvalueKernel hU hW hx hXm hX 0 t (A := Set.univ) .univ
    rw [Measure.restrict_univ, zero_add] at h
    have h0 : (fun ω k ↦ X 0 ω (e k)) =ᵐ[P] fun _ ↦ A.sortedEigenvalues := by
      filter_upwards [hX] with ω hω
      ext k
      simp [hω.apply_zero, hW.apply_zero ω, hAx, e]
    rw [h, Measure.map_congr h0, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_bind (Kernel.measurable _), ← hU.map_sortedEigenvalues_eq hA hAr]
    simp only [one_smul]
  have h := congrArg (Measure.map fun (v : Fin (Fintype.card n) → ℝ) i ↦ v (e.symm i)) key
  rw [Measure.map_map hr hXe, Measure.map_map hr hUe] at h
  simpa only [Function.comp_def, OrderIso.apply_symm_apply] using h

end Comparison

end RandomMatrix
