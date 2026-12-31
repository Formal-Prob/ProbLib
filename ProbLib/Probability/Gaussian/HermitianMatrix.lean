/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Architect
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Gaussian.IntegrationByParts

/-!
# Gaussian Hermitian matrices

Let `X` be a random Hermitian matrix whose law is a centred Gaussian measure on the real vector
space of complex matrices. Its law is determined by the second moments `𝔼[X i j * X k l]`, and
integration by parts takes the form

`𝔼[X a b • f X] = ∑ k, ∑ l, 𝔼[X a b * X k l] • 𝔼[∂ₖₗ f X]`.

Here `f` is a function on matrices that is differentiable over `ℝ` at the Hermitian matrices, and
`∂ₖₗ f` is its derivative in the entry `(k, l)`: the complex-linear extension of the real derivative
on Hermitian matrices, applied to the matrix unit `Eₖₗ`. For a function that is differentiable over
`ℂ`, such as an entry of a resolvent, it is the ordinary derivative in the direction `Eₖₗ`.

No norm on matrices is used in the statements; differentiability refers to the entrywise topology.

## Main definitions

* `Matrix.entryDeriv`: the derivative of a function of a Hermitian matrix in one entry.

## Main statements

* `Matrix.entryDeriv_of_differentiableAt`, `Matrix.entryDeriv_star`: the entry derivative of a
  complex-differentiable function and of a complex conjugate.
* `Matrix.exists_differentiable_eqOn_isHermitian`: extension from the Hermitian matrices.
* `ProbabilityTheory.HasGaussianLaw.integral_apply_smul_matrix`: integration by parts.
* `ProbabilityTheory.HasGaussianLaw.map_eq_of_integral_mul_eq`: the second moments determine the
  law.

## Tags

Gaussian measure, Hermitian matrix, integration by parts, random matrix
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Matrix

variable {n F : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivative in the entry `(i, j)` of a function `f` of a Hermitian matrix. The matrix unit is
`Eᵢⱼ = S + I • T` with the Hermitian matrices `S = (Eᵢⱼ + Eⱼᵢ) / 2` and `T = (Eᵢⱼ - Eⱼᵢ) / (2 I)`,
and `entryDeriv f A i j = f' A S + I • f' A T`, where `f' A` is the derivative over `ℝ`. Only
derivatives in Hermitian directions enter. It is `0` if `f` is not differentiable over `ℝ` at `A`.
-/
@[blueprint "def:entry-derivative"
  (title := /-- Derivative in a matrix entry -/)
  (statement := /-- Let $f$ be a map from complex $n\times n$ matrices to a complex Banach space, differentiable over $\mathbb R$ at $A$. Write the matrix unit as $E_{ij}=S+\mathrm iT$ with $S=\frac12(E_{ij}+E_{ji})$ and $T=\frac1{2\mathrm i}(E_{ij}-E_{ji})$, which are Hermitian. Then $\partial_{ij}f(A)=f'(A)S+\mathrm i\,f'(A)T$. -/)]
noncomputable def entryDeriv (f : Matrix n n ℂ → F) (A : Matrix n n ℂ) (i j : n) : F :=
  fderiv ℝ f A ((2⁻¹ : ℂ) • (single i j 1 + single j i 1)) +
    I • fderiv ℝ f A ((-(I / 2)) • (single i j 1 - single j i 1))

omit [Fintype n] [DecidableEq n] in
/-- The real derivative of a function that is differentiable over `ℂ`, for the entrywise topology.
-/
@[blueprint "lem:matrix-restrict-scalars"
  (title := /-- Real derivative of a holomorphic function -/)
  (statement := /-- If a map from complex $n\times n$ matrices to a complex Banach space is differentiable over $\mathbb C$ at $A$, then its derivative over $\mathbb R$ at $A$ is its derivative over $\mathbb C$. -/)
  (proof := /-- The topology on matrices is that of the entrywise supremum norm. For normed spaces the statement is known. -/)
  (latexEnv := "lemma")]
private theorem fderiv_restrictScalars_real [Finite n] {f : Matrix n n ℂ → F} {A : Matrix n n ℂ}
    (hf : DifferentiableAt ℂ f A) : fderiv ℝ f A = (fderiv ℂ f A).restrictScalars ℝ := by
  have := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℂ (Matrix n n ℂ) := Matrix.normedSpace
  exact (HasFDerivAt.restrictScalars (E := Matrix n n ℂ) ℝ hf.hasFDerivAt).fderiv

omit [Fintype n] in
/-- For a function that is differentiable over `ℂ`, the entry derivative is the derivative in the
direction of the matrix unit. -/
@[blueprint "lem:entry-derivative-holomorphic"
  (title := /-- Entry derivative of a holomorphic function -/)
  (statement := /-- If $f$ is differentiable over $\mathbb C$ at $A$, then $\partial_{ij}f(A)=f'(A)E_{ij}$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The derivative is complex linear and $E_{ij}=S+\mathrm iT$. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_of_differentiableAt [Finite n] {f : Matrix n n ℂ → F} {A : Matrix n n ℂ}
    (hf : DifferentiableAt ℂ f A) (i j : n) : entryDeriv f A i j = fderiv ℂ f A (single i j 1) := by
  have h : fderiv ℝ f A = (fderiv ℂ f A).restrictScalars ℝ :=
    fderiv_restrictScalars_real hf
  rw [entryDeriv, h]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [← map_smul, ← map_add]
  congr 1
  rw [smul_smul, show I * -(I / 2) = 2⁻¹ by
    linear_combination (-(2 : ℂ)⁻¹) * I_mul_I]
  module

omit [Fintype n] in
/-- The entry derivative of the complex conjugate of `f` is the conjugate of the entry derivative in
the transposed entry. -/
@[blueprint "lem:entry-derivative-conj"
  (title := /-- Entry derivative of a complex conjugate -/)
  (statement := /-- If $f$ is complex valued and differentiable over $\mathbb R$ at $A$, then $\partial_{ij}\bar f(A)=\overline{\partial_{ji}f(A)}$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- Exchanging $i$ and $j$ fixes $S$ and changes the sign of $T$. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_star [Finite n] {f : Matrix n n ℂ → ℂ} {A : Matrix n n ℂ}
    (hf : DifferentiableAt ℝ f A)
    (i j : n) : entryDeriv (fun B ↦ conj (f B)) A i j = conj (entryDeriv f A j i) := by
  have := Fintype.ofFinite n
  have h (B : Matrix n n ℂ) : fderiv ℝ (fun B ↦ conj (f B)) A B = conj (fderiv ℝ f A B) := by
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    have hc : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ ↦ conj z) (conjCLE : ℂ →L[ℝ] ℂ) (f A) :=
      conjCLE.hasFDerivAt
    exact congrArg (fun T : Matrix n n ℂ →L[ℝ] ℂ ↦ T B)
      (HasFDerivAt.comp (E := Matrix n n ℂ) A hc hf.hasFDerivAt).fderiv
  rw [entryDeriv, entryDeriv, h, h, map_add, add_comm (single j i 1), smul_eq_mul, smul_eq_mul,
    map_mul, conj_I, ← neg_sub (single j i 1 : Matrix n n ℂ), smul_neg, map_neg, map_neg]
  ring

omit [DecidableEq n] in
/-- The Hermitian part, as a continuous real-linear map. It does not increase the Hilbert–Schmidt
norm. -/
-- leanbrowse: supporting = hermitian part
@[blueprint "lem:hermitian-part-map"
  (title := /-- Hermitian part -/)
  (statement := /-- There is a continuous real-linear map $L$ on complex $n\times n$ matrices such that $L(A)$ is Hermitian, $L(A)=A$ if $A$ is Hermitian, and $\sum_{ij}|L(A)_{ij}|^2\le\sum_{ij}|A_{ij}|^2$. -/)
  (proof := /-- Take $L(A)=\frac12(A+A^*)$. The last claim is $|\frac12(a+\bar b)|^2\le\frac12(|a|^2+|b|^2)$, summed over all entries. -/)
  (latexEnv := "lemma")]
theorem exists_continuousLinearMap_hermitianPart :
    ∃ L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ, (∀ A, (L A).IsHermitian) ∧
      (∀ A : Matrix n n ℂ, A.IsHermitian → L A = A) ∧
      ∀ A, ∑ i, ∑ j, ‖L A i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  refine ⟨⟨⟨⟨fun A ↦ (2⁻¹ : ℝ) • (A + Aᴴ), fun A B ↦ ?_⟩, fun c A ↦ ?_⟩, ?_⟩, fun A ↦ ?_,
    fun A hA ↦ ?_, fun A ↦ ?_⟩
  · rw [conjTranspose_add]; module
  · simp only [conjTranspose_smul, star_trivial, RingHom.id_apply]; module
  · exact (continuous_id.add (continuous_id (X := Matrix n n ℂ)).matrix_conjTranspose).const_smul
      (2⁻¹ : ℝ)
  · exact (isHermitian_add_transpose_self A).smul (star_trivial (2⁻¹ : ℝ))
  · change (2⁻¹ : ℝ) • (A + Aᴴ) = A
    rw [hA.eq]; module
  · have h (i j : n) : ‖((2⁻¹ : ℝ) • (A + Aᴴ)) i j‖ ^ 2 ≤ (‖A i j‖ ^ 2 + ‖A j i‖ ^ 2) / 2 := by
      have h := norm_add_le (A i j) (Aᴴ i j)
      rw [conjTranspose_apply, norm_star] at h
      rw [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, norm_smul,
        Real.norm_of_nonneg (by norm_num), mul_pow]
      nlinarith [norm_nonneg (A i j + star (A j i)), sq_nonneg (‖A i j‖ - ‖A j i‖)]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans_eq ?_
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ ‖A j i‖ ^ 2)]
    ring

omit [Fintype n] in
/-- A function that is differentiable at the Hermitian matrices agrees there, together with its
entry derivatives, with a function that is differentiable everywhere. -/
-- leanbrowse: supporting = extension from the hermitian matrices
@[blueprint "lem:entry-derivative-hermitian-part"
  (title := /-- Differentiability at Hermitian matrices suffices -/)
  (statement := /-- Let $f$ be a map from complex $n\times n$ matrices to a complex Banach space that is real-differentiable at every Hermitian matrix. There is an everywhere real-differentiable $g$ such that $g(A)=f(A)$ and $\partial_{ij}g(A)=\partial_{ij}f(A)$, \cref{def:entry-derivative}, for all Hermitian $A$ and all $i,j$. -/)
  (proof := /-- Take $g=f\circ L$ with $L$ from \cref{lem:hermitian-part-map}. The entry derivatives use Hermitian directions only. -/)
  (latexEnv := "lemma")]
theorem exists_differentiable_eqOn_isHermitian [Finite n] {f : Matrix n n ℂ → F}
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A) :
    ∃ g : Matrix n n ℂ → F, Differentiable ℝ g ∧ ∀ A : Matrix n n ℂ, A.IsHermitian →
      g A = f A ∧ ∀ i j, entryDeriv g A i j = entryDeriv f A i j := by
  have := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  obtain ⟨L, hL, hL', -⟩ := exists_continuousLinearMap_hermitianPart (n := n)
  have hd (A : Matrix n n ℂ) : HasFDerivAt (fun B ↦ f (L B)) ((fderiv ℝ f (L A)).comp L) A :=
    HasFDerivAt.comp (E := Matrix n n ℂ) A (hf _ (hL A)).hasFDerivAt L.hasFDerivAt
  refine ⟨fun A ↦ f (L A), fun A ↦ (hd A).differentiableAt, fun A hA ↦
    ⟨congrArg f (hL' A hA), fun i j ↦ ?_⟩⟩
  have hS : ((2⁻¹ : ℂ) • (single i j 1 + single j i 1) : Matrix n n ℂ).IsHermitian := by
    simp [IsHermitian, add_comm]
  have hT : ((-(I / 2)) • (single i j 1 - single j i 1) : Matrix n n ℂ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_single, star_one,
      RCLike.star_def, map_neg, map_div₀, conj_I, map_ofNat]
    module
  rw [entryDeriv, entryDeriv, (hd A).fderiv, hL' A hA]
  simp only [ContinuousLinearMap.comp_apply, hL' _ hS, hL' _ hT]

omit [Fintype n] [DecidableEq n] in
/-- The complex-linear extension of a real-linear map on Hermitian matrices. -/
@[blueprint "lem:hermitian-extension"
  (title := /-- Complex-linear extension from Hermitian matrices -/)
  (statement := /-- Let $T$ be a real-linear map from complex $n\times n$ matrices to a complex vector space. Then $\Phi(M)=T(\frac12(M+M^*))+\mathrm i\,T(\frac1{2\mathrm i}(M-M^*))$ is complex linear. -/)
  (proof := /-- It is real linear, and $\Phi(\mathrm iM)=\mathrm i\Phi(M)$ because $(\mathrm iM)^*=-\mathrm iM^*$. -/)
  (latexEnv := "lemma")]
private theorem exists_linearMap_eq (T : Matrix n n ℂ →ₗ[ℝ] F) : ∃ Φ : Matrix n n ℂ →ₗ[ℂ] F,
    ∀ M, Φ M = T ((2⁻¹ : ℂ) • (M + Mᴴ)) + I • T ((-(I / 2)) • (M - Mᴴ)) := by
  set g : Matrix n n ℂ → F := fun M ↦ T ((2⁻¹ : ℂ) • (M + Mᴴ)) + I • T ((-(I / 2)) • (M - Mᴴ))
    with hg
  have hadd (M N : Matrix n n ℂ) : g (M + N) = g M + g N := by
    simp only [hg, conjTranspose_add]
    rw [show (2⁻¹ : ℂ) • (M + N + (Mᴴ + Nᴴ)) = (2⁻¹ : ℂ) • (M + Mᴴ) + (2⁻¹ : ℂ) • (N + Nᴴ) by
        module,
      show (-(I / 2)) • (M + N - (Mᴴ + Nᴴ)) = (-(I / 2)) • (M - Mᴴ) + (-(I / 2)) • (N - Nᴴ) by
        module, map_add, map_add]
    module
  have hreal (r : ℝ) (M : Matrix n n ℂ) : g ((r : ℂ) • M) = (r : ℂ) • g M := by
    have hr (B : Matrix n n ℂ) : T ((r : ℂ) • B) = (r : ℂ) • T B := by
      rw [Complex.coe_smul, map_smul, Complex.coe_smul]
    simp only [hg, conjTranspose_smul, RCLike.star_def, conj_ofReal]
    rw [← smul_add, ← smul_sub, smul_comm _ (r : ℂ), smul_comm _ (r : ℂ), hr, hr]
    module
  have hI (M : Matrix n n ℂ) : g (I • M) = I • g M := by
    simp only [hg, conjTranspose_smul, RCLike.star_def, conj_I]
    rw [show (2⁻¹ : ℂ) • (I • M + -I • Mᴴ) = -((-(I / 2)) • (M - Mᴴ)) by module,
      show (-(I / 2)) • (I • M - -I • Mᴴ) = (2⁻¹ : ℂ) • (M + Mᴴ) by
        match_scalars <;> linear_combination (-(2 : ℂ)⁻¹) * I_mul_I, map_neg]
    match_scalars
    · simp
    · ring
  refine ⟨{ toFun := g, map_add' := hadd, map_smul' := fun c M ↦ ?_ }, fun M ↦ rfl⟩
  conv_lhs => rw [← re_add_im c, add_smul, hadd, hreal, mul_smul, hreal, hI]
  conv_rhs => rw [RingHom.id_apply, ← re_add_im c]
  module

/-- Expansion of a real-linear map at a Hermitian matrix in the matrix units. -/
@[blueprint "lem:hermitian-expansion"
  (title := /-- Expansion at a Hermitian matrix -/)
  (statement := /-- Let $T$ be a real-linear map from complex $n\times n$ matrices to a complex vector space, and put $T_{kl}=T(\frac12(E_{kl}+E_{lk}))+\mathrm i\,T(\frac1{2\mathrm i}(E_{kl}-E_{lk}))$. Then $T(C)=\sum_{k,l}C_{kl}T_{kl}$ for every Hermitian $C$. -/)
  (proof := /-- The map $\Phi$ of \cref{lem:hermitian-extension} satisfies $\Phi(C)=T(C)$ for Hermitian $C$ and $\Phi(E_{kl})=T_{kl}$. Expand $C=\sum C_{kl}E_{kl}$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.map_eq_sum_smul {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (T : Matrix n n ℂ →ₗ[ℝ] F) :
    T C = ∑ k, ∑ l, C k l • (T ((2⁻¹ : ℂ) • (single k l 1 + single l k 1)) +
      I • T ((-(I / 2)) • (single k l 1 - single l k 1))) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq T
  have h : Φ C = T C := by
    rw [hΦ, hC.eq, sub_self, smul_zero, map_zero, smul_zero, add_zero, ← two_smul ℂ, smul_smul]
    norm_num
  rw [← h]
  conv_lhs => rw [matrix_eq_sum_single C]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show single k l (C k l) = C k l • single k l (1 : ℂ) by simp [smul_single], map_smul, hΦ,
    conjTranspose_single, star_one]

end Matrix

namespace ProbabilityTheory.HasGaussianLaw

open Matrix

variable {n F Ω Ω' : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  {X : Ω → Matrix n n ℂ} {Y : Ω' → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
/-- A Gaussian matrix as a Gaussian element of a product of normed spaces. -/
@[blueprint "lem:gaussian-matrix-pi"
  (title := /-- A Gaussian matrix as a Gaussian vector -/)
  (statement := /-- A random matrix with Gaussian law is a Gaussian element of $(\mathbb C^n)^n$. -/)
  (proof := /-- The two spaces are the same as topological vector spaces. -/)
  (latexEnv := "lemma")]
private theorem pi_matrix (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω i j ↦ X ω i j) P := hX

omit [Fintype n] [DecidableEq n] in
/-- The entries of a Gaussian matrix are square integrable. -/
@[blueprint "lem:gaussian-matrix-entries"
  (title := /-- Entries of a Gaussian matrix -/)
  (statement := /-- The entries of a random matrix with Gaussian law are square integrable. -/)
  (proof := /-- They are images of the matrix under real-linear maps, hence Gaussian. -/)
  (latexEnv := "lemma")]
theorem memLp_two_apply [Finite n] (hX : HasGaussianLaw X P) (i j : n) :
    MemLp (fun ω ↦ X ω i j) 2 P := by
  have := Fintype.ofFinite n
  exact (hX.pi_matrix.map_fun
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) i))).memLp_two

omit [Fintype n] [DecidableEq n] in
/-- Real-linear functionals of a Gaussian matrix are square integrable. -/
@[blueprint "lem:gaussian-matrix-functionals"
  (title := /-- Functionals of a Gaussian matrix -/)
  (statement := /-- Real-linear functionals of a random matrix with Gaussian law are square integrable. -/)
  (proof := /-- They are Gaussian. -/)
  (latexEnv := "lemma")]
private theorem memLp_two_dual [Finite n] (hX : HasGaussianLaw X P)
    (L : StrongDual ℝ (Matrix n n ℂ)) :
    MemLp (fun ω ↦ L (X ω)) 2 P := by
  have := Fintype.ofFinite n
  exact (hX.pi_matrix.map_fun L).memLp_two

/-- Moments of a linear functional of a Hermitian Gaussian matrix against another variable. -/
@[blueprint "lem:gaussian-matrix-functional-expansion"
  (title := /-- Expansion of moments in the entries -/)
  (statement := /-- Let $X$ be a Hermitian random matrix with square-integrable entries, $\xi$ a square-integrable complex random variable and $L$ a real-linear functional. With $L_{kl}=L(\frac12(E_{kl}+E_{lk}))+\mathrm i\,L(\frac1{2\mathrm i}(E_{kl}-E_{lk}))$ one has $\mathbb E[\xi L(X)]=\sum_{k,l}\mathbb E[\xi X_{kl}]\,L_{kl}$. -/)
  (proof := /-- Take expectations in \cref{lem:hermitian-expansion}. -/)
  (latexEnv := "lemma")]
private theorem integral_mul_dual (hX : ∀ i j, MemLp (fun ω ↦ X ω i j) 2 P)
    (hH : ∀ ω, (X ω).IsHermitian) {ξ : Ω → ℂ} (hξ : MemLp ξ 2 P)
    (L : StrongDual ℝ (Matrix n n ℂ)) :
    ∫ ω, ξ ω * L (X ω) ∂P = ∑ k, ∑ l, (∫ ω, ξ ω * X ω k l ∂P) *
      (L ((2⁻¹ : ℂ) • (single k l 1 + single l k 1)) +
        I * L ((-(I / 2)) • (single k l 1 - single l k 1))) := by
  have h (ω : Ω) := (hH ω).map_eq_sum_smul (ofRealCLM.toLinearMap ∘ₗ L.toLinearMap)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ofRealCLM_apply, smul_eq_mul] at h
  simp only [h, Finset.mul_sum, ← mul_assoc]
  have hi (k l : n) : Integrable (fun ω ↦ ξ ω * X ω k l) P := hξ.integrable_mul (hX k l)
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hi k l).mul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (hi k l).mul_const _]
  exact Finset.sum_congr rfl fun l _ ↦ integral_mul_const _ _

omit [Fintype n] [DecidableEq n] in
/-- Linear functionals of a centred matrix are centred. -/
-- leanbrowse: supporting = centering linear functionals
@[blueprint "lem:gaussian-matrix-centred"
  (title := /-- Functionals of a centred matrix -/)
  (statement := /-- If a Gaussian Hermitian matrix has centred entries, then its real-linear functionals are centred. -/)
  (proof := /-- Take $\xi=1$ in \cref{lem:gaussian-matrix-functional-expansion}. -/)
  (latexEnv := "lemma")]
theorem integral_dual_eq_zero [Finite n] (hX : HasGaussianLaw X P)
    (hH : ∀ ω, (X ω).IsHermitian)
    (h0 : ∀ i j, ∫ ω, X ω i j ∂P = 0) (L : StrongDual ℝ (Matrix n n ℂ)) :
    ∫ ω, L (X ω) ∂P = 0 := by
  classical
  have := Fintype.ofFinite n
  have : IsProbabilityMeasure P := hX.pi_matrix.isProbabilityMeasure
  have h := integral_mul_dual hX.memLp_two_apply hH (memLp_const (1 : ℂ)) L
  simp only [one_mul, h0, zero_mul, Finset.sum_const_zero] at h
  exact_mod_cast integral_complex_ofReal.symm.trans h

omit [Fintype n] [DecidableEq n] in
/-- **The second moments of the entries determine the law** of a centred Gaussian Hermitian
matrix. -/
@[blueprint "thm:gaussian-hermitian-law"
  (title := /-- The law is determined by the second moments -/)
  (statement := /-- Let $X$ and $Y$ be Gaussian Hermitian matrices with centred entries, possibly on different probability spaces. If $\mathbb E[X_{ij}X_{kl}]=\mathbb E[Y_{ij}Y_{kl}]$ for all $i,j,k,l$, then $X$ and $Y$ have the same law. -/)
  (proof := /-- By \cref{lem:gaussian-matrix-centred,lem:gaussian-matrix-functional-expansion} every real-linear functional has the same mean and variance under both laws. Hence the characteristic functions agree. -/)
  (latexEnv := "theorem")]
theorem map_eq_of_integral_mul_eq [Finite n] (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hXH : ∀ ω, (X ω).IsHermitian) (hYH : ∀ ω, (Y ω).IsHermitian)
    (hX0 : ∀ i j, ∫ ω, X ω i j ∂P = 0) (hY0 : ∀ i j, ∫ ω, Y ω i j ∂P' = 0)
    (h : ∀ i j k l, ∫ ω, X ω i j * X ω k l ∂P = ∫ ω, Y ω i j * Y ω k l ∂P') :
    P.map X = P'.map Y := by
  classical
  have := Fintype.ofFinite n
  have : IsProbabilityMeasure P := hX.pi_matrix.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.pi_matrix.isProbabilityMeasure
  have key (L : StrongDual ℝ (Matrix n n ℂ)) :
      Var[fun ω ↦ L (X ω); P] = Var[fun ω ↦ L (Y ω); P'] := by
    rw [variance_of_integral_eq_zero (hX.memLp_two_dual L).aemeasurable
        (hX.integral_dual_eq_zero hXH hX0 L),
      variance_of_integral_eq_zero (hY.memLp_two_dual L).aemeasurable
        (hY.integral_dual_eq_zero hYH hY0 L), ← ofReal_inj,
      ← integral_complex_ofReal, ← integral_complex_ofReal]
    have e₁ := integral_mul_dual hX.memLp_two_apply hXH (hX.memLp_two_dual L).ofReal L
    have e₂ := integral_mul_dual hY.memLp_two_apply hYH (hY.memLp_two_dual L).ofReal L
    have d₁ (k l : n) := integral_mul_dual hX.memLp_two_apply hXH (hX.memLp_two_apply k l) L
    have d₂ (k l : n) := integral_mul_dual hY.memLp_two_apply hYH (hY.memLp_two_apply k l) L
    push_cast
    simp only [sq]
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)).trans ((d₁ k l).trans
      (Eq.trans ?_ ((integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)).trans (d₂ k l)).symm))
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h]
  have := hX.pi_matrix.isGaussian_map
  have := hY.pi_matrix.isGaussian_map
  refine Measure.ext_of_charFunDual (E := n → n → ℂ) (μ := P.map fun ω i j ↦ X ω i j)
    (ν := P'.map fun ω i j ↦ Y ω i j) ?_
  ext L
  rw [hX.pi_matrix.charFunDual_map_eq_fun, hY.pi_matrix.charFunDual_map_eq_fun]
  exact congrArg₂ (fun a b : ℝ ↦ cexp (a * I - b / 2))
    ((hX.integral_dual_eq_zero hXH hX0 L).trans (hY.integral_dual_eq_zero hYH hY0 L).symm) (key L)

section IntegrationByParts

variable [CompleteSpace F] {f : Matrix n n ℂ → F}

/-- Integration by parts along a real-linear functional. -/
@[blueprint "lem:gaussian-matrix-ibp-functional"
  (title := /-- Integration by parts along a functional -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix with centred entries, $L$ a real-linear functional and $f$ real-differentiable with values in a complex Banach space, such that $f(X)$ and all $\partial_{kl}f(X)$, \cref{def:entry-derivative}, are integrable. Then $L(X)f(X)$ is integrable and $\mathbb E[L(X)f(X)]=\sum_{k,l}\mathbb E[L(X)X_{kl}]\,\mathbb E[\partial_{kl}f(X)]$. -/)
  (proof := /-- The matrix $C=\mathbb E[L(X)X]$ is Hermitian and, by \cref{lem:gaussian-matrix-functional-expansion,lem:gaussian-matrix-centred}, it is the covariance vector of $L$. Apply \cref{thm:gaussian-ibp} and expand $f'(X)C$ by \cref{lem:hermitian-expansion}. -/)
  (latexEnv := "lemma")]
private theorem integral_dual_smul_matrix (hX : HasGaussianLaw X P)
    (hH : ∀ ω, (X ω).IsHermitian) (h0 : ∀ i j, ∫ ω, X ω i j ∂P = 0)
    (L : StrongDual ℝ (Matrix n n ℂ)) (hf : Differentiable ℝ f)
    (hfi : Integrable (fun ω ↦ f (X ω)) P)
    (hdf : ∀ k l, Integrable (fun ω ↦ entryDeriv f (X ω) k l) P) :
    Integrable (fun ω ↦ (L (X ω) : ℂ) • f (X ω)) P ∧
      ∫ ω, (L (X ω) : ℂ) • f (X ω) ∂P =
        ∑ k, ∑ l, (∫ ω, L (X ω) * X ω k l ∂P) • ∫ ω, entryDeriv f (X ω) k l ∂P := by
  have hL := hX.memLp_two_dual L
  set C : Matrix n n ℂ := .of fun k l ↦ ∫ ω, L (X ω) * X ω k l ∂P
  have hC : C.IsHermitian := by
    ext k l
    simp only [C, conjTranspose_apply, of_apply, RCLike.star_def, ← integral_conj, map_mul,
      conj_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [← (hH ω).apply k l])
  have hc (L' : StrongDual ℝ (Matrix n n ℂ)) :
      L' C = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P] := by
    have : IsProbabilityMeasure P := hX.pi_matrix.isProbabilityMeasure
    rw [covariance_eq_sub (hX.memLp_two_dual L') hL, hX.integral_dual_eq_zero hH h0 L, mul_zero,
      sub_zero, ← ofReal_inj, ← integral_complex_ofReal]
    have e₁ := hC.map_eq_sum_smul (ofRealCLM.toLinearMap ∘ₗ L'.toLinearMap)
    have e₂ := integral_mul_dual hX.memLp_two_apply hH hL.ofReal L'
    refine (e₁.trans e₂.symm).trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    simp [mul_comm]
  have hexp (ω : Ω) : fderiv ℝ f (X ω) C = ∑ k, ∑ l, C k l • entryDeriv f (X ω) k l :=
    hC.map_eq_sum_smul (fderiv ℝ f (X ω)).toLinearMap
  have hi' (k l : n) : Integrable (fun ω ↦ C k l • entryDeriv f (X ω) k l) P := (hdf k l).smul _
  have hi : Integrable (fun ω ↦ fderiv ℝ f (X ω) C) P := by
    simp only [hexp]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi' k l
  have h₁ := hX.pi_matrix.integrable_dual_sub_smul L hc hf hfi hi
  have h₂ := hX.pi_matrix.integral_dual_sub_smul L hc hf hfi hi
  have h₃ : ∫ ω, L (X ω) ∂P = 0 := hX.integral_dual_eq_zero hH h0 L
  have h₄ (ω : Ω) : (L (X ω) : ℂ) • f (X ω) = (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) := by
    rw [h₃, sub_zero, Complex.coe_smul]
  simp only [h₄]
  refine ⟨h₁, h₂.trans ?_⟩
  have h₅ : ∫ ω, fderiv ℝ f (X ω) C ∂P = ∑ k, ∑ l, C k l • ∫ ω, entryDeriv f (X ω) k l ∂P := by
    simp only [hexp]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi' k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hi' k l]
    exact Finset.sum_congr rfl fun l _ ↦ integral_smul _ _
  exact h₅

/-- **Gaussian integration by parts for Hermitian matrices**, in terms of the entries. -/
@[blueprint "thm:gaussian-matrix-ibp"
  (title := /-- Integration by parts for Hermitian matrices -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix with centred entries and $f$ a function of matrices with values in a complex Banach space, real-differentiable at every Hermitian matrix, such that $f(X)$ and all $\partial_{kl}f(X)$, \cref{def:entry-derivative}, are integrable. Then $X_{ab}f(X)$ is integrable and $\mathbb E[X_{ab}f(X)]=\sum_{k,l}\mathbb E[X_{ab}X_{kl}]\,\mathbb E[\partial_{kl}f(X)]$. -/)
  (proof := /-- By \cref{lem:entry-derivative-hermitian-part} we may assume that $f$ is differentiable everywhere. Apply \cref{lem:gaussian-matrix-ibp-functional} to the real and the imaginary part of $X_{ab}$. -/)
  (latexEnv := "theorem")]
theorem integral_apply_smul_matrix (hX : HasGaussianLaw X P)
    (hH : ∀ ω, (X ω).IsHermitian) (h0 : ∀ i j, ∫ ω, X ω i j ∂P = 0) (a b : n)
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A)
    (hfi : Integrable (fun ω ↦ f (X ω)) P)
    (hdf : ∀ k l, Integrable (fun ω ↦ entryDeriv f (X ω) k l) P) :
    Integrable (fun ω ↦ X ω a b • f (X ω)) P ∧
      ∫ ω, X ω a b • f (X ω) ∂P =
        ∑ k, ∑ l, (∫ ω, X ω a b * X ω k l ∂P) • ∫ ω, entryDeriv f (X ω) k l ∂P := by
  obtain ⟨g, hg, hgf⟩ := exists_differentiable_eqOn_isHermitian hf
  simp only [← (hgf _ (hH _)).1, ← (hgf _ (hH _)).2] at hfi hdf ⊢
  clear hgf hf
  rename' g => f, hg => hf
  let e : (n → n → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) a)
  have hre : Integrable (fun ω ↦ ((X ω a b).re : ℂ) • f (X ω)) P ∧
      ∫ ω, ((X ω a b).re : ℂ) • f (X ω) ∂P =
        ∑ k, ∑ l, (∫ ω, (X ω a b).re * X ω k l ∂P) • ∫ ω, entryDeriv f (X ω) k l ∂P :=
    hX.integral_dual_smul_matrix hH h0 (reCLM.comp e) hf hfi hdf
  have him : Integrable (fun ω ↦ ((X ω a b).im : ℂ) • f (X ω)) P ∧
      ∫ ω, ((X ω a b).im : ℂ) • f (X ω) ∂P =
        ∑ k, ∑ l, (∫ ω, (X ω a b).im * X ω k l ∂P) • ∫ ω, entryDeriv f (X ω) k l ∂P :=
    hX.integral_dual_smul_matrix hH h0 (imCLM.comp e) hf hfi hdf
  obtain ⟨i₁, h₁⟩ := hre
  obtain ⟨i₂, h₂⟩ := him
  have hab := hX.memLp_two_apply a b
  have hs (ω : Ω) : X ω a b • f (X ω) =
      ((X ω a b).re : ℂ) • f (X ω) + I • ((X ω a b).im : ℂ) • f (X ω) := by
    conv_lhs => rw [← re_add_im (X ω a b), add_smul, mul_comm, mul_smul]
  have i₃ : Integrable (fun ω ↦ I • ((X ω a b).im : ℂ) • f (X ω)) P := i₂.smul I
  rw [funext hs]
  refine ⟨i₁.add i₃, ?_⟩
  rw [integral_add i₁ i₃, integral_smul, h₁, h₂]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have j₁ : Integrable (fun ω ↦ ((X ω a b).re : ℂ) * X ω k l) P :=
    hab.re.ofReal.integrable_mul (hX.memLp_two_apply k l)
  have j₂ : Integrable (fun ω ↦ I * (((X ω a b).im : ℂ) * X ω k l)) P :=
    (hab.im.ofReal.integrable_mul (hX.memLp_two_apply k l)).const_mul I
  rw [← integral_const_mul, ← integral_add j₁ j₂]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  linear_combination X ω k l * re_add_im (X ω a b)

end IntegrationByParts

end ProbabilityTheory.HasGaussianLaw

end
