/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.GaussianSplitting
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Model.SecondMoments

import Architect
import ProbLib.RandomMatrix.Model.WignerSum

/-!
# Full matrices in the two symmetry classes

Universality compares a complex Hermitian matrix with a GUE matrix (`β = 2`) and a real symmetric matrix with a
GOE matrix (`β = 1`). In both cases the entries must have a Gaussian component of the same class. For this the
second moments must be bounded from below. We collect the two conditions in one predicate.

## Main definitions

* `RandomMatrix.IsFullInClass`: the lower bound for the second moments in the class `β`.

## Main statements

* `RandomMatrix.IsFullInClass.isPrimitiveWignerType`: such Wigner-type matrices are uniformly primitive.
* `RandomMatrix.IsGaussianEnsemble.isFullInClass`: the Gaussian ensembles satisfy the condition.
* `RandomMatrix.exists_indepFun_isGaussianHermitian`: an independent Gaussian matrix with the same second moments
  exists after an extension of the probability space.

## Tags

random matrix, symmetry class, Wigner-type matrix, universality
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {q β : ℝ}

/-- `IsFullInClass H P q β` says that `β = 2` and `H` is `q`-full, or that `β = 1`, all entries of `H` are real
and their second moments are at least `q / N`. For other values of `β` it is false. In dimension `0` it says
that `β = 1` or `β = 2`. For `β = 2` it does not say that `H` is not real, but for `q > 0` a real matrix of dimension
at least `2` is not `q`-full. -/
@[blueprint "def:full-in-class"
  (title := /-- Full matrices in a symmetry class -/)
  (statement := /-- A random $N\times N$ matrix $H$ is $q$-full in the class $\beta$ in the following two cases. Complex case, $\beta=2$: $H$ is $q$-full, \cref{def:full}. Real case, $\beta=1$: the entries of $H$ are real and $\mathbb E|h_{ij}|^2\ge\frac qN$ for all $i,j$, \cref{def:variance-matrix}. -/)]
def IsFullInClass (H : Ω → Matrix n n ℂ) (P : Measure Ω) (q β : ℝ) : Prop :=
  (β = 2 ∧ IsFull H P q) ∨ (β = 1 ∧ (∀ ω i j, (H ω i j).im = 0) ∧
    ∀ i j, q / Fintype.card n ≤ varianceMatrix H P i j)

/-- Full matrices, and real matrices with variances bounded below by `q / N`, are uniformly primitive. -/
@[blueprint "lem:primitive-from-symmetry-class"
  (title := /-- Full matrices are uniformly primitive -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, of dimension $N$ with $\mathbb E|h_{ij}|^2\le\frac CN$, \cref{def:variance-matrix,def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}, and let $q>0$. Let $H$ be $q$-full in the class $\beta$, \cref{def:full-in-class}. Then $H$ satisfies \cref{def:primitive-wigner-type} with constants $C,q,1,\mu$. -/)
  (proof := /-- Fullness gives $\mathbb E|h_{ij}|^2\ge\frac qN$ by \cref{lem:full-pseudo-variance}. Use \cref{lem:primitive-wigner-type-lower-bound}. -/)
  (latexEnv := "lemma")]
theorem IsFullInClass.isPrimitiveWignerType {C : ℝ} {μ : ℕ → ℝ} (hsym : IsFullInClass H P q β)
    (hq : 0 < q) (hH : IsWignerType H P) (hC : IsFlat (varianceMatrix H P) C)
    (hμ : HasRelativeMomentBounds H P μ) :
    IsPrimitiveWignerType H P C q 1 μ := by
  refine .of_div_card_le hq hH hC (fun i j ↦ ?_) hμ
  rcases hsym with ⟨-, h⟩ | ⟨-, -, h⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact h.1 i
    · have h' : 0 ≤ q / (Fintype.card n : ℝ) := by positivity
      linarith [norm_nonneg (∫ x, H x i j * H x i j ∂P),
        h.norm_integral_mul_self_le hij (hH.memLp_two i j)]
  · exact h i j

/-- GOE matrices are full in the class `β = 1` and GUE matrices in the class `β = 2`. -/
@[blueprint "lem:gaussian-ensemble-full"
  (title := /-- The Gaussian ensembles are full -/)
  (statement := /-- A matrix from the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, is $\frac12$-full in the class $\beta$, \cref{def:full-in-class}. -/)
  (proof := /-- The variances are at least $\frac1N$, \cref{lem:gue-variances,lem:goe-variances}. For $\beta=2$ and $i\ne j$ we have $\mathbb Eh_{ij}^2=0$, so $\mathbb E(\operatorname{Re}\bar wh_{ij})^2=\frac{|w|^2}{2N}$ by \cref{lem:integral-re-mul-sq}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.isFullInClass (h : IsGaussianEnsemble H P β) :
    IsFullInClass H P (1 / 2) β := by
  have hN : (0 : ℝ) ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  rcases h with ⟨hβ, h⟩ | ⟨hβ, h⟩
  · refine .inr ⟨hβ, h.im_eq_zero, fun i j ↦ ?_⟩
    rw [h.varianceMatrix_eq]
    split_ifs <;> gcongr <;> norm_num
  · refine .inl ⟨hβ, fun i ↦ ?_, fun i j hij w ↦ ?_⟩
    · rw [h.varianceMatrix_eq, div_eq_mul_inv]; linarith
    · have h₁ : ∫ ω, H ω i j * H ω i j ∂P = 0 := by simp [h.integral_mul, hij]
      have h₂ : ∫ ω, ‖H ω i j‖ ^ 2 ∂P = _ := h.varianceMatrix_eq i j
      rw [integral_re_mul_sq (h.isWignerType.memLp_two i j), h₁, h₂, mul_zero, Complex.zero_re]
      exact le_of_eq (by ring)

/-- After an extension of the probability space there is an independent Gaussian matrix with the first two
moments of `H`, real if `H` is real. -/
@[blueprint "lem:independent-gaussian-counterpart"
  (title := /-- An independent Gaussian matrix with the same second moments -/)
  (statement := /-- Let $H$ satisfy \cref{def:primitive-wigner-type}. On the product of its probability space with the space of \cref{def:standard-gaussian-measure}, $H$ satisfies \cref{def:primitive-wigner-type} with the same constants and has the same second moments, \cref{def:variance-matrix}, and there is a Gaussian Hermitian matrix $Z$, \cref{def:gaussian-hermitian}, independent of $H$, with $\mathbb E|z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb Ez_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. If $H$ is real, then $Z$ is real. -/)
  (proof := /-- Take $Z$ from \cref{thm:gaussian-counterpart} on the second factor. The projections of the product preserve the measures, \cref{lem:wigner-comp,lem:gaussian-hermitian-comp,lem:entry-integral-comp,lem:moment-bounds-comp}. -/)
  (latexEnv := "lemma")]
theorem exists_indepFun_isGaussianHermitian {C p : ℝ} {L : ℕ} {μ : ℕ → ℝ}
    (hH : IsPrimitiveWignerType H P C p L μ) :
    let P₁ := P.prod (stdGaussianMeasure (n × n × Bool))
    let H₁ := fun x : Ω × (n × n × Bool → ℝ) ↦ H x.1
    IsPrimitiveWignerType H₁ P₁ C p L μ ∧ varianceMatrix H₁ P₁ = varianceMatrix H P ∧
      (∀ i j, ∫ x, H₁ x i j * H₁ x i j ∂P₁ = ∫ ω, H ω i j * H ω i j ∂P) ∧
      ∃ (Z : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ) (s : Matrix n n ℝ) (t : Matrix n n ℂ),
        IsGaussianHermitian Z P₁ s t ∧ IndepFun H₁ Z P₁ ∧
        (∀ i j, varianceMatrix Z P₁ i j = varianceMatrix H₁ P₁ i j) ∧
        (∀ i j, i ≠ j → ∫ x, Z x i j * Z x i j ∂P₁ = ∫ x, H₁ x i j * H₁ x i j ∂P₁) ∧
        ((∀ ω i j, (H ω i j).im = 0) → ∀ x i j, (Z x i j).im = 0) := by
  intro P₁ H₁
  have := hH.isWignerType.isProbabilityMeasure
  obtain ⟨Z, s, t, hZ, hZv, hZp, hZr⟩ := hH.isWignerType.exists_isGaussianHermitian
  have hm := hH.isWignerType.measurable
  have hf : MeasurePreserving (Prod.fst : Ω × (n × n × Bool → ℝ) → Ω) P₁ P := measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : Ω × (n × n × Bool → ℝ) → _) P₁
      (stdGaussianMeasure (n × n × Bool)) := measurePreserving_snd
  have hv : varianceMatrix H₁ P₁ = varianceMatrix H P := Matrix.ext fun a b ↦
    integral_entry_comp_measurePreserving hf (hm a b) (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)
  have hp (a b : n) : ∫ x, H₁ x a b * H₁ x a b ∂P₁ = ∫ ω, H ω a b * H ω a b ∂P :=
    integral_entry_comp_measurePreserving hf (hm a b) (f := fun z ↦ z * z) (by fun_prop)
  refine ⟨⟨hH.isWignerType.comp_measurePreserving hf, by rw [hv]; exact hH.isFlat,
    by rw [hv]; exact hH.isUniformlyPrimitive, hH.moments.comp_measurePreserving hm hf⟩, hv, hp,
    fun x ↦ Z x.2, s, t, hZ.comp_measurePreserving hs,
    indepFun_prod (X := H) (Y := Z) (.of_eval_matrix _ hm) (.of_eval_matrix _ hZ.measurable),
    fun a b ↦ ?_, fun a b hab ↦ ?_, fun h x ↦ hZr h x.2⟩
  · rw [hv, ← hZv]
    exact integral_entry_comp_measurePreserving hs (hZ.measurable a b) (f := fun z ↦ ‖z‖ ^ 2)
      (by fun_prop)
  · rw [hp, ← hZp a b hab]
    exact integral_entry_comp_measurePreserving hs (hZ.measurable a b) (f := fun z ↦ z * z)
      (by fun_prop)

omit [DecidableEq n] in
/-- A measure-preserving change of sample space preserves fullness in either class. -/
-- leanbrowse: supporting = transfer to a product space
@[blueprint "lem:full-in-class-comp"
  (title := /-- Fullness under a change of sample space -/)
  (statement := /-- If $H$ has measurable entries and satisfies \cref{def:full-in-class}, then $H\circ f$ satisfies it with the same constants for any measure-preserving $f$. -/)
  (proof := /-- Apply \cref{lem:entry-integral-comp} to the variances and the real directional second moments in \cref{def:full}. Real entries stay real. -/)
  (latexEnv := "lemma")]
theorem IsFullInClass.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Ω' → Ω} (h : IsFullInClass H P q β) (hm : ∀ i j, Measurable fun ω ↦ H ω i j)
    (hf : MeasurePreserving f P' P) : IsFullInClass (H ∘ f) P' q β := by
  have hv (i j : n) : varianceMatrix (H ∘ f) P' i j = varianceMatrix H P i j :=
    integral_entry_comp_measurePreserving hf (hm i j) (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)
  rcases h with ⟨hb, hd, ho⟩ | ⟨hb, hr, hl⟩
  · refine .inl ⟨hb, fun i ↦ (hd i).trans_eq (hv i i).symm, fun i j hij w ↦ ?_⟩
    exact (ho i j hij w).trans_eq (integral_entry_comp_measurePreserving hf (hm i j)
      (f := fun z ↦ (star w * z).re ^ 2) (by fun_prop)).symm
  · exact .inr ⟨hb, fun x ↦ hr (f x), fun i j ↦ (hl i j).trans_eq (hv i j).symm⟩

end RandomMatrix
