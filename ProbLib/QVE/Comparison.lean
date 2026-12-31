/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.UniformOn
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.Semicircle
public import ProbLib.QVE.Measure

import Architect
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Analysis.Stieltjes.Convergence
import ProbLib.Probability.Kernel.Bound
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.ApproximateSolution
import ProbLib.QVE.Semicircle

/-!
# Quadratic vector equations on different spaces

Let `κ` be a kernel on `X`, `κ'` a kernel on `Y` and `φ : Y → X`. If the integral of the solution
for `κ` against `κ (φ y)` is close to the integral of its pullback against `κ' y`, on average
over `y`, then the pullback of the solution for `κ` is close to the solution for `κ'`. This applies
to finite matrices that approximate a kernel on a continuous space. If `X` is a point, it applies
to kernels whose total masses are close to one, and the limit is the semicircle distribution.

## Main statements

* `QVE.exists_forall_integral_norm_solution_comp_sub_le`: comparison of the solutions.
* `QVE.tendsto_integral_densityOfStates`: weak convergence of the densities of states.
* `QVE.tendsto_integral_densityOfStates_semicircle`: the densities of states converge to the
  semicircle distribution if the total masses tend to one in the mean.
* `QVE.tendsto_integral_densityOfStates_toKernel_semicircle`: the case of matrices whose row sums
  tend to one on average.
* `QVE.isTightMeasureSet_range_densityOfStates_toKernel`: tightness for matrices with bounded row
  sums.

## Tags

quadratic vector equation, stability, semicircle law
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction Topology

namespace QVE

universe u v

/-- **Comparison of two quadratic vector equations.** The solution for the kernel `κ` on `X`, pulled
back along `φ : Y → X`, is compared with the solution for the kernel `κ'` on `Y`. The constant `K`
depends only on `ε`, on the bound `M` for the total masses of `κ'` and on the lower bound `η` for
`Im z`. -/
@[blueprint "thm:qve-comparison"
  (title := /-- Comparison of two equations -/)
  (statement := /-- For all $M\in\mathbb R$, $\eta>0$ and $\varepsilon>0$ there is $K>0$ with the following property. Let $\kappa$ be a finite kernel on $X$ and $a\colon X\to\mathbb R$ measurable, let $\kappa'$ be a finite kernel on $Y$ that is reversible with respect to a probability measure $\pi'$, with $\kappa'_y(Y)\le M$, and let $\varphi\colon Y\to X$ be measurable and $\operatorname{Im}z\ge\eta$. Let $m$ and $m'$ be the solutions of \cref{def:qve-the-solution} for $(\kappa,a)$ and $(\kappa',a\circ\varphi)$. Then $\int|m\circ\varphi-m'|\,d\pi'\le\varepsilon+K\int\Bigl|\int m\,d\kappa_{\varphi(y)}-\int m\circ\varphi\,d\kappa'_y\Bigr|\,\pi'(dy)$. -/)
  (proof := /-- The function $m\circ\varphi$ solves the perturbed equation on $Y$, \cref{def:qve-perturbed}, and the error is the difference on the right side. It is bounded, since $|m|\le1/\eta$. Apply \cref{thm:qve-mean-stability}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_norm_solution_comp_sub_le (M : ℝ) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ {X : Type v} {Y : Type u} [MeasurableSpace X]
      [MeasurableSpace Y] (κ : Kernel X X) [IsFiniteKernel κ] (κ' : Kernel Y Y) [IsFiniteKernel κ']
      (π' : Measure Y) [IsProbabilityMeasure π'] (a : X → ℝ) (φ : Y → X) (z : ℂ),
      κ'.IsReversible π' → Measurable a → Measurable φ → (∀ y, (κ' y).real Set.univ ≤ M) →
      η ≤ z.im →
        ∫ y, ‖solution κ a z (φ y) - solution κ' (a ∘ φ) z y‖ ∂π' ≤
          ε + K * ∫ y, ‖∫ x, solution κ a z x ∂κ (φ y) -
            ∫ y', solution κ a z (φ y') ∂κ' y‖ ∂π' := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_integral_norm_sub_solution_le.{u} M hη hε
  refine ⟨K, hK0, fun κ _ κ' _ π' _ a φ z hκ' ha hφ hM hz ↦ ?_⟩
  have hz0 := hη.trans_le hz
  have hsol := isSolution_solution κ ha hz0
  have hm := hsol.measurable
  have hb (x) : ‖solution κ a z x‖ ≤ z.im⁻¹ := norm_solution_le hz0 x
  have h1 : Measurable fun x ↦ ∫ x', solution κ a z x' ∂κ x :=
    (hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have h2 : Measurable fun y ↦ ∫ y', solution κ a z (φ y') ∂κ' y :=
    ((hm.comp hφ).stronglyMeasurable.integral_kernel (κ := κ')).measurable
  have h3 (x) : ‖∫ x', solution κ a z x' ∂κ x‖ ≤ z.im⁻¹ * κ.bound.toReal :=
    (norm_integral_le_of_norm_le_const (.of_forall hb)).trans
      (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (by positivity))
  have h4 (y) : ‖∫ y', solution κ a z (φ y') ∂κ' y‖ ≤ z.im⁻¹ * M :=
    (norm_integral_le_of_norm_le_const (.of_forall fun y' ↦ hb (φ y'))).trans
      (mul_le_mul_of_nonneg_left (hM y) (by positivity))
  refine hK κ' π' (a ∘ φ) z _ (fun y ↦ solution κ a z (φ y)) hκ' (ha.comp hφ) hM hz
    ⟨hm.comp hφ, ⟨_, fun y ↦ hb (φ y)⟩, fun y h0 ↦ by simpa [h0] using hsol.im_pos (φ y),
      fun y ↦ ?_⟩
    (fun y ↦ (hsol.im_pos (φ y)).le) (fun y ↦ hb (φ y))
    (.of_bound ((h1.comp hφ).sub h2).aestronglyMeasurable (z.im⁻¹ * κ.bound.toReal + z.im⁻¹ * M)
      (.of_forall fun y ↦ (norm_sub_le _ _).trans (add_le_add (h3 _) (h4 _))))
  rw [hsol.neg_inv_eq (φ y), Function.comp_apply]
  ring

section Sequences

variable {ι : Type*} {l : Filter ι} {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)]
  {κ' : ∀ i, Kernel (Y i) (Y i)} [∀ i, IsFiniteKernel (κ' i)] {π' : ∀ i, Measure (Y i)}
  [∀ i, IsProbabilityMeasure (π' i)] {M : ℝ}

/-- **Weak convergence of the densities of states.** The kernels `κ' i` live on different spaces, and
`φ i` maps these spaces to the one of the limit kernel `κ`. -/
@[blueprint "thm:qve-averaged-convergence"
  (title := /-- Weak convergence of the densities of states -/)
  (statement := /-- Let $\kappa$ be a finite kernel on $X$, $\pi$ a probability measure on $X$ and $a\colon X\to\mathbb R$ measurable. Let $m(z)$ be the solution of \cref{def:qve-the-solution} for $(\kappa,a)$. Along a filter let $\kappa'_i$ be finite kernels on $Y_i$ that are reversible with respect to probability measures $\pi'_i$, with total masses at most $M$, and let $\varphi_i\colon Y_i\to X$ be measurable. Suppose that for every $z$ in the upper half-plane $\int\bigl|\int m(z)\,d\kappa_{\varphi_i(y)}-\int m(z)\circ\varphi_i\,d\kappa'_{i,y}\bigr|\,\pi'_i(dy)\to0$ and $\int m(z)\circ\varphi_i\,d\pi'_i\to\int m(z)\,d\pi$. Then the densities of states, \cref{def:density-of-states}, for $(\kappa'_i,a\circ\varphi_i)$ and $\pi'_i$ converge weakly to the one for $(\kappa,a)$ and $\pi$. -/)
  (proof := /-- By \cref{thm:density-of-states-transform} the Stieltjes transforms are the averages of the solutions. They converge by \cref{thm:qve-comparison} and the second hypothesis. Apply \cref{thm:stieltjes-convergence}. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_densityOfStates {X : Type v} [MeasurableSpace X] {κ : Kernel X X}
    [IsFiniteKernel κ] {π : Measure X} [IsProbabilityMeasure π] {a : X → ℝ} (ha : Measurable a)
    (hκ' : ∀ i, (κ' i).IsReversible (π' i)) (hM : ∀ i y, (κ' i y).real Set.univ ≤ M)
    {φ : ∀ i, Y i → X} (hφ : ∀ i, Measurable (φ i))
    (h1 : ∀ z : ℂ, 0 < z.im → Tendsto (fun i ↦ ∫ y, ‖∫ x, solution κ a z x ∂κ (φ i y) -
      ∫ y', solution κ a z (φ i y') ∂κ' i y‖ ∂π' i) l (𝓝 0))
    (h2 : ∀ z : ℂ, 0 < z.im → Tendsto (fun i ↦ ∫ y, solution κ a z (φ i y) ∂π' i) l
      (𝓝 (∫ x, solution κ a z x ∂π))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, f t ∂densityOfStates (κ' i) (a ∘ φ i) (π' i)) l
      (𝓝 (∫ t, f t ∂densityOfStates κ a π)) := by
  let ν : ι → ProbabilityMeasure ℝ :=
    fun i ↦ ⟨densityOfStates (κ' i) (a ∘ φ i) (π' i), inferInstance⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨densityOfStates κ a π, inferInstance⟩
  suffices h : Tendsto ν l (𝓝 ν₀) from
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f
  rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  simp only [ν, ν₀, ProbabilityMeasure.coe_mk, resolventTransform_densityOfStates ha _ hz,
    fun i ↦ resolventTransform_densityOfStates (κ := κ' i) (ha.comp (hφ i)) (π' i) hz]
  have h3 : Tendsto (fun i ↦ ∫ y, ‖solution κ a z (φ i y) - solution (κ' i) (a ∘ φ i) z y‖ ∂π' i)
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK0, hK⟩ := exists_forall_integral_norm_solution_comp_sub_le.{u, v} M hz
      (half_pos hε)
    filter_upwards [(h1 z hz).eventually_lt_const (show 0 < ε / (2 * K) by positivity)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
    refine (hK κ (κ' i) (π' i) a (φ i) z (hκ' i) ha (hφ i) (hM i) le_rfl).trans_lt ?_
    have h4 := mul_lt_mul_of_pos_left hi hK0
    have h5 : K * (ε / (2 * K)) = ε / 2 := by field_simp
    linarith
  have h6 : Tendsto (fun i ↦ ∫ y, solution κ a z (φ i y) ∂π' i -
      ∫ y, solution (κ' i) (a ∘ φ i) z y ∂π' i) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_) h3
    have hi {f : Y i → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ z.im⁻¹) : Integrable f (π' i) :=
      .of_bound hf.aestronglyMeasurable _ (.of_forall hb)
    rw [← integral_sub (f := fun y ↦ solution κ a z (φ i y))
      (hi ((measurable_solution κ a z).comp (hφ i)) fun y ↦ norm_solution_le hz _)
      (hi (measurable_solution _ _ _) fun y ↦ norm_solution_le hz _)]
    exact norm_integral_le_integral_norm _
  simpa using (h2 z hz).sub h6

/-- **The semicircle distribution as a limit.** If the total masses of reversible kernels tend to one
in the mean, the densities of states of the quadratic vector equation without shift converge weakly to
the semicircle distribution. -/
@[blueprint "thm:qve-semicircle-limit"
  (title := /-- Kernels with total masses close to one -/)
  (statement := /-- Along a filter let $\kappa_i$ be finite kernels on $Y_i$ that are reversible with respect to probability measures $\pi_i$, with total masses at most $M$ and $\int|\kappa_{i,y}(Y_i)-1|\,\pi_i(dy)\to0$. Then the densities of states of \cref{def:density-of-states} for $\kappa_i$ and $\pi_i$, without shift, converge weakly to the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- Apply \cref{thm:qve-averaged-convergence} to the identity kernel on a space $X$ with one point. The solution on $X$ is a number $m$ with $|m|\le1/\operatorname{Im}z$, and the error is $|1-\kappa_{i,y}(Y_i)|\,|m|$. The limit is the semicircle distribution by \cref{cor:qve-semicircle-averaged}. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_densityOfStates_semicircle (hκ' : ∀ i, (κ' i).IsReversible (π' i))
    (hM : ∀ i y, (κ' i y).real Set.univ ≤ M)
    (h : Tendsto (fun i ↦ ∫ y, |(κ' i y).real Set.univ - 1| ∂π' i) l (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, f t ∂densityOfStates (κ' i) 0 (π' i)) l
      (𝓝 (∫ t, f t ∂semicircle 0 1)) := by
  have key := tendsto_integral_densityOfStates (l := l) (κ := (Kernel.id : Kernel Unit Unit))
    (π := Measure.dirac ()) (a := 0) measurable_zero hκ' hM (φ := fun _ _ ↦ ())
    (fun _ ↦ measurable_const) (fun z hz ↦ ?_) (fun z hz ↦ by simp [tendsto_const_nhds]) f
  · rw [densityOfStates_eq_semicircle] at key
    exact key
  have h1 := h.const_mul ‖solution (Kernel.id : Kernel Unit Unit) 0 z ()‖
  rw [mul_zero] at h1
  refine h1.congr fun i ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Kernel.id_apply, integral_dirac, integral_const]
  have h2 (c : ℝ) (w : ℂ) : w - c • w = -((c - 1) • w) := by module
  rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]

end Sequences

section Matrices

variable {ι : Type*} {n : ι → Type u} [∀ k, Fintype (n k)] [∀ k, MeasurableSpace (n k)]
  [∀ k, DiscreteMeasurableSpace (n k)] {s : ∀ k, Matrix (n k) (n k) ℝ} {M : ℝ}

/-- The densities of states of matrices with uniformly bounded row sums are uniformly tight. -/
@[blueprint "lem:density-of-states-tight"
  (title := /-- Tightness of the densities of states -/)
  (statement := /-- Let $s_k$ be matrices with non-negative entries and row sums at most a common constant $M$. The densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, are carried by $[-2\sqrt M,2\sqrt M]$. In particular they are uniformly tight. -/)
  (proof := /-- \cref{cor:density-of-states-support}. -/)
  (latexEnv := "lemma")]
theorem isTightMeasureSet_range_densityOfStates_toKernel (hs : ∀ k i j, 0 ≤ s k i j)
    (hM : ∀ k i, ∑ j, s k i j ≤ M) : IsTightMeasureSet (Set.range fun k ↦
      densityOfStates (s k).toKernel 0 (uniformOn Set.univ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨Set.Icc (-(0 + 2 * √M)) (0 + 2 * √M), isCompact_Icc, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (densityOfStates_compl_Icc measurable_zero (by simp) (fun i ↦
    (Matrix.measureReal_toKernel_univ (hs k) i).trans_le (hM k i)) _).trans_le zero_le

/-- For symmetric matrices with bounded row sums that tend to one on average, the densities of states
converge weakly to the semicircle distribution. -/
@[blueprint "cor:qve-matrix-semicircle-limit"
  (title := /-- Row sums close to one -/)
  (statement := /-- Let $s_k$ be symmetric matrices with non-negative entries, of dimensions $N_k$, with row sums at most a common constant and $\frac1{N_k}\sum_i\bigl|\sum_j(s_k)_{ij}-1\bigr|\to0$ along a filter. Then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- The kernel of $s_k$ is reversible with respect to the uniform measure, \cref{lem:matrix-kernel-reversible}, and its total masses are the row sums. Apply \cref{thm:qve-semicircle-limit}. -/)
  (latexEnv := "corollary")]
theorem tendsto_integral_densityOfStates_toKernel_semicircle [∀ k, Nonempty (n k)] {l : Filter ι}
    (hs : ∀ k i j, 0 ≤ s k i j) (hsymm : ∀ k i j, s k i j = s k j i)
    (hM : ∀ k i, ∑ j, s k i j ≤ M)
    (h1 : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, |∑ j, s k i j - 1|) l (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn Set.univ)) l
      (𝓝 (∫ t, f t ∂semicircle 0 1)) := by
  refine tendsto_integral_densityOfStates_semicircle
    (fun k ↦ Matrix.isReversible_toKernel (hsymm k)) (M := M)
    (fun k i ↦ (Matrix.measureReal_toKernel_univ (hs k) i).trans_le (hM k i)) ?_ f
  simpa only [integral_uniformOn_univ, Matrix.measureReal_toKernel_univ (hs _), smul_eq_mul]
    using h1

end Matrices

end QVE

end
