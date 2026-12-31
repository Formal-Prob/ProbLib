/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.ResolventEnergy

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.ResolventPair

/-!
# Eigenvalue velocities in a spectral window

A diagonal perturbation with velocity `D` moves an eigenvalue with velocity
`∑ k, D k * ‖v k‖ ^ 2` for some unit eigenvector `v` whenever the eigenvalue is differentiable.
Subtracting the velocity `c` of the window centre amounts to replacing `D k` by `D k - c`.
The resolvent energy of that weight controls every choice of eigenvector at once.

## Main statements

* `RandomMatrix.exists_velocity_bound_of_integral_energy_le` bounds all centred velocities
  in the window by one integrable random variable.

## Tags

random matrix, eigenvalue, velocity, resolvent energy
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

/-- **Velocity in a moving window.** A bound on the expected energy gives one bound for
all unit eigenvectors in the closed window, including those in multiple eigenspaces. -/
@[blueprint "prop:velocity-window"
  (title := /-- Velocity relative to a moving centre -/)
  (statement := /-- Let $H=\operatorname{diag}V+\sqrt t\,U$ with $U$ as in \cref{def:gaussian-ensemble-beta}, $N\ge1$, $t\ge0$, and let $D$ be real. For $\eta,B>0$, assume $4N\eta^2\mathbb E\mathcal E(D-c,E+i\eta,H)\le B^2$ with the energy of \cref{def:resolvent-energy}. There is an integrable $\Psi\ge0$ with $\mathbb E\Psi\le B$ such that $\big|\sum_k D_k|v_k|^2-c\big|\le\Psi$ for every unit eigenvector of $H$ with eigenvalue in $[E-\eta,E+\eta]$. -/)
  (proof := /-- The squared velocity is bounded by $4N\eta^2\mathcal E$ by \cref{lem:eigenvector-energy} and unit normalisation. Apply \cref{lem:measurable-square-root-bound} using \cref{lem:resolvent-energy-integrable,lem:resolvent-energy-measurable,lem:resolvent-energy-nonneg,lem:real-diagonal-adjoint,lem:gaussian-ensemble-sqrt-smul,lem:gaussian-ensemble-probability}. -/)
  (latexEnv := "proposition")]
theorem exists_velocity_bound_of_integral_energy_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix n n ℂ}
    {V D : n → ℝ} {t β E η c B : ℝ} (hU : IsGaussianEnsemble U P β)
    (ht : 0 ≤ t) (hη : 0 < η) (hB : 0 < B) :
    let H := fun ω ↦ diagonal (fun k ↦ (V k : ℂ)) + √t • U ω
    let z := (E : ℂ) + η * Complex.I
    let W := fun k ↦ ((D k - c : ℝ) : ℂ)
    4 * Fintype.card n * η ^ 2 * (∫ ω, resolventEnergy W z (H ω) ∂P) ≤ B ^ 2 →
    ∃ Ψ : Ω → ℝ, (∀ ω, 0 ≤ Ψ ω) ∧ Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ B ∧
      ∀ ω (μ : ℝ) (v : n → ℂ), H ω *ᵥ v = (μ : ℂ) • v → ∑ k, ‖v k‖ ^ 2 = 1 →
        |μ - E| ≤ η → |∑ k, D k * ‖v k‖ ^ 2 - c| ≤ Ψ ω := by
  intro H z W henergy
  have := hU.isProbabilityMeasure
  obtain ⟨_, hX, -, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht
  have hV := isHermitian_diagonal_ofReal V
  have hz : 0 < z.im := by simpa [z] using hη
  have hm : Measurable H := (Measurable.of_eval_matrix _ hX.measurable).const_add _
  let Z := fun ω ↦ 4 * Fintype.card n * η ^ 2 * resolventEnergy W z (H ω)
  have hi : Integrable Z P := (integrable_resolventEnergy hV hX hz W).const_mul _
  have hb : ∫ ω, Z ω ∂P ≤ B ^ 2 := by
    unfold Z
    rw [integral_const_mul]
    exact henergy
  obtain ⟨Ψ, -, hpos, hint, hmean, -, hbound⟩ := exists_measurable_bound
    (Z := Z) ((measurable_resolventEnergy hm W z).const_mul _)
    (fun ω ↦ mul_nonneg (by positivity) (resolventEnergy_nonneg _ _ _)) hi
    (by positivity) hb MeasurableSet.empty (le_refl 0)
  refine ⟨Ψ, hpos, hint, by simpa [Real.sqrt_sq hB.le] using hmean, ?_⟩
  intro ω μ v hv hv1 hμ
  have hw : |μ - z.re| ≤ z.im := by simpa [z] using hμ
  have hs := norm_sum_mul_norm_sq_eigenvector_sq_le (hV.add (hX.isHermitian ω)) hz hw hv hv1 W
  simp only [W, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv1, mul_one] at hs
  have him : z.im = η := by simp [z]
  rw [him] at hs
  exact (add_zero _).symm.trans_le (hbound ω _ hs)

end RandomMatrix

end
