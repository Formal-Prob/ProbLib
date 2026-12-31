/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.RandomMatrix.LocalLaw.IsotropicBootstrap
import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent

/-!
# The isotropic local law

The local law for `⟨w, (G - diag m) v⟩` with deterministic vectors `w` and `v`, as a consequence of
the law for the diagonal entries of the Green function. The theorem has the entrywise law as a
hypothesis, so it applies wherever that law is known, in the bulk and at the edges.

## Main statements

* `RandomMatrix.stochDominated_isotropic_of_diagonal`: the isotropic law from the diagonal entries.

## Implementation notes

The heights are at most the dimension, for large dimensions. The number `ρ i` is any upper bound for
the imaginary part of the solution at the spectral parameter, not necessarily its maximum.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, isotropic local law, Green function
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

/-- The numerical inequality behind the improvement of the bound. -/
@[blueprint "lem:iso-scale-inequality"
  (title := /-- The scale of one step -/)
  (statement := /-- Let $N\ge1$, $\eta>0$, $e,\rho\ge0$, $1\le a\le\sqrt N$, $\sqrt{\frac\rho{N\eta}}\le B$, $\frac1{N\eta}\le B$, $M^2\le\frac\rho\eta$ and $e\le a^2B$. Then $\sqrt{\frac{\rho+e}{N\eta}}+\frac{M+e}{\sqrt N}\le4aB$. -/)
  (proof := /-- $\sqrt{\frac e{N\eta}}\le aB$, $\frac M{\sqrt N}\le\sqrt{\frac\rho{N\eta}}$ and $\frac e{\sqrt N}\le aB$. -/)
  (latexEnv := "lemma")]
private theorem scale_le {N η M e ρ B a : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (he : 0 ≤ e)
    (hρ : 0 ≤ ρ) (ha : 1 ≤ a) (haN : a ≤ √N) (h1 : √(ρ / (N * η)) ≤ B) (h2 : (N * η)⁻¹ ≤ B)
    (hMρ : M ^ 2 ≤ ρ / η) (heB : e ≤ a ^ 2 * B) :
    √((ρ + e) / (N * η)) + (M + e) / √N ≤ 4 * (a * B) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < √N := Real.sqrt_pos.2 hN0
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans h1
  have h3 : √(e / (N * η)) ≤ a * B := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc e / (N * η) = e * (N * η)⁻¹ := div_eq_mul_inv _ _
      _ ≤ a ^ 2 * B * B := by gcongr
      _ = _ := by ring
  have h4 : √((ρ + e) / (N * η)) ≤ B + a * B := by
    have h7 := Real.sq_sqrt (by positivity : 0 ≤ ρ / (N * η))
    have h8 := Real.sq_sqrt (by positivity : 0 ≤ e / (N * η))
    have h9 := mul_nonneg (Real.sqrt_nonneg (ρ / (N * η))) (Real.sqrt_nonneg (e / (N * η)))
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (add_le_add h1 h3)
    rw [add_div]
    nlinarith
  have h5 : M / √N ≤ B := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) h1
    rw [div_pow, Real.sq_sqrt hN0.le, mul_comm N, ← div_div]
    gcongr
  have h6 : e / √N ≤ a * B := by
    rw [div_le_iff₀ hr]
    calc e ≤ a ^ 2 * B := heB
      _ = a * B * a := by ring
      _ ≤ _ := by gcongr
  have h7 : B ≤ a * B := le_mul_of_one_le_left hB ha
  rw [add_div M]
  linarith

/-- The bound of one step, in terms of the error `B`. -/
@[blueprint "lem:iso-step-improves"
  (title := /-- The bound of one step in terms of the error -/)
  (statement := /-- Let $N\ge1$, $\eta>0$, $\rho,\Psi\ge0$, $B=\Psi+\sqrt{\frac\rho{N\eta}}+\frac1{N\eta}$, $0<\nu\le1$, $e=\min\{1,N^\nu B\}$ and $X=\min\{|K|,\sqrt{\rho/\eta}\}+e$. Then $(1+X)^2\Big(\sqrt{\frac{\rho+e}{N\eta}}+\frac X{\sqrt N}+X\Psi\Big)\le(2+|K|)^2(5+|K|)N^{\nu/2}B$. -/)
  (proof := /-- \cref{lem:iso-scale-inequality} with $a=N^{\nu/2}$, and $X\le|K|+1$, $\Psi\le B$. -/)
  (latexEnv := "lemma")]
private theorem step_bound_le {N η K ρ Ψ B ν : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hΨ : 0 ≤ Ψ) (hB : B = Ψ + √(ρ / (N * η)) + (N * η)⁻¹) (hν0 : 0 < ν) (hν : ν ≤ 1) :
    (1 + (min |K| √(ρ / η) + min 1 (N ^ ν * B))) ^ 2 *
      (√((ρ + min 1 (N ^ ν * B)) / (N * η)) + (min |K| √(ρ / η) + min 1 (N ^ ν * B)) / √N +
        (min |K| √(ρ / η) + min 1 (N ^ ν * B)) * Ψ) ≤
      (2 + |K|) ^ 2 * (5 + |K|) * (N ^ (ν / 2) * B) := by
  have hN0 : 0 < N := by linarith
  have h1 : 0 ≤ (N * η)⁻¹ := by positivity
  have h2 := Real.sqrt_nonneg (ρ / (N * η))
  have hB0 : 0 ≤ B := by linarith
  have ha : 1 ≤ N ^ (ν / 2) := Real.one_le_rpow hN (by linarith)
  set e := min 1 (N ^ ν * B)
  set M := min |K| √(ρ / η)
  have he0 : 0 ≤ e := le_min zero_le_one (by positivity)
  have hM0 : 0 ≤ M := le_min (abs_nonneg K) (Real.sqrt_nonneg _)
  have hsc : √((ρ + e) / (N * η)) + (M + e) / √N ≤ 4 * (N ^ (ν / 2) * B) := by
    refine scale_le hN hη he0 hρ ha ?_ (by linarith) (by linarith) ?_ ?_
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    · refine (pow_le_pow_left₀ hM0 (min_le_right _ _) 2).trans_eq ?_
      exact Real.sq_sqrt (div_nonneg hρ hη.le)
    · refine (min_le_right _ _).trans_eq ?_
      rw [← Real.rpow_natCast (N ^ (ν / 2)), ← Real.rpow_mul hN0.le]
      congr 2
      push_cast
      ring
  have hXK : M + e ≤ |K| + 1 := add_le_add (min_le_left _ _) (min_le_left _ _)
  have hX0 : 0 ≤ M + e := add_nonneg hM0 he0
  have hΨB : Ψ ≤ N ^ (ν / 2) * B :=
    (by linarith : Ψ ≤ B).trans (le_mul_of_one_le_left hB0 ha)
  calc _ ≤ (1 + (|K| + 1)) ^ 2 * (4 * (N ^ (ν / 2) * B) + (|K| + 1) * (N ^ (ν / 2) * B)) := by
        gcongr
    _ = _ := by ring

/-- The conditions of one step. -/
@[blueprint "lem:iso-step-conditions"
  (title := /-- The conditions of one step -/)
  (statement := /-- Let $N\ge1$, $0<\eta\le N$, $X,\rho\ge0$ and $e\ge\min\{1,\frac1{N\eta}\}$. Then $\varphi=\sqrt{\frac{\rho+e}{N\eta}}+\frac X{\sqrt N}$ satisfies $\varphi\ge N^{-2}$, $\varphi^2\ge\frac{X^2}N$ and $N\eta\varphi^2\ge\rho+e$. -/)
  (proof := /-- $\frac1{N\eta}\ge N^{-2}$ and $e\ge N^{-2}$. -/)
  (latexEnv := "lemma")]
private theorem step_conditions {N η X e ρ : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hηN : η ≤ N)
    (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (he : (N * η)⁻¹ ≤ e ∨ 1 ≤ e) :
    (N ^ 2)⁻¹ ≤ √((ρ + e) / (N * η)) + X / √N ∧
      X ^ 2 / N ≤ (√((ρ + e) / (N * η)) + X / √N) ^ 2 ∧
      ρ + e ≤ N * η * (√((ρ + e) / (N * η)) + X / √N) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have h2 : (N ^ 2)⁻¹ ≤ (N * η)⁻¹ := by rw [sq]; gcongr
  have h3 : (N ^ 2)⁻¹ ≤ e :=
    he.elim h2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hN)).trans
  have he0 : 0 ≤ e := (by positivity : 0 ≤ (N ^ 2)⁻¹).trans h3
  have hY0 : 0 ≤ (ρ + e) / (N * η) := by positivity
  have hq0 : 0 ≤ X / √N := by positivity
  refine ⟨le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le ?_) hq0, ?_, ?_⟩
  · rw [sq, div_eq_mul_inv]
    gcongr
    linarith
  · calc _ = (X / √N) ^ 2 := by rw [div_pow, Real.sq_sqrt hN0.le]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · calc ρ + e = N * η * ((ρ + e) / (N * η)) := by field_simp
      _ = N * η * √((ρ + e) / (N * η)) ^ 2 := by rw [Real.sq_sqrt hY0]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hq0

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {C K γ c : ℝ}
  {μ : ℕ → ℝ} {E η ρ Ψ : ι → ℝ}

/-- The error of the isotropic law. -/
@[blueprint "def:iso-error"
  (title := /-- The error of the isotropic law -/)
  (statement := /-- Let $B=\Psi+\sqrt{\frac\rho{N\eta}}+\frac1{N\eta}$. -/)]
private noncomputable def err (n : ι → Type*) [∀ i, Fintype (n i)] (η ρ Ψ : ι → ℝ) (i : ι) : ℝ :=
  Ψ i + √(ρ i / (Fintype.card (n i) * η i)) + (Fintype.card (n i) * η i)⁻¹

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
@[blueprint "lem:iso-error-nonneg"
  (title := /-- The error is non-negative -/)
  (statement := /-- If $\eta>0$ and $\Psi\ge0$, the error of \cref{def:iso-error} is non-negative. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem err_nonneg (hη0 : ∀ i, 0 < η i) (hΨ0 : ∀ i, 0 ≤ Ψ i) (i : ι) :
    0 ≤ err n η ρ Ψ i := by
  have := hΨ0 i
  have := hη0 i
  unfold err
  positivity

section Sharp

variable (hW : ∀ i, IsWignerType (H i) (P i))
  (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (hη0 : ∀ i, 0 < η i)
  (hηN : ∀ i, (Fintype.card (n i) : ℝ)⁻¹ ≤ η i ∨ Fintype.card (n i) = 0)
  (hηle : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, η i ≤ Fintype.card (n i))
  (hK : ∀ i a,
    ‖QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + η i * Complex.I) a‖ ≤ K)
  (hρ0 : ∀ i, 0 ≤ ρ i)
  (hρ : ∀ i a,
    (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + η i * Complex.I) a).im ≤ ρ i)
  (hΨ0 : ∀ i, 0 ≤ Ψ i)
  (hdiag : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (E q.1 + η q.1 * Complex.I) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (E q.1 + η q.1 * Complex.I) q.2‖)
      fun q _ ↦ Ψ q.1)

omit [∀ i, DecidableEq (n i)] in
include hη0 hK hρ in
@[blueprint "lem:iso-solution-min"
  (title := /-- Two bounds for the solution -/)
  (statement := /-- Let $\eta>0$, and let the solution of \cref{def:iso-solution-height} at the height $\eta$ satisfy $|m_a|\le K$ and $\operatorname{Im}m_a\le\rho$. Then $|m_a|\le\min\{|K|,\sqrt{\rho/\eta}\}$. -/)
  (proof := /-- $\eta|m_a|^2\le\operatorname{Im}m_a$, \cref{lem:qve-solution-matrix}. -/)
  (latexEnv := "lemma")]
private theorem norm_isotropicSolution_le_min (i : ι) (a : n i) :
    ‖isotropicSolution H P E η i a‖ ≤ min |K| √(ρ i / η i) := by
  refine le_min ((hK i a).trans (le_abs_self K)) (Real.le_sqrt_of_sq_le ?_)
  have h := (QVE.solution_toKernel_spec (varianceMatrix_nonneg (H i) (P i)) 0
    (z := E i + η i * Complex.I) (by simpa using hη0 i) a).2.2
  rw [show (E i + η i * Complex.I : ℂ).im = η i by simp] at h
  rw [le_div_iff₀ (hη0 i), mul_comm]
  exact h.trans (hρ i a)

include hη0 hK hρ0 hρ in
/-- The bounds for the forms that follow from a bound for the difference. -/
@[blueprint "lem:iso-forms-of-difference"
  (title := /-- Bounds for the forms from the difference -/)
  (statement := /-- In the situation of \cref{lem:iso-solution-min} let $\rho\ge0$ and $|G_{xy}(\eta)-m_{xy}(\eta)|\prec e$ uniformly in $x,y$, with \cref{def:iso-form-height,def:iso-solution-form-height}. Then $|G_{xy}(\eta)|\prec\min\{|K|,\sqrt{\rho/\eta}\}+e$ and $\operatorname{Im}G_{xx}(\eta)\prec\rho+e$ uniformly. -/)
  (proof := /-- Add the bounds of \cref{lem:diagonal-form-norm,lem:diagonal-form-im,lem:iso-solution-min}, \cref{lem:stoch-dominated-add}. -/)
  (latexEnv := "lemma")]
private theorem forms_of_diff {e : ι → ℝ}
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ e q.1) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E η q ω‖)
      (fun q _ ↦ min |K| √(ρ q.1 / η q.1) + e q.1) ∧
    StochDominated (fun q : Σ i, UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ (isotropicForm H E η ⟨q.1, q.2, q.2⟩ ω).im)
      fun q _ ↦ ρ q.1 + e q.1 := by
  have hM0 (i : ι) : 0 ≤ min |K| √(ρ i / η i) := le_min (abs_nonneg K) (Real.sqrt_nonneg _)
  constructor
  · refine ((StochDominated.refl
      (P := fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (X := fun q _ ↦ min |K| √(ρ q.1 / η q.1)) fun q _ ↦ hM0 q.1).add h1).mono (fun q ω ↦ ?_)
      fun q ω ↦ le_rfl
    have h2 := norm_dotProduct_diagonal_le (hM0 q.1) (norm_isotropicSolution_le_min hη0 hK hρ q.1)
      q.snd.fst.property
      q.snd.snd.property
    have h3 := norm_add_le (isotropicSolutionForm H P E η q)
      (isotropicForm H E η q ω - isotropicSolutionForm H P E η q)
    rw [add_sub_cancel] at h3
    exact h3.trans (add_le_add_left h2 _)
  · refine ((StochDominated.refl (P := fun q : Σ i, UnitClosedBall (n i) ↦ P q.1)
      (X := fun q _ ↦ ρ q.1) fun q _ ↦ hρ0 q.1).add
      (h1.comp fun q : Σ i, UnitClosedBall (n i) ↦ ⟨q.1, q.2, q.2⟩)).mono (fun q ω ↦ ?_)
      fun q ω ↦ le_rfl
    have h2 := im_dotProduct_diagonal_le (hρ0 q.1) (hρ q.1) q.2.property
    have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm
      (isotropicForm H E η ⟨q.1, q.2, q.2⟩ ω - isotropicSolutionForm H P E η ⟨q.1, q.2, q.2⟩))
    rw [Complex.sub_im] at h3
    linarith

include hW hC hμ hη0 hηN hηle hK hρ0 hρ hΨ0 hdiag in
/-- The bound of one step, started from `N ^ ν * B`. -/
@[blueprint "lem:iso-sharp-step-raw"
  (title := /-- One step of the improvement -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type} with uniformly flat variance matrices and uniform moment bounds, \cref{def:flat,def:relative-moment-bounds}. Let $\eta\ge\frac1N$, and $\eta\le N$ for large $N$, and let the solution at $z=E+i\eta$ satisfy $|m_a|\le K$ and $\operatorname{Im}m_a\le\rho$. Let $|G_{aa}(z)-m_a(z)|\prec\Psi$ uniformly in $a$, with $\rho,\Psi\ge0$ deterministic. Let $B$ be the error of \cref{def:iso-error}, $\nu>0$, $e=\min\{1,N^\nu B\}$ and $X=\min\{|K|,\sqrt{\rho/\eta}\}+e$. If $|G_{xy}(\eta)-m_{xy}(\eta)|\prec e$ uniformly in $x,y$, then $|G_{xy}(\eta)-m_{xy}(\eta)|\prec(1+X)^2\Big(\sqrt{\frac{\rho+e}{N\eta}}+\frac X{\sqrt N}+X\Psi\Big)$ uniformly in $x,y$. -/)
  (proof := /-- \cref{lem:iso-step-uniform} with the bounds of \cref{lem:iso-forms-of-difference}. The conditions are \cref{lem:iso-step-conditions}. Here $\eta\le N$ is used. -/)
  (latexEnv := "lemma")]
private theorem sharp_step_aux {ν : ℝ} (hν0 : 0 < ν)
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ min 1 ((Fintype.card (n q.1) : ℝ) ^ ν * err n η ρ Ψ q.1)) :
    let e : ι → ℝ := fun i ↦ min 1 ((Fintype.card (n i) : ℝ) ^ ν * err n η ρ Ψ i)
    let X : ι → ℝ := fun i ↦ min |K| √(ρ i / η i) + e i
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ (1 + X q.1) ^ 2 * (√((ρ q.1 + e q.1) / (Fintype.card (n q.1) * η q.1)) +
        X q.1 / √(Fintype.card (n q.1)) + X q.1 * Ψ q.1) := by
  intro e X
  have hB0 := err_nonneg (n := n) (ρ := ρ) hη0 hΨ0
  have he0 (i : ι) : 0 ≤ e i := le_min zero_le_one (mul_nonneg (by positivity) (hB0 i))
  have hX0 (i : ι) : 0 ≤ X i :=
    add_nonneg (le_min (abs_nonneg K) (Real.sqrt_nonneg _)) (he0 i)
  obtain ⟨hX, hY⟩ := forms_of_diff (e := e) hη0 hK hρ0 hρ h1
  refine stochDominated_isotropicForm_sub hW hC hμ hη0 hK (X := X) (Y := fun i ↦ ρ i + e i) (Ψ := Ψ)
    (φ := fun i ↦ √((ρ i + e i) / (Fintype.card (n i) * η i)) + X i / √(Fintype.card (n i)))
    hX0 hΨ0 (fun i ↦ add_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (hX0 i) (Real.sqrt_nonneg _))) ?_ hX hY hdiag
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 1, hηle,
    eventually_const_le_rpow (fun i ↦ Fintype.card (n i)) (|K| + 1)
      (show (0 : ℝ) < 1 / 4 by norm_num)] with i hi hiN hKi
  have hi1 : (1 : ℝ) ≤ Fintype.card (n i) := hi
  obtain ⟨h2, h3, h4⟩ := step_conditions hi1 (hη0 i) hiN
    (hX0 i) (hρ0 i) (e := e i) (by
      have h5 : ((Fintype.card (n i) : ℝ) * η i)⁻¹ ≤ err n η ρ Ψ i := by
        have := hΨ0 i
        have := Real.sqrt_nonneg (ρ i / (Fintype.card (n i) * η i))
        simp only [err]; linarith
      rcases min_choice 1 ((Fintype.card (n i) : ℝ) ^ ν * err n η ρ Ψ i) with h | h
      · exact .inr h.ge
      · exact .inl ((h5.trans (le_mul_of_one_le_left (hB0 i)
          (Real.one_le_rpow hi1 hν0.le))).trans_eq h.symm))
  exact ⟨(hηN i).resolve_right fun h ↦ by simp [h] at hi1; linarith,
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hKi, h2, h3, h4⟩

include hW hC hμ hη0 hηN hηle hK hρ0 hρ hΨ0 hdiag in
/-- The bound improves from `N ^ ν * B` to `N ^ (ν / 2) * B`. -/
@[blueprint "lem:iso-sharp-step"
  (title := /-- The exponent is halved -/)
  (statement := /-- In the situation of \cref{lem:iso-sharp-step-raw} let $\nu\le1$. If $|G_{xy}(\eta)-m_{xy}(\eta)|\prec\min\{1,N^\nu B\}$ uniformly in $x,y$, then $|G_{xy}(\eta)-m_{xy}(\eta)|\prec\min\{1,N^{\nu/2}B\}$ uniformly in $x,y$. -/)
  (proof := /-- \cref{lem:iso-sharp-step-raw,lem:iso-step-improves,lem:stoch-dominated-min}. -/)
  (latexEnv := "lemma")]
private theorem sharp_step {ν : ℝ} (hν0 : 0 < ν) (hν : ν ≤ 1)
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ min 1 ((Fintype.card (n q.1) : ℝ) ^ ν * err n η ρ Ψ q.1)) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ min 1 ((Fintype.card (n q.1) : ℝ) ^ (ν / 2) * err n η ρ Ψ q.1) := by
  have hB0 := err_nonneg (n := n) (ρ := ρ) hη0 hΨ0
  have h2 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ (2 + |K|) ^ 2 * (5 + |K|) *
        ((Fintype.card (n q.1) : ℝ) ^ (ν / 2) * err n η ρ Ψ q.1) := by
    refine (sharp_step_aux hW hC hμ hη0 hηN hηle hK hρ0 hρ hΨ0 hdiag hν0 h1).trans
      (.of_le ?_ (.of_forall fun q ω ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hB0 q.1))))
    filter_upwards [eventually_le_size (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦
      Fintype.card (n q.1)) 1] with q hq ω
    have h3 : err n η ρ Ψ q.1 = Ψ q.1 + √(ρ q.1 / (Fintype.card (n q.1) * η q.1)) +
      (Fintype.card (n q.1) * η q.1)⁻¹ := rfl
    exact step_bound_le hq (hη0 q.1) (hρ0 q.1) (hΨ0 q.1) h3 hν0 hν
  have h3 := (h1.mono (fun _ _ ↦ le_rfl) (Y' := fun _ _ ↦ (1 : ℝ))
    fun _ _ ↦ min_le_left _ _).min_of_const_mul h2 (by positivity)
      fun q _ ↦ mul_nonneg (by positivity) (hB0 q.1)
  exact h3

include hW hη0 hK hΨ0 in
/-- The trivial bound, from which the improvement starts. -/
@[blueprint "lem:iso-base-bound"
  (title := /-- Start of the improvement -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type}. Let $\eta>0$, and let the solution at $E+i\eta$ be bounded by $K$. Let $\Psi\ge0$. Let $B$ be the error of \cref{def:iso-error}. If $|G_{xy}(\eta)|\prec1$ uniformly in $x,y$, then $|G_{xy}(\eta)-m_{xy}(\eta)|\prec\min\{1,NB\}$ uniformly in $x,y$. -/)
  (proof := /-- The difference is $\prec1+|K|$, \cref{lem:diagonal-form-norm}. It is also at most $\frac2\eta\le2NB$, \cref{lem:unit-form-opnorm,prop:green-norm,cor:qve-solution-norm}. Apply \cref{lem:stoch-dominated-min}. -/)
  (latexEnv := "lemma")]
private theorem base_bound
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E η q ω‖) fun _ _ ↦ 1) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ min 1 ((Fintype.card (n q.1) : ℝ) * err n η ρ Ψ q.1) := by
  have hB0 := err_nonneg (n := n) (ρ := ρ) hη0 hΨ0
  have h2 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun _ _ ↦ 1 := by
    refine ((h1.add (.refl (P := fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (X := fun _ _ ↦ |K|) fun _ _ ↦ abs_nonneg K)).mono (fun q ω ↦ ?_)
      fun q ω ↦ le_rfl).mono_const (c := 1 + |K|) (by positivity) (fun _ _ ↦ zero_le_one)
      fun q ω ↦ by simp
    exact norm_sub_le_of_le le_rfl (norm_dotProduct_diagonal_le (abs_nonneg K)
      (fun a ↦ (hK q.1 a).trans (le_abs_self K)) q.snd.fst.property q.snd.snd.property)
  have h3 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
      fun q _ ↦ 2 * ((Fintype.card (n q.1) : ℝ) * err n η ρ Ψ q.1) := by
    refine .of_le ?_ (.of_forall fun q ω ↦ by have := hB0 q.1; positivity)
    filter_upwards [eventually_le_size (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦
      Fintype.card (n q.1)) 1] with q hq ω
    have hz : (E q.1 + η q.1 * Complex.I : ℂ).im = η q.1 := by simp
    have hz0 : 0 < (E q.1 + η q.1 * Complex.I : ℂ).im := by rw [hz]; exact hη0 q.1
    have h4 := (norm_dotProduct_mulVec_le_l2_opNorm _ q.2.1.property q.2.2.property).trans
      (((hW q.1).isHermitian ω).norm_greenFunction_le hz0.ne')
    have h5 := norm_dotProduct_diagonal_le (inv_nonneg.2 hz0.le)
      (QVE.norm_solution_le (κ := (varianceMatrix (H q.1) (P q.1)).toKernel) (a := 0) hz0)
      q.snd.fst.property q.snd.snd.property
    rw [hz, abs_of_pos (hη0 q.1)] at h4
    rw [hz] at h5
    have h6 : (η q.1)⁻¹ ≤ (Fintype.card (n q.1) : ℝ) * err n η ρ Ψ q.1 := by
      have h7 : ((Fintype.card (n q.1) : ℝ) * η q.1)⁻¹ ≤ err n η ρ Ψ q.1 := by
        have := hΨ0 q.1
        have := Real.sqrt_nonneg (ρ q.1 / (Fintype.card (n q.1) * η q.1))
        simp only [err]; linarith
      have h8 : (0 : ℝ) < Fintype.card (n q.1) := by linarith
      calc (η q.1)⁻¹ = Fintype.card (n q.1) * ((Fintype.card (n q.1) : ℝ) * η q.1)⁻¹ := by
            field_simp
        _ ≤ _ := by gcongr
    exact (norm_sub_le_of_le h4 h5).trans (by linarith)
  exact h2.min_of_const_mul h3 zero_le_two fun q _ ↦ mul_nonneg (by positivity) (hB0 q.1)

end Sharp

/-- **The isotropic law from the diagonal entries, for families.** Consider Wigner-type matrices of
dimension `N` with flat variance matrices and uniform relative moment bounds, and spectral
parameters `z = E + i η` with `N ^ (-1 + γ) ≤ η`, and `η ≤ N` for large `N`. Suppose that the
solution `m` is bounded by `K` at the heights between `η` and `max η 1`, that the diagonal entries
of the Green function are within `N ^ (-c)` of `m` at these heights, and within `Ψ` at `z`. If
`Im m ≤ ρ` at `z`, then `|⟨w, (G - diag m) v⟩|` is stochastically dominated by
`Ψ + √(ρ / (N * η)) + 1 / (N * η)` for deterministic `w`, `v` of norm at most one. Only diagonal
entries are used. The bound is uniform in `w` and `v`, which may depend on the index of the family.
-/
@[blueprint "thm:isotropic-of-diagonal"
  (title := /-- The isotropic law from the diagonal entries -/)
  (statement := /-- Let $C,K$, moment constants $\mu$ and $\gamma,c>0$ be given. Consider a family of random matrices $H$ of dimension $N$ as in \cref{def:wigner-type}, with flat variance matrices, \cref{def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $z=E+i\eta$ with $\eta\ge N^{-1+\gamma}$, $\eta>0$, and $\eta\le N$ for large $N$, let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix, and suppose that $|m_a(E+ih)|\le K$ for $h\in[\eta,\max\{\eta,1\}]$. Suppose that $|G_{aa}(E+ih)-m_a(E+ih)|\prec N^{-c}$ uniformly in $a$ for every choice of such heights $h$, and that $|G_{aa}(z)-m_a(z)|\prec\Psi$ uniformly in $a$, where $\Psi\ge0$ is deterministic, \cref{def:stoch-dominated}. Let $\rho\ge0$ and $\operatorname{Im}m_a(z)\le\rho$ for all $a$. Then $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\prec\Psi+\sqrt{\frac\rho{N\eta}}+\frac1{N\eta}$ for deterministic vectors $w,v$ of norm at most one, uniformly in everything but the constants. -/)
  (proof := /-- All forms at the height $\eta$ are bounded, \cref{thm:iso-a-priori}. Hence the bound $\min\{1,N^\nu B\}$ with $\nu=1$ holds, where $B$ is the error of \cref{def:iso-error}, by \cref{lem:iso-base-bound}. By \cref{lem:iso-sharp-step} it holds for $\nu=2^{-k}$ and every $k$. The factor $N^\nu$ is absorbed, \cref{lem:stoch-dominated-absorb-power}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_isotropic_of_diagonal (hγ : 0 < γ) (hc : 0 < c)
    (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (hη0 : ∀ i, 0 < η i)
    (hη : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ η i)
    (hηle : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, η i ≤ Fintype.card (n i))
    (hK : ∀ i, ∀ h ∈ Set.Icc (η i) (max (η i) 1), ∀ a,
      ‖QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + h * Complex.I) a‖ ≤ K)
    (hdiag : ∀ h : ι → ℝ, (∀ i, h i ∈ Set.Icc (η i) (max (η i) 1)) →
      StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
        (fun q ω ↦ ‖greenFunction (H q.1 ω) (E q.1 + h q.1 * Complex.I) q.2 q.2 -
          QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
            (E q.1 + h q.1 * Complex.I) q.2‖)
        fun q _ ↦ (Fintype.card (n q.1) : ℝ) ^ (-c))
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ : ∀ i a,
      (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + η i * Complex.I) a).im ≤ ρ i)
    (hΨ0 : ∀ i, 0 ≤ Ψ i)
    (hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (E q.1 + η q.1 * Complex.I) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (E q.1 + η q.1 * Complex.I) q.2‖)
      fun q _ ↦ Ψ q.1)
    {w v : ∀ i, n i → ℂ} (hw : ∀ i, ∑ a, ‖w i a‖ ^ 2 ≤ 1) (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 ≤ 1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (E i + η i * Complex.I) - diagonal
        (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + η i * Complex.I))) *ᵥ v i‖)
      fun i _ ↦ Ψ i + √(ρ i / (Fintype.card (n i) * η i)) + (Fintype.card (n i) * η i)⁻¹ := by
  have hmem (i : ι) : η i ∈ Set.Icc (η i) (max (η i) 1) := ⟨le_rfl, le_max_left _ _⟩
  have hKη (i : ι) (a : n i) := hK i _ (hmem i) a
  have hηN (i : ι) : (Fintype.card (n i) : ℝ)⁻¹ ≤ η i ∨ Fintype.card (n i) = 0 :=
    (Nat.eq_zero_or_pos _).symm.imp_left fun h ↦
      Real.inv_le_of_rpow_neg_one_add_le (by exact_mod_cast h) hγ.le (hη i)
  have hB0 := err_nonneg (n := n) (ρ := ρ) hη0 hΨ0
  have hbd := stochDominated_isotropicForm_one hW hC hμ hη0 hγ hη hc hK hdiag
  have hk (k : ℕ) :
      StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
        (fun q ↦ Fintype.card (n q.1))
        (fun q ω ↦ ‖isotropicForm H E η q ω - isotropicSolutionForm H P E η q‖)
        fun q _ ↦ min 1 ((Fintype.card (n q.1) : ℝ) ^ ((1 : ℝ) / 2 ^ k) * err n η ρ Ψ q.1) := by
    induction k with
    | zero =>
      simpa using base_bound hW hη0 hKη hΨ0 hbd
    | succ k ih =>
      have := sharp_step hW hC hμ hη0 hηN hηle hKη hρ0 hρ hΨ0 hΨ (ν := 1 / 2 ^ k) (by positivity)
        (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) ih
      rwa [div_div, ← pow_succ] at this
  refine .of_forall_rpow_mul fun ε hε ↦ ?_
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := (hk k).comp fun i ↦ ⟨i, ⟨w i, hw i⟩, ⟨v i, hv i⟩⟩
  refine StochDominated.trans (h1.mono (fun i ω ↦ ?_) fun i ω ↦ le_rfl) (.of_le ?_ ?_)
  · rw [sub_mulVec, dotProduct_sub]
  · filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 1] with i hi ω
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (hB0 i))
    refine Real.rpow_le_rpow_of_exponent_le hi ?_
    rw [one_div, ← inv_pow, ← one_div]
    exact hk'.le
  · exact .of_forall fun i ω ↦ mul_nonneg (by positivity) (hB0 i)

end Family

end RandomMatrix
