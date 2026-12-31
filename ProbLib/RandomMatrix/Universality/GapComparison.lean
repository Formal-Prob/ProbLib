/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.DysonBrownian.EigenvalueKernel
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.CouplingPath

import Architect
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.AffineSpectrum
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.ComparisonBounds
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Model.GaussianSplitting
import ProbLib.RandomMatrix.Universality.StaticCoupling

/-!
# Comparison of the gaps of a deformed matrix with those of a Gaussian ensemble

Let `V` be a deterministic sequence with a regular local density at the label `i`. We compare the gaps of
`diagonal V + √t U` at `i` with those of a GOE or GUE matrix `U'` at a label `r`.

For fixed `U'`, the sequence `V i + a (g j - g r)`, where `g` is the spectrum of `U'` and `a` matches the
densities, can be coupled with `V`. Averaged over `U'`, the matrix `a diagonal g + √t U` has the spectrum
of `√(a ^ 2 + t) U'` in law, because the law of `U` is invariant under conjugation. The change from
`√(a ^ 2 + t)` to `a` is negligible.

## Main statements

* `RandomMatrix.exists_gap_comparison`: the comparison, for bounded Lipschitz functions of finitely
  many gaps.

## Tags

random matrix, universality, eigenvalue gap, Gaussian orthogonal ensemble, Gaussian unitary ensemble
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RandomMatrix

/-! ### Laws -/

section Law

variable {n Ω Ω' : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {β : ℝ} {U : Ω → Matrix n n ℂ}
  {U' : Ω' → Matrix n n ℂ}

/-- The ordered eigenvalues of `A + c M` are measurable in `M`. -/
-- leanbrowse: supporting = measurability of the ordered eigenvalues
@[blueprint "lem:perturbed-eigenvalues-measurable"
  (title := /-- Measurability of the perturbed eigenvalues -/)
  (statement := /-- The ordered eigenvalues of $A+cM$ are measurable functions of $M$. -/)
  (proof := /-- \cref{cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "lemma")]
theorem measurable_sortedEigenvalues_add_smul (A : Matrix n n ℂ) (c : ℝ) :
    Measurable fun M : Matrix n n ℂ ↦ (A + c • M).sortedEigenvalues :=
  measurable_sortedEigenvalues.comp (.of_eval_matrix _ fun i j ↦
    (Matrix.measurable_apply.const_smul c).const_add (A i j))

end Law

section Average

variable {N : ℕ} {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} {β : ℝ} {U : Ω → Matrix (Fin N) (Fin N) ℂ}
  {U' : Ω' → Matrix (Fin N) (Fin N) ℂ}

/-- **Average over the initial spectrum.** -/
-- leanbrowse: supporting = Gaussian comparison
@[blueprint "prop:average-initial-spectrum"
  (title := /-- Average over the initial spectrum -/)
  (statement := /-- Let $U$ and $U^\prime$ belong to the ensemble with the same parameter, \cref{def:gaussian-ensemble-beta}, on two probability spaces. Let $\lambda$ denote the vector of ordered eigenvalues, \cref{def:sorted-eigenvalues}, let $\Phi$ be bounded and measurable, $a\in\mathbb R$ and $t\ge0$. Then $J=E_U\Phi\big(\lambda(a\operatorname{diag}(\lambda(U^\prime))+\sqrt tU)\big)$ is integrable in $U^\prime$ and $$E_{U^\prime}J=E\,\Phi\big(\lambda(\sqrt{a^2+t}\,U^\prime)\big).$$ -/)
  (proof := /-- By \cref{thm:eigenvalue-kernel-intertwining,lem:diagonal-decreasing-eigenvalues,lem:real-diagonal-adjoint} the inner expectation is the integral of $\Phi$ for the kernel of \cref{def:eigenvalue-kernel} with parameters $(a,\sqrt t)$ at $\lambda(U^\prime)$, and the law of $\lambda(cU^\prime)$ is the kernel with parameters $(0,c)$ at $\lambda(0)$, \cref{lem:gaussian-ensemble-same-law}. Compose the two kernels by \cref{thm:eigenvalue-kernel-comp}, see also \cref{lem:eigenvalue-kernel-markov,lem:perturbed-eigenvalues-measurable,lem:gaussian-ensemble-measurable}. -/)
  (latexEnv := "proposition")]
theorem integral_integral_sortedEigenvalues (hU : IsGaussianEnsemble U P β)
    (hU' : IsGaussianEnsemble U' P' β) {Φ : (Fin (Fintype.card (Fin N)) → ℝ) → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let J := fun ω' ↦ ∫ ω, Φ (a • diagonal (fun j ↦ ((U' ω').sortedEigenvalues
      (Fin.cast (Fintype.card_fin N).symm j) : ℂ)) + √t • U ω).sortedEigenvalues ∂P
    Integrable J P' ∧
      ∫ ω', J ω' ∂P' = ∫ ω', Φ (√(a ^ 2 + t) • U' ω').sortedEigenvalues ∂P' := by
  intro J
  have := hU.isProbabilityMeasure
  have hm := hU.measurable
  have hh := hU.isHermitian
  have := hU'.isProbabilityMeasure
  have hm' := hU'.measurable
  have hh' := hU'.isHermitian
  have hZ : β = 1 → ∀ i j, ((0 : Matrix (Fin N) (Fin N) ℂ) i j).im = 0 := fun _ _ _ ↦ rfl
  have hg : Measurable fun ω' ↦ (U' ω').sortedEigenvalues := measurable_sortedEigenvalues.comp hm'
  have := isMarkovKernel_eigenvalueKernel (P := P) hm a √t
  have := isMarkovKernel_eigenvalueKernel (P := P) hm 0 1
  have hJ (ω' : Ω') : J ω' =
      ∫ x, Φ x ∂eigenvalueKernel U P a √t (U' ω').sortedEigenvalues := by
    have h := hU.map_sortedEigenvalues_eq (isHermitian_diagonal_ofReal fun j ↦
      (U' ω').sortedEigenvalues (Fin.cast (Fintype.card_fin N).symm j)) (fun _ i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · rw [diagonal_apply_eq, Complex.ofReal_im]
        · rw [diagonal_apply_ne _ hij, Complex.zero_im]) a √t
    rw [sortedEigenvalues_diagonal_fin (fun k l hkl ↦ sortedEigenvalues_antitone _
      ((Fin.cast_le_cast _).2 hkl))] at h
    change _ = eigenvalueKernel U P a √t (U' ω').sortedEigenvalues at h
    have hM := (measurable_sortedEigenvalues_add_smul (a • diagonal fun j ↦
      ((U' ω').sortedEigenvalues (Fin.cast (Fintype.card_fin N).symm j) : ℂ)) √t).comp hm
    simp only [Function.comp_def] at hM
    rw [← h, integral_map hM.aemeasurable hΦ.aestronglyMeasurable]
  have hlaw (c : ℝ) : P'.map (fun ω' ↦ (c • U' ω').sortedEigenvalues) =
      eigenvalueKernel U P 0 c (0 : Matrix (Fin N) (Fin N) ℂ).sortedEigenvalues := by
    have h := measurable_sortedEigenvalues_add_smul (0 : Matrix (Fin N) (Fin N) ℂ) c
    calc _ = (P'.map U').map fun M ↦ (0 + c • M).sortedEigenvalues := by
          rw [Measure.map_map h hm']; simp only [Function.comp_def, zero_add]
      _ = P.map fun ω ↦ ((0 : ℝ) • (0 : Matrix (Fin N) (Fin N) ℂ) + c • U ω).sortedEigenvalues := by
          rw [← hU.map_eq hU', Measure.map_map h hm]; simp only [Function.comp_def, smul_zero]
      _ = _ := hU.map_sortedEigenvalues_eq isHermitian_zero hZ 0 c
  have hcomp := hU.eigenvalueKernel_comp 0 1 a √t
  rw [mul_zero, mul_one, Real.sq_sqrt ht] at hcomp
  have hi : Integrable Φ ((eigenvalueKernel U P a √t ∘ₖ eigenvalueKernel U P 0 1)
      (0 : Matrix (Fin N) (Fin N) ℂ).sortedEigenvalues) :=
    .of_bound hΦ.aestronglyMeasurable B (.of_forall hB)
  have h₁ := hi.integral_comp
  have h₂ := Kernel.integral_comp hi
  have hM := (measurable_sortedEigenvalues_add_smul (0 : Matrix (Fin N) (Fin N) ℂ)
    √(a ^ 2 + t)).comp hm'
  simp only [Function.comp_def, zero_add] at hM
  rw [hcomp, ← hlaw, integral_map hM.aemeasurable hΦ.aestronglyMeasurable] at h₂
  have hlaw1 := hlaw 1
  simp only [one_smul] at hlaw1
  rw [← hlaw1] at h₁ h₂
  constructor
  · simp only [funext hJ]
    exact h₁.comp_measurable hg
  · simp only [hJ]
    rw [h₂, integral_map hg.aemeasurable (by
      rw [hlaw1] at h₁ ⊢; exact h₁.aestronglyMeasurable)]

end Average

/-! ### Estimates -/

/-- Entries with close labels of a decreasing rigid sequence. -/
-- leanbrowse: supporting = close labels of a rigid sequence
@[blueprint "lem:rigid-close-labels"
  (title := /-- Entries with close labels -/)
  (statement := /-- Let $v\in\mathbb R^N$ be decreasing and rigid near $r$ with constants $c_1,c,C$ and error $e$, \cref{def:rigid-near}. If $|l-r|\le m\le c_1N$, then $|v_r-v_l|\le Cm/N+e$. -/)
  (proof := /-- The upper bound in the definition for the labels $r$ and $l$ in their order. -/)
  (latexEnv := "lemma")]
theorem IsRigidNear.abs_sub_le_of_label {N : ℕ} {v : Fin N → ℝ} {r l : Fin N}
    {ϱ c₁ c C e m : ℝ} (h : IsRigidNear v r ϱ c₁ c C e) (hv : Antitone v) (hC : 0 ≤ C)
    (hl : |(l : ℝ) - r| ≤ m) (hm : m ≤ c₁ * N) : |v r - v l| ≤ C * (m / N) + e := by
  have h0 : 0 ≤ c₁ * N := (abs_nonneg _).trans (hl.trans hm)
  have hr : |(r : ℝ) - r| ≤ c₁ * N := by rwa [sub_self, abs_zero]
  have key {k k' : Fin N} (hk : |(k : ℝ) - r| ≤ c₁ * N) (hk' : |(k' : ℝ) - r| ≤ c₁ * N)
      (hkk : k ≤ k') (hm : (k' : ℝ) - k ≤ m) : |v k - v k'| ≤ C * (m / N) + e := by
    rw [abs_of_nonneg (sub_nonneg.2 (hv hkk))]
    refine (h.sub_le k k' hk hk' hkk).trans ?_
    gcongr
  rcases le_total r l with hrl | hrl
  · exact key hr (hl.trans hm) hrl ((le_abs_self _).trans hl)
  · rw [abs_sub_comm]
    exact key (hl.trans hm) hr hrl (by rw [abs_sub_comm] at hl; exact (le_abs_self _).trans hl)

/-- The scales of the comparison. -/
@[blueprint "lem:gap-comparison-scales"
  (title := /-- Scales for the comparison -/)
  (statement := /-- Let $c_1>0$, $\varepsilon\ge0$ and $\theta+\varepsilon<1-\delta$. For all large $x$, $m\le c_1x$ and $\kappa^3x\cdot x^{-1+\delta}(Cm/x+x^{-1+\varepsilon})\le x^{-\theta}$. -/)
  (proof := /-- Compare exponents, \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_comparison_scales {κ δ ε θ c₁ C m : ℝ} (hc₁ : 0 < c₁)
    (h : θ + ε < 1 - δ) (hε : 0 ≤ ε) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ m ≤ c₁ * x ∧
      x * (κ * x ^ (-1 + δ) * κ * (κ * (C * (m / x) + x ^ (-1 + ε)))) ≤ x ^ (-θ) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (m / c₁),
    Real.eventually_mul_rpow_le (by linarith : -1 + δ < -θ) (2 * (κ ^ 3 * (C * m))),
    Real.eventually_mul_rpow_le (by linarith : -1 + δ + ε < -θ) (2 * κ ^ 3)] with x h0 h₁ h₂ h₃
  refine ⟨h0, by rwa [div_le_iff₀' hc₁] at h₁, ?_⟩
  have e : x * x ^ (-1 + ε) = x ^ ε := by
    rw [mul_comm, ← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [Real.rpow_add h0 (-1 + δ)] at h₃
  calc _ = κ ^ 3 * (C * m) * x ^ (-1 + δ) * (x / x) +
        κ ^ 3 * (x ^ (-1 + δ) * (x * x ^ (-1 + ε))) := by ring
    _ ≤ _ := by rw [e, div_self h0.ne']; linarith

/-- A Lipschitz function of a vector of gaps, in mean. -/
@[blueprint "lem:lipschitz-expectation-difference"
  (title := /-- Lipschitz functions of random vectors -/)
  (statement := /-- Let $F:\mathbb R^\iota\to\mathbb R$ be $K$-Lipschitz for the maximum norm, let $x$ and $y$ be random vectors such that $F(Nx)$ and $F(Ny)$ are integrable and $E|x_j-y_j|\le q$ for all $j$. Then $|EF(Nx)-EF(Ny)|\le K|\iota|Nq$. -/)
  (proof := /-- The maximum norm is at most the sum of the moduli. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_lipschitz_sub_le {Ω ι : Type*} [Fintype ι] {_ : MeasurableSpace Ω}
    {P : Measure Ω} {F : (ι → ℝ) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {x y : Ω → ι → ℝ}
    {N q : ℝ} (hN : 0 ≤ N) (hx : Integrable (fun ω ↦ F (N • x ω)) P)
    (hy : Integrable (fun ω ↦ F (N • y ω)) P)
    (hi : ∀ j, Integrable (fun ω ↦ x ω j - y ω j) P) (h : ∀ j, ∫ ω, |x ω j - y ω j| ∂P ≤ q) :
    |∫ ω, F (N • x ω) ∂P - ∫ ω, F (N • y ω) ∂P| ≤ K * (Fintype.card ι * (N * q)) := by
  have hs : Integrable (fun ω ↦ ∑ j, N * |x ω j - y ω j|) P :=
    integrable_finsetSum _ fun j _ ↦ (hi j).abs.const_mul N
  rw [← integral_sub hx hy]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hs.const_mul (K : ℝ)) (.of_forall fun ω ↦ ?_)).trans ?_
  · rw [← dist_eq_norm]
    refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.val_nonneg)
    refine (dist_pi_le_iff (Finset.sum_nonneg fun j _ ↦ by positivity)).2 fun j ↦ ?_
    rw [Real.dist_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg hN]
    exact Finset.single_le_sum (f := fun j ↦ N * |x ω j - y ω j|) (fun j _ ↦ by positivity)
      (Finset.mem_univ j)
  · rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hi j).abs.const_mul N]
    refine mul_le_mul_of_nonneg_left ?_ K.val_nonneg
    calc _ ≤ ∑ _j : ι, N * q := Finset.sum_le_sum fun j _ ↦ by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (h j) hN
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The gaps do not change under a shift of the diagonal matrix. -/
@[blueprint "lem:gap-affine-invariance"
  (title := /-- Gaps and shifts -/)
  (statement := /-- If $H$ is Hermitian and $g\in\mathbb R^n$, the differences of the ordered eigenvalues of $\operatorname{diag}(s+a(g-c))+H$ and of $a\operatorname{diag}(g)+H$ agree. -/)
  (proof := /-- \cref{lem:sorted-eigenvalues-diagonal-shift}. -/)
  (latexEnv := "lemma")]
private theorem sortedEigenvalues_affine_sub {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (g : n → ℝ) (s a c : ℝ)
    (k k' : Fin (Fintype.card n)) :
    (diagonal (fun j ↦ ((s + a * (g j - c) : ℝ) : ℂ)) + H).sortedEigenvalues k -
      (diagonal (fun j ↦ ((s + a * (g j - c) : ℝ) : ℂ)) + H).sortedEigenvalues k' =
    (a • diagonal (fun j ↦ (g j : ℂ)) + H).sortedEigenvalues k -
      (a • diagonal (fun j ↦ (g j : ℂ)) + H).sortedEigenvalues k' := by
  have e : a • diagonal (fun j ↦ (g j : ℂ)) = diagonal fun j ↦ ((a * g j : ℝ) : ℂ) := by
    rw [← diagonal_smul]; congr 1; ext j; simp
  have shift (j) : s + a * (g j - c) = a * g j + (s - a * c) := by ring
  simp only [e, shift,
    hH.sortedEigenvalues_diagonal_add_const, add_sub_add_right_eq_sub]

/-- The change of the variance of the noise does not matter, in mean. -/
@[blueprint "lem:gap-scaling-error"
  (title := /-- Change of the variance in mean -/)
  (statement := /-- Let $F$ be $K$-Lipschitz for the maximum norm with $|F|\le B$, $a>0$, $t\ge0$, and let $x$ be a random vector with $|x_q|\le d$ for all $q$ on an event $E$, where $N\frac tad\le b$. Then $|EF(N\sqrt{a^2+t}\,x)-EF(Nax)|\le Kb+2BP(E^c)$. -/)
  (proof := /-- \cref{lem:sqrt-sum-variance,lem:expectation-from-event}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_scaling_le {Ω ι : Type*} [Fintype ι] {_ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : (ι → ℝ) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {E : Set Ω} (hE : MeasurableSet E) {B N a t d b : ℝ} (hB : ∀ x, |F x| ≤ B) (hN : 0 ≤ N)
    (ha : 0 < a) (ht : 0 ≤ t) {x : Ω → ι → ℝ} (hx : Measurable x) (hb : 0 ≤ b)
    (hd : N * (t / a * d) ≤ b) (h : ∀ ω ∈ E, ∀ q, |x ω q| ≤ d) :
    |∫ ω, F (N • √(a ^ 2 + t) • x ω) ∂P - ∫ ω, F (N • a • x ω) ∂P| ≤
      K * b + 2 * B * P.real Eᶜ := by
  have hi (c : ℝ) : Integrable (fun ω ↦ F (N • c • x ω)) P :=
    .of_bound (hF.continuous.measurable.comp ((hx.const_smul c).const_smul N)).aestronglyMeasurable
      B (.of_forall fun ω ↦ hB _)
  rw [← integral_sub (hi _) (hi _)]
  have hKb : 0 ≤ K * b := by positivity
  refine (abs_integral_le_integral_abs).trans ((integral_abs_le_of_event hE
    (integrable_const (K * b)) (M := 2 * B) (fun ω hω ↦ ?_) fun ω ↦ (abs_sub _ _).trans (by
      linarith [hB (N • √(a ^ 2 + t) • x ω), hB (N • a • x ω)])).1.trans_eq (by
        rw [integral_const, probReal_univ, one_smul]))
  rw [← Real.dist_eq]
  refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.val_nonneg)
  refine (dist_pi_le_iff hb).2 fun q ↦ le_trans ?_ hd
  simp only [Real.dist_eq, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hN]
  gcongr
  · exact Real.abs_sqrt_sq_add_sub_le ha ht
  · exact h ω hω q

/-! ### The comparison -/

/-- The signed offsets of `l` from `i` and of `l'` from `k` agree and have size at most `M`.
Eigenvalues have decreasing, zero-based labels. Addition avoids truncated subtraction in `ℕ`.
An empty family imposes no conditions. -/
@[blueprint "def:matching-offsets"
  (title := /-- Matching label offsets -/)
  (statement := /-- Number eigenvalues from zero in decreasing order. The families $l,l'$ have matching offsets from $i,k$ if $l_j-i=l'_j-k$ and $|l_j-i|\le M$ for every $j$. -/)]
def HasMatchingOffsets {ι : Type*} {N N' : ℕ} (i k : Fin N) (l l' : ι → Fin N') (M : ℝ) : Prop :=
  (∀ j, (l j : ℕ) + k = l' j + i) ∧ ∀ j, |(l j : ℝ) - i| ≤ M

section Comparison

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- A function of the gaps at a label is measurable. -/
-- leanbrowse: supporting = measurability of functions of the gaps
@[blueprint "lem:gap-function-measurable"
  (title := /-- Measurability of a function of gaps -/)
  (statement := /-- If $F$ is Lipschitz, $x\mapsto F\big((N(x_k-x_{l_q}))_q\big)$ is measurable. -/)
  (proof := /-- It is continuous. -/)
  (latexEnv := "lemma")]
theorem measurable_gap_function {m : ℕ} {F : (ι → ℝ) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (k : Fin m) (l : ι → Fin m) (N : ℝ) :
    Measurable fun x : Fin m → ℝ ↦ F (N • fun q ↦ x k - x (l q)) := by
  refine hF.continuous.measurable.comp (measurable_pi_iff.2 fun q ↦ ?_)
  exact ((measurable_pi_apply k).sub (measurable_pi_apply (l q))).const_smul N

/-- The comparison for two deterministic sequences, in law. -/
@[blueprint "prop:gap-comparison-deterministic"
  (title := /-- Comparison of gaps for two sequences -/)
  (statement := /-- Let $c_1,c,C,\kappa>0$, $m\in\mathbb R$, $0<\delta\le\frac18$ and $\varepsilon,\theta\ge0$ with $\theta+\varepsilon<\delta/12$. There is $N_0$ such that the following holds for $N\ge N_0$. Let $V,V^\prime\in\mathbb R^N$ be decreasing with entries in $[-N,N]$, rigid near $i$ and near $r$ with the same density, constants $c_1,c,C$ and error $N^{-1+\varepsilon}$, \cref{def:rigid-near}, and $V^\prime_r=V_i$. Let $N^{-1+\delta}\le\kappa t$, $t\le\kappa N^{-1+\delta}$ and let $U$ belong to the ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}. Let $F:\mathbb R^\iota\to\mathbb R$ be bounded and $K$-Lipschitz for the maximum norm, and let $|j_q|\le m$ for $q\in\iota$. Then the expectations of $F$ at the vectors $N(\lambda_i-\lambda_{i+j_q})_q$ for $\operatorname{diag}(V)+\sqrt tU$ and $N(\lambda_r-\lambda_{r+j_q})_q$ for $\operatorname{diag}(V^\prime)+\sqrt tU$ differ by at most $K|\iota|N^{-\theta}$. -/)
  (proof := /-- Each expectation depends only on the law of $U$, \cref{lem:gaussian-ensemble-same-expectation,lem:perturbed-eigenvalues-measurable,lem:gap-function-measurable}. So replace $U$ by the two blocks of one matrix of size $2N$, \cref{lem:gaussian-ensemble-label-block,cor:gue-exists,cor:goe-exists}, and apply \cref{thm:static-coupling,lem:lipschitz-expectation-difference,lem:gaussian-ensemble-measurable}. -/)
  (latexEnv := "proposition")]
private theorem exists_comparison_of_isRigidNear.{v} {c₁ c C κ δ ε θ : ℝ} (m : ℝ) (hc₁ : 0 < c₁)
    (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hθε : θ + ε < δ / 12) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {i r : Fin N} {ϱ t β B : ℝ} {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix (Fin N) (Fin N) ℂ}
      {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ≥0},
      N₀ ≤ N → IsGaussianEnsemble U P β → Antitone V → Antitone V' → (∀ j, |V j| ≤ N) →
      (∀ j, |V' j| ≤ N) → IsRigidNear V i ϱ c₁ c C (N ^ (-1 + ε)) →
      IsRigidNear V' r ϱ c₁ c C (N ^ (-1 + ε)) → V' r = V i → (N : ℝ) ^ (-1 + δ) ≤ κ * t →
      t ≤ κ * (N : ℝ) ^ (-1 + δ) → LipschitzWith K F → (∀ x, |F x| ≤ B) →
      ∀ (k k' : Fin (Fintype.card (Fin N))) (l l' : ι → Fin (Fintype.card (Fin N))),
      (k : ℕ) = i → (k' : ℕ) = r → HasMatchingOffsets i r l l' m →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      let H' := fun ω ↦ diagonal (fun a ↦ (V' a : ℂ)) + √t • U ω
      |∫ ω, F ((N : ℝ) • fun q ↦ (H ω).sortedEigenvalues k - (H ω).sortedEigenvalues (l q)) ∂P -
        ∫ ω, F ((N : ℝ) • fun q ↦ (H' ω).sortedEigenvalues k' -
          (H' ω).sortedEigenvalues (l' q)) ∂P| ≤ K * (Fintype.card ι * (N : ℝ) ^ (-θ)) := by
  obtain ⟨N₀, h⟩ := exists_static_coupling.{0} m hc₁ hc hC hκ hδ hδ' hε hθ hθε
  refine ⟨N₀, ?_⟩
  intro N V V' i r ϱ t β B Ω _ P U ι _ F K hN hU hV hV' hVN hVN' hR hR' hVV ht ht' hF hB k k' l l'
    hk hk' offsets H H'
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 i.pos
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin (2 * N) × Fin (2 * N) × Bool → ℝ) →
      Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ,
      IsGaussianEnsemble Y (stdGaussianMeasure (Fin (2 * N) × Fin (2 * N) × Bool)) β := by
    rcases hU with ⟨hβ, -⟩ | ⟨hβ, -⟩
    · exact (exists_isGOE _).imp fun Y hY ↦ .inl ⟨hβ, hY⟩
    · exact (exists_isGUE _).imp fun Y hY ↦ .inr ⟨hβ, hY⟩
  have hYi := hY.sqrt_two_smul_submatrix_labelShift
  have hm (z : Fin N → ℝ) (k : Fin (Fintype.card (Fin N))) (l : ι → Fin (Fintype.card (Fin N))) :=
    (measurable_gap_function hF k l N).comp
      (measurable_sortedEigenvalues_add_smul (diagonal fun a ↦ (z a : ℂ)) √t)
  have e₁ := hU.integral_eq (hYi i) (hm V k l)
  have e₂ := hU.integral_eq (hYi r) (hm V' k' l')
  simp only [Function.comp_apply] at e₁ e₂
  have hi (z : Fin N → ℝ) (k : Fin (Fintype.card (Fin N))) (l : ι → Fin (Fintype.card (Fin N)))
      (j : Fin N) : Integrable _ (stdGaussianMeasure (Fin (2 * N) × Fin (2 * N) × Bool)) :=
    have := (hYi j).isProbabilityMeasure
    .of_bound ((hm z k l).comp (hYi j).measurable).aestronglyMeasurable B
      (.of_forall fun ω ↦ hB _)
  rw [e₁, e₂]
  have hq (q : ι) := h hN hY hV hV' hVN hVN' hR hR' hVV ht ht' k (l q) k' (l' q) hk hk'
    (offsets.1 q)
    (offsets.2 q)
  refine (abs_integral_lipschitz_sub_le hF hN0.le (hi V k l i) (hi V' k' l' r)
    (fun q ↦ (hq q).1) fun q ↦ (hq q).2).trans_eq ?_
  rw [show -1 - θ = -θ + -1 by ring, Real.rpow_add hN0, Real.rpow_neg_one]
  field_simp

/-- **Comparison of gaps with a Gaussian ensemble.** Let `V` be a decreasing sequence that is rigid near
the label `i` with density `ϱ`. After the addition of `√t U` with `t ≍ N ^ (-1 + δ)`, the rescaled gaps at the
label `i` have nearly the same law as those of a GOE or GUE matrix `U'` at the label `r`, multiplied by
the constant `a` that matches the two densities. For a GUE or GOE matrix with density `ϱ'` near the
eigenvalue with label `r`, this constant is `a = ϱ' / ϱ`.

The event `E` is the set where the spectrum of `U'` is rigid. Its probability is part of the bound and is
not estimated here; it follows from rigidity of the eigenvalues of `U'` and the smoothness of the
semicircle density. For `E = ∅` the bound is trivial. The matrices `U` and `U'` may live on different
probability spaces, and only their laws matter. -/
@[blueprint "thm:gap-comparison"
  (title := /-- Comparison of gaps with a Gaussian ensemble -/)
  (statement := /-- Let $c_1,c,C,\kappa>0$, $m\in\mathbb R$, $0<\delta\le\frac18$ and $\varepsilon,\theta\ge0$ with $\theta+\varepsilon<\delta/12$. There is $N_0$ such that the following holds for $N\ge N_0$. Let $U$ and $U^\prime$ be two GOE or two GUE matrices of size $N$, \cref{def:gaussian-ensemble-beta}. Let $V\in\mathbb R^N$ be decreasing with entries in $[-N,N]$, rigid near $i$ with density $\varrho$, constants $c_1,c,C$ and error $N^{-1+\varepsilon}$, \cref{def:rigid-near}. Let $N^{-1+\delta}\le\kappa t$, $t\le\kappa N^{-1+\delta}$ and $1\le\kappa a$. Let $e$ and $g$ be the ordered eigenvalues, \cref{def:sorted-eigenvalues}, of $\operatorname{diag}(V)+\sqrt tU$ and of $U^\prime$. Let $E$ be an event on which the sequence $V_i+a(g_j-g_r)$, $0\le j<N$, has entries in $[-N,N]$ and is rigid near $r$ with the same density, constants and error. Let $F:\mathbb R^\iota\to[-B,B]$ be $K$-Lipschitz for the maximum norm. Let $j_q$, $q\in\iota$, be integers with $|j_q|\le m$ such that $i+j_q$ and $r+j_q$ are labels, as in \cref{def:matching-offsets}. Then $$\Big|\mathbb E\,F\big(N(e_i-e_{i+j_q})_q\big)-\mathbb E\,F\big(Na(g_r-g_{r+j_q})_q\big)\Big|\le K(|\iota|+1)N^{-\theta}+4B\,\mathbb P(E^c).$$ -/)
  (proof := /-- For fixed $U^\prime$ in $E$ compare $V$ with $V^\prime_j=V_i+a(g_j-g_r)$ by \cref{prop:gap-comparison-deterministic}. The gaps for $V^\prime$ are those of $a\operatorname{diag}(g)+\sqrt tU$, \cref{lem:gap-affine-invariance}. Average over $U^\prime$ with \cref{lem:expectation-from-likely-property,lem:bounded-expectation,lem:gap-function-measurable}: by \cref{prop:average-initial-spectrum,lem:sorted-eigenvalues-smul} the result is the expectation for the gaps $\sqrt{a^2+t}\,(g_r-g_{r+j_q})$. On $E$ these gaps are at most of order $N^{-1+\varepsilon}$ by \cref{lem:rigid-close-labels}, so \cref{lem:gap-scaling-error,lem:gap-comparison-scales} replace $\sqrt{a^2+t}$ by $a$. -/)
  (latexEnv := "theorem")]
theorem exists_gap_comparison.{v, w} {c₁ c C κ δ ε θ : ℝ} (m : ℝ) (hc₁ : 0 < c₁)
    (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hθε : θ + ε < δ / 12) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} {V : Fin N → ℝ} {i r : Fin N} {ϱ t a β B : ℝ} {Ω : Type v} {Ω' : Type w}
      {_ : MeasurableSpace Ω} {_ : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
      {U : Ω → Matrix (Fin N) (Fin N) ℂ} {U' : Ω' → Matrix (Fin N) (Fin N) ℂ} {E : Set Ω'}
      {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ≥0},
      N₀ ≤ N → IsGaussianEnsemble U P β → IsGaussianEnsemble U' P' β → Antitone V →
      (∀ j, |V j| ≤ N) → IsRigidNear V i ϱ c₁ c C (N ^ (-1 + ε)) →
      (N : ℝ) ^ (-1 + δ) ≤ κ * t → t ≤ κ * (N : ℝ) ^ (-1 + δ) → 1 ≤ κ * a →
      let g := fun ω (j : Fin N) ↦
        (U' ω).sortedEigenvalues (Fin.cast (Fintype.card_fin N).symm j)
      MeasurableSet E → (∀ ω ∈ E, (∀ j, |V i + a * (g ω j - g ω r)| ≤ N) ∧
        IsRigidNear (fun j ↦ V i + a * (g ω j - g ω r)) r ϱ c₁ c C (N ^ (-1 + ε))) →
      LipschitzWith K F → (∀ x, |F x| ≤ B) → ∀ l l' : ι → Fin N,
      HasMatchingOffsets i r l l' m →
      let e := fun ω (j : Fin N) ↦ (diagonal (fun a ↦ (V a : ℂ)) + √t • U ω).sortedEigenvalues
        (Fin.cast (Fintype.card_fin N).symm j)
      |∫ ω, F ((N : ℝ) • fun q ↦ e ω i - e ω (l q)) ∂P -
        ∫ ω, F ((N : ℝ) • fun q ↦ a * (g ω r - g ω (l' q))) ∂P'| ≤
          K * ((Fintype.card ι + 1) * (N : ℝ) ^ (-θ)) + 4 * B * P'.real Eᶜ := by
  obtain ⟨N₁, h₁⟩ := exists_comparison_of_isRigidNear.{v} m hc₁ hc hC hκ hδ hδ' hε hθ hθε
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_comparison_scales (κ := κ) (δ := δ) (C := C) (m := |m|) hc₁
      (by linarith : θ + ε < 1 - δ) hε))
  refine ⟨max N₁ N₂, ?_⟩
  intro N V i r ϱ t a β B Ω Ω' _ _ P P' U U' E ι _ F K hN hU hU' hV hVN hR ht ht' hκa g hE hEg
    hF hB l l' offsets e
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.1 hN
  obtain ⟨h0, s₁, s₂⟩ := h₂ N hN₂
  have := hU.isProbabilityMeasure
  have hm := hU.measurable
  have hh := hU.isHermitian
  have := hU'.isProbabilityMeasure
  have hm' := hU'.measurable
  have hh' := hU'.isHermitian
  have ht0 : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos h0 _).trans_le ht) hκ.le
  have ha : 0 < a := pos_of_mul_pos_right (one_pos.trans_le hκa) hκ.le
  let cs : Fin N → Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm
  have hanti (ω : Ω') : Antitone (g ω) := fun j j' hj ↦
    sortedEigenvalues_antitone _ ((Fin.cast_le_cast _).2 hj)
  have hg : Measurable fun ω ↦ (U' ω).sortedEigenvalues := measurable_sortedEigenvalues.comp hm'
  have hκa' : 1 / a ≤ κ := by rwa [div_le_iff₀ ha]
  have he : 0 ≤ C * (|m| / N) + (N : ℝ) ^ (-1 + ε) := by positivity
  obtain ⟨hJi, hJ⟩ := integral_integral_sortedEigenvalues hU hU'
    (measurable_gap_function hF (cs r) (fun q ↦ cs (l' q)) N) (fun x ↦ hB _) a ht0.le
  have key (ω : Ω') (hω : ω ∈ E) := h₁ hN₁ hU hV (V' := fun j ↦ V i + a * (g ω j - g ω r))
    (fun j j' hj ↦ by
      have := mul_le_mul_of_nonneg_left (hanti ω hj) ha.le
      linarith) hVN (hEg ω hω).1 hR (hEg ω hω).2 (by simp) ht ht' hF hB (cs i) (cs r)
    (fun q ↦ cs (l q)) (fun q ↦ cs (l' q)) rfl rfl ⟨offsets.1, offsets.2⟩
  simp only [sortedEigenvalues_affine_sub ((hh _).smul (star_trivial √t))] at key
  have k₁ := abs_integral_le_of_measure_compl_le (p := (· ∈ E))
    (ofReal_measureReal (μ := P') (s := Eᶜ)).ge measureReal_nonneg (by positivity) key fun ω ↦
      (abs_sub _ _).trans (add_le_add (abs_integral_le_of_abs_le fun ω ↦ hB _)
        (abs_integral_le_of_abs_le fun ω ↦ hB _))
  rw [integral_sub (integrable_const _) hJi, integral_const, probReal_univ, one_smul] at k₁
  have k₂ := abs_integral_scaling_le (P := P') hF hE hB h0.le ha ht0.le
    (x := fun ω q ↦ g ω r - g ω (l' q)) (d := κ * (C * (|m| / N) + (N : ℝ) ^ (-1 + ε)))
    (b := (N : ℝ) ^ (-θ)) (measurable_pi_iff.2 fun q ↦
      ((measurable_pi_apply (cs r)).comp hg).sub ((measurable_pi_apply (cs (l' q))).comp hg))
    (by positivity) (le_trans (by
          rw [div_eq_mul_one_div t a]; gcongr) s₂) fun ω hω q ↦ by
      have hl' : |(l' q : ℝ) - r| ≤ |m| := by
        have : (l q : ℝ) + r = l' q + i := by exact_mod_cast offsets.1 q
        rw [show (l' q : ℝ) - r = l q - i by linarith]
        exact (offsets.2 q).trans (le_abs_self m)
      have h := (hEg ω hω).2.abs_sub_le_of_label (fun j j' hj ↦ by
        have := mul_le_mul_of_nonneg_left (hanti ω hj) ha.le
        linarith) hC.le hl' s₁
      rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos ha] at h
      calc _ ≤ (κ * a) * |g ω r - g ω (l' q)| := le_mul_of_one_le_left (abs_nonneg _) hκa
        _ = κ * (a * |g ω r - g ω (l' q)|) := mul_assoc _ _ _
        _ ≤ _ := by gcongr
  rw [hJ] at k₁
  simp only [(hh' _).sortedEigenvalues_smul (Real.sqrt_nonneg _), ← mul_sub] at k₁
  refine (abs_sub_le _ _ _).trans ((add_le_add k₁ k₂).trans_eq ?_)
  ring

end Comparison

end RandomMatrix

end
