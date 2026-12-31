/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import ProbLib.Probability.Diffusion.OneStep
public import ProbLib.RandomMatrix.DysonBrownian.EigenvalueKernel
public import ProbLib.RandomMatrix.DysonBrownian.Path

import Architect
import ProbLib.Probability.Kernel.MarkovChain
import ProbLib.RandomMatrix.DysonBrownian.EigenvalueLaw

/-!
# Dyson's theorem for finitely many times

Let `X` be the Dyson Brownian motion with `β = 1` or `β = 2` that starts at the distinct eigenvalues
of a Hermitian matrix `A`, and let `0 = t 0 ≤ t 1 ≤ ⋯ ≤ t k`. Let `V 0, …, V (k - 1)` be independent
matrices of the Gaussian ensemble with parameter `β`. The random matrices

  `S i = A + ∑_{j < i} √(t (j + 1) - t j) V j`

have the joint law of a matrix-valued Brownian motion that starts at `A`, at the times `t i`. We show
that `(X (t 0), …, X (t k))` has the law of the ordered eigenvalues of `(S 0, …, S k)`. So Dyson
Brownian motion and the eigenvalues of the matrix-valued Brownian motion have the same
finite-dimensional distributions. No matrix-valued Brownian motion has to be constructed.

Both processes are Markov chains with the same transition kernels `RandomMatrix.eigenvalueKernel`.

## Main statements

* `RandomMatrix.IsGaussianEnsemble.map_restrict_sortedEigenvalues_add`: the Markov property of the
  eigenvalues when an independent Gaussian matrix is added.
* `RandomMatrix.map_pi_eq_map_sortedEigenvalues_of_isDysonPath`: Dyson's theorem for finitely many
  times.

## References

* F. J. Dyson, *A Brownian-motion model for the eigenvalues of a random matrix*,
  J. Math. Phys. 3 (1962).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.

## Tags

Dyson Brownian motion, eigenvalues, GOE, GUE, finite-dimensional distributions
-/

public section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω' : Type*} {𝒢 mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {β : ℝ}

/-- **The Markov property of the eigenvalues.** Let `S` be a random Hermitian matrix that is known at
the present time, and real if `β = 1`, and let `U` be a matrix of the Gaussian ensemble that is
independent of the past. On every event of the past, the law of the ordered eigenvalues of `S + b U`
is obtained from the law of the ordered eigenvalues of `S` by the kernel `eigenvalueKernel U P' 1 b`. -/
@[blueprint "lem:eigenvalue-markov-step"
  (title := /-- The Markov property of the eigenvalues -/)
  (statement := /-- Let $\mathcal G$ be a $\sigma$-algebra, let $S$ be a $\mathcal G$-measurable Hermitian matrix, and real if $\beta=1$, and let $U$ be as in \cref{def:gaussian-ensemble-beta} and independent of $\mathcal G$. For $A\in\mathcal G$ and $b\in\mathbb R$, $\mathbb P(\lambda(S+bU)\in\cdot,A)=\mathbb E[\kappa_{1,b}(\lambda(S),\cdot);A]$ with the kernels of \cref{def:eigenvalue-kernel}. Here $\lambda$ is the vector of ordered eigenvalues, \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- By \cref{lem:independent-of-past} and Fubini the left side is an average over $S$ of the laws of the eigenvalues of $S+bU$ for fixed $S$, which are computed in \cref{thm:eigenvalue-kernel-intertwining}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.map_restrict_sortedEigenvalues_add {U : Ω' → Matrix n n ℂ}
    (hU : IsGaussianEnsemble U P' β) (h𝒢 : 𝒢 ≤ mΩ')
    (hind : Indep 𝒢 (MeasurableSpace.comap U inferInstance) P') {S : Ω' → Matrix n n ℂ}
    (hS : Measurable[𝒢] S) (hSh : ∀ ω, (S ω).IsHermitian)
    (hSr : β = 1 → ∀ ω i j, (S ω i j).im = 0) (b : ℝ) {A : Set Ω'} (hA : MeasurableSet[𝒢] A) :
    (P'.restrict A).map (fun ω ↦ (S ω + b • U ω).sortedEigenvalues) =
      ((P'.restrict A).map fun ω ↦ (S ω).sortedEigenvalues).bind (eigenvalueKernel U P' 1 b) := by
  have hUm := hU.isGaussianHermitian.measurable_matrix
  have hSm : Measurable S := hS.mono h𝒢 le_rfl
  have hf : Measurable fun p : Matrix n n ℂ × Matrix n n ℂ ↦ (p.1 + b • p.2).sortedEigenvalues :=
    measurable_sortedEigenvalues.comp (by fun_prop)
  have hpair := hind.map_restrict_prodMk h𝒢 hS hUm hA
  have : (fun ω ↦ (S ω + b • U ω).sortedEigenvalues) =
      (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ (p.1 + b • p.2).sortedEigenvalues) ∘
        fun ω ↦ (S ω, U ω) := rfl
  rw [this, ← Measure.map_map hf (hSm.prodMk hUm), hpair]
  ext B hB
  rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB),
    lintegral_map (measurable_measure_prodMk_left (hf hB)) hSm,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (g := fun ω ↦ (S ω).sortedEigenvalues) (Kernel.measurable_coe _ hB)
      (measurable_sortedEigenvalues.comp hSm)]
  refine lintegral_congr fun ω ↦ ?_
  have h := hU.map_sortedEigenvalues_eq (hSh ω) (fun hβ ↦ hSr hβ ω) 1 b
  simp only [one_smul] at h
  have hg : Measurable fun ω' ↦ (S ω + b • U ω').sortedEigenvalues :=
    measurable_sortedEigenvalues.comp (by fun_prop)
  rw [← h, Measure.map_apply hUm (measurable_prodMk_left (hf hB)), Measure.map_apply hg hB]
  rfl

section GaussianWalk

variable {k : ℕ} {V : Fin k → Ω' → Matrix n n ℂ}

/-- The filtration generated by a finite sequence of random matrices. At time `i` the matrices `V l`
with `l < i` are known. -/
@[blueprint "def:matrix-walk-filtration"
  (title := /-- The filtration of a sequence of matrices -/)
  (statement := /-- For random matrices $V_0,\dots,V_{k-1}$ let $\mathcal G_i=\sigma(V_l:l<i)$, $0\le i\le k$. -/)]
private noncomputable def walkFiltration (hV : ∀ j, Measurable (V j)) :
    Filtration (Fin (k + 1)) mΩ' where
  seq i := ⨆ l ∈ {l : Fin k | l.castSucc < i}, MeasurableSpace.comap (V l) inferInstance
  mono' _ _ hij := biSup_mono fun _ hl ↦ lt_of_lt_of_le hl hij
  le' _ := iSup₂_le fun l _ ↦ (hV l).comap_le

omit [IsProbabilityMeasure P'] [Fintype n] [DecidableEq n] in
/-- Properties of the partial sums. -/
@[blueprint "lem:matrix-walk"
  (title := /-- Partial sums of the matrices -/)
  (statement := /-- Let $A$ and $V_0,\dots,V_{k-1}$ be Hermitian, $c_j\in\mathbb R$ and $S_i=A+\sum_{j<i}c_jV_j$. Then $S_i$ is measurable for the $\sigma$-algebra $\mathcal G_i$ of \cref{def:matrix-walk-filtration} and Hermitian, and it is real if $A$ and all $V_j$ are real. -/)
  (proof := /-- Induction on $i$. -/)
  (latexEnv := "lemma")]
private theorem walk_properties [Finite n] (hV : ∀ j, Measurable (V j)) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hVh : ∀ j ω, (V j ω).IsHermitian) (c : Fin k → ℝ) (i : Fin (k + 1)) :
    (Measurable[walkFiltration hV i] fun ω ↦ A + Fin.partialSum (fun j ↦ c j • V j ω) i) ∧
      (∀ ω, (A + Fin.partialSum (fun j ↦ c j • V j ω) i).IsHermitian) ∧
      ((∀ a b, (A a b).im = 0) → (∀ j ω a b, (V j ω a b).im = 0) →
        ∀ ω a b, ((A + Fin.partialSum (fun j ↦ c j • V j ω) i) a b).im = 0) := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.partialSum_zero, add_zero]
    exact ⟨measurable_const, fun _ ↦ hA, fun h _ _ ↦ h⟩
  | succ j ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [Fin.partialSum_succ, ← add_assoc]
    refine ⟨?_, fun ω ↦ (h₂ ω).add ((hVh j ω).smul (.all _)), fun hAr hVr ω a b ↦ ?_⟩
    · have hVj : Measurable[walkFiltration hV j.succ] (V j) :=
        measurable_iff_comap_le.2 (le_iSup₂_of_le j j.castSucc_lt_succ le_rfl)
      exact (h₁.mono ((walkFiltration hV).mono j.castSucc_lt_succ.le) le_rfl).add
        (hVj.const_smul (c j))
    · rw [Matrix.add_apply, add_im, h₃ hAr hVr ω a b, Matrix.smul_apply, real_smul, im_ofReal_mul,
        hVr, mul_zero, add_zero]

end GaussianWalk

variable [LinearOrder n]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W X : ℝ≥0 → Ω → n → ℝ} {x : n → ℝ}

/-- **Dyson's theorem for finitely many times.** Let `A` be a Hermitian matrix with the distinct
eigenvalues `x i`, and real if `β = 1`. Let `X` be the Dyson Brownian motion that starts at `x`, let
`0 = t 0 ≤ t 1 ≤ ⋯ ≤ t k`, and let `V j`, `j < k`, be independent GOE matrices (`β = 1`) or GUE
matrices (`β = 2`). Then `(X (t 0), …, X (t k))` has the joint law of the ordered eigenvalues of the
matrices `A + ∑_{j < i} √(t (j + 1) - t j) V j`, `i ≤ k`. The map `monoEquivOfFin` enumerates the index
set of `X t` in its order. -/
@[blueprint "thm:dyson-multi-time"
  (title := /-- Dyson's theorem for finitely many times -/)
  (statement := /-- Let $A$ be Hermitian with ordered eigenvalues, \cref{def:sorted-eigenvalues}, $x_1>\dots>x_N$, and real if $\beta=1$. Let $X$ be an adapted process whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$ and noise $\sqrt{2/(\beta N)}\,W$, where $W$ is a Brownian motion, \cref{def:adapted-brownian}. Let $0=t_0\le t_1\le\dots\le t_k$, and let $V_1,\dots,V_k$ be independent GOE matrices ($\beta=1$) or GUE matrices ($\beta=2$), \cref{def:gaussian-ensemble-beta}. Then $(X_{t_0},\dots,X_{t_k})$ has the joint law of the vectors of ordered eigenvalues of $A+\sum_{j\le i}\sqrt{t_j-t_{j-1}}\,V_j$, $0\le i\le k$. -/)
  (proof := /-- Both sequences are Markov chains with the kernels $\kappa_{1,\sqrt{t_j-t_{j-1}}}$ of \cref{def:eigenvalue-kernel}: the first by \cref{thm:dyson-markov}, the second by \cref{lem:eigenvalue-markov-step,lem:matrix-walk}, since $V_j$ is independent of the $\sigma$-algebra $\mathcal G_{j-1}$ of \cref{def:matrix-walk-filtration}. The kernels do not depend on the choice of the Gaussian matrix, and both chains start at $x$, \cref{lem:dyson-path-zero}. Use \cref{thm:markov-chain-law}; the kernels are Markov by \cref{lem:eigenvalue-kernel-markov}. -/)
  (latexEnv := "theorem")]
theorem map_pi_eq_map_sortedEigenvalues_of_isDysonPath (hW : IsAdaptedBrownian W ℱ P)
    (hx : StrictAnti x) (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card n)) • W t ω) (X · ω))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hAr : β = 1 → ∀ i j, (A i j).im = 0)
    (hAx : ∀ i, x i = A.sortedEigenvalues ((monoEquivOfFin n rfl).symm i))
    {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht0 : t 0 = 0) (ht : Monotone t)
    {V : Fin k → Ω' → Matrix n n ℂ} (hV : ∀ j, IsGaussianEnsemble (V j) P' β)
    (hind : iIndepFun V P') :
    P.map (fun ω i ↦ X (t i) ω) = P'.map fun ω i l ↦
      (A + Fin.partialSum (fun j ↦ √(t j.succ - t j.castSucc : ℝ≥0) • V j ω) i).sortedEigenvalues
        ((monoEquivOfFin n rfl).symm l) := by
  have hVm (j : Fin k) := (hV j).isGaussianHermitian.measurable_matrix
  have hVr (hβ : β = 1) (j : Fin k) (ω : Ω') (a b : n) : (V j ω a b).im = 0 := by
    rcases hV j with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.im_eq_zero ω a b
    · exact absurd (hβ.symm.trans h) (by norm_num)
  set e := monoEquivOfFin n rfl
  set S : Fin (k + 1) → Ω' → Matrix n n ℂ := fun i ω ↦
    A + Fin.partialSum (fun j ↦ √(t j.succ - t j.castSucc : ℝ≥0) • V j ω) i
  have hS := walk_properties hVm hA (fun j ↦ (hV j).isGaussianHermitian.isHermitian)
    fun j ↦ √(t j.succ - t j.castSucc : ℝ≥0)
  let κ (j : Fin k) := eigenvalueKernel (V j) P' 1 √(t j.succ - t j.castSucc : ℝ≥0)
  have (j : Fin k) : IsMarkovKernel (κ j) := isMarkovKernel_eigenvalueKernel (hVm j) _ _
  let ℋ : Filtration (Fin (k + 1)) mΩ :=
    ⟨fun i ↦ ℱ (t i), fun i j h ↦ ℱ.mono (ht h), fun i ↦ ℱ.le _⟩
  have hr : Measurable fun (y : n → ℝ) l ↦ y (e l) :=
    measurable_pi_iff.2 fun l ↦ measurable_pi_apply _
  have hXu (u : ℝ≥0) : Measurable (X u) := (hXm u).mono (ℱ.le u) le_rfl
  have key : P.map (fun ω i l ↦ X (t i) ω (e l)) = P'.map fun ω i ↦ (S i ω).sortedEigenvalues := by
    refine map_eq_of_forall_restrict_map_eq_bind (κ := κ) (ℱ := ℋ) (ℋ := walkFiltration hVm)
      (X := fun i ω l ↦ X (t i) ω (e l)) (Y := fun i ω ↦ (S i ω).sortedEigenvalues)
      (fun i ↦ hr.comp (hXm (t i))) (fun i ↦ measurable_sortedEigenvalues.comp (hS i).1) ?_
      (fun j B hB ↦ ?_) fun j B hB ↦ ?_
    · have h0 : (fun ω l ↦ X (t 0) ω (e l)) =ᵐ[P] fun _ ↦ A.sortedEigenvalues := by
        filter_upwards [hX] with ω hω
        ext l
        simp [ht0, hω.apply_zero, hW.apply_zero ω, hAx, e]
      rw [Measure.map_congr h0]
      simp [S, Measure.map_const]
    · have h := map_restrict_eq_bind_eigenvalueKernel (hV j) hW hx hXu hX (t j.castSucc)
        (t j.succ - t j.castSucc) hB
      rwa [add_tsub_cancel_of_le (ht j.castSucc_lt_succ.le)] at h
    · have h := (hV j).map_restrict_sortedEigenvalues_add ((walkFiltration hVm).le j.castSucc) ?_
        (hS _).1 (hS _).2.1 (fun hβ ↦ (hS _).2.2 (hAr hβ) (hVr hβ))
        √(t j.succ - t j.castSucc : ℝ≥0) hB
      · simpa only [S, Fin.partialSum_succ, add_assoc] using h
      · have := indep_iSup_of_disjoint (fun l ↦ (hVm l).comap_le) hind.iIndep
          (S := {l : Fin k | l.castSucc < j.castSucc}) (T := {j}) (by simp)
        simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at this
        exact this
  have hr' : Measurable fun (v : Fin (k + 1) → Fin (Fintype.card n) → ℝ) i l ↦ v i (e.symm l) := by
    fun_prop
  have h := congrArg (Measure.map fun (v : Fin (k + 1) → Fin (Fintype.card n) → ℝ) i l ↦
    v i (e.symm l)) key
  have hXe : Measurable fun ω i l ↦ X (t i) ω (e l) :=
    measurable_pi_iff.2 fun i ↦ hr.comp (hXu (t i))
  have hSe : Measurable fun ω i ↦ (S i ω).sortedEigenvalues :=
    measurable_pi_iff.2 fun i ↦ measurable_sortedEigenvalues.comp
      ((hS i).1.mono ((walkFiltration hVm).le i) le_rfl)
  rw [Measure.map_map hr' hXe, Measure.map_map hr' hSe] at h
  simpa only [Function.comp_def, OrderIso.apply_symm_apply] using h

end RandomMatrix
