/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.TraceNorm
public import ProbLib.Probability.VanishInProbability

import Architect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Deterministic equivalents of random matrices

Two families of random matrices `A i` and `B i`, usually of growing size and with `B i`
deterministic, are asymptotically equivalent if `tr (C i (A i - B i)) → 0` in probability for all
deterministic test matrices `C i` of trace norm at most one. If `B i` is deterministic it is called
a deterministic equivalent of `A i`. The entries of `A i - B i` tend to zero, but its operator norm
in general does not.

Design. The index `i` runs along an arbitrary filter, and the matrices may live on different
probability spaces. A sequence is the case `ι = ℕ`, `l = atTop`. For a sample covariance matrix one
can take for `i` the pair of the dimensions, or all data of the model. The test matrices contain two
classes that are used in practice:

* `C = v uᴴ` with unit vectors gives the bilinear forms `uᴴ (A - B) v`, in particular the entries;
* `C = N⁻¹ M` with a bounded matrix `M` gives normalized traces `N⁻¹ tr M (A - B)`.

Conversely, the bilinear forms are sufficient if they tend to zero in the mean, uniformly in the
unit vectors. This is how deterministic equivalents are proved. They are also sufficient if `A i`
and `B i` are bounded in operator norm; the bound is used in the proof given here.

Not treated: almost sure convergence, Hadamard products, and functions of the matrices beyond sums,
products and derivatives.

## Main definitions

* `RandomMatrix.AsymptoticallyEquivalentInProb`: asymptotic equivalence.

## Main statements

* `RandomMatrix.AsymptoticallyEquivalentInProb.refl`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.symm`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.trans`.
* `RandomMatrix.AsymptoticallyEquivalentInProb.add`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.smul`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.mul_left`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.mul_right`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.conjTranspose`: calculus.
* `RandomMatrix.AsymptoticallyEquivalentInProb.smul_of_vanishInProb`: random coefficients.
* `RandomMatrix.AsymptoticallyEquivalentInProb.bilinear`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.quadForm`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.apply`,
  `RandomMatrix.AsymptoticallyEquivalentInProb.normalizedTrace`: consequences.
* `RandomMatrix.asymptoticallyEquivalentInProb_iff_forall_eventually`: uniformity in the test
  matrices.
* `RandomMatrix.AsymptoticallyEquivalentInProb.of_eLpNorm_bilinear`,
  `RandomMatrix.asymptoticallyEquivalentInProb_iff_bilinear`: bilinear forms are sufficient.
* `RandomMatrix.asymptoticallyEquivalentInProb_deterministic_iff`: deterministic equivalents are
  unique up to matrices whose operator norm tends to zero.

## References

* [W. Hachem, P. Loubaton, J. Najim, *Deterministic equivalents for certain functionals of large
  random matrices*][hachem_loubaton_najim2007]
* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022]

## Tags

random matrix, deterministic equivalent, resolvent
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace RandomMatrix

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {l : Filter ι} {k m n : ι → Type*} [∀ i, Fintype (k i)] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (k i)] [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
  {𝕜 : Type*} [RCLike 𝕜] {A A' B B' D : ∀ i, Ω i → Matrix (m i) (n i) 𝕜}

/-- **Asymptotic equivalence of random matrices.** The families `A` and `B` are equivalent along the
filter `l` if `tr (C i (A i - B i)) → 0` in probability for every family of deterministic matrices
`C i` of trace norm at most one. If `B` is deterministic, it is a deterministic equivalent of `A`.

The matrices may be rectangular and need not be bounded or measurable. If `m i` or `n i` is empty
along `l`, or if `P i` is zero, then all families are equivalent. If the dimensions stay fixed, the
condition says that `A i - B i → 0` in probability. -/
@[blueprint "def:asymptotic-equivalent"
  (title := /-- Asymptotic equivalence of random matrices -/)
  (statement := /-- Let $A_i,B_i$ be random $m_i\times n_i$ matrices on probability spaces $(\Omega_i,\mathbb P_i)$, and let $i$ run along a filter. We write $A\asymp B$ if $\operatorname{tr}C_i(A_i-B_i)\to0$ in probability, \cref{def:vanish-in-prob}, for all deterministic $n_i\times m_i$ matrices $C_i$ of trace norm at most one, \cref{def:trace-norm-le}. If $B$ is deterministic, it is called a deterministic equivalent of $A$. -/)]
def AsymptoticallyEquivalentInProb (P : ∀ i, Measure (Ω i)) (l : Filter ι)
    (A B : ∀ i, Ω i → Matrix (m i) (n i) 𝕜) : Prop :=
  ∀ C : ∀ i, Matrix (n i) (m i) 𝕜, (∀ i, (C i).TraceNormLE 1) →
    VanishInProb P l fun i ω ↦ (C i * (A i ω - B i ω)).trace

omit [∀ i, DecidableEq (m i)] in
/-- Test matrices of bounded trace norm. -/
@[blueprint "lem:asymptotic-equivalent-bounded-test"
  (title := /-- Test matrices of bounded trace norm -/)
  (statement := /-- Let $A\asymp B$, \cref{def:asymptotic-equivalent}. If the deterministic matrices $C_i$ have trace norm at most $K$ for all $i$, then $\operatorname{tr}C_i(A_i-B_i)\to0$ in probability. -/)
  (proof := /-- Divide by $\max(K,1)$ and use \cref{lem:vanish-bounded-factor}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.trace_mul (h : AsymptoticallyEquivalentInProb P l A B)
    {C : ∀ i, Matrix (n i) (m i) 𝕜} {K : ℝ} (hC : ∀ i, (C i).TraceNormLE K) :
    VanishInProb P l fun i ω ↦ (C i * (A i ω - B i ω)).trace := by
  have hK : 0 < max K 1 := by positivity
  refine (h (fun i ↦ (((max K 1)⁻¹ : ℝ) : 𝕜) • C i) fun i ↦ ?_).of_le_mul (max K 1)
    (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
  · refine (((hC i).mono (le_max_left K 1)).smul _).mono ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hK), inv_mul_cancel₀ hK.ne']
  · rw [Matrix.smul_mul, trace_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hK),
      mul_inv_cancel_left₀ hK.ne']

omit [∀ i, DecidableEq (m i)] in
/-- Test matrices whose trace norm is bounded only eventually. -/
@[blueprint "lem:asymptotic-equivalent-eventual-test"
  (title := /-- Eventually bounded test matrices -/)
  (statement := /-- In \cref{lem:asymptotic-equivalent-bounded-test} it is sufficient that $C_i$ has trace norm at most $K$ eventually. -/)
  (proof := /-- Replace the other matrices $C_i$ by zero. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.trace_mul_of_eventually
    (h : AsymptoticallyEquivalentInProb P l A B) {C : ∀ i, Matrix (n i) (m i) 𝕜} {K : ℝ}
    (hC : ∀ᶠ i in l, (C i).TraceNormLE K) :
    VanishInProb P l fun i ω ↦ (C i * (A i ω - B i ω)).trace := by
  classical
  refine (h.trace_mul (C := fun i ↦ if (C i).TraceNormLE K then C i else 0) (K := max K 0)
    fun i ↦ ?_).mono (hC.mono fun i hi ↦ .of_forall fun ω ↦ by simp [hi])
  split_ifs with hi
  · exact hi.mono (le_max_left _ _)
  · exact traceNormLE_zero (le_max_right _ _)

section Equivalence

omit [∀ i, DecidableEq (m i)]

/-- Every family is equivalent to itself. -/
@[refl, blueprint "lem:det-equiv-refl"
  (title := /-- Reflexivity -/)
  (statement := /-- The relation $\asymp$ of \cref{def:asymptotic-equivalent} is reflexive. -/)
  (proof := /-- The trace is linear. Use \cref{lem:vanish-add}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.refl (A : ∀ i, Ω i → Matrix (m i) (n i) 𝕜) :
    AsymptoticallyEquivalentInProb P l A A := fun C _ ↦ by
  simpa using VanishInProb.zero

/-- The relation is symmetric. -/
@[symm, blueprint "lem:det-equiv-symm"
  (title := /-- Symmetry -/)
  (statement := /-- If $A\asymp B$, \cref{def:asymptotic-equivalent}, then $B\asymp A$. -/)
  (proof := /-- The traces change their sign. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.symm (h : AsymptoticallyEquivalentInProb P l A B) :
    AsymptoticallyEquivalentInProb P l B A := fun C hC ↦ by
  simpa [Matrix.mul_sub] using (h C hC).neg

/-- The relation is transitive. -/
@[trans, blueprint "lem:det-equiv-trans"
  (title := /-- Transitivity -/)
  (statement := /-- If $A\asymp B$ and $B\asymp D$, \cref{def:asymptotic-equivalent}, then $A\asymp D$. -/)
  (proof := /-- Add the two traces. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.trans (h : AsymptoticallyEquivalentInProb P l A B)
    (h' : AsymptoticallyEquivalentInProb P l B D) : AsymptoticallyEquivalentInProb P l A D :=
  fun C hC ↦ by simpa [Matrix.mul_sub] using (h C hC).add (h' C hC)

/-- Sums. -/
@[blueprint "lem:asymptotic-equivalent-add"
  (title := /-- Sums -/)
  (statement := /-- If $A\asymp B$ and $A'\asymp B'$, \cref{def:asymptotic-equivalent}, then $A+A'\asymp B+B'$. -/)
  (proof := /-- The trace is linear. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.add (h : AsymptoticallyEquivalentInProb P l A B)
    (h' : AsymptoticallyEquivalentInProb P l A' B') :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω + A' i ω) fun i ω ↦ B i ω + B' i ω :=
  fun C hC ↦ by
    simpa [Matrix.mul_sub, Matrix.mul_add, add_sub_add_comm] using (h C hC).add (h' C hC)

/-- Negatives. -/
@[blueprint "lem:asymptotic-equivalent-neg"
  (title := /-- Negatives -/)
  (statement := /-- If $A\asymp B$, \cref{def:asymptotic-equivalent}, then $-A\asymp-B$. -/)
  (proof := /-- The trace is linear. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.neg (h : AsymptoticallyEquivalentInProb P l A B) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ -A i ω) fun i ω ↦ -B i ω := fun C hC ↦ by
  simpa [Matrix.mul_sub, neg_add_eq_sub] using (h C hC).neg

/-- Differences. -/
@[blueprint "lem:asymptotic-equivalent-sub"
  (title := /-- Differences -/)
  (statement := /-- If $A\asymp B$ and $A'\asymp B'$, \cref{def:asymptotic-equivalent}, then $A-A'\asymp B-B'$. -/)
  (proof := /-- \cref{lem:asymptotic-equivalent-add} and \cref{lem:asymptotic-equivalent-neg}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.sub (h : AsymptoticallyEquivalentInProb P l A B)
    (h' : AsymptoticallyEquivalentInProb P l A' B') :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω - A' i ω) fun i ω ↦ B i ω - B' i ω := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Multiples with bounded deterministic coefficients. -/
@[blueprint "lem:asymptotic-equivalent-smul"
  (title := /-- Bounded coefficients -/)
  (statement := /-- Let $A\asymp B$, \cref{def:asymptotic-equivalent}, and let $c_i$ be deterministic numbers with $|c_i|\le K$ for all $i$. Then $cA\asymp cB$. -/)
  (proof := /-- The trace is linear. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.smul (h : AsymptoticallyEquivalentInProb P l A B)
    {c : ι → 𝕜} {K : ℝ} (hc : ∀ i, ‖c i‖ ≤ K) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ c i • A i ω) fun i ω ↦ c i • B i ω :=
  fun C hC ↦ by
    refine (h C hC).of_le_mul K (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
    rw [← smul_sub, Matrix.mul_smul, trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

/-- Multiples with random coefficients `c` that are close to bounded deterministic numbers `c'`. -/
@[blueprint "lem:asymptotic-equivalent-random-smul"
  (title := /-- Random coefficients -/)
  (statement := /-- Let $A\asymp B$, \cref{def:asymptotic-equivalent}, with $\|B_i\|\le K'$. Let $c_i$ be random and $c'_i$ deterministic numbers with $c_i-c'_i\to0$ in probability and $|c'_i|\le K$. Then $cA\asymp c'B$. -/)
  (proof := /-- $cA-c'B=(c-c')(A-B)+c'(A-B)+(c-c')B$. Use \cref{lem:vanish-mul,lem:vanish-add,lem:vanish-bounded-factor}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.smul_of_vanishInProb
    (h : AsymptoticallyEquivalentInProb P l A B) {c : ∀ i, Ω i → 𝕜} {c' : ι → 𝕜}
    (hc : VanishInProb P l fun i ω ↦ c i ω - c' i) {K K' : ℝ} (hc' : ∀ i, ‖c' i‖ ≤ K)
    (hB : ∀ i ω, ‖B i ω‖ ≤ K') :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ c i ω • A i ω) fun i ω ↦ c' i • B i ω :=
  fun C hC ↦ by
    have h1 : VanishInProb P l fun i ω ↦ c' i * (C i * (A i ω - B i ω)).trace :=
      (h C hC).of_le_mul K (.of_forall fun i ↦ .of_forall fun ω ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hc' i) (norm_nonneg _)))
    have h2 : VanishInProb P l fun i ω ↦ (c i ω - c' i) * (C i * B i ω).trace :=
      hc.of_le_mul K' (.of_forall fun i ↦ .of_forall fun ω ↦ (norm_mul_le _ _).trans (by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ((hC i _).trans ?_) (norm_nonneg _)
        rw [one_mul]
        exact hB i ω))
    refine (((hc.mul (h C hC)).add h1).add h2).mono
      (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq (congrArg norm ?_))
    simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
    ring

end Equivalence

section Products

omit [∀ i, DecidableEq (k i)] in
/-- Multiplication by bounded deterministic matrices from the left. -/
@[blueprint "thm:asymptotic-equivalent-mul"
  (title := /-- Products with deterministic matrices -/)
  (statement := /-- Let $A\asymp B$, \cref{def:asymptotic-equivalent}, and let $X_i$, $Y_i$ be deterministic matrices with $\|X_i\|,\|Y_i\|\le K$ for all $i$. Then $XA\asymp XB$ and $AY\asymp BY$. -/)
  (proof := /-- $\operatorname{tr}C(XA)=\operatorname{tr}(CX)A$, and $CX$ has trace norm at most $K$ by \cref{lem:trace-norm-mul}. Use \cref{lem:asymptotic-equivalent-bounded-test}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.mul_left (h : AsymptoticallyEquivalentInProb P l A B)
    {X : ∀ i, Matrix (k i) (m i) 𝕜} {K : ℝ} (hX : ∀ i, ‖X i‖ ≤ K) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ X i * A i ω) fun i ω ↦ X i * B i ω :=
  fun C hC ↦ by
    have h1 := h.trace_mul (C := fun i ↦ C i * X i) fun i ↦
      ((hC i).mul_right zero_le_one (X i)).mono (by simpa using hX i)
    simpa only [Matrix.mul_assoc, Matrix.mul_sub] using h1

omit [∀ i, DecidableEq (m i)] in
/-- Multiplication by bounded deterministic matrices from the right. -/
@[blueprint "lem:asymptotic-equivalent-mul-right"
  (title := /-- Products with deterministic matrices from the right -/)
  (statement := /-- Let $A\asymp B$, \cref{def:asymptotic-equivalent}, and let $Y_i$ be deterministic with $\|Y_i\|\le K$ for all $i$. Then $AY\asymp BY$. -/)
  (proof := /-- $\operatorname{tr}C(AY)=\operatorname{tr}(YC)A$, and $YC$ has trace norm at most $K$ by \cref{lem:trace-norm-mul}. Use \cref{lem:asymptotic-equivalent-bounded-test}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.mul_right (h : AsymptoticallyEquivalentInProb P l A B)
    {Y : ∀ i, Matrix (n i) (k i) 𝕜} {K : ℝ} (hY : ∀ i, ‖Y i‖ ≤ K) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω * Y i) fun i ω ↦ B i ω * Y i :=
  fun C hC ↦ by
    have h1 := h.trace_mul (C := fun i ↦ Y i * C i) fun i ↦
      ((hC i).mul_left zero_le_one (Y i)).mono (by simpa using hY i)
    refine h1.mono (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
    rw [← Matrix.sub_mul, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

/-- Conjugate transposes. -/
@[blueprint "lem:asymptotic-equivalent-adjoint"
  (title := /-- Adjoints -/)
  (statement := /-- If $A\asymp B$, \cref{def:asymptotic-equivalent}, then $A^*\asymp B^*$. -/)
  (proof := /-- $\operatorname{tr}C(A-B)^*$ is the conjugate of $\operatorname{tr}C^*(A-B)$, and the adjoint does not change the operator norm. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.conjTranspose (h : AsymptoticallyEquivalentInProb P l A B) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ (A i ω)ᴴ) fun i ω ↦ (B i ω)ᴴ := fun C hC ↦ by
  have key (i : ι) (M : Matrix (m i) (n i) 𝕜) : ‖((C i)ᴴ * M).trace‖ = ‖(C i * Mᴴ).trace‖ := by
    rw [← norm_star, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      trace_mul_comm]
  refine (h (fun i ↦ (C i)ᴴ) fun i M ↦ ?_).mono
    (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  · rw [key, ← l2_opNorm_conjTranspose M]
    exact hC i Mᴴ
  · rw [key, conjTranspose_sub]

end Products

section Consequences

omit [∀ i, DecidableEq (m i)] in
/-- **Bilinear forms.** -/
@[blueprint "thm:asymptotic-equivalent-bilinear"
  (title := /-- Bilinear forms -/)
  (statement := /-- If $A\asymp B$, \cref{def:asymptotic-equivalent}, then $u_i^*(A_i-B_i)v_i\to0$ in probability for all deterministic vectors with $\|u_i\|\le1$ and $\|v_i\|\le1$. -/)
  (proof := /-- Take $C_i=v_iu_i^*$, \cref{lem:trace-norm-rank-one,lem:trace-rank-one}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.bilinear (h : AsymptoticallyEquivalentInProb P l A B)
    {u : ∀ i, EuclideanSpace 𝕜 (m i)} {v : ∀ i, EuclideanSpace 𝕜 (n i)} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    VanishInProb P l fun i ω ↦ star ⇑(u i) ⬝ᵥ (A i ω - B i ω) *ᵥ ⇑(v i) := by
  simpa only [trace_vecMulVec_star_mul] using h _ fun i ↦ traceNormLE_vecMulVec (hu i) (hv i)

/-- **Quadratic forms** in bounded vectors. -/
@[blueprint "cor:asymptotic-equivalent-quadratic"
  (title := /-- Quadratic forms -/)
  (statement := /-- Let $A\asymp B$ be random square matrices, \cref{def:asymptotic-equivalent}, and let $\beta_i$ be deterministic vectors with $\|\beta_i\|\le b$ for all $i$. Then $\beta_i^*(A_i-B_i)\beta_i\to0$ in probability. -/)
  (proof := /-- Divide by $\max(b,1)$ and use \cref{thm:asymptotic-equivalent-bilinear,lem:vanish-bounded-factor}. -/)
  (latexEnv := "corollary")]
theorem AsymptoticallyEquivalentInProb.quadForm {A B : ∀ i, Ω i → Matrix (n i) (n i) 𝕜}
    (h : AsymptoticallyEquivalentInProb P l A B) {b : ℝ} {β : ∀ i, EuclideanSpace 𝕜 (n i)}
    (hβ : ∀ i, ‖β i‖ ≤ b) :
    VanishInProb P l fun i ω ↦ star ⇑(β i) ⬝ᵥ (A i ω - B i ω) *ᵥ ⇑(β i) := by
  let c : ℝ := max b 1
  have hc : 0 < c := lt_max_of_lt_right one_pos
  have h1 (i) : ‖(c : 𝕜)⁻¹ • β i‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact (hβ i).trans (le_max_left _ _)
  refine (h.bilinear h1 h1).of_le_mul (c ^ 2) (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [WithLp.ofLp_smul, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    norm_smul, norm_mul, norm_star, norm_inv, RCLike.norm_ofReal, abs_of_pos hc]
  field_simp

omit [∀ i, DecidableEq (m i)] in
/-- Entries, at deterministic positions that may depend on the index. -/
@[blueprint "cor:asymptotic-equivalent-entry"
  (title := /-- Entries -/)
  (statement := /-- If $A\asymp B$, \cref{def:asymptotic-equivalent}, then $(A_i-B_i)_{a_ib_i}\to0$ in probability for all deterministic positions $(a_i,b_i)$. -/)
  (proof := /-- \cref{thm:asymptotic-equivalent-bilinear} for basis vectors. -/)
  (latexEnv := "corollary")]
theorem AsymptoticallyEquivalentInProb.apply (h : AsymptoticallyEquivalentInProb P l A B)
    (a : ∀ i, m i) (b : ∀ i, n i) :
    VanishInProb P l fun i ω ↦ A i ω (a i) (b i) - B i ω (a i) (b i) := by
  classical
  have h1 := h.bilinear (u := fun i ↦ EuclideanSpace.single (a i) 1)
    (v := fun i ↦ EuclideanSpace.single (b i) 1) (by simp) (by simp)
  simpa [← Pi.single_star] using h1

/-- **Normalized traces** against bounded deterministic matrices. If `n i` is empty, the normalized
trace is `0`. -/
@[blueprint "thm:asymptotic-equivalent-trace"
  (title := /-- Normalised traces -/)
  (statement := /-- Let $A\asymp B$ be random $N_i\times N_i$ matrices, \cref{def:asymptotic-equivalent}, and let $M_i$ be deterministic with $\|M_i\|\le K$ for all $i$. Then $\frac1{N_i}\operatorname{tr}M_i(A_i-B_i)\to0$ in probability. -/)
  (proof := /-- $M_i/N_i$ has trace norm at most $K$ by \cref{lem:trace-norm-dimension}. Use \cref{lem:asymptotic-equivalent-bounded-test}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.normalizedTrace {A B : ∀ i, Ω i → Matrix (n i) (n i) 𝕜}
    (h : AsymptoticallyEquivalentInProb P l A B) {M : ∀ i, Matrix (n i) (n i) 𝕜} {K : ℝ}
    (hM : ∀ i, ‖M i‖ ≤ K) :
    VanishInProb P l fun i ω ↦ (Fintype.card (n i) : 𝕜)⁻¹ * (M i * (A i ω - B i ω)).trace := by
  have h1 := h.trace_mul (C := fun i ↦ (Fintype.card (n i) : 𝕜)⁻¹ • M i) (K := K) fun i ↦ by
    refine ((traceNormLE_card_mul (M i)).smul _).mono ?_
    rw [norm_inv, RCLike.norm_natCast]
    rcases (Fintype.card (n i)).eq_zero_or_pos with h0 | h0
    · simpa [h0] using (norm_nonneg _).trans (hM i)
    · rw [inv_mul_cancel_left₀ (by positivity)]
      exact hM i
  simpa only [Matrix.smul_mul, trace_smul, smul_eq_mul] using h1

omit [∀ i, DecidableEq (m i)] in
/-- **Uniformity in the test matrices.** -/
@[blueprint "prop:asymptotic-equivalent-uniform"
  (title := /-- Uniformity in the test matrices -/)
  (statement := /-- $A\asymp B$, \cref{def:asymptotic-equivalent}, if and only if for every $\varepsilon>0$ the probabilities $\mathbb P_i(|\operatorname{tr}C(A_i-B_i)|\ge\varepsilon)$ tend to zero uniformly in the matrices $C$ of trace norm at most one. -/)
  (proof := /-- This is \cref{lem:uniform-from-choices} for the functions $C\mapsto\mathbb P_i(|\operatorname{tr}C(A_i-B_i)|\ge\varepsilon)$. -/)
  (latexEnv := "proposition")]
theorem asymptoticallyEquivalentInProb_iff_forall_eventually :
    AsymptoticallyEquivalentInProb P l A B ↔ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ i in l, ∀ C : Matrix (n i) (m i) 𝕜, C.TraceNormLE 1 →
        P i {ω | ε ≤ ‖(C * (A i ω - B i ω)).trace‖} ≤ δ := by
  have h (ε : ℝ) := forall_tendsto_zero_iff_forall_eventually (l := l)
    (S := fun i ↦ {C : Matrix (n i) (m i) 𝕜 | C.TraceNormLE 1})
    (φ := fun i C ↦ P i {ω | ε ≤ ‖(C * (A i ω - B i ω)).trace‖})
    fun i ↦ ⟨0, traceNormLE_zero zero_le_one⟩
  exact ⟨fun hA ε hε ↦ (h ε).1 fun C hC ↦ hA C hC ε hε, fun hA C hC ε hε ↦ (h ε).2 (hA ε hε) C hC⟩

end Consequences

section Criteria

omit [∀ i, DecidableEq (m i)] in
/-- Convergence to zero of the operator norm of `A - B` is sufficient. -/
@[blueprint "lem:asymptotic-equivalent-norm"
  (title := /-- Convergence in operator norm is sufficient -/)
  (statement := /-- If $\|A_i-B_i\|\to0$ in probability, then $A\asymp B$, \cref{def:asymptotic-equivalent}. -/)
  (proof := /-- $|\operatorname{tr}C(A-B)|\le\|A-B\|$ by \cref{def:trace-norm-le}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.of_norm_sub
    (h : VanishInProb P l fun i ω ↦ ‖A i ω - B i ω‖) :
    AsymptoticallyEquivalentInProb P l A B :=
  fun _ hC ↦ h.mono (.of_forall fun i ↦ .of_forall fun _ ↦ by simpa using hC i _)

omit [∀ i, DecidableEq (m i)] in
/-- Families that can be approximated in operator norm, uniformly in the index, by equivalent
families are equivalent. -/
@[blueprint "lem:asymptotic-equivalent-approx"
  (title := /-- Deterministic equivalents of approximations -/)
  (statement := /-- Suppose that for every $\eta>0$ there are $A'\asymp B'$, \cref{def:asymptotic-equivalent}, such that eventually $\|A_i-A'_i\|\le\eta$ and $\|B_i-B'_i\|\le\eta$ almost surely. Then $A\asymp B$. -/)
  (proof := /-- $|\operatorname{tr}C(A-B)|\le|\operatorname{tr}C(A'-B')|+2\eta$. Use \cref{lem:vanish-approx}. -/)
  (latexEnv := "lemma")]
theorem AsymptoticallyEquivalentInProb.of_approx
    (h : ∀ η : ℝ, 0 < η → ∃ A' B' : ∀ i, Ω i → Matrix (m i) (n i) 𝕜,
      AsymptoticallyEquivalentInProb P l A' B' ∧
        ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖A i ω - A' i ω‖ ≤ η ∧ ‖B i ω - B' i ω‖ ≤ η) :
    AsymptoticallyEquivalentInProb P l A B := by
  refine fun C hC ↦ VanishInProb.of_approx (F := 𝕜) fun η hη ↦ ?_
  obtain ⟨A', B', h1, h2⟩ := h (η / 2) (half_pos hη)
  refine ⟨_, h1 C hC, h2.mono fun i hi ↦ hi.mono fun ω hω ↦ ?_⟩
  have h3 := hC i (A i ω - A' i ω)
  have h4 := hC i (B i ω - B' i ω)
  have h5 : (C i * (A i ω - B i ω)).trace = (C i * (A' i ω - B' i ω)).trace +
      ((C i * (A i ω - A' i ω)).trace - (C i * (B i ω - B' i ω)).trace) := by
    simp only [Matrix.mul_sub, trace_sub]
    ring
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
  linarith [hω.1, hω.2]

/-- **Bilinear forms control all traces in the mean.** -/
@[blueprint "prop:trace-lp-bilinear"
  (title := /-- Bilinear forms control traces in the mean -/)
  (statement := /-- Let $D$ be a random matrix, $p\ge1$ and $\|u^*Dv\|_{L^p}\le b$ for all deterministic vectors with $\|u\|\le1$ and $\|v\|\le1$. If $C$ is deterministic with trace norm at most $c$, \cref{def:trace-norm-le}, then $\|\operatorname{tr}CD\|_{L^p}\le c\,b$. -/)
  (proof := /-- Write $C=\sum_ks_kv_ku_k^*$ with $\sum_ks_k\le c$, \cref{prop:trace-norm-decomposition}, and use the triangle inequality in $L^p$. -/)
  (latexEnv := "proposition")]
theorem eLpNorm_trace_mul_le {Ω m n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype m]
    [Fintype n] [DecidableEq n] {D : Ω → Matrix m n 𝕜} {p b : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      eLpNorm (fun ω ↦ star ⇑u ⬝ᵥ D ω *ᵥ ⇑v) p P ≤ b) {C : Matrix n m 𝕜} {c : ℝ}
    (hC : C.TraceNormLE c) (hc : 0 ≤ c) :
    eLpNorm (fun ω ↦ (C * D ω).trace) p P ≤ ENNReal.ofReal c * b := by
  obtain ⟨s, u, v, hs, hsc, hu, hv, rfl⟩ := hC.exists_eq_sum hc
  have h1 : (fun ω ↦ ((∑ k, (s k : 𝕜) • vecMulVec ⇑(v k) (star ⇑(u k))) * D ω).trace) =
      ∑ k, (s k : 𝕜) • fun ω ↦ star ⇑(u k) ⬝ᵥ D ω *ᵥ ⇑(v k) := by
    ext ω
    simp only [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, trace_vecMulVec_star_mul,
      Finset.sum_apply, Pi.smul_apply]
  rw [h1]
  refine (eLpNorm_sum_le hp).trans ?_
  calc ∑ k, eLpNorm ((s k : 𝕜) • fun ω ↦ star ⇑(u k) ⬝ᵥ D ω *ᵥ ⇑(v k)) p P
      ≤ ∑ k, ENNReal.ofReal (s k) * b := Finset.sum_le_sum fun k _ ↦ by
        refine eLpNorm_const_smul_le.trans ?_
        rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (hs k)]
        gcongr
        exact h _ _ (hu k) (hv k)
    _ = ENNReal.ofReal (∑ k, s k) * b := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hs k, Finset.sum_mul]
    _ ≤ _ := by gcongr

omit [∀ i, DecidableEq (m i)] in
/-- **Criterion.** If the bilinear forms of `A i - B i` tend to zero in `L^p`, `1 ≤ p < ∞`,
uniformly in the vectors of norm at most one, then `A` and `B` are equivalent. -/
@[blueprint "thm:asymptotic-equivalent-criterion"
  (title := /-- Criterion by bilinear forms -/)
  (statement := /-- Let $1\le p<\infty$ and let $r_i\to0$ be numbers with $\|u^*(A_i-B_i)v\|_{L^p}\le r_i$ for all deterministic vectors with $\|u\|\le1$ and $\|v\|\le1$. Then $A\asymp B$, \cref{def:asymptotic-equivalent}. -/)
  (proof := /-- By \cref{prop:trace-lp-bilinear} the $L^p$ norm of $\operatorname{tr}C_i(A_i-B_i)$ is at most $r_i$. Use \cref{lem:vanish-lp}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.of_eLpNorm_bilinear {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {r : ι → ℝ≥0∞} (hr : Tendsto r l (𝓝 0))
    (h : ∀ i (u : EuclideanSpace 𝕜 (m i)) (v : EuclideanSpace 𝕜 (n i)),
      ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → eLpNorm (fun ω ↦ star ⇑u ⬝ᵥ (A i ω - B i ω) *ᵥ ⇑v) p (P i) ≤ r i) :
    AsymptoticallyEquivalentInProb P l A B := fun C hC ↦ by
  refine .of_eLpNorm (zero_lt_one.trans_le hp).ne' hp' ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa using eLpNorm_trace_mul_le hp (h i) (hC i) zero_le_one

/-- A bounded random variable that is small with high probability is small in the mean. -/
private theorem eLpNorm_one_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → 𝕜} {K ε δ : ℝ} (hf : AEStronglyMeasurable f P)
    (hK : ∀ ω, ‖f ω‖ ≤ K) (h : P {ω | ε ≤ ‖f ω‖} ≤ ENNReal.ofReal δ) :
    eLpNorm f 1 P ≤ ENNReal.ofReal ε + ENNReal.ofReal K * ENNReal.ofReal δ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  calc ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal ε +
          {ω | ε ≤ ‖f ω‖}.indicator (fun _ ↦ ENNReal.ofReal K) ω ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ofReal_norm]
        by_cases hω : ε ≤ ‖f ω‖
        · rw [Set.indicator_of_mem (by exact hω)]
          exact (ENNReal.ofReal_le_ofReal (hK ω)).trans le_add_self
        · exact (ENNReal.ofReal_le_ofReal (not_le.1 hω).le).trans le_self_add
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        gcongr
        exact (lintegral_indicator_const_le _ _).trans (by gcongr)

omit [∀ i, DecidableEq (m i)] in
/-- For matrices that are bounded in operator norm it is sufficient, and by
`RandomMatrix.AsymptoticallyEquivalentInProb.bilinear` necessary, that the bilinear forms with
deterministic unit vectors tend to zero in probability. -/
@[blueprint "thm:asymptotic-equivalent-bounded"
  (title := /-- Bounded matrices -/)
  (statement := /-- Let $\|A_i\|\le K$ and $\|B_i\|\le K$ at every sample point, and let the entries of $A_i-B_i$ be measurable. Then $A\asymp B$, \cref{def:asymptotic-equivalent}, if and only if $u_i^*(A_i-B_i)v_i\to0$ in probability for all deterministic vectors with $\|u_i\|\le1$ and $\|v_i\|\le1$. -/)
  (proof := /-- One direction is \cref{thm:asymptotic-equivalent-bilinear}. For the other let $r_i$ be the supremum of $\mathbb E|u^*(A_i-B_i)v|$ over all such vectors. By \cref{lem:uniform-from-choices} the probabilities tend to zero uniformly in $u,v$, and the bilinear forms are at most $2K$, so $r_i\to0$. Use \cref{thm:asymptotic-equivalent-criterion}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_iff_bilinear [∀ i, IsProbabilityMeasure (P i)] {K : ℝ}
    (hm : ∀ i a b, AEStronglyMeasurable (fun ω ↦ A i ω a b - B i ω a b) (P i))
    (hA : ∀ i ω, ‖A i ω‖ ≤ K) (hB : ∀ i ω, ‖B i ω‖ ≤ K) :
    AsymptoticallyEquivalentInProb P l A B ↔
      ∀ (u : ∀ i, EuclideanSpace 𝕜 (m i)) (v : ∀ i, EuclideanSpace 𝕜 (n i)),
        (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
          VanishInProb P l fun i ω ↦ star ⇑(u i) ⬝ᵥ (A i ω - B i ω) *ᵥ ⇑(v i) := by
  refine ⟨fun h u v hu hv ↦ h.bilinear hu hv, fun h ↦ ?_⟩
  let S (i : ι) : Set (EuclideanSpace 𝕜 (m i) × EuclideanSpace 𝕜 (n i)) :=
    {t | ‖t.1‖ ≤ 1 ∧ ‖t.2‖ ≤ 1}
  let f (i : ι) (t : EuclideanSpace 𝕜 (m i) × EuclideanSpace 𝕜 (n i)) (ω : Ω i) : 𝕜 :=
    star ⇑t.1 ⬝ᵥ (A i ω - B i ω) *ᵥ ⇑t.2
  have hf (i t) : AEStronglyMeasurable (f i t) (P i) := by
    simp only [f, dotProduct, mulVec, Matrix.sub_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ (Finset.aestronglyMeasurable_fun_sum _
      fun b _ ↦ (hm i a b).mul_const _).const_mul _
  have hfK (i t) (ht : t ∈ S i) (ω) : ‖f i t ω‖ ≤ 2 * K := by
    refine (norm_star_dotProduct_mulVec_le _ _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) ht.1).trans ht.2)).trans ((norm_sub_le _ _).trans ?_)
    linarith [hA i ω, hB i ω]
  refine .of_eLpNorm_bilinear (p := 1) le_rfl (by simp) (r := fun i ↦ ⨆ t ∈ S i, eLpNorm (f i t) 1
    (P i)) (ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_) fun i u v hu hv ↦
      le_iSup₂_of_le (u, v) ⟨hu, hv⟩ le_rfl
  obtain ⟨d, hd, hdδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK' : 0 < 2 * |K| + 1 := by positivity
  have h1 := (forall_tendsto_zero_iff_forall_eventually (l := l) (S := S)
    (φ := fun i t ↦ P i {ω | (d / 2 : ℝ) ≤ ‖f i t ω‖}) fun i ↦ ⟨0, by simp [S]⟩).1
    (fun t ht ↦ h (fun i ↦ (t i).1) (fun i ↦ (t i).2) (fun i ↦ (ht i).1) (fun i ↦ (ht i).2)
      (d / 2) (by positivity)) (ENNReal.ofReal (d / 2 / (2 * |K| + 1)))
      (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [h1] with i hi
  refine iSup₂_le fun t ht ↦ ((eLpNorm_one_le_of_measure_le (hf i t) (hfK i t ht) (hi t ht)).trans
    ?_).trans hdδ.le
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine (add_le_add_right (ENNReal.ofReal_le_ofReal (q := d / 2) ?_) _).trans_eq ?_
  · rw [mul_div_assoc', div_le_iff₀ hK']
    nlinarith [le_abs_self K]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

omit [∀ i, DecidableEq (m i)] in
/-- **Uniqueness.** Two deterministic families are equivalent if and only if the operator norm of
their difference tends to zero. A deterministic equivalent is therefore unique up to such a
difference. -/
@[blueprint "thm:asymptotic-equivalent-unique"
  (title := /-- Uniqueness of deterministic equivalents -/)
  (statement := /-- Let $A_i$ and $B_i$ be deterministic matrices and let the $\mathbb P_i$ be probability measures. Then $A\asymp B$, \cref{def:asymptotic-equivalent}, if and only if $\|A_i-B_i\|\to0$. -/)
  (proof := /-- If $A\asymp B$, choose $C_i$ of trace norm at most one with $\|A_i-B_i\|\le2|\operatorname{tr}C_i(A_i-B_i)|$, \cref{lem:trace-norm-dual}, and use \cref{lem:vanish-deterministic}. The converse is \cref{lem:asymptotic-equivalent-norm}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_deterministic_iff [∀ i, IsProbabilityMeasure (P i)]
    {A B : ∀ i, Matrix (m i) (n i) 𝕜} :
    AsymptoticallyEquivalentInProb P l (fun i _ ↦ A i) (fun i _ ↦ B i) ↔
      Tendsto (fun i ↦ ‖A i - B i‖) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .of_norm_sub (vanishInProb_const_iff.2 (by simpa using h))⟩
  choose C hC hC' using fun i ↦ exists_traceNormLE_norm_le (A i - B i)
  have h1 := (vanishInProb_const_iff.1 (h C hC)).const_mul 2
  rw [mul_zero] at h1
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hC' h1

end Criteria

end RandomMatrix

end
