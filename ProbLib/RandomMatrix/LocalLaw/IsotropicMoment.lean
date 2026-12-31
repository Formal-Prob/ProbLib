/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Gaussian.HermitianMatrix
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Smooth
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.Gaussian.EntryDeriv
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.RandomMatrix.Model.CumulantExpansion

/-!
# One step for the isotropic local law

The even moments of `⟨w, (G - diag m) v⟩` after an integration by parts. The starting point is an
exact identity that needs no stability of the equation for `m`. It contains `(G - m) c c` only
between vectors, so the bound for the diagonal enters linearly.

## Main definitions

* `RandomMatrix.isotropicTestFun`: the function that is integrated by parts.
* `RandomMatrix.isotropicRemainder`: what remains after the cancellation of the main terms.

## Main statements

* `RandomMatrix.norm_remainder_le_mul`: a bound for the remainder at one matrix.
* `RandomMatrix.integral_norm_pow_le_add`: the moment is at most the expectation of the remainder
  plus the errors of the cumulant expansion.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace RandomMatrix

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

/-- The difference of the Green function and the solution between two vectors. -/
@[blueprint "lem:iso-exact-identity"
  (title := /-- An exact identity for the form -/)
  (statement := /-- Let $A-z$ be invertible with inverse $G$, \cref{def:green-function}, let $m_a(z+\sum_cs_{ac}m_c)=-1$ for all $a$, and $y^c_a=\bar m_as_{ac}w_a$. Then $\langle w,(G-\operatorname{diag}m)v\rangle=\sum_c(G_{cc}-m_c)\langle y^c,Gv\rangle-\sum_{a,c}\bar w_am_a\big(A_{ac}(Gv)_c+s_{ac}G_{cc}(Gv)_a\big)$. -/)
  (proof := /-- Insert $AG=1+zG$ and the equation for $m$, \cref{lem:green-right-inverse}. There is no inversion of $1-m^2s$. -/)
  (latexEnv := "lemma")]
private theorem form_sub_eq (hz : IsUnit (A - z • (1 : Matrix n n ℂ))) {s : Matrix n n ℝ}
    {m : n → ℂ} (hm : ∀ a, m a * (z + ∑ c, (s a c : ℂ) * m c) = -1) (w v : n → ℂ) :
    star w ⬝ᵥ greenFunction A z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v =
      ∑ c, (greenFunction A z c c - m c) *
          (star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ greenFunction A z *ᵥ v) -
        ∑ a, ∑ c, conj (w a) * m a * (A a c * (greenFunction A z *ᵥ v) c +
          s a c * (greenFunction A z c c * (greenFunction A z *ᵥ v) a)) := by
  set g := greenFunction A z *ᵥ v with hg
  have h1 (a : n) : ∑ c, A a c * g c = z * g a + v a := by
    have h := congrFun (congrArg (· *ᵥ v) (sub_smul_one_mul_greenFunction hz)) a
    rw [← mulVec_mulVec, ← hg, one_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add'] at h
    exact h
  have h2 : ∑ c, (greenFunction A z c c - m c) *
      (star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ g) =
        ∑ a, ∑ c, conj (w a) * m a * (s a c * ((greenFunction A z c c - m c) * g a)) := by
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [h2, ← sum_sub_distrib, dotProduct, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have h3 : ∑ c, conj (w a) * m a * (s a c * ((greenFunction A z c c - m c) * g a)) -
      ∑ c, conj (w a) * m a * (A a c * g c + s a c * (greenFunction A z c c * g a)) =
        -(conj (w a) * m a * (∑ c, A a c * g c + (∑ c, (s a c : ℂ) * m c) * g a)) := by
    rw [sum_mul, ← sum_add_distrib, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    ring
  rw [h3, h1, mulVec_diagonal, Pi.star_apply, Complex.star_def]
  linear_combination (conj (w a) * g a) * hm a

omit [DecidableEq n] in
/-- What remains after the main terms cancel. -/
@[blueprint "lem:iso-remainder-cancel"
  (title := /-- What remains after the cancellation -/)
  (statement := /-- Let $g,h,m,w$ be vectors, $G,s,t$ matrices, $y^c_a=\bar m_as_{ac}w_a$ and $\tilde y^c_a=\bar w_am_at_{ac}$. Suppose that $|\langle y^c,g\rangle|$, $|\sum_ah_ay^c_a|$, $|(G\tilde y^c)_c|$, $|\sum_ah_a\tilde y^c_a|$ and $|\langle\tilde y^c,g\rangle|$ are at most $B$ and $|G_{cc}-m_c|\le\Psi$ for all $c$. Then the sum of $\sum_c(G_{cc}-m_c)\langle y^c,g\rangle Q^k\bar Q^{k+1}$ and of the terms with $s_{ac}$ and $t_{ac}$ in the derivatives of $g_cQ^k\bar Q^{k+1}$ that do not cancel is at most $\sum_c\big(B(\Psi+|g_c|+|h_c|)|Q|^{2k+1}+(4k+2)B(|g_c|+|h_c|)^2|Q|^{2k}\big)$. -/)
  (proof := /-- The sum over $a$ for fixed $c$ turns each term into one of the five forms. Apply the triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_remainder_le {g h m w : n → ℂ} {G : Matrix n n ℂ} {s : Matrix n n ℝ}
    {t : Matrix n n ℂ} {Q : ℂ} {B Ψ : ℝ} (k : ℕ) (hB : 0 ≤ B)
    (h₁ : ∀ c, ‖star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ g‖ ≤ B)
    (h₂ : ∀ c, ‖h ⬝ᵥ fun a ↦ conj (m a) * s a c * w a‖ ≤ B)
    (h₃ : ∀ c, ‖(G *ᵥ fun a ↦ conj (w a) * m a * t a c) c‖ ≤ B)
    (h₄ : ∀ c, ‖h ⬝ᵥ fun a ↦ conj (w a) * m a * t a c‖ ≤ B)
    (h₅ : ∀ c, ‖star (fun a ↦ conj (w a) * m a * t a c) ⬝ᵥ g‖ ≤ B)
    (hΨ : ∀ c, ‖G c c - m c‖ ≤ Ψ) :
    ‖(∑ c, (G c c - m c) * (star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ g)) *
        (Q ^ k * conj Q ^ (k + 1)) +
      ∑ a, ∑ c, conj (w a) * m a * (s a c * (g c * (k * Q ^ (k - 1) * (h c * g a) *
          conj Q ^ (k + 1) + Q ^ k * ((k + 1) * conj Q ^ k * conj (h a * g c)))) +
        t a c * (G c a * g c * (Q ^ k * conj Q ^ (k + 1)) + g c * (k * Q ^ (k - 1) *
          (h a * g c) * conj Q ^ (k + 1) + Q ^ k * ((k + 1) * conj Q ^ k * conj (h c * g a)))))‖ ≤
      ∑ c, (B * (Ψ + (‖g c‖ + ‖h c‖)) * ‖Q‖ ^ (2 * k + 1) +
        (4 * k + 2) * B * (‖g c‖ + ‖h c‖) ^ 2 * ‖Q‖ ^ (2 * k)) := by
  rw [sum_comm, sum_mul, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun c _ ↦ ?_
  set α := star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ g with hα
  set β := h ⬝ᵥ fun a ↦ conj (m a) * s a c * w a with hβ
  set γ := (G *ᵥ fun a ↦ conj (w a) * m a * t a c) c with hγ
  set δ := h ⬝ᵥ fun a ↦ conj (w a) * m a * t a c with hδ
  set ε := star (fun a ↦ conj (w a) * m a * t a c) ⬝ᵥ g with hε
  set p := k * Q ^ (k - 1) with hp
  have hpn : ‖p‖ * ‖Q‖ ^ (k + 1) = k * ‖Q‖ ^ (2 * k) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hp]
    · rw [hp, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc, ← pow_add,
        show k - 1 + (k + 1) = 2 * k by omega]
  have he : ∑ a, conj (w a) * m a * (s a c * (g c * (p * (h c * g a) * conj Q ^ (k + 1) +
        Q ^ k * ((k + 1) * conj Q ^ k * conj (h a * g c)))) +
      t a c * (G c a * g c * (Q ^ k * conj Q ^ (k + 1)) + g c * (p * (h a * g c) *
        conj Q ^ (k + 1) + Q ^ k * ((k + 1) * conj Q ^ k * conj (h c * g a))))) =
      α * (g c * p * h c * conj Q ^ (k + 1)) +
        conj β * (g c * Q ^ k * (k + 1) * conj Q ^ k * conj (g c)) +
        γ * (g c * (Q ^ k * conj Q ^ (k + 1))) + δ * (g c * p * g c * conj Q ^ (k + 1)) +
        conj ε * (g c * Q ^ k * (k + 1) * conj Q ^ k * conj (h c)) := by
    simp only [hα, hβ, hγ, hδ, hε, dotProduct, mulVec, map_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [he]
  have hk : ‖(k + 1 : ℂ)‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  have e₁ := h₁ c
  have e₂ := h₂ c
  have e₃ := h₃ c
  have e₄ := h₄ c
  have e₅ := h₅ c
  rw [← hα] at e₁
  rw [← hβ] at e₂
  rw [← hγ] at e₃
  rw [← hδ] at e₄
  rw [← hε] at e₅
  clear_value α β γ δ ε p
  refine (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hΨ c) e₁) le_rfl)
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_mul_le_of_le e₁ le_rfl) (norm_mul_le_of_le ((RCLike.norm_conj β).trans_le e₂) le_rfl))
      (norm_mul_le_of_le e₃ le_rfl)) (norm_mul_le_of_le e₄ le_rfl))
      (norm_mul_le_of_le ((RCLike.norm_conj ε).trans_le e₅) le_rfl))).trans ?_
  simp only [norm_mul, norm_pow, RCLike.norm_conj, hk]
  have hx := norm_nonneg (g c)
  have hy := norm_nonneg (h c)
  have hq := norm_nonneg Q
  generalize ‖g c‖ = x at *
  generalize ‖h c‖ = y at *
  generalize ‖Q‖ = q at *
  generalize ‖p‖ = P at *
  have e : Ψ * B * (q ^ k * q ^ (k + 1)) + (B * (x * P * y * q ^ (k + 1)) +
      B * (x * q ^ k * (k + 1) * q ^ k * x) + B * (x * (q ^ k * q ^ (k + 1))) +
      B * (x * P * x * q ^ (k + 1)) + B * (x * q ^ k * (k + 1) * q ^ k * y)) =
      B * (Ψ + x) * q ^ (2 * k + 1) + (2 * k + 1) * B * (x ^ 2 + x * y) * q ^ (2 * k) := by
    linear_combination (B * x * y + B * x ^ 2) * hpn
  rw [e]
  have h1 : 0 ≤ B * y * q ^ (2 * k + 1) := by positivity
  have h2 : 0 ≤ (2 * k + 1) * B * (x ^ 2 + 3 * (x * y) + 2 * y ^ 2) * q ^ (2 * k) := by positivity
  linarith

end Algebra

section EntryDeriv

variable {n : Type*} [Fintype n] [DecidableEq n] {z : ℂ} (hz : z.im ≠ 0)
include hz

@[blueprint "lem:iso-form-bounded-derivatives"
  (title := /-- Forms have bounded entry derivatives -/)
  (statement := /-- If $\operatorname{Im}z\ne0$, then $B\mapsto\langle x,G(B)y\rangle$ has bounded entry derivatives, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:green-bounded-derivatives,lem:bounded-deriv-sum,lem:bounded-deriv-const-mul}. -/)
  (latexEnv := "lemma")]
private theorem hasBoundedEntryDeriv_form (x y : n → ℂ) :
    HasBoundedEntryDeriv fun B ↦ star x ⬝ᵥ greenFunction B z *ᵥ y := by
  have h := HasBoundedEntryDeriv.sum univ fun a _ ↦ HasBoundedEntryDeriv.sum univ fun b _ ↦
    ((isHermitian_zero (n := n) (α := ℂ)).hasBoundedEntryDeriv_greenFunction hz a b).const_mul
      (star x a * y b)
  convert h using 2 with B
  simp only [dotProduct, mulVec, mul_sum, zero_add]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

@[blueprint "lem:iso-form-entry-derivative"
  (title := /-- Entry derivative of a form -/)
  (statement := /-- Let $A$ be Hermitian and $\operatorname{Im}z\ne0$. The entry derivative of \cref{def:entry-derivative} of $B\mapsto\langle x,G(B)y\rangle$ at $A$ in the entry $(i,j)$ is $-(x^*G)_i(Gy)_j$. -/)
  (proof := /-- \cref{lem:green-entry-derivative,lem:entry-derivative-sum,lem:entry-derivative-const-mul}, where the entries are differentiable by \cref{lem:green-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
private theorem entryDeriv_form {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) (i j : n) :
    entryDeriv (fun B ↦ star x ⬝ᵥ greenFunction B z *ᵥ y) A i j =
      -((star x ᵥ* greenFunction A z) i * (greenFunction A z *ᵥ y) j) := by
  have hd (a b : n) := ((isHermitian_zero (n := n)
    (α := ℂ)).hasBoundedEntryDeriv_greenFunction hz a b).const_mul (star x a * y b)
  have h1 : (fun B : Matrix n n ℂ ↦ star x ⬝ᵥ greenFunction B z *ᵥ y) =
      fun B ↦ ∑ a, ∑ b, star x a * y b * greenFunction (0 + B) z a b := by
    funext B
    simp only [dotProduct, mulVec, mul_sum, zero_add]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  rw [h1, entryDeriv_sum _ fun a _ ↦ (HasBoundedEntryDeriv.sum univ
    fun b _ ↦ hd a b).differentiableAt A hA]
  simp only [vecMul, mulVec, dotProduct, sum_mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [entryDeriv_sum _ fun b _ ↦ (hd a b).differentiableAt A hA]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [entryDeriv_const_mul (((isHermitian_zero (n := n)
    (α := ℂ)).hasBoundedEntryDeriv_greenFunction hz a b).differentiableAt A hA),
    entryDeriv_greenFunction (by simpa using hA.isUnit_sub_smul_one hz), zero_add]
  ring

variable {A : Matrix n n ℂ} (hA : A.IsHermitian) (w v : n → ℂ) (q : ℂ) (k : ℕ)

/-- The function that is integrated by parts. -/
-- leanbrowse: supporting = the function that is integrated by parts
@[blueprint "def:iso-test-function"
  (title := /-- The function that is integrated by parts -/)
  (statement := /-- For $z,q\in\mathbb C$, vectors $w,v$, $k\in\mathbb N$ and an index $c$ let $g_c(B)=(G(B)v)_cQ^k\bar Q^{k+1}$ with $Q=\langle w,G(B)v\rangle-q$, where $G(B)$ is the Green function at $z$, \cref{def:green-function}. -/)]
noncomputable def isotropicTestFun (z : ℂ) (w v : n → ℂ) (q : ℂ) (k : ℕ) (c : n)
    (B : Matrix n n ℂ) : ℂ :=
  (greenFunction B z *ᵥ v) c * ((star w ⬝ᵥ greenFunction B z *ᵥ v - q) ^ k *
    conj (star w ⬝ᵥ greenFunction B z *ᵥ v - q) ^ (k + 1))

@[blueprint "lem:iso-test-function-bounded"
  (title := /-- Bounded derivatives of the test function for the isotropic law -/)
  (statement := /-- If $\operatorname{Im}z\ne0$, the function $g_c$ of \cref{def:iso-test-function} has bounded entry derivatives, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:iso-form-bounded-derivatives,lem:bounded-deriv-sub,lem:bounded-deriv-const,lem:bounded-deriv-pow,lem:bounded-deriv-conj,lem:bounded-deriv-mul}. -/)
  (latexEnv := "lemma")]
private theorem hasBoundedEntryDeriv_testFun (c : n) :
    HasBoundedEntryDeriv (isotropicTestFun z w v q k c) := by
  have h := (hasBoundedEntryDeriv_form hz w v).sub (.const q)
  have h1 := hasBoundedEntryDeriv_form hz (Pi.single c 1) v
  simp only [← Pi.single_star, star_one, single_one_dotProduct] at h1
  exact h1.mul ((h.pow k).mul (h.star.pow (k + 1)))

include hA in
@[blueprint "lem:iso-test-function-derivative"
  (title := /-- Entry derivative of the test function -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $g=Gv$, $h=w^*G$. The entry derivative of the function $g_c$ of \cref{def:iso-test-function} at $A$ in the entry $(i,j)$ is $-G_{ci}g_jQ^k\bar Q^{k+1}-g_c\big(kQ^{k-1}h_ig_j\bar Q^{k+1}+Q^k(k+1)\bar Q^k\overline{h_jg_i}\big)$. -/)
  (proof := /-- Product and chain rules \cref{lem:entry-derivative-mul,lem:entry-derivative-comp,lem:entry-derivative-conj,lem:entry-derivative-sub} with \cref{lem:iso-form-entry-derivative}. The factors have bounded entry derivatives by \cref{lem:iso-form-bounded-derivatives,lem:bounded-deriv-sub,lem:bounded-deriv-pow,lem:bounded-deriv-conj,lem:bounded-deriv-mul}. -/)
  (latexEnv := "lemma")]
private theorem entryDeriv_testFun (c i j : n) :
    entryDeriv (isotropicTestFun z w v q k c) A i j =
      -(greenFunction A z c i * (greenFunction A z *ᵥ v) j *
          ((star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ k *
            conj (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ (k + 1)) +
        (greenFunction A z *ᵥ v) c * (k * (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ (k - 1) *
            ((star w ᵥ* greenFunction A z) i * (greenFunction A z *ᵥ v) j) *
            conj (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ (k + 1) +
          (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ k * ((k + 1) *
            conj (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ k *
            conj ((star w ᵥ* greenFunction A z) j * (greenFunction A z *ᵥ v) i)))) := by
  have h := (hasBoundedEntryDeriv_form hz w v).sub (.const q)
  have h1 := hasBoundedEntryDeriv_form hz (Pi.single c 1) v
  have d1 := entryDeriv_form hz hA (Pi.single c 1) v i j
  simp only [← Pi.single_star, star_one, single_one_dotProduct, single_one_vecMul, row_apply]
    at h1 d1
  have dQ (i j : n) : entryDeriv (fun B ↦ star w ⬝ᵥ greenFunction B z *ᵥ v - q) A i j =
      -((star w ᵥ* greenFunction A z) i * (greenFunction A z *ᵥ v) j) := by
    rw [entryDeriv_sub ((hasBoundedEntryDeriv_form hz w v).differentiableAt A hA)
      ((HasBoundedEntryDeriv.const q).differentiableAt A hA), entryDeriv_form hz hA,
      entryDeriv_const, sub_zero]
  have hdQ := h.differentiableAt A hA
  have hdQ' := h.star.differentiableAt A hA
  unfold isotropicTestFun
  rw [entryDeriv_mul (h1.differentiableAt A hA)
      (((h.pow k).mul (h.star.pow (k + 1))).differentiableAt A hA), d1,
    entryDeriv_mul ((h.pow k).differentiableAt A hA) ((h.star.pow (k + 1)).differentiableAt A hA),
    entryDeriv_comp (hasDerivAt_pow k _) hdQ, entryDeriv_comp (hasDerivAt_pow (k + 1) _) hdQ',
    entryDeriv_star hdQ, dQ, dQ]
  simp only [map_neg, Nat.add_sub_cancel]
  push_cast
  ring

include hA in
/-- The function is smooth at Hermitian matrices. -/
@[blueprint "lem:iso-test-function-smooth"
  (title := /-- The test function is smooth -/)
  (statement := /-- Let $A$ be Hermitian and $\operatorname{Im}z\ne0$. The function of \cref{def:iso-test-function} is twice continuously differentiable over $\mathbb R$ at $A$. -/)
  (proof := /-- \cref{lem:green-smooth}. -/)
  (latexEnv := "lemma")]
private theorem contDiffAt_testFun (c : n) : ContDiffAt ℝ 2 (isotropicTestFun z w v q k c) A := by
  have h1 (c : n) : ContDiffAt ℝ 2 (fun B ↦ (greenFunction B z *ᵥ v) c) A := by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun b _ ↦ (hA.contDiffAt_greenFunction_apply hz c b).mul contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun B ↦ star w ⬝ᵥ greenFunction B z *ᵥ v - q) A := by
    simp only [dotProduct]
    exact (ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (h1 a)).sub contDiffAt_const
  have h3 : ContDiffAt ℝ 2 (fun B ↦ conj (star w ⬝ᵥ greenFunction B z *ᵥ v - q)) A :=
    Complex.conjCLE.contDiff.contDiffAt.comp A h2
  exact (h1 c).mul ((h2.pow k).mul (h3.pow (k + 1)))

end EntryDeriv

section Expectation

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {z : ℂ}

/-- What is left of the moment after the integration by parts, for one matrix. -/
-- leanbrowse: supporting = the remainder of the integration by parts
@[blueprint "def:iso-remainder"
  (title := /-- The remainder of the integration by parts -/)
  (statement := /-- With $y^c_a=\bar m_as_{ac}w_a$, the function $g_c$ of \cref{def:iso-test-function} and its entry derivatives $\partial_{ij}$, \cref{def:entry-derivative}, let $\mathcal R(A)=\sum_c(G_{cc}-m_c)\langle y^c,Gv\rangle Q^k\bar Q^{k+1}-\sum_{a,c}\bar w_am_a\big(s_{ac}(\partial_{ca}g_c+G_{cc}(Gv)_aQ^k\bar Q^{k+1})+t_{ac}\partial_{ac}g_c\big)$. -/)]
noncomputable def isotropicRemainder (s : Matrix n n ℝ) (t : Matrix n n ℂ) (m : n → ℂ) (z : ℂ)
    (w v : n → ℂ) (q : ℂ) (k : ℕ) (A : Matrix n n ℂ) : ℂ :=
  (∑ c, (greenFunction A z c c - m c) *
      (star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ greenFunction A z *ᵥ v)) *
        ((star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ k *
          conj (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ (k + 1)) -
    ∑ a, ∑ c, conj (w a) * m a * (s a c * (entryDeriv (isotropicTestFun z w v q k c) A c a +
        greenFunction A z c c * (greenFunction A z *ᵥ v) a *
          ((star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ k *
            conj (star w ⬝ᵥ greenFunction A z *ᵥ v - q) ^ (k + 1))) +
      t a c * entryDeriv (isotropicTestFun z w v q k c) A a c)

omit [DecidableEq n] in
/-- The arithmetic of the bound for the remainder. -/
@[blueprint "lem:iso-remainder-arithmetic"
  (title := /-- Arithmetic of the bound for the remainder -/)
  (statement := /-- Let $X,\psi,D,x\ge0$, $\sum_c\varphi_c\le N\psi$, $\sum_c\varphi_c^2\le N\psi^2$, $(1+X)^2\psi\le\chi$ and $X\Psi\le\chi$. Then $\sum_c\big(\frac{DX}N(\Psi+\varphi_c)x^{2k+1}+(4k+2)\frac{DX}N\varphi_c^2x^{2k}\big)\le D(4k+4)\chi(x+\chi)^{2k+1}$. -/)
  (proof := /-- Sum over $c$ and use $X\Psi,X\psi\le\chi$ and $X\psi^2\le\chi^2$. -/)
  (latexEnv := "lemma")]
private theorem remainder_arith {φ : n → ℝ} {k : ℕ} {X ψ Ψ χ D N x : ℝ} (hX : 0 ≤ X)
    (hψ : 0 ≤ ψ) (hD : 0 ≤ D) (hN : N ≠ 0) (hx : 0 ≤ x) (hφ1 : ∑ c, φ c ≤ Fintype.card n * ψ)
    (hφ : ∑ c, φ c ^ 2 ≤ Fintype.card n * ψ ^ 2) (hN' : N = Fintype.card n)
    (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχ' : X * Ψ ≤ χ) :
    ∑ c, (D * X / N * (Ψ + φ c) * x ^ (2 * k + 1) +
      (4 * k + 2) * (D * X / N) * φ c ^ 2 * x ^ (2 * k)) ≤
        D * (4 * k + 4) * (χ * (x + χ) ^ (2 * k + 1)) := by
  subst hN'
  have hχ0 : 0 ≤ χ := le_trans (by positivity) hχ
  have h1 : X * ψ ≤ χ := le_trans (by nlinarith [mul_nonneg hX hψ, mul_nonneg (sq_nonneg X) hψ]) hχ
  have h2 : X * ψ ^ 2 ≤ χ ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hχ 2)
    have h : X ≤ (1 + X) ^ 4 := by nlinarith [pow_nonneg hX 3, pow_nonneg hX 4, sq_nonneg X]
    calc _ ≤ (1 + X) ^ 4 * ψ ^ 2 := by gcongr
      _ = _ := by ring
  have ha : x ^ (2 * k + 1) ≤ (x + χ) ^ (2 * k + 1) := by gcongr; linarith
  have hb : χ * x ^ (2 * k) ≤ (x + χ) ^ (2 * k + 1) := by
    rw [pow_succ']
    gcongr <;> linarith
  calc _ = D * X / Fintype.card n * (Fintype.card n * Ψ + ∑ c, φ c) * x ^ (2 * k + 1) +
        (4 * k + 2) * (D * X / Fintype.card n) * (∑ c, φ c ^ 2) * x ^ (2 * k) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
          nsmul_eq_mul, ← sum_mul, ← mul_sum]
    _ ≤ D * X / Fintype.card n * (Fintype.card n * Ψ + Fintype.card n * ψ) * x ^ (2 * k + 1) +
        (4 * k + 2) * (D * X / Fintype.card n) * (Fintype.card n * ψ ^ 2) * x ^ (2 * k) := by
        gcongr
    _ = D * ((X * Ψ + X * ψ) * x ^ (2 * k + 1)) +
        D * ((4 * k + 2) * (X * ψ ^ 2 * x ^ (2 * k))) := by
        field_simp
    _ ≤ D * ((χ + χ) * (x + χ) ^ (2 * k + 1)) +
        D * ((4 * k + 2) * (χ ^ 2 * x ^ (2 * k))) := by gcongr
    _ ≤ D * ((χ + χ) * (x + χ) ^ (2 * k + 1)) +
        D * ((4 * k + 2) * (χ * (x + χ) ^ (2 * k + 1))) := by
        rw [sq χ, mul_assoc χ χ]
        gcongr
    _ = _ := by ring

/-- The bound for the remainder. The sizes that occur are the parameters, so that the statement
applies both on the event where the Green function is small and everywhere. -/
-- leanbrowse: supporting = bound for the remainder
@[blueprint "prop:iso-remainder-bound"
  (title := /-- Bound for the remainder -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, and let $\varphi_c=|(Gv)_c|+|(w^*G)_c|$ satisfy $\sum_c\varphi_c^2\le N\psi^2$. Suppose that the five forms $\langle y^c,Gv\rangle$, $w^*Gy^c$, $(G\tilde y^c)_c$, $w^*G\tilde y^c$, $\langle\tilde y^c,Gv\rangle$ with $y^c_a=\bar m_as_{ac}w_a$ and $\tilde y^c_a=\bar w_am_at_{ac}$ are at most $\frac{DX}N$, that $|G_{cc}-m_c|\le\Psi$, $(1+X)^2\psi\le\chi$ and $X\Psi\le\chi$. Then the remainder of \cref{def:iso-remainder} is at most $D(4k+4)\chi(|Q|+\chi)^{2k+1}$. -/)
  (proof := /-- By \cref{lem:iso-test-function-derivative} the main terms cancel. Apply \cref{lem:iso-remainder-cancel,lem:iso-remainder-arithmetic}. -/)
  (latexEnv := "proposition")]
theorem norm_remainder_le_mul (hz : z.im ≠ 0) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {s : Matrix n n ℝ} {t : Matrix n n ℂ} {m w v : n → ℂ} {q : ℂ} {k : ℕ} {X ψ Ψ χ D : ℝ}
    (hX : 0 ≤ X) (hψ : 0 ≤ ψ) (hD : 0 ≤ D)
    (hφ : ∑ c, (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖) ^ 2 ≤
      Fintype.card n * ψ ^ 2)
    (h₁ : ∀ c, ‖star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ greenFunction A z *ᵥ v‖ ≤
      D * X / Fintype.card n)
    (h₂ : ∀ c, ‖(star w ᵥ* greenFunction A z) ⬝ᵥ fun a ↦ conj (m a) * s a c * w a‖ ≤
      D * X / Fintype.card n)
    (h₃ : ∀ c, ‖(greenFunction A z *ᵥ fun a ↦ conj (w a) * m a * t a c) c‖ ≤
      D * X / Fintype.card n)
    (h₄ : ∀ c, ‖(star w ᵥ* greenFunction A z) ⬝ᵥ fun a ↦ conj (w a) * m a * t a c‖ ≤
      D * X / Fintype.card n)
    (h₅ : ∀ c, ‖star (fun a ↦ conj (w a) * m a * t a c) ⬝ᵥ greenFunction A z *ᵥ v‖ ≤
      D * X / Fintype.card n)
    (hΨ : ∀ c, ‖greenFunction A z c c - m c‖ ≤ Ψ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχ' : X * Ψ ≤ χ) :
    ‖isotropicRemainder s t m z w v q k A‖ ≤ D * (4 * k + 4) *
      (χ * (‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ + χ) ^ (2 * k + 1)) := by
  have hB : 0 ≤ D * X / Fintype.card n := by positivity
  have h := norm_remainder_le (Q := star w ⬝ᵥ greenFunction A z *ᵥ v - q) k hB h₁ h₂ h₃ h₄ h₅ hΨ
  set g := greenFunction A z *ᵥ v
  set h' := star w ᵥ* greenFunction A z
  set Q := star w ⬝ᵥ g - q with hQ
  refine (le_trans (le_of_eq ?_) h).trans ?_
  · rw [isotropicRemainder]
    simp only [entryDeriv_testFun hz hA]
    rw [sub_eq_add_neg]
    simp only [← sum_neg_distrib]
    refine congrArg norm (congrArg₂ _ rfl (sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_))
    ring
  have hχ0 : 0 ≤ χ := le_trans (by positivity) hχ
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [univ_eq_empty, sum_empty]
    positivity
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hφ1 : ∑ c, (‖g c‖ + ‖h' c‖) ≤ Fintype.card n * ψ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : n ↦ (1 : ℝ)) fun c ↦ ‖g c‖ + ‖h' c‖
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hψ, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact remainder_arith hX hψ hD hN (norm_nonneg Q) hφ1 hφ rfl hχ hχ'

/-- The moment is the remainder minus the terms that are small after integration by parts. -/
-- leanbrowse: supporting = the moment as a remainder and entries
@[blueprint "lem:iso-moment-identity"
  (title := /-- The moment as a remainder and entries -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $m_a(z+\sum_cs_{ac}m_c)=-1$ for all $a$, $q=\langle w,\operatorname{diag}(m)v\rangle$ and $Q=\langle w,Gv\rangle-q$. With \cref{def:iso-test-function,def:iso-remainder}, $|Q|^{2k+2}=\mathcal R(A)-\sum_{a,c}\bar w_am_a\big(A_{ac}g_c-s_{ac}\partial_{ca}g_c-t_{ac}\partial_{ac}g_c\big)$ for every matrix $t$. -/)
  (proof := /-- Multiply \cref{lem:iso-exact-identity} by $Q^k\bar Q^{k+1}$, then add and subtract the derivatives. -/)
  (latexEnv := "lemma")]
theorem ofReal_norm_pow_eq (hz : z.im ≠ 0) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {s : Matrix n n ℝ} (t : Matrix n n ℂ) {m : n → ℂ}
    (hm : ∀ a, m a * (z + ∑ c, (s a c : ℂ) * m c) = -1) (w v : n → ℂ) (k : ℕ) :
    ((‖star w ⬝ᵥ greenFunction A z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ ^ (2 * k + 2) : ℝ) : ℂ) =
      isotropicRemainder s t m z w v (star w ⬝ᵥ diagonal m *ᵥ v) k A -
        ∑ a, ∑ c, conj (w a) * m a *
          (A a c * isotropicTestFun z w v (star w ⬝ᵥ diagonal m *ᵥ v) k c A -
          s a c * entryDeriv (isotropicTestFun z w v (star w ⬝ᵥ diagonal m *ᵥ v) k c) A c a -
          t a c * entryDeriv (isotropicTestFun z w v (star w ⬝ᵥ diagonal m *ᵥ v) k c) A a c) := by
  have h := form_sub_eq (hA.isUnit_sub_smul_one hz) hm w v
  set q := star w ⬝ᵥ diagonal m *ᵥ v
  set Q := star w ⬝ᵥ greenFunction A z *ᵥ v - q with hQ
  have h1 : ((‖Q‖ ^ (2 * k + 2) : ℝ) : ℂ) = Q * (Q ^ k * conj Q ^ (k + 1)) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
    push_cast
    rw [← Complex.mul_conj', mul_pow]
    ring
  rw [h1]
  nth_rw 1 [h]
  rw [sub_mul, isotropicRemainder, ← hQ, sub_sub, ← sum_add_distrib]
  refine congrArg _ ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [isotropicTestFun, ← hQ]
  ring

/-- The entries of the Green function, its rows and columns in fixed directions, and its forms are
measurable. -/
-- leanbrowse: supporting = measurability of the forms
@[blueprint "lem:iso-measurable-forms"
  (title := /-- Measurability of the forms -/)
  (statement := /-- For a random matrix as in \cref{def:wigner-type} the entries of $G$, of $Gv$ and of $w^*G$, and the form $\langle w,Gv\rangle$ are measurable. -/)
  (proof := /-- \cref{thm:green-measurable}. -/)
  (latexEnv := "lemma")]
theorem measurable_form (h : IsWignerType H P) (z : ℂ) (w v : n → ℂ) :
    (∀ a b, Measurable fun ω ↦ greenFunction (H ω) z a b) ∧
      (∀ a, Measurable fun ω ↦ (greenFunction (H ω) z *ᵥ v) a) ∧
      (∀ a, Measurable fun ω ↦ (star w ᵥ* greenFunction (H ω) z) a) ∧
      Measurable fun ω ↦ star w ⬝ᵥ greenFunction (H ω) z *ᵥ v := by
  have hG : Measurable fun ω ↦ greenFunction (H ω) z :=
    (Measurable.of_eval_matrix _ h.measurable).greenFunction measurable_const
  have hG' (a b : n) : Measurable fun ω ↦ greenFunction (H ω) z a b := hG.eval_matrix
  have h1 (a : n) : Measurable fun ω ↦ (greenFunction (H ω) z *ᵥ v) a := by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun b _ ↦ (hG' a b).mul_const _
  refine ⟨hG', h1, fun a ↦ ?_, ?_⟩
  · simp only [vecMul, dotProduct]
    exact Finset.measurable_sum _ fun b _ ↦ (hG' b a).const_mul _
  · have h2 (a : n) : Measurable fun ω ↦ star w a * (greenFunction (H ω) z *ᵥ v) a :=
      (h1 a).const_mul _
    exact Finset.measurable_sum _ fun b _ ↦ h2 b

/-- The test function and its entry derivatives are measurable functions of the sample point. -/
-- leanbrowse: supporting = measurability of the test function
@[blueprint "lem:iso-measurable-test-function"
  (title := /-- Measurability of the test function -/)
  (statement := /-- For a random matrix as in \cref{def:wigner-type} and $\operatorname{Im}z\ne0$, the function of \cref{def:iso-test-function} and its entry derivatives are measurable. -/)
  (proof := /-- \cref{lem:iso-measurable-forms,lem:iso-test-function-derivative}. -/)
  (latexEnv := "lemma")]
private theorem measurable_testFun (h : IsWignerType H P) (hz : z.im ≠ 0) (w v : n → ℂ) (q : ℂ)
    (k : ℕ) (c : n) : (Measurable fun ω ↦ isotropicTestFun z w v q k c (H ω)) ∧
      ∀ i j, Measurable fun ω ↦ entryDeriv (isotropicTestFun z w v q k c) (H ω) i j := by
  obtain ⟨hG', h1, h2, h3'⟩ := measurable_form h z w v
  have h3 := h3'.sub_const q
  have h4 : Measurable fun ω ↦ conj (star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q) :=
    Complex.continuous_conj.measurable.comp h3
  refine ⟨(h1 c).mul ((h3.pow_const k).mul (h4.pow_const _)), fun i j ↦ ?_⟩
  simp only [entryDeriv_testFun hz (h.isHermitian _)]
  exact ((((hG' c i).mul (h1 j)).mul ((h3.pow_const k).mul (h4.pow_const _))).add
    ((h1 c).mul ((((h3.pow_const _).const_mul _).mul ((h2 i).mul (h1 j))).mul
      (h4.pow_const _) |>.add ((h3.pow_const k).mul (((h4.pow_const k).const_mul _).mul
        (Complex.continuous_conj.measurable.comp ((h2 j).mul (h1 i)))))))).neg

/-- Every power of the shifted norm of a resolvent form is integrable. -/
-- leanbrowse: supporting = integrability of moments
@[blueprint "lem:iso-form-power-integrable"
  (title := /-- Powers of the form are integrable -/)
  (statement := /-- For $H$ as in \cref{def:wigner-type}, $\operatorname{Im}z\ne0$, $q\in\mathbb C$, $\chi\in\mathbb R$ and $j\in\mathbb N$ the function $(|\langle w,Gv\rangle-q|+\chi)^j$ is integrable. -/)
  (proof := /-- It is measurable, \cref{lem:iso-measurable-forms}, and bounded, \cref{lem:green-form-norm}. -/)
  (latexEnv := "lemma")]
theorem integrable_form_pow (h : IsWignerType H P) (hz : z.im ≠ 0) (w v : n → ℂ) (q : ℂ)
    (χ : ℝ) (j : ℕ) :
    Integrable (fun ω ↦ (‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ + χ) ^ j) P := by
  have := h.isProbabilityMeasure
  refine .of_bound (C := (|z.im|⁻¹ * (√(∑ i, ‖w i‖ ^ 2) * √(∑ i, ‖v i‖ ^ 2)) + ‖q‖ + |χ|) ^ j)
    ?_ (.of_forall fun ω ↦ ?_)
  · obtain ⟨-, -, -, hform⟩ := measurable_form h z w v
    exact (((hform.sub_const q).norm.add_const χ).pow_const _).aestronglyMeasurable
  · rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) _
    rw [norm_norm, Real.norm_eq_abs]
    gcongr
    exact norm_sub_le_of_le ((h.isHermitian ω).norm_dotProduct_greenFunction_mulVec_le hz w v)
      le_rfl

/-- **The moment after integration by parts.** The function `M a c` bounds the second derivatives in
the entry `(a, c)`. -/
@[blueprint "thm:iso-moment-expansion"
  (title := /-- The moment after integration by parts -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type} with variance matrix $s$, \cref{def:variance-matrix}, let $\operatorname{Im}z\ne0$ and $m_a(z+\sum_cs_{ac}m_c)=-1$ for all $a$. Let $t_{ac}=\mathbb Eh_{ac}^2$ for $a\ne c$ and $t_{aa}=0$, and $Q=\langle w,Gv\rangle-\langle w,\operatorname{diag}(m)v\rangle$. Suppose that $M_{ac}$ bounds the second derivative of $u\mapsto g_c(H+\Delta(u))$ for $|u|\le|h_{ac}|$, with \cref{def:iso-test-function,def:hermitian-single}, and that $(|h_{ac}|^3+2s_{ac}|h_{ac}|)M_{ac}$ is integrable. Then the remainder $\mathcal R$ of \cref{def:iso-remainder} is integrable and $\mathbb E|Q|^{2k+2}\le|\mathbb E\mathcal R|+\sum_{a,c}|w_a||m_a|\,\mathbb E(|h_{ac}|^3+2s_{ac}|h_{ac}|)M_{ac}$. -/)
  (proof := /-- Take the expectation in \cref{lem:iso-moment-identity} and apply the cumulant expansion \cref{thm:cumulant-expansion} to $\mathbb Eh_{ac}g_c$. Its hypotheses hold by \cref{lem:iso-test-function-smooth,lem:iso-test-function-bounded}, and everything is integrable by \cref{lem:iso-measurable-forms,lem:iso-measurable-test-function,lem:iso-form-power-integrable}. -/)
  (latexEnv := "theorem")]
theorem integral_norm_pow_le_add (h : IsWignerType H P) (hz : z.im ≠ 0) {m : n → ℂ}
    (hm : ∀ a, m a * (z + ∑ c, (varianceMatrix H P a c : ℂ) * m c) = -1) (w v : n → ℂ) (k : ℕ)
    {t : Matrix n n ℂ} (ht : ∀ a c, t a c = if a = c then 0 else ∫ ω, H ω a c * H ω a c ∂P)
    {M : n → n → Ω → ℝ}
    (hM : ∀ a c ω, ∀ u : ℂ, ‖u‖ ≤ ‖H ω a c‖ → ‖iteratedFDeriv ℝ 2 (fun u ↦
      isotropicTestFun z w v (star w ⬝ᵥ diagonal m *ᵥ v) k c (H ω + hermitianSingle a c u)) u‖ ≤
        M a c ω)
    (hMi : ∀ a c, Integrable (fun ω ↦
      (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω) P) :
    Integrable (fun ω ↦ isotropicRemainder (varianceMatrix H P) t m z w v
      (star w ⬝ᵥ diagonal m *ᵥ v) k (H ω)) P ∧
    ∫ ω, ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ ^ (2 * k + 2) ∂P ≤
      ‖∫ ω, isotropicRemainder (varianceMatrix H P) t m z w v
          (star w ⬝ᵥ diagonal m *ᵥ v) k (H ω) ∂P‖ +
        ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * ∫ ω,
          (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω ∂P := by
  have := h.isProbabilityMeasure
  set q := star w ⬝ᵥ diagonal m *ᵥ v with hq
  have hb (c : n) := hasBoundedEntryDeriv_testFun hz w v q k c
  choose B hB using fun c ↦ (hb c).exists_norm_le
  choose D hD using fun c ↦ (hb c).exists_norm_entryDeriv_le
  have hmeas (c : n) := measurable_testFun h hz w v q k c
  have hd (c i j : n) :
      Integrable (fun ω ↦ entryDeriv (isotropicTestFun z w v q k c) (H ω) i j) P :=
    .of_bound ((hmeas c).2 i j).aestronglyMeasurable (D c)
      (.of_forall fun ω ↦ hD c _ (h.isHermitian ω) i j)
  have hX : MemLp (fun ω ↦ (H ω : n → n → ℂ)) (0 + 1 : ℕ) P :=
    MemLp.of_eval fun a ↦ MemLp.of_eval fun c ↦
      (h.memLp_two a c).mono_exponent (by norm_num)
  have hg (a c : n) : Integrable (fun ω ↦ H ω a c * isotropicTestFun z w v q k c (H ω)) P :=
    ((h.memLp_two a c).integrable one_le_two).mul_bdd (c := B c)
      (hmeas c).1.aestronglyMeasurable (.of_forall fun ω ↦ hB c _ (h.isHermitian ω))
  -- Apply the cumulant expansion to one entry before summing over the matrix.
  have hg' (a c : n) : Integrable (fun ω ↦ H ω a c * isotropicTestFun z w v q k c (H ω) -
      varianceMatrix H P a c * entryDeriv (isotropicTestFun z w v q k c) (H ω) c a) P :=
    (hg a c).sub ((hd c c a).const_mul _)
  let residual (a c : n) (ω : Ω) := H ω a c * isotropicTestFun z w v q k c (H ω) -
    varianceMatrix H P a c * entryDeriv (isotropicTestFun z w v q k c) (H ω) c a -
    t a c * entryDeriv (isotropicTestFun z w v q k c) (H ω) a c
  have herr (a c : n) : ‖∫ ω, residual a c ω ∂P‖ ≤
      ∫ ω, (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω ∂P := by
    unfold residual
    rw [integral_sub (hg' a c) ((hd c a c).const_mul _),
      integral_sub (hg a c) ((hd c c a).const_mul _), integral_const_mul, integral_const_mul]
    refine h.norm_integral_apply_mul_sub_le (K := max (B c) (D c)) (k := 0) (fun hac ↦ ⟨rfl, ?_⟩)
      (fun hac ↦ ?_) (fun A hA ↦ contDiffAt_testFun hz hA w v q k c)
      (fun A hA ↦ ?_) (fun A hA i j ↦ ?_) hX (.of_forall (hM a c)) (hMi a c)
    · rw [ht, ite_eq_right hac]
    · rw [ht, ite_eq_left hac, add_zero]
    · simpa using (hB c A hA).trans (le_max_left _ _)
    · simpa using (hD c A hA i j).trans (le_max_right _ _)
  -- The moment identity gives integrability of the remainder as well.
  have hT (a c : n) : Integrable (fun ω ↦ conj (w a) * m a * residual a c ω) P :=
    ((hg' a c).sub ((hd c a c).const_mul _)).const_mul _
  have hS := integrable_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun c _ ↦ hT a c
  have hQ : Integrable (fun ω ↦
      ((‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ ^ (2 * k + 2) : ℝ) : ℂ)) P := by
    simpa only [add_zero] using! (integrable_form_pow h hz w v q 0 (2 * k + 2)).ofReal
  have hR : Integrable (fun ω ↦ isotropicRemainder (varianceMatrix H P) t m z w v q k (H ω)) P := by
    refine (hQ.add hS).congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, residual]
    rw [ofReal_norm_pow_eq hz (h.isHermitian ω) t hm, sub_add_cancel]
  refine ⟨hR, ?_⟩
  have h0 : 0 ≤ ∫ ω, ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ ^ (2 * k + 2) ∂P :=
    integral_nonneg fun ω ↦ by positivity
  rw [← Complex.norm_of_nonneg h0, ← integral_complex_ofReal]
  simp only [hq, ofReal_norm_pow_eq hz (h.isHermitian _) t hm]
  unfold residual at hS hT
  rw [integral_sub hR hS]
  refine norm_sub_le_of_le le_rfl ?_
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ hT a c]
  refine norm_sum_le_of_le _ fun a _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ hT a c]
  refine norm_sum_le_of_le _ fun c _ ↦ ?_
  rw [integral_const_mul]
  exact norm_mul_le_of_le (norm_mul_le_of_le (RCLike.norm_conj _).le le_rfl) (herr a c)

end Expectation

end RandomMatrix

end
