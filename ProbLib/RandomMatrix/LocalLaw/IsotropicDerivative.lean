/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Complex.Basic
public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.RandomMatrix.LocalLaw.IsotropicDerivBound

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Perturbation

/-!
# Second derivatives in one entry for the isotropic local law

The derivatives of forms of the Green function when one entry of a Hermitian matrix and its mirror
image are changed. The proofs are written with bounds for a function and its first two derivatives.

## Main statements

* `RandomMatrix.norm_iteratedFDeriv_isotropic_le`: the second derivative of the test function is at
  most a constant times `RandomMatrix.isotropicDerivBound`, for a small change of the entry.
* `RandomMatrix.norm_iteratedFDeriv_isotropic_le_of_im`: a bound by powers of `1 / Im z` for every
  change.
-/

public section

open Matrix
open scoped ComplexConjugate

namespace RandomMatrix

/-! ### Products of functions with bounded derivatives -/

/-- Bounds for a function and its first two derivatives at a point. -/
@[blueprint "def:iso-jet-bound"
  (title := /-- Bounds for a function and two derivatives -/)
  (statement := /-- A function $f\colon\mathbb C\to\mathbb C$ has the jet bounds $(r,d_1,d_2)$ at $u$ if it is twice continuously differentiable over $\mathbb R$ and $|f(u)|\le r$, $\|Df(u)\|\le d_1$, $\|D^2f(u)\|\le d_2$. -/)]
private structure HasJetBound (f : ℂ → ℂ) (u : ℂ) (r d₁ d₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  norm_le : ‖f u‖ ≤ r
  fderiv_le : ‖iteratedFDeriv ℝ 1 f u‖ ≤ d₁
  fderiv_fderiv_le : ‖iteratedFDeriv ℝ 2 f u‖ ≤ d₂

@[blueprint "lem:iso-jet-mono"
  (title := /-- Jet bounds are monotone -/)
  (statement := /-- The bounds of \cref{def:iso-jet-bound} may be increased. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.mono {f : ℂ → ℂ} {u : ℂ} {r d₁ d₂ r' d₁' d₂' : ℝ}
    (h : HasJetBound f u r d₁ d₂) (h₀ : r ≤ r') (h₁ : d₁ ≤ d₁') (h₂ : d₂ ≤ d₂') :
    HasJetBound f u r' d₁' d₂' :=
  ⟨h.contDiff, h.norm_le.trans h₀, h.fderiv_le.trans h₁, h.fderiv_fderiv_le.trans h₂⟩

@[blueprint "lem:iso-jet-sub-const"
  (title := /-- Jet bounds after subtracting a constant -/)
  (statement := /-- If $f$ has the jet bounds $(r,d_1,d_2)$ at $u$, \cref{def:iso-jet-bound}, and $|f(u)-q|\le r^\prime$, then $f-q$ has the jet bounds $(r^\prime,d_1,d_2)$ at $u$. -/)
  (proof := /-- Constants have no derivatives. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.sub_const {f : ℂ → ℂ} {u q : ℂ} {r r' d₁ d₂ : ℝ}
    (h : HasJetBound f u r d₁ d₂) (hr : ‖f u - q‖ ≤ r') :
    HasJetBound (fun u ↦ f u - q) u r' d₁ d₂ := by
  have h' (i : ℕ) : ‖iteratedFDeriv ℝ (i + 1) (fun u ↦ f u - q) u‖ =
      ‖iteratedFDeriv ℝ (i + 1) f u‖ := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (fun u ↦ f u - q) = fderiv ℝ f from funext fun _ ↦ fderiv_sub_const _]
  exact ⟨h.contDiff.sub contDiff_const, hr, (h' 0).trans_le h.fderiv_le,
    (h' 1).trans_le h.fderiv_fderiv_le⟩

@[blueprint "lem:iso-jet-mul"
  (title := /-- Jet bounds of a product -/)
  (statement := /-- If $f$ and $g$ have the jet bounds $(r,d_1,d_2)$ and $(r^\prime,d_1^\prime,d_2^\prime)$ at $u$, \cref{def:iso-jet-bound}, then $fg$ has the jet bounds $(rr^\prime,\;d_1r^\prime+rd_1^\prime,\;d_2r^\prime+2d_1d_1^\prime+rd_2^\prime)$. -/)
  (proof := /-- Leibniz rule. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.mul {f g : ℂ → ℂ} {u : ℂ} {r d₁ d₂ r' d₁' d₂' : ℝ}
    (hf : HasJetBound f u r d₁ d₂) (hg : HasJetBound g u r' d₁' d₂') :
    HasJetBound (fun u ↦ f u * g u) u (r * r') (d₁ * r' + r * d₁')
      (d₂ * r' + 2 * d₁ * d₁' + r * d₂') := by
  have h₀ := (norm_nonneg _).trans hf.norm_le
  have h₁ := (norm_nonneg _).trans hf.fderiv_le
  have h₂ := (norm_nonneg _).trans hf.fderiv_fderiv_le
  have h1 := norm_iteratedFDeriv_mul_le (hf.contDiff.of_le one_le_two)
    (hg.contDiff.of_le one_le_two) u
    (n := 1) le_rfl
  have h2 := norm_iteratedFDeriv_mul_le hf.contDiff hg.contDiff u (n := 2) le_rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_iteratedFDeriv_zero,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.cast_one, one_mul,
    Nat.sub_zero, zero_add, Nat.reduceSub, Nat.cast_ofNat] at h1 h2
  refine ⟨hf.contDiff.mul hg.contDiff, norm_mul_le_of_le hf.norm_le hg.norm_le, h1.trans ?_,
    h2.trans ?_⟩
  · rw [add_comm]
    exact add_le_add (mul_le_mul hf.fderiv_le hg.norm_le (norm_nonneg _) h₁)
      (mul_le_mul hf.norm_le hg.fderiv_le (norm_nonneg _) h₀)
  · rw [add_comm, ← add_assoc, add_right_comm]
    refine add_le_add (add_le_add (mul_le_mul hf.fderiv_fderiv_le hg.norm_le (norm_nonneg _) h₂) ?_)
      (mul_le_mul hf.norm_le hg.fderiv_fderiv_le (norm_nonneg _) h₀)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf.fderiv_le zero_le_two) hg.fderiv_le
      (norm_nonneg _)
      (by positivity)

@[blueprint "lem:iso-jet-conj"
  (title := /-- Jet bounds of the conjugate -/)
  (statement := /-- If $f$ has the jet bounds $(r,d_1,d_2)$ at $u$, \cref{def:iso-jet-bound}, then so has $\bar f$. -/)
  (proof := /-- Conjugation is a real linear isometry. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.conj {f : ℂ → ℂ} {u : ℂ} {r d₁ d₂ : ℝ}
    (hf : HasJetBound f u r d₁ d₂) : HasJetBound (fun u ↦ conj (f u)) u r d₁ d₂ := by
  have h {i : ℕ} (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i (fun u ↦ conj (f u)) u‖ =
      ‖iteratedFDeriv ℝ i f u‖ :=
    Complex.conjLIE.norm_iteratedFDeriv_comp_left (f := f) (x := u) i
  refine ⟨Complex.conjCLE.contDiff.comp hf.contDiff, by simpa using hf.norm_le, ?_, ?_⟩
  · rw [h one_le_two]; exact hf.fderiv_le
  · rw [h le_rfl]; exact hf.fderiv_fderiv_le

/-- The bounds for a product of `k` functions with the same bounds. -/
@[blueprint "lem:iso-jet-pow"
  (title := /-- Jet bounds of a power -/)
  (statement := /-- Let $R\ge0$. If $f$ has the jet bounds $(R,R\sigma,R\rho)$ at $u$, \cref{def:iso-jet-bound}, then $f^k$ has the jet bounds $(R^k,\;R^kk\sigma,\;R^k(k\rho+k^2\sigma^2))$. -/)
  (proof := /-- Induction on $k$ with \cref{lem:iso-jet-mul,lem:iso-jet-mono}. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.pow {f : ℂ → ℂ} {u : ℂ} {R σ ρ : ℝ} (hR : 0 ≤ R)
    (hf : HasJetBound f u R (R * σ) (R * ρ)) (k : ℕ) :
    HasJetBound (fun u ↦ f u ^ k) u (R ^ k) (R ^ k * (k * σ))
      (R ^ k * (k * ρ + (k : ℝ) ^ 2 * σ ^ 2)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨contDiff_const, by simp, ?_, ?_⟩ <;>
    · rw [iteratedFDeriv_const_of_ne (by norm_num)]
      simp
  | succ k ih =>
    simp only [pow_succ]
    refine (ih.mul hf).mono le_rfl (le_of_eq ?_) ?_
    · push_cast; ring
    · push_cast
      have : 0 ≤ R ^ k * R * σ ^ 2 := by positivity
      nlinarith

@[blueprint "lem:iso-jet-pow-conj"
  (title := /-- Jet bounds of a power of a function and its conjugate -/)
  (statement := /-- Let $R\ge0$, $K=2k+1$. If $f$ has the jet bounds $(R,R\sigma,R\rho)$ at $u$, \cref{def:iso-jet-bound}, then $f^k\bar f^{k+1}$ has the jet bounds $(R^K,\;R^KK\sigma,\;R^K(K\rho+K^2\sigma^2))$. -/)
  (proof := /-- \cref{lem:iso-jet-pow,lem:iso-jet-conj,lem:iso-jet-mul,lem:iso-jet-mono}. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.pow_mul_conj_pow {f : ℂ → ℂ} {u : ℂ} {R σ ρ : ℝ} (hR : 0 ≤ R)
    (hf : HasJetBound f u R (R * σ) (R * ρ)) (k : ℕ) :
    HasJetBound (fun u ↦ f u ^ k * conj (f u) ^ (k + 1)) u (R ^ (2 * k + 1))
      (R ^ (2 * k + 1) * ((2 * k + 1) * σ))
      (R ^ (2 * k + 1) * ((2 * k + 1) * ρ + (2 * k + 1) ^ 2 * σ ^ 2)) := by
  refine ((hf.pow hR k).mul (hf.conj.pow hR (k + 1))).mono (le_of_eq ?_)
    (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

/-- The second derivative of `P * Q ^ k * conj Q ^ (k + 1)` for the bounds that occur below. -/
@[blueprint "lem:iso-jet-test-function"
  (title := /-- Second derivative of the test function -/)
  (statement := /-- Let $X,f,g\ge0$ and $R>0$. If $P$ has the jet bounds $(g,X(f+g),8X^2(f+g))$ and $Q$ has the jet bounds $(R,fg,4X(f+g)^2)$ at $u$, \cref{def:iso-jet-bound}, then the second derivative of $PQ^k\bar Q^{k+1}$ at $u$ is at most $8(2k+1)^2R^{2k+1}\big(X^2(f+g)+\frac XRg(f+g)^2+\frac1{R^2}f^2g^3\big)$. -/)
  (proof := /-- \cref{lem:iso-jet-pow-conj,lem:iso-jet-mul}. -/)
  (latexEnv := "lemma")]
private theorem HasJetBound.norm_iteratedFDeriv_two_mul_le {P Q : ℂ → ℂ} {u : ℂ} {X R f g : ℝ}
    (hX : 0 ≤ X) (hR : 0 < R) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hP : HasJetBound P u g (X * (f + g)) (8 * X ^ 2 * (f + g)))
    (hQ : HasJetBound Q u R (f * g) (4 * X * (f + g) ^ 2)) (k : ℕ) :
    ‖iteratedFDeriv ℝ 2 (fun u ↦ P u * (Q u ^ k * conj (Q u) ^ (k + 1))) u‖ ≤
      8 * (2 * k + 1) ^ 2 * R ^ (2 * k + 1) *
        (X ^ 2 * (f + g) + X * (g * (f + g) ^ 2) / R + f ^ 2 * g ^ 3 / R ^ 2) := by
  have hQ' : HasJetBound Q u R (R * (f * g / R)) (R * (4 * X * (f + g) ^ 2 / R)) := by
    rwa [mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne']
  refine (hP.mul (hQ'.pow_mul_conj_pow hR.le k)).fderiv_fderiv_le.trans ?_
  have hK : (1 : ℝ) ≤ 2 * k + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  generalize (2 * k + 1 : ℝ) = K at hK ⊢
  have hU : 0 ≤ f ^ 2 * g ^ 3 / R ^ 2 := by positivity
  have hS : 0 ≤ X ^ 2 * (f + g) := by positivity
  have hT : 0 ≤ X * (g * (f + g) ^ 2) / R := by positivity
  have hT' : X * (f + g) * (f * g) / R ≤ X * (g * (f + g) ^ 2) / R := by
    refine div_le_div_of_nonneg_right ?_ hR.le
    have : 0 ≤ X * (f + g) * g ^ 2 := by positivity
    nlinarith
  calc _ = R ^ (2 * k + 1) * (8 * (X ^ 2 * (f + g)) + 2 * K * (X * (f + g) * (f * g) / R) +
        4 * K * (X * (g * (f + g) ^ 2) / R) + K ^ 2 * (f ^ 2 * g ^ 3 / R ^ 2)) := by
        field_simp
        ring
    _ ≤ R ^ (2 * k + 1) * (8 * K ^ 2 * (X ^ 2 * (f + g) + X * (g * (f + g) ^ 2) / R +
        f ^ 2 * g ^ 3 / R ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        generalize X ^ 2 * (f + g) = S at *
        generalize X * (g * (f + g) ^ 2) / R = T at *
        generalize X * (f + g) * (f * g) / R = T' at *
        generalize f ^ 2 * g ^ 3 / R ^ 2 = U at *
        have hK2 : K ≤ K ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hT' (by linarith : 0 ≤ 2 * K)
        have := mul_le_mul_of_nonneg_right hK2 hT
        have := mul_le_mul_of_nonneg_right (hK.trans hK2) hS
        have := mul_nonneg (sq_nonneg K) hU
        have := mul_nonneg (sq_nonneg K) hT
        linarith
    _ = _ := by ring

/-! ### The Green function as a function of one entry -/

/-- The arithmetic behind the bounds for the entries after a small change of one entry pair. -/
@[blueprint "lem:iso-jet-arithmetic"
  (title := /-- Arithmetic of a small change -/)
  (statement := /-- Let $X,t\ge0$, $8tX\le1$, and let $v_a,v_c,w_a,w_c,v_a^\prime,v_c^\prime,w_a^\prime,w_c^\prime\ge0$ satisfy $v_i+w_i\le2X$, $v_i^\prime\le v_i+2tX(v_a+v_c)$ and $w_i^\prime\le w_i+2tX(w_a+w_c)$. Let $\gamma_{ca},\gamma_{cc}\le2X$, and put $f=v_a+w_a$, $g=v_c+w_c$, $f^\prime=v_a^\prime+w_a^\prime$, $g^\prime=v_c^\prime+w_c^\prime$. Then $\gamma_{ca}v_c^\prime+\gamma_{cc}v_a^\prime\le2X(f^\prime+g^\prime)$, $8X(\gamma_{ca}+\gamma_{cc})(v_a^\prime+v_c^\prime)\le32X^2(f^\prime+g^\prime)$, $t(w_av_c^\prime+w_cv_a^\prime)\le32tX^2$, $(w_a^\prime+w_c^\prime)(v_a^\prime+v_c^\prime)\cdot8X\le8X(f^\prime+g^\prime)^2$, $f^\prime\le2(f+4tXg)$ and $g^\prime\le2(g+4tXf)$. -/)
  (proof := /-- Elementary, with $8tX\le1$. -/)
  (latexEnv := "lemma")]
private theorem jet_arith {X t va vc wa wc va' vc' wa' wc' ca cc : ℝ} (hX0 : 0 ≤ X) (ht : 0 ≤ t)
    (htX : 8 * (t * X) ≤ 1) (p1 : 0 ≤ va) (p2 : 0 ≤ vc) (p3 : 0 ≤ wa) (p4 : 0 ≤ wc)
    (q1 : 0 ≤ va') (q2 : 0 ≤ vc') (q3 : 0 ≤ wa') (q4 : 0 ≤ wc') (hφa : va + wa ≤ 2 * X)
    (hφc : vc + wc ≤ 2 * X) (hca : ca ≤ 2 * X) (hcc : cc ≤ 2 * X)
    (hva : va' ≤ va + t * (2 * X * vc + 2 * X * va))
    (hvc : vc' ≤ vc + t * (2 * X * vc + 2 * X * va))
    (hwa : wa' ≤ wa + t * (wa * (2 * X) + wc * (2 * X)))
    (hwc : wc' ≤ wc + t * (wa * (2 * X) + wc * (2 * X))) :
    ca * vc' + cc * va' ≤ 2 * X * (va' + wa' + (vc' + wc')) ∧
      4 * (2 * X) * (ca + cc) * (va' + vc') ≤ 8 * (2 * X) ^ 2 * (va' + wa' + (vc' + wc')) ∧
      t * (wa * vc' + wc * va') ≤ 32 * (t * X ^ 2) ∧
      4 * (2 * X) * (wa' + wc') * (va' + vc') ≤ 4 * (2 * X) * (va' + wa' + (vc' + wc')) ^ 2 ∧
      va' + wa' ≤ 2 * (va + wa + 4 * (t * X) * (vc + wc)) ∧
      vc' + wc' ≤ 2 * (vc + wc + 4 * (t * X) * (va + wa)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hca q2
    have := mul_le_mul_of_nonneg_right hcc q1
    have : 0 ≤ X * (wa' + wc') := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right (add_le_add hca hcc) (add_nonneg q1 q2)
    have := mul_le_mul_of_nonneg_left this hX0
    have : 0 ≤ X ^ 2 * (wa' + wc') := by positivity
    linarith
  · have hs : t * (2 * X * vc + 2 * X * va) ≤ X := by
      have := mul_le_mul_of_nonneg_left (by linarith : vc + va ≤ 4 * X)
        (by positivity : 0 ≤ t * X)
      have := mul_le_mul_of_nonneg_right htX hX0
      linarith
    have k1 : wa * vc' ≤ 2 * X * (3 * X) :=
      mul_le_mul (by linarith) (by linarith) q2 (by positivity)
    have k2 : wc * va' ≤ 2 * X * (3 * X) :=
      mul_le_mul (by linarith) (by linarith) q1 (by positivity)
    have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) ht
    have : 0 ≤ t * X ^ 2 := by positivity
    linarith
  · have h1 : (wa' + wc') * (va' + vc') ≤ (va' + wa' + (vc' + wc')) ^ 2 := by
      rw [sq]
      gcongr <;> linarith
    linarith [mul_le_mul_of_nonneg_left h1 hX0]
  all_goals
    have := mul_le_mul_of_nonneg_right htX p1
    have := mul_le_mul_of_nonneg_right htX p2
    have := mul_le_mul_of_nonneg_right htX p3
    have := mul_le_mul_of_nonneg_right htX p4
    have : 0 ≤ t * X * va := by positivity
    have : 0 ≤ t * X * vc := by positivity
    have : 0 ≤ t * X * wa := by positivity
    have : 0 ≤ t * X * wc := by positivity
    linarith

section Green

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

/-- `⟨x, G y⟩` as a function of a Hermitian change of the entry `(a, c)`. -/
@[blueprint "def:iso-entry-form"
  (title := /-- A form of the Green function as a function of one entry pair -/)
  (statement := /-- For a matrix $A$, indices $a,c$ and vectors $x,y$ let $F_{xy}(u)=\langle x,G(A+\Delta(u))y\rangle$, where $G$ is the Green function at $z$, \cref{def:green-function}, and $\Delta(u)$ is the Hermitian matrix of \cref{def:hermitian-single} with entry $u$ at $(a,c)$. -/)]
private noncomputable def entryForm (A : Matrix n n ℂ) (z : ℂ) (a c : n) (x y : n → ℂ) (u : ℂ) :
    ℂ :=
  star x ⬝ᵥ greenFunction (A + hermitianSingle a c u) z *ᵥ y

@[blueprint "lem:iso-entry-form-left"
  (title := /-- Rows as forms -/)
  (statement := /-- For the basis vector $e_b$ the form of \cref{def:iso-entry-form} is $F_{e_by}(u)=(G(A+\Delta(u))y)_b$. -/)
  (proof := /-- \cref{def:iso-entry-form}. -/)
  (latexEnv := "lemma")]
private theorem entryForm_single_left (a c b : n) (y : n → ℂ) (u : ℂ) :
    entryForm A z a c (Pi.single b 1) y u =
      (greenFunction (A + hermitianSingle a c u) z *ᵥ y) b := by
  rw [entryForm, ← Pi.single_star, star_one, single_one_dotProduct]

@[blueprint "lem:iso-entry-form-right"
  (title := /-- Columns as forms -/)
  (statement := /-- For the basis vector $e_b$ the form of \cref{def:iso-entry-form} is $F_{xe_b}(u)=(x^*G(A+\Delta(u)))_b$. -/)
  (proof := /-- \cref{def:iso-entry-form}. -/)
  (latexEnv := "lemma")]
private theorem entryForm_single_right (a c b : n) (x : n → ℂ) (u : ℂ) :
    entryForm A z a c x (Pi.single b 1) u =
      (star x ᵥ* greenFunction (A + hermitianSingle a c u) z) b := by
  rw [entryForm, dotProduct_mulVec, dotProduct_single_one]

@[blueprint "lem:iso-form-of-single"
  (title := /-- A form with one entry pair in the middle -/)
  (statement := /-- For matrices $G,G^\prime$ and $\Delta(u)$ as in \cref{def:hermitian-single}, $\langle x,G\Delta(u)G^\prime y\rangle=(x^*G)_au(G^\prime y)_c+(x^*G)_c\bar u(G^\prime y)_a$. -/)
  (proof := /-- Expand the product, \cref{def:hermitian-single}. -/)
  (latexEnv := "lemma")]
private theorem dotProduct_mul_hermitianSingle_mul (x y : n → ℂ) (G G' : Matrix n n ℂ) (a c : n)
    (u : ℂ) : star x ⬝ᵥ (G * hermitianSingle a c u * G') *ᵥ y =
      (star x ᵥ* G) a * u * (G' *ᵥ y) c + (star x ᵥ* G) c * conj u * (G' *ᵥ y) a := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hermitianSingle_apply, add_mulVec,
    dotProduct_add, single_mulVec, single_mulVec]
  change _ ⬝ᵥ Pi.single a _ + _ ⬝ᵥ Pi.single c _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

/-- The arithmetic behind the second derivative of an entry of the Green function. -/
@[blueprint "lem:iso-second-deriv-arithmetic"
  (title := /-- Arithmetic of the second derivative -/)
  (statement := /-- Let $x_a,x_c,y_a,y_c,X\ge0$, let $\gamma_{ij}\le X$ for $i,j\in\{a,c\}$, and let $d_1\le\gamma_{ca}y_c+\gamma_{cc}y_a$, $d_2\le\gamma_{aa}y_c+\gamma_{ac}y_a$, $d_3\le x_a\gamma_{ca}+x_c\gamma_{aa}$, $d_4\le x_a\gamma_{cc}+x_c\gamma_{ac}$. Then $x_ad_1+y_cd_3+x_cd_2+y_ad_4\le4X(x_a+x_c)(y_a+y_c)$. -/)
  (proof := /-- Insert the bounds and compare the terms. -/)
  (latexEnv := "lemma")]
private theorem second_deriv_arith {xa xc ay cy d₁ d₂ d₃ d₄ aa ac ca cc X : ℝ} (hxa : 0 ≤ xa)
    (hxc : 0 ≤ xc) (hay : 0 ≤ ay) (hcy : 0 ≤ cy) (hX : 0 ≤ X) (h₁ : d₁ ≤ ca * cy + cc * ay)
    (h₂ : d₂ ≤ aa * cy + ac * ay) (h₃ : d₃ ≤ xa * ca + xc * aa) (h₄ : d₄ ≤ xa * cc + xc * ac)
    (haa : aa ≤ X) (hac : ac ≤ X) (hca : ca ≤ X) (hcc : cc ≤ X) :
    xa * d₁ + cy * d₃ + (xc * d₂ + ay * d₄) ≤ 4 * X * (xa + xc) * (ay + cy) := by
  have k₁ : d₁ ≤ X * (ay + cy) := by nlinarith
  have k₂ : d₂ ≤ X * (ay + cy) := by nlinarith
  have k₃ : d₃ ≤ X * (xa + xc) := by nlinarith
  have k₄ : d₄ ≤ X * (xa + xc) := by nlinarith
  have := mul_le_mul_of_nonneg_left k₁ hxa
  have := mul_le_mul_of_nonneg_left k₂ hxc
  have := mul_le_mul_of_nonneg_left k₃ hcy
  have := mul_le_mul_of_nonneg_left k₄ hay
  have h0 : 0 ≤ X * (xa + xc) * (ay + cy) := by positivity
  nlinarith

variable (hA : A.IsHermitian) (hz : z.im ≠ 0)
include hA hz

@[blueprint "lem:iso-changed-unit"
  (title := /-- The changed matrix has a Green function -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$ and $\Delta(u)$ as in \cref{def:hermitian-single}. Then $A+\Delta(u)-z$ is invertible. -/)
  (proof := /-- $A+\Delta(u)$ is Hermitian by \cref{lem:hermitian-single-hermitian}. Apply \cref{lem:green-unit}. -/)
  (latexEnv := "lemma")]
private theorem isUnit_add_hermitianSingle (a c : n) (u : ℂ) :
    IsUnit (A + hermitianSingle a c u - z • (1 : Matrix n n ℂ)) :=
  (hA.add (isHermitian_hermitianSingle a c u)).isUnit_sub_smul_one hz

/-- The two forms of the resolvent identity for a change of one entry. -/
@[blueprint "lem:iso-entry-form-identity"
  (title := /-- Resolvent identity in one entry pair -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $G=G(A)$, and $F$ as in \cref{def:iso-entry-form}. Then $F_{xy}(u)=\langle x,Gy\rangle-(x^*G)_auF_{e_cy}(u)-(x^*G)_c\bar uF_{e_ay}(u)$ and $F_{xy}(u)=\langle x,Gy\rangle-F_{xe_a}(u)u(Gy)_c-F_{xe_c}(u)\bar u(Gy)_a$. -/)
  (proof := /-- The resolvent identity \cref{lem:green-resolvent-identity-matrix} in its two orders, with \cref{lem:iso-form-of-single,lem:iso-changed-unit,lem:iso-entry-form-left,lem:iso-entry-form-right}. -/)
  (latexEnv := "lemma")]
private theorem entryForm_sub (a c : n) (x y : n → ℂ) (u : ℂ) :
    entryForm A z a c x y u = star x ⬝ᵥ greenFunction A z *ᵥ y -
      ((star x ᵥ* greenFunction A z) a * u * entryForm A z a c (Pi.single c 1) y u +
        (star x ᵥ* greenFunction A z) c * conj u * entryForm A z a c (Pi.single a 1) y u) ∧
    entryForm A z a c x y u = star x ⬝ᵥ greenFunction A z *ᵥ y -
      (entryForm A z a c x (Pi.single a 1) u * u * (greenFunction A z *ᵥ y) c +
        entryForm A z a c x (Pi.single c 1) u * conj u * (greenFunction A z *ᵥ y) a) := by
  have h0 := hA.isUnit_sub_smul_one hz
  have hu := isUnit_add_hermitianSingle hA hz a c u
  have h1 := greenFunction_sub_greenFunction_eq_mul_sub_mul h0 hu
  have h2 := greenFunction_sub_greenFunction_eq_mul_sub_mul hu h0
  rw [add_sub_cancel_left] at h1
  rw [sub_add_cancel_left, mul_neg, neg_mul] at h2
  simp only [entryForm_single_left, entryForm_single_right]
  have h3 := congrArg (fun M ↦ star x ⬝ᵥ M *ᵥ y) h1
  have h4 := congrArg (fun M ↦ star x ⬝ᵥ M *ᵥ y) h2
  simp only [sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg,
    dotProduct_mul_hermitianSingle_mul] at h3 h4
  constructor
  · rw [← h3, entryForm]; ring
  · rw [entryForm]; linear_combination h4

omit hA hz in
/-- The function `v ↦ α v + β conj v`. -/
@[blueprint "def:iso-conj-linear"
  (title := /-- A real linear map on the complex plane -/)
  (statement := /-- For $\alpha,\beta\in\mathbb C$ let $\ell_{\alpha,\beta}(v)=\alpha v+\beta\bar v$, a real linear map $\mathbb C\to\mathbb C$. -/)]
private noncomputable def conjLinear (α β : ℂ) : ℂ →L[ℝ] ℂ :=
  α • ContinuousLinearMap.id ℝ ℂ + β • Complex.conjCLE.toContinuousLinearMap

omit hA hz in
@[blueprint "lem:iso-conj-linear-norm"
  (title := /-- Norm of the real linear map -/)
  (statement := /-- The map of \cref{def:iso-conj-linear} has norm at most $|\alpha|+|\beta|$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_conjLinear_le (α β : ℂ) : ‖conjLinear α β‖ ≤ ‖α‖ + ‖β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [conjLinear, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  refine (norm_add_le _ _).trans_eq ?_
  simp [add_mul]

@[blueprint "lem:iso-entry-form-derivative"
  (title := /-- Derivative in one entry pair -/)
  (statement := /-- Let $A$ be Hermitian and $\operatorname{Im}z\ne0$. The function $F_{xy}$ of \cref{def:iso-entry-form} is twice continuously differentiable over $\mathbb R$, and its derivative at $u$ is $v\mapsto-F_{xe_a}(u)F_{e_cy}(u)v-F_{xe_c}(u)F_{e_ay}(u)\bar v$, a map as in \cref{def:iso-conj-linear}. -/)
  (proof := /-- Inversion is smooth at invertible matrices, \cref{lem:iso-changed-unit}. The derivative of $G$ is $-G\,\Delta(v)\,G$. Apply \cref{lem:iso-form-of-single,lem:iso-entry-form-left,lem:iso-entry-form-right}. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_entryForm (a c : n) (x y : n → ℂ) (u : ℂ) :
    HasFDerivAt (entryForm A z a c x y)
      (-conjLinear (entryForm A z a c x (Pi.single a 1) u * entryForm A z a c (Pi.single c 1) y u)
        (entryForm A z a c x (Pi.single c 1) u * entryForm A z a c (Pi.single a 1) y u)) u ∧
    ContDiffAt ℝ 2 (entryForm A z a c x y) u := by
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hu := isUnit_add_hermitianSingle hA hz a c u
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun M := star x ⬝ᵥ M *ᵥ y
      map_add' M M' := by rw [add_mulVec, dotProduct_add]
      map_smul' r M := by rw [smul_mulVec, dotProduct_smul]; rfl }
  let L' := L.toContinuousLinearMap
  let D : ℂ →L[ℝ] Matrix n n ℂ := (hermitianSingle a c : ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap
  have hB : HasFDerivAt (𝕜 := ℝ) (fun u ↦ A + hermitianSingle a c u - z • (1 : Matrix n n ℂ)) D u :=
    (D.hasFDerivAt.const_add A).sub_const _
  have hB' : ContDiffAt ℝ 2 (fun u ↦ A + hermitianSingle a c u - z • (1 : Matrix n n ℂ)) u :=
    (contDiffAt_const.add D.contDiff.contDiffAt).sub contDiffAt_const
  have e : entryForm A z a c x y = fun u ↦ L' (Ring.inverse (A + hermitianSingle a c u -
      z • (1 : Matrix n n ℂ))) := by
    funext u
    simp [entryForm, L', L, greenFunction, nonsing_inv_eq_ringInverse]
  obtain ⟨B, hBu⟩ := hu
  refine ⟨?_, ?_⟩
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) B
    rw [hBu] at h1
    rw [e]
    refine (L'.hasFDerivAt.comp u (HasFDerivAt.comp
      (f := fun u ↦ A + hermitianSingle a c u - z • (1 : Matrix n n ℂ)) u h1 hB)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hG : ((B⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        greenFunction (A + hermitianSingle a c u) z := by
      rw [greenFunction, ← hBu, coe_units_inv]
    have h2 := dotProduct_mul_hermitianSingle_mul x y (greenFunction (A + hermitianSingle a c u) z)
      (greenFunction (A + hermitianSingle a c u) z) a c v
    rw [← entryForm_single_right, ← entryForm_single_right, ← entryForm_single_left,
      ← entryForm_single_left] at h2
    change L' (-((B⁻¹ : (Matrix n n ℂ)ˣ) * hermitianSingle a c v *
      (B⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = _
    rw [hG, map_neg]
    refine (congrArg Neg.neg h2).trans ?_
    simp only [conjLinear, _root_.neg_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change _ = -(_ * v + _ * conj v)
    ring
  · have h1 := contDiffAt_ringInverse (n := 2) ℝ B
    rw [hBu] at h1
    rw [e]
    exact L'.contDiff.contDiffAt.comp u (ContDiffAt.comp (f := fun u ↦ A + hermitianSingle a c u -
      z • (1 : Matrix n n ℂ)) u h1 hB')

/-- The jet of `u ↦ ⟨x, G y⟩`, in terms of the Green function at `u`. -/
@[blueprint "lem:iso-entry-form-jet"
  (title := /-- Jet bounds in one entry pair -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, and suppose that $|F_{e_ie_j}(u)|\le X$ for $i,j\in\{a,c\}$, with $F$ as in \cref{def:iso-entry-form}. Then $F_{xy}$ has at $u$ the jet bounds of \cref{def:iso-jet-bound} with $r=|F_{xy}|$, $d_1=|F_{xe_a}||F_{e_cy}|+|F_{xe_c}||F_{e_ay}|$ and $d_2=4X(|F_{xe_a}|+|F_{xe_c}|)(|F_{e_ay}|+|F_{e_cy}|)$. -/)
  (proof := /-- Differentiate the formula of \cref{lem:iso-entry-form-derivative} again, and apply \cref{lem:iso-conj-linear-norm,lem:iso-second-deriv-arithmetic} to the maps of \cref{def:iso-conj-linear}. -/)
  (latexEnv := "lemma")]
private theorem hasJetBound_entryForm {a c : n} {u : ℂ} {X : ℝ}
    (hX : ∀ i ∈ ({a, c} : Set n), ∀ j ∈ ({a, c} : Set n),
      ‖entryForm A z a c (Pi.single i 1) (Pi.single j 1) u‖ ≤ X) (x y : n → ℂ) :
    HasJetBound (entryForm A z a c x y) u ‖entryForm A z a c x y u‖
      (‖entryForm A z a c x (Pi.single a 1) u‖ * ‖entryForm A z a c (Pi.single c 1) y u‖ +
        ‖entryForm A z a c x (Pi.single c 1) u‖ * ‖entryForm A z a c (Pi.single a 1) y u‖)
      (4 * X * (‖entryForm A z a c x (Pi.single a 1) u‖ +
          ‖entryForm A z a c x (Pi.single c 1) u‖) *
        (‖entryForm A z a c (Pi.single a 1) y u‖ + ‖entryForm A z a c (Pi.single c 1) y u‖)) := by
  have h1 (x y : n → ℂ) : ‖fderiv ℝ (entryForm A z a c x y) u‖ ≤
      ‖entryForm A z a c x (Pi.single a 1) u‖ * ‖entryForm A z a c (Pi.single c 1) y u‖ +
        ‖entryForm A z a c x (Pi.single c 1) u‖ * ‖entryForm A z a c (Pi.single a 1) y u‖ := by
    rw [(hasFDerivAt_entryForm hA hz a c x y u).1.fderiv, norm_neg]
    refine (norm_conjLinear_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul]
  have hd (x y : n → ℂ) : HasFDerivAt (entryForm A z a c x y)
      (fderiv ℝ (entryForm A z a c x y) u) u :=
    (hasFDerivAt_entryForm hA hz a c x y u).1.differentiableAt.hasFDerivAt
  have hp (x x' y y' : n → ℂ) : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun u ↦ entryForm A z a c x y u * entryForm A z a c x' y' u) L u ∧
      ‖L‖ ≤ ‖entryForm A z a c x y u‖ * ‖fderiv ℝ (entryForm A z a c x' y') u‖ +
        ‖entryForm A z a c x' y' u‖ * ‖fderiv ℝ (entryForm A z a c x y) u‖ :=
    ⟨_, (hd x y).mul (hd x' y'), (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun u ↦ (hasFDerivAt_entryForm hA hz a c x y u).2, le_rfl,
    ?_, ?_⟩
  · rw [norm_iteratedFDeriv_one]
    exact h1 x y
  · obtain ⟨L₁, hL₁, hn₁⟩ := hp x (Pi.single c 1) (Pi.single a 1) y
    obtain ⟨L₂, hL₂, hn₂⟩ := hp x (Pi.single a 1) (Pi.single c 1) y
    have he : fderiv ℝ (entryForm A z a c x y) = fun u ↦
        -((entryForm A z a c x (Pi.single a 1) u * entryForm A z a c (Pi.single c 1) y u) •
            ContinuousLinearMap.id ℝ ℂ +
          (entryForm A z a c x (Pi.single c 1) u * entryForm A z a c (Pi.single a 1) y u) •
            Complex.conjCLE.toContinuousLinearMap) :=
      funext fun u ↦ (hasFDerivAt_entryForm hA hz a c x y u).1.fderiv
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, he]
    have hs := ((hL₁.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      (hL₂.smul_const Complex.conjCLE.toContinuousLinearMap)).neg
    refine (congrArg norm hs.fderiv).trans_le ?_
    rw [norm_neg]
    have hc : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hr (L : ℂ →L[ℝ] ℂ) {F : ℂ →L[ℝ] ℂ} (hF : ‖F‖ ≤ 1) : ‖L.smulRight F‖ ≤ ‖L‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hF).trans (L.le_opNorm v)
    refine (norm_add_le _ _).trans ((add_le_add (hr L₁ ContinuousLinearMap.norm_id_le)
      (hr L₂ hc)).trans ?_)
    refine (add_le_add hn₁ hn₂).trans ?_
    have a1 := h1 (Pi.single c 1) y
    have a2 := h1 (Pi.single a 1) y
    have a3 := h1 x (Pi.single a 1)
    have a4 := h1 x (Pi.single c 1)
    have x1 := hX a (by simp) a (by simp)
    have x2 := hX a (by simp) c (by simp)
    have x3 := hX c (by simp) a (by simp)
    have x4 := hX c (by simp) c (by simp)
    exact second_deriv_arith (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      ((norm_nonneg _).trans x1) a1 a2 a3 a4 x1 x2 x3 x4

omit [Fintype n] [DecidableEq n] hA hz in
@[blueprint "lem:iso-two-term-bound"
  (title := /-- A bound for two terms -/)
  (statement := /-- If $|u|\le t$, then $|p-(buc+d\bar ue)|\le|p|+t(|b||c|+|d||e|)$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_add_le {p b c d e u : ℂ} {t : ℝ} (hu : ‖u‖ ≤ t) :
    ‖p - (b * u * c + d * conj u * e)‖ ≤ ‖p‖ + t * (‖b‖ * ‖c‖ + ‖d‖ * ‖e‖) := by
  refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg b) (norm_nonneg c)),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg d) (norm_nonneg e))]

/-- All entries of the Green function at most double after a small change of one entry pair. -/
@[blueprint "lem:iso-entries-double"
  (title := /-- Entries at most double after a small change -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $|G_{ij}|\le X$ for all $i,j$, $8tX\le1$ and $|u|\le t$. Then $|F_{e_ie_j}(u)|\le2X$ for all $i,j$, with $F$ as in \cref{def:iso-entry-form}. -/)
  (proof := /-- The absolute values of the entries of $\Delta(u)$ have sum at most $2t$, \cref{lem:entry-pair-size}, and $2tX\le\frac14$. Apply \cref{prop:green-perturbed-bound}, whose hypothesis holds by \cref{lem:iso-changed-unit}, and \cref{lem:iso-entry-form-left}. -/)
  (latexEnv := "lemma")]
private theorem norm_entryForm_single_le {X t : ℝ} (hX : ∀ i j, ‖greenFunction A z i j‖ ≤ X)
    (htX : 8 * (t * X) ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ t) (a c i j : n) :
    ‖entryForm A z a c (Pi.single i 1) (Pi.single j 1) u‖ ≤ 2 * X := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX i j)
  rw [entryForm_single_left, mulVec_single_one, col_apply]
  have hs : ∑ i, ∑ j, ‖hermitianSingle a c u i j‖ ≤ 2 * t := by
    refine (sum_norm_single_add_single_le a c u (conj u)).trans ?_
    rw [RCLike.norm_conj]
    linarith
  have h1 : X * (2 * t) ≤ 1 / 4 := by linarith
  refine (norm_greenFunction_add_apply_le (hA.isUnit_sub_smul_one hz)
    (isUnit_add_hermitianSingle hA hz a c u) hX hs (by linarith) i j).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Second derivative in one entry pair.** Here `f` and `g` are the sizes of the Green function
between the directions `w`, `v` and the indices `a`, `c`. -/
@[blueprint "prop:iso-second-derivative"
  (title := /-- Second derivative in one entry pair -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $G=G(A)$, \cref{def:green-function}, and suppose that $|G_{ij}|\le X$, $8tX\le1$ and $\varphi_i:=|(Gv)_i|+|(w^*G)_i|\le2X$ for all $i,j$. Let $q\in\mathbb C$, $R>0$ and $|\langle w,Gv\rangle-q|+32tX^2\le R$. Let $\Delta(u)$ be as in \cref{def:hermitian-single}. Then for $|u|\le t$ the second derivative of $u\mapsto(G^uv)_cQ_u^k\bar Q_u^{k+1}$, where $G^u=G(A+\Delta(u))$ and $Q_u=\langle w,G^uv\rangle-q$, is at most $8192\,\beta_k(X,4tX,R;\varphi_a,\varphi_c)$ with \cref{def:iso-deriv-bound}. -/)
  (proof := /-- The entries of $G^u$ are at most $2X$, \cref{lem:iso-entries-double}. The vectors $G^uv$ and $w^*G^u$ at $a,c$ and $Q_u$ are controlled by \cref{lem:iso-entry-form-identity,lem:iso-two-term-bound,lem:iso-jet-arithmetic}. The jets of the two factors, one of them in the form of \cref{lem:iso-entry-form-left}, are bounded by \cref{lem:iso-entry-form-jet,lem:iso-jet-mono,lem:iso-jet-sub-const}. Conclude with \cref{lem:iso-jet-test-function,lem:iso-deriv-bound-perturbed}. The bound has no term $f^3$ or $f^5$ without a small factor $\theta=4tX$, since every differentiation of a form gives one factor with the index $c$. -/)
  (latexEnv := "proposition")]
theorem norm_iteratedFDeriv_isotropic_le {X t R : ℝ}
    (hX : ∀ i j, ‖greenFunction A z i j‖ ≤ X) (htX : 8 * (t * X) ≤ 1) (w v : n → ℂ) (q : ℂ)
    (hφ : ∀ i, ‖(greenFunction A z *ᵥ v) i‖ + ‖(star w ᵥ* greenFunction A z) i‖ ≤ 2 * X)
    (hR0 : 0 < R) (hR : ‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ + 32 * (t * X ^ 2) ≤ R)
    (k : ℕ) (a c : n) {u : ℂ} (hu : ‖u‖ ≤ t) :
    ‖iteratedFDeriv ℝ 2 (fun u ↦ (greenFunction (A + hermitianSingle a c u) z *ᵥ v) c *
      ((star w ⬝ᵥ greenFunction (A + hermitianSingle a c u) z *ᵥ v - q) ^ k *
        conj (star w ⬝ᵥ greenFunction (A + hermitianSingle a c u) z *ᵥ v - q) ^ (k + 1))) u‖ ≤
      8192 * isotropicDerivBound k X (4 * (t * X)) R
        (‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖)
        (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖) := by
  have ht : 0 ≤ t := (norm_nonneg u).trans hu
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX a c)
  have hE := norm_entryForm_single_le hA hz hX htX hu a c
  -- Use the two resolvent identities to control the perturbed column and row.
  set F := entryForm A z a c with hF
  have hv (i : n) : ‖F (Pi.single i 1) v u‖ ≤ ‖(greenFunction A z *ᵥ v) i‖ +
      t * (2 * X * ‖(greenFunction A z *ᵥ v) c‖ + 2 * X * ‖(greenFunction A z *ᵥ v) a‖) := by
    rw [hF, (entryForm_sub hA hz a c (Pi.single i 1) v u).2]
    refine (norm_sub_add_le hu).trans ?_
    rw [← Pi.single_star, star_one, single_one_dotProduct]
    gcongr <;> exact hE _ _
  have hw (i : n) : ‖F w (Pi.single i 1) u‖ ≤ ‖(star w ᵥ* greenFunction A z) i‖ +
      t * (‖(star w ᵥ* greenFunction A z) a‖ * (2 * X) +
        ‖(star w ᵥ* greenFunction A z) c‖ * (2 * X)) := by
    rw [hF, (entryForm_sub hA hz a c w (Pi.single i 1) u).1]
    refine (norm_sub_add_le hu).trans ?_
    rw [dotProduct_mulVec, dotProduct_single_one]
    gcongr <;> exact hE _ _
  have hQ : ‖F w v u - q‖ ≤ ‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ +
      t * (‖(star w ᵥ* greenFunction A z) a‖ * ‖F (Pi.single c 1) v u‖ +
        ‖(star w ᵥ* greenFunction A z) c‖ * ‖F (Pi.single a 1) v u‖) := by
    rw [hF, (entryForm_sub hA hz a c w v u).1, sub_right_comm]
    exact norm_sub_add_le hu
  have hE' : ∀ i ∈ ({a, c} : Set n), ∀ j ∈ ({a, c} : Set n),
      ‖F (Pi.single i 1) (Pi.single j 1) u‖ ≤ 2 * X := fun i _ j _ ↦ hE i j
  have jP := hasJetBound_entryForm hA hz hE' (Pi.single c 1) v
  have jQ := hasJetBound_entryForm hA hz hE' w v
  simp only [← entryForm_single_left]
  rw [← hF] at jP jQ ⊢
  -- Only the coordinates a and c enter the derivative bounds.
  set va' := ‖F (Pi.single a 1) v u‖
  set vc' := ‖F (Pi.single c 1) v u‖
  set wa' := ‖F w (Pi.single a 1) u‖
  set wc' := ‖F w (Pi.single c 1) u‖
  have q1 : 0 ≤ va' := norm_nonneg _
  have q2 : 0 ≤ vc' := norm_nonneg _
  have q3 : 0 ≤ wa' := norm_nonneg _
  have q4 : 0 ≤ wc' := norm_nonneg _
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := jet_arith (ca := ‖F (Pi.single c 1) (Pi.single a 1) u‖)
    (cc := ‖F (Pi.single c 1) (Pi.single c 1) u‖) hX0 ht htX (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) q1 q2 q3 q4 (hφ a) (hφ c) (hE c a) (hE c c)
    (hv a) (hv c) (hw a) (hw c)
  -- Combine the jets, then return to unperturbed coordinates.
  exact (HasJetBound.norm_iteratedFDeriv_two_mul_le (X := 2 * X) (f := va' + wa')
    (g := vc' + wc') (by positivity) hR0 (by positivity) (by positivity)
    (jP.mono (le_add_of_nonneg_right q4) c₁ c₂)
    ((jQ.sub_const (r' := R) (hQ.trans ((add_le_add_right c₃ _).trans hR))).mono le_rfl
      (by linarith [mul_nonneg q1 q2, mul_nonneg q3 q4]) c₄) k).trans
    (isotropicDerivBound_perturbed_le hX0 hR0 (by positivity) (by positivity) (by positivity)
      (by linarith) (by positivity) (by positivity) c₅ c₆)

/-- **Second derivative in one entry pair, for every change of the entry.** -/
-- leanbrowse: supporting = second derivative in one entry pair, trivial bound
@[blueprint "lem:iso-second-derivative-trivial"
  (title := /-- Second derivative in one entry pair, trivial bound -/)
  (statement := /-- Let $A$ be Hermitian, $L\ge1$, $|\operatorname{Im}z|^{-1}\le L$, $\|w\|,\|v\|\le1$ and $|q|\le L$. For all $u\in\mathbb C$ the second derivative of $u\mapsto(G^uv)_cQ_u^k\bar Q_u^{k+1}$, where $G^u=G(A+\Delta(u))$ with \cref{def:green-function,def:hermitian-single} and $Q_u=\langle w,G^uv\rangle-q$, is at most $8(2k+1)^2(2L)^{2k+1}\cdot28L^3$. -/)
  (proof := /-- All forms of the Green function between vectors of norm at most one are at most $L$, \cref{lem:green-form-norm}, since $A+\Delta(u)$ is Hermitian, \cref{lem:hermitian-single-hermitian}. Apply \cref{lem:iso-entry-form-left,lem:iso-entry-form-jet,lem:iso-jet-mono,lem:iso-jet-sub-const,lem:iso-jet-test-function}. -/)
  (latexEnv := "lemma")]
theorem norm_iteratedFDeriv_isotropic_le_of_im {L : ℝ} (hL : 1 ≤ L) (hzL : |z.im|⁻¹ ≤ L)
    {w v : n → ℂ} (hw : ∑ i, ‖w i‖ ^ 2 ≤ 1) (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1) {q : ℂ} (hq : ‖q‖ ≤ L)
    (k : ℕ) (a c : n) (u : ℂ) :
    ‖iteratedFDeriv ℝ 2 (fun u ↦ (greenFunction (A + hermitianSingle a c u) z *ᵥ v) c *
      ((star w ⬝ᵥ greenFunction (A + hermitianSingle a c u) z *ᵥ v - q) ^ k *
        conj (star w ⬝ᵥ greenFunction (A + hermitianSingle a c u) z *ᵥ v - q) ^ (k + 1))) u‖ ≤
      8 * (2 * k + 1) ^ 2 * (2 * L) ^ (2 * k + 1) * (28 * L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hE {x y : n → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hy : ∑ i, ‖y i‖ ^ 2 ≤ 1) :
      ‖entryForm A z a c x y u‖ ≤ L := by
    refine ((hA.add (isHermitian_hermitianSingle a c u)).norm_dotProduct_greenFunction_mulVec_le
      hz x y).trans ?_
    have h1 := mul_le_mul (Real.sqrt_le_one.2 hx) (Real.sqrt_le_one.2 hy) (Real.sqrt_nonneg _)
      zero_le_one
    exact (mul_le_mul hzL h1 (by positivity) hL0.le).trans_eq (by ring)
  have he (i : n) : ∑ j, ‖(Pi.single i 1 : n → ℂ) j‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]
    simp
  have hE' : ∀ i ∈ ({a, c} : Set n), ∀ j ∈ ({a, c} : Set n),
      ‖entryForm A z a c (Pi.single i 1) (Pi.single j 1) u‖ ≤ L := fun i _ j _ ↦ hE (he i) (he j)
  have jP := hasJetBound_entryForm hA hz hE' (Pi.single c 1) v
  have jQ := (hasJetBound_entryForm hA hz hE' w v).sub_const (q := q) (r' := 2 * L)
    ((norm_sub_le_of_le (hE hw hv) hq).trans_eq (by ring))
  simp only [← entryForm_single_left]
  have e1 := hE (he c) (he a)
  have e2 := hE (he c) (he c)
  have e3 := hE hw (he a)
  have e4 := hE hw (he c)
  have e5 := hE (he a) hv
  have e6 := hE (he c) hv
  refine (HasJetBound.norm_iteratedFDeriv_two_mul_le (X := L) (f := 2 * L) (g := 2 * L)
    hL0.le (by positivity) (by positivity) (by positivity) (jP.mono (by linarith) ?_ ?_)
    (jQ.mono le_rfl ?_ ?_) k).trans_eq ?_
  · refine (add_le_add (mul_le_mul e1 e6 (norm_nonneg _) hL0.le)
      (mul_le_mul e2 e5 (norm_nonneg _) hL0.le)).trans ?_
    nlinarith
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity))
      (add_le_add e5 e6) (by positivity) (by positivity)).trans ?_
    have : 0 ≤ L ^ 3 := by positivity
    nlinarith
  · refine (add_le_add (mul_le_mul e3 e6 (norm_nonneg _) hL0.le)
      (mul_le_mul e4 e5 (norm_nonneg _) hL0.le)).trans ?_
    nlinarith
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add e3 e4) (by positivity))
      (add_le_add e5 e6) (by positivity) (by positivity)).trans ?_
    have : 0 ≤ L ^ 3 := by positivity
    nlinarith
  · field_simp
    ring

end Green

end RandomMatrix

end
