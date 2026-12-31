/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Functions whose derivative is quadratic in the function

Let `R` satisfy the differential equation `D R = B(R, R)` with a bounded bilinear map `B`. Then `R`
is smooth, and its `i`-th derivative at `x` is at most `i! ‖B‖ ^ i ‖R x‖ ^ (i + 1)`. The main
example is the resolvent of a linear family of operators, or a block of it, where
`D R u = -R τ(u) R`. The bound at `x` uses the value of `R` at `x` only.

## Main statements

* `contDiff_and_norm_iteratedFDeriv_le_of_quadratic`.

## Tags

Riccati equation, resolvent, iterated derivative
-/

public section

open Finset
open scoped ContDiff Nat

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Leibniz's rule for two functions with factorial derivative bounds. -/
@[blueprint "lem:factorial-bilinear"
  (title := /-- Bilinear products of factorial bounds -/)
  (statement := /-- If derivatives through order $i$ of $f,g$ are bounded at a point by $k!D^k$ times $U,V$ respectively, those of $B(f,g)$ at order $i$ are bounded by $\|B\|(i+1)!D^iUV$. -/)
  (proof := /-- The binomial coefficient times the two factorials is $i!$. -/)
  (latexEnv := "lemma")]
private theorem norm_iteratedFDeriv_bilinear_factorial_le
    (B : F →L[𝕜] F →L[𝕜] E →L[𝕜] F) {f g : E → F} {i : ℕ} {x : E}
    (hf : ContDiff 𝕜 i f) (hg : ContDiff 𝕜 i g) {D U V : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hu : ∀ k ≤ i, ‖iteratedFDeriv 𝕜 k f x‖ ≤ k ! * D ^ k * U)
    (hv : ∀ k ≤ i, ‖iteratedFDeriv 𝕜 k g x‖ ≤ k ! * D ^ k * V) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ B (f y) (g y)) x‖ ≤
      ‖B‖ * ((i + 1)! * D ^ i * (U * V)) := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf hg x le_rfl).trans ?_
  have h (k : ℕ) (hk : k ∈ range (i + 1)) :
      (i.choose k : ℝ) * ‖iteratedFDeriv 𝕜 k f x‖ * ‖iteratedFDeriv 𝕜 (i - k) g x‖ ≤
        i ! * D ^ i * (U * V) := by
    have hk' : k ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have e : (i.choose k : ℝ) * k ! * (i - k)! = i ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    calc _ ≤ (i.choose k : ℝ) * (k ! * D ^ k * U) * ((i - k)! * D ^ (i - k) * V) := by
          gcongr
          · exact hu k hk'
          · exact hv _ (Nat.sub_le _ _)
      _ = ((i.choose k : ℝ) * k ! * (i - k)!) * D ^ (k + (i - k)) * (U * V) := by
          rw [pow_add]; ring
      _ = _ := by rw [e, Nat.add_sub_cancel' hk']
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (norm_nonneg _)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.factorial_succ]
  push_cast
  ring

/-- **Derivatives of the solutions of a quadratic differential equation.** If the derivative of `R`
is `B (R x) (R x)` for a bounded bilinear map `B`, then `R` is smooth and
`‖D^i R(x)‖ ≤ i! ‖B‖ ^ i ‖R x‖ ^ (i + 1)`. -/
@[blueprint "lem:quadratic-derivative"
  (title := /-- Derivatives of solutions of a quadratic equation -/)
  (statement := /-- Let $E,F$ be normed spaces, $B$ a bounded bilinear map from $F\times F$ to the bounded linear maps $E\to F$, and $R\colon E\to F$ with $DR(x)=B(R(x),R(x))$ for all $x$. Then $R$ is infinitely differentiable, and $\|D^iR(x)\|\le i!\,\|B\|^i\|R(x)\|^{i+1}$ for all $i$ and $x$. -/)
  (proof := /-- If $R$ is $i$ times continuously differentiable, then so is $B(R,R)=DR$. By Leibniz' rule and induction, $\|D^{i+1}R\|\le\|B\|\sum_k\binom ik\|D^kR\|\|D^{i-k}R\|\le\|B\|^{i+1}\|R\|^{i+2}\sum_{k\le i}i!$. -/)
  (latexEnv := "lemma")]
theorem contDiff_and_norm_iteratedFDeriv_le_of_quadratic (B : F →L[𝕜] F →L[𝕜] E →L[𝕜] F)
    {R : E → F} (hR : ∀ x, HasFDerivAt R (B (R x) (R x)) x) :
    ContDiff 𝕜 ∞ R ∧
      ∀ (i : ℕ) (x : E), ‖iteratedFDeriv 𝕜 i R x‖ ≤ i ! * ‖B‖ ^ i * ‖R x‖ ^ (i + 1) := by
  have hd : fderiv 𝕜 R = fun x ↦ B (R x) (R x) := funext fun x ↦ (hR x).fderiv
  have hc (m : ℕ) : ContDiff 𝕜 m R := by
    induction m with
    | zero => exact contDiff_zero.2 (Differentiable.continuous fun x ↦ (hR x).differentiableAt)
    | succ m ih =>
      push_cast
      refine contDiff_succ_iff_fderiv.2 ⟨fun x ↦ (hR x).differentiableAt, by simp, ?_⟩
      rw [hd]
      exact (B.contDiff.comp ih).clm_apply ih
  refine ⟨contDiff_infty.2 hc, fun i ↦ ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x
    rcases i with - | i
    · simp
    rw [← norm_iteratedFDeriv_fderiv, hd]
    have h (k : ℕ) (hk : k ≤ i) :
        ‖iteratedFDeriv 𝕜 k R x‖ ≤ k ! * (‖B‖ * ‖R x‖) ^ k * ‖R x‖ := by
      refine (ih k (by omega) x).trans_eq ?_
      rw [mul_pow, pow_succ]; ring
    refine (norm_iteratedFDeriv_bilinear_factorial_le B (hc i) (hc i) (by positivity)
      (norm_nonneg _) h h).trans_eq ?_
    rw [mul_pow, pow_succ ‖B‖]; ring

/-- Differences of solutions retain a factor of the distance at the point of evaluation. -/
-- leanbrowse: supporting = derivative comparison
@[blueprint "lem:quadratic-derivative-difference"
  (title := /-- Differences of solutions of a quadratic equation -/)
  (statement := /-- If $DR=B(R,R)$ and $DS=B(S,S)$ with $\|R(x)\|,\|S(x)\|\le M$, then $\|D^i(R-S)(x)\|\le i!(2\|B\|M)^i\|R(x)-S(x)\|$. -/)
  (proof := /-- Write the derivative as $B(R-S,R)+B(S,R-S)$ and use \cref{lem:factorial-bilinear,lem:quadratic-derivative} inductively. -/)
  (latexEnv := "lemma")]
theorem norm_iteratedFDeriv_sub_le_of_quadratic (B : F →L[𝕜] F →L[𝕜] E →L[𝕜] F)
    {R S : E → F} (hR : ∀ x, HasFDerivAt R (B (R x) (R x)) x)
    (hS : ∀ x, HasFDerivAt S (B (S x) (S x)) x) {M : ℝ} {x : E}
    (hr : ‖R x‖ ≤ M) (hs : ‖S x‖ ≤ M) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ R y - S y) x‖ ≤
      i ! * (2 * ‖B‖ * M) ^ i * ‖R x - S x‖ := by
  have hM := (norm_nonneg _).trans hr
  have h {f : E → F} (hf : ∀ y, HasFDerivAt f (B (f y) (f y)) y) (hx : ‖f x‖ ≤ M) :
      ContDiff 𝕜 ∞ f ∧ ∀ k, ‖iteratedFDeriv 𝕜 k f x‖ ≤ k ! * (2 * ‖B‖ * M) ^ k * M := by
    obtain ⟨hc, hd⟩ := contDiff_and_norm_iteratedFDeriv_le_of_quadratic B hf
    refine ⟨hc, fun k ↦ (hd k x).trans ?_⟩
    rw [pow_succ, ← mul_assoc, mul_assoc (k ! : ℝ), ← mul_pow]
    have hB : ‖B‖ ≤ 2 * ‖B‖ := by linarith [norm_nonneg B]
    gcongr
  obtain ⟨cr, br⟩ := h hR hr
  obtain ⟨cs, bs⟩ := h hS hs
  let f := fun y ↦ R y - S y
  have hd : fderiv 𝕜 f = fun y ↦ B (f y) (R y) + B (S y) (f y) := by
    funext y
    rw [show fderiv 𝕜 f y = _ from ((hR y).sub (hS y)).fderiv]
    simp [f, map_sub, sub_add_sub_cancel]
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with - | i
    · simp
    have r := contDiff_infty.1 cr i
    have s := contDiff_infty.1 cs i
    have d : ContDiff 𝕜 i f := r.sub s
    have h₁ : ContDiff 𝕜 i (fun y ↦ B (f y) (R y)) := (B.contDiff.comp d).clm_apply r
    have h₂ : ContDiff 𝕜 i (fun y ↦ B (S y) (f y)) := (B.contDiff.comp s).clm_apply d
    rw [← norm_iteratedFDeriv_fderiv, hd,
      fun_iteratedFDeriv_add_apply h₁.contDiffAt h₂.contDiffAt]
    have hdiff := fun k (hk : k ≤ i) ↦ ih k (Nat.lt_succ_of_le hk)
    refine (norm_add_le _ _).trans ((add_le_add
      (norm_iteratedFDeriv_bilinear_factorial_le B d r (by positivity) (norm_nonneg _)
        hdiff (fun k _ ↦ br k))
      (norm_iteratedFDeriv_bilinear_factorial_le B s d (by positivity) hM
        (fun k _ ↦ bs k) hdiff)).trans_eq ?_)
    rw [pow_succ]; ring

end
