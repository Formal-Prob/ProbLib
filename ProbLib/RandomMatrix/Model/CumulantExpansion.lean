/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.Probability.Gaussian.HermitianMatrix
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import ProbLib.Probability.MatrixBorelSpace
import ProbLib.RandomMatrix.Model.EraseIndex

/-!
# Integration by parts for matrices of Wigner type

For a centred Gaussian Hermitian matrix `X` with `𝔼 |X a b| ^ 2 = σ` and `𝔼 (X a b) ^ 2 = τ` one has
`𝔼 X_ab g(X) = σ 𝔼 ∂_ba g(X) + τ 𝔼 ∂_ab g(X)`. For a matrix of Wigner type the same formula holds up
to an error that is controlled by third moments of the entry and by second derivatives of `g` in
this entry. This is the cumulant expansion, stopped after the second cumulant.

The second derivatives are needed when the entry `(a, b)` is replaced by other values. The bound for
them may depend on the matrix. So one can use a good bound on an event of large probability, and a
crude one on its complement.

## Main statements

* `RandomMatrix.IsWignerType.norm_integral_apply_mul_sub_le`: the expansion.

## Tags

Cumulant expansion, integration by parts, Wigner matrix, random matrix
-/

public section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace RandomMatrix

/-- Taylor's formula at the centre of a ball, with a bound for the second derivative in the ball. -/
@[blueprint "lem:taylor-second-ball"
  (title := /-- Taylor's formula in a ball -/)
  (statement := /-- Let $\gamma\colon\mathbb C\to\mathbb C$ be twice continuously differentiable over $\mathbb R$ with $\|D^2\gamma(u)\|\le M$ for $|u|\le r$, and let $|u_0|\le r$. Then $\|D\gamma(0)-D\gamma(u_0)\|\le Mr$ and $|\gamma(0)-\gamma(u_0)+D\gamma(u_0)u_0|\le Mr^2$. -/)
  (proof := /-- Apply the mean value inequality to $D\gamma$ and to $\gamma-D\gamma(u_0)$ on the segment from $u_0$ to $0$. -/)
  (latexEnv := "lemma")]
private theorem taylor_ball {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) {r M : ℝ}
    (hM : ∀ u : ℂ, ‖u‖ ≤ r → ‖iteratedFDeriv ℝ 2 γ u‖ ≤ M) {u₀ : ℂ} (hu : ‖u₀‖ ≤ r) :
    ‖fderiv ℝ γ 0 - fderiv ℝ γ u₀‖ ≤ M * r ∧
      ‖γ 0 - γ u₀ - fderiv ℝ γ u₀ (-u₀)‖ ≤ M * r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hu
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hr))
  have hd : Differentiable ℝ (fderiv ℝ γ) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hb (u : ℂ) (hu : ‖u‖ ≤ r) : ‖fderiv ℝ (fderiv ℝ γ) u‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM u hu
  have hseg {u : ℂ} (h : u ∈ segment ℝ u₀ 0) : ‖u‖ ≤ r := by
    have := (convex_closedBall (0 : ℂ) r).segment_subset (x := u₀) (y := 0) (by simpa using hu)
      (by simpa using hr) h
    simpa using this
  have h₁ {u : ℂ} (h : u ∈ segment ℝ u₀ 0) :
      ‖fderiv ℝ γ u - fderiv ℝ γ u₀‖ ≤ M * r := by
    refine ((convex_segment u₀ 0).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ hd x) (fun x hx ↦ hb x (hseg hx)) (left_mem_segment ℝ _ _) h).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    refine (norm_sub_le_of_mem_segment h).trans ?_
    simpa using hu
  refine ⟨h₁ (right_mem_segment ℝ _ _), ?_⟩
  have h₂ := (convex_segment u₀ 0).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun x _ ↦ (hγ.differentiable (by norm_num)) x) (fun x hx ↦ h₁ hx)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [zero_sub, norm_neg] at h₂
  refine h₂.trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

variable {n Ω : Type*} [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ}

/-- Entry derivatives in terms of the derivative along Hermitian matrix units. -/
@[blueprint "lem:entry-derivative-hermitian-single"
  (title := /-- Entry derivatives and Hermitian matrix units -/)
  (statement := /-- With $\Delta_{ab}$ of \cref{def:hermitian-single} and the entry derivatives of \cref{def:entry-derivative}, $\partial_{ab}f(A)=\frac12\big(Df(A)\Delta_{ab}(1)-\mathrm iDf(A)\Delta_{ab}(\mathrm i)\big)$ and $\partial_{ba}f(A)=\frac12\big(Df(A)\Delta_{ab}(1)+\mathrm iDf(A)\Delta_{ab}(\mathrm i)\big)$. -/)
  (proof := /-- The Hermitian parts of $E_{ab}$ are $\frac12\Delta_{ab}(1)$ and $-\frac12\Delta_{ab}(\mathrm i)$. -/)
  (latexEnv := "lemma")]
theorem _root_.Matrix.entryDeriv_eq_hermitianSingle (f : Matrix n n ℂ → ℂ) (A : Matrix n n ℂ)
    (a b : n) :
    entryDeriv f A a b = 2⁻¹ * (fderiv ℝ f A (hermitianSingle a b 1) -
        I * fderiv ℝ f A (hermitianSingle a b I)) ∧
      entryDeriv f A b a = 2⁻¹ * (fderiv ℝ f A (hermitianSingle a b 1) +
        I * fderiv ℝ f A (hermitianSingle a b I)) := by
  have h₁ : (2⁻¹ : ℂ) • (single a b (1 : ℂ) + single b a 1) =
      (2⁻¹ : ℝ) • hermitianSingle a b 1 := by
    simp only [hermitianSingle_apply, map_one]
    ext i j; simp [mul_add]
  have h₂ : (2⁻¹ : ℂ) • (single b a (1 : ℂ) + single a b 1) =
      (2⁻¹ : ℝ) • hermitianSingle a b 1 := by
    rw [add_comm, h₁]
  have e (i j : n) : I • single i j (1 : ℂ) = single i j I := by simp [smul_single]
  have h₃ : (-(I / 2)) • (single a b (1 : ℂ) - single b a 1) =
      (-(2⁻¹) : ℝ) • hermitianSingle a b I := by
    simp only [hermitianSingle_apply, conj_I]
    ext i j; simp [single_apply]; split_ifs <;> ring
  have h₄ : (-(I / 2)) • (single b a (1 : ℂ) - single a b 1) =
      (2⁻¹ : ℝ) • hermitianSingle a b I := by
    rw [← neg_sub, smul_neg, h₃, neg_smul, neg_neg]
  rw [entryDeriv, entryDeriv, h₁, h₂, h₃, h₄]
  simp only [map_smul, real_smul, smul_eq_mul]
  push_cast
  constructor <;> ring

variable [Fintype n]

/-- The expansion of a function in one entry of a Hermitian matrix, for one matrix. -/
@[blueprint "lem:entry-expansion"
  (title := /-- Expansion in one entry -/)
  (statement := /-- Let $g$ be twice continuously differentiable over $\mathbb R$, $A$ Hermitian, $\kappa\in[0,1]$, $x\in\mathbb C$ and $B=A-\Delta_{ab}(\kappa x)$, \cref{def:hermitian-single}. Suppose that the second derivative of $u\mapsto g(A+\Delta_{ab}(u))$ has norm at most $M$ for $|u|\le|x|$. Then $|g(A)-g(B)-\kappa(x\partial_{ab}g(B)+\bar x\partial_{ba}g(B))|\le M|x|^2$, and $\partial_{ab}g$, $\partial_{ba}g$ change by at most $M|x|$ between $A$ and $B$. -/)
  (proof := /-- \cref{lem:taylor-second-ball} with $u_0=-\kappa x$, and \cref{lem:entry-derivative-hermitian-single}. -/)
  (latexEnv := "lemma")]
private theorem expansion_apply {g : Matrix n n ℂ → ℂ} (hg : ContDiff ℝ 2 g) (A : Matrix n n ℂ)
    (a b : n) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (x : ℂ) {M : ℝ}
    (hM : ∀ u : ℂ, ‖u‖ ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ 2 (fun u ↦ g (A + hermitianSingle a b u)) u‖ ≤ M) :
    ‖g A - g (A - hermitianSingle a b (κ • x)) -
        κ * (x * entryDeriv g (A - hermitianSingle a b (κ • x)) a b +
          conj x * entryDeriv g (A - hermitianSingle a b (κ • x)) b a)‖ ≤ M * ‖x‖ ^ 2 ∧
      ‖entryDeriv g A a b - entryDeriv g (A - hermitianSingle a b (κ • x)) a b‖ ≤ M * ‖x‖ ∧
      ‖entryDeriv g A b a - entryDeriv g (A - hermitianSingle a b (κ • x)) b a‖ ≤ M * ‖x‖ := by
  set B := A - hermitianSingle a b (κ • x) with hB
  have hl (u : ℂ) : HasFDerivAt (fun u ↦ A + hermitianSingle a b u) (hermitianSingle a b) u :=
    (hermitianSingle a b).hasFDerivAt.const_add _
  have hγ : ContDiff ℝ 2 fun u ↦ g (A + hermitianSingle a b u) :=
    hg.comp (contDiff_const.add (hermitianSingle a b).contDiff)
  have hd (u v : ℂ) : fderiv ℝ (fun u ↦ g (A + hermitianSingle a b u)) u v =
      fderiv ℝ g (A + hermitianSingle a b u) (hermitianSingle a b v) :=
    congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v)
      (((hg.differentiable (by norm_num)) _).hasFDerivAt.comp u (hl u)).fderiv
  have hu : ‖-(κ • x)‖ ≤ ‖x‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  obtain ⟨t₁, t₂⟩ := taylor_ball hγ hM hu
  have e₀ : A + hermitianSingle a b (-(κ • x)) = B := by rw [hB, map_neg, sub_eq_add_neg]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have t₃ (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ g A (hermitianSingle a b v) -
      fderiv ℝ g B (hermitianSingle a b v)‖ ≤ M * ‖x‖ := by
    have := (ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [hv, mul_one]) |>.trans t₁
    rwa [_root_.sub_apply, hd, hd, e₀, map_zero, add_zero] at this
  have hI : ‖I‖ = 1 := norm_I
  have t₄ (p q p' q' : ℂ) (hp : ‖p - p'‖ ≤ M * ‖x‖) (hq : ‖q - q'‖ ≤ M * ‖x‖) (c : ℂ)
      (hc : ‖c‖ = 1) : ‖2⁻¹ * (p + c * q) - 2⁻¹ * (p' + c * q')‖ ≤ M * ‖x‖ := by
    rw [show 2⁻¹ * (p + c * q) - 2⁻¹ * (p' + c * q') = 2⁻¹ * ((p - p') + c * (q - q')) by ring,
      norm_mul]
    have := norm_add_le (p - p') (c * (q - q'))
    rw [norm_mul c, hc, one_mul] at this
    rw [norm_inv, RCLike.norm_ofNat]
    linarith
  obtain ⟨dA, dA'⟩ := entryDeriv_eq_hermitianSingle g A a b
  obtain ⟨dB, dB'⟩ := entryDeriv_eq_hermitianSingle g B a b
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, e₀, map_zero, add_zero, neg_neg] at t₂
    convert t₂ using 2
    rw [dB, dB']
    have hx : hermitianSingle a b (κ • x) =
        (κ * x.re) • hermitianSingle a b 1 + (κ * x.im) • hermitianSingle a b I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [hx, map_add, map_smul, map_smul]
    simp only [real_smul]
    have h₁ : conj x = x.re - x.im * I := by apply Complex.ext <;> simp
    have h₂ : x = x.re + x.im * I := (re_add_im x).symm
    rw [h₁]
    generalize fderiv ℝ g B (hermitianSingle a b 1) = p
    generalize fderiv ℝ g B (hermitianSingle a b I) = q
    push_cast
    linear_combination (-(κ : ℂ) * (2⁻¹ * (p - I * q))) * h₂ + (κ * x.im * q) * I_sq
  · rw [dA, dB, sub_eq_add_neg _ (I * _), sub_eq_add_neg _ (I * _), ← neg_mul, ← neg_mul]
    exact t₄ _ _ _ _ (t₃ 1 norm_one) (t₃ I hI) _ (by rw [norm_neg, hI])
  · rw [dA', dB']
    exact t₄ _ _ _ _ (t₃ 1 norm_one) (t₃ I hI) _ hI

/-- The matrix without the entry `(a, b)` and its transpose is independent of this entry. -/
@[blueprint "lem:wigner-entry-removed"
  (title := /-- Removing one entry -/)
  (statement := /-- Let $X$ be of Wigner type, \cref{def:wigner-type}, and let $\kappa=\frac12$ if $a=b$ and $\kappa=1$ otherwise. Then $B=X-\Delta_{ab}(\kappa X_{ab})$, \cref{def:hermitian-single}, is $X$ with the entries $(a,b)$ and $(b,a)$ replaced by $0$. It is Hermitian, measurable, independent of $X_{ab}$, and its entrywise supremum norm is at most that of $X$. -/)
  (proof := /-- $X_{aa}$ is real. Use \cref{prop:wigner-disjoint-entries} for the independence. -/)
  (latexEnv := "lemma")]
private theorem removeEntry (h : IsWignerType X P) (a b : n) {κ : ℝ}
    (hκ : κ = if a = b then 2⁻¹ else 1) :
    (∀ ω, (X ω - hermitianSingle a b (κ • X ω a b)).IsHermitian) ∧
      Measurable (fun ω ↦ X ω - hermitianSingle a b (κ • X ω a b)) ∧
      IndepFun (fun ω ↦ X ω a b) (fun ω ↦ X ω - hermitianSingle a b (κ • X ω a b)) P ∧
      ∀ ω, ‖X ω - hermitianSingle a b (κ • X ω a b)‖ ≤ ‖X ω‖ := by
  have he (ω : Ω) (i j : n) : (X ω - hermitianSingle a b (κ • X ω a b)) i j =
      if s(i, j) = s(a, b) then 0 else X ω i j := by
    have hX (i j : n) : conj (X ω i j) = X ω j i := (h.isHermitian ω).apply j i
    rw [Matrix.sub_apply, hermitianSingle_apply, Matrix.add_apply, single_apply, single_apply, hκ]
    simp only [Sym2.eq_iff, @eq_comm _ a i, @eq_comm _ b j, @eq_comm _ b i, @eq_comm _ a j]
    by_cases hab : a = b
    · subst hab
      by_cases h₁ : i = a ∧ j = a
      · simp only [h₁, and_self, or_self, ite_true, real_smul, map_mul, conj_ofReal, hX]
        push_cast
        ring
      · simp [h₁]
    · by_cases h₁ : i = a ∧ j = b
      · simp [h₁, hab]
      · by_cases h₂ : i = b ∧ j = a
        · simp [h₂, hab, Ne.symm hab, hX]
        · simp [h₁, h₂]
  let ψ : ({p : n × n // s(p.1, p.2) ≠ s(a, b)} → ℂ) → Matrix n n ℂ := fun x ↦ Matrix.of fun i j ↦
    if hij : s(i, j) = s(a, b) then 0 else x ⟨(i, j), hij⟩
  have hψ : Measurable ψ := .of_eval_matrix _ fun i j ↦ by
    by_cases hij : s(i, j) = s(a, b)
    · simp only [ψ, of_apply, hij, dite_true]; exact measurable_const
    · simp only [ψ, of_apply, hij, dite_false]; exact measurable_pi_apply _
  have hB : (fun ω ↦ X ω - hermitianSingle a b (κ • X ω a b)) =
      ψ ∘ fun ω p ↦ X ω p.val.1 p.val.2 := by
    funext ω
    ext i j
    rw [he]
    by_cases hij : s(i, j) = s(a, b)
    · simp only [Function.comp_apply, ψ, of_apply, hij, ite_true, dite_true]
    · simp only [Function.comp_apply, ψ, of_apply, hij, ite_false, dite_false]
  refine ⟨fun ω ↦ (h.isHermitian ω).sub (isHermitian_hermitianSingle a b _), ?_, ?_, fun ω ↦ ?_⟩
  · rw [hB]
    exact hψ.comp (Measurable.of_eval fun p ↦ h.measurable p.val.1 p.val.2)
  · rw [hB]
    exact (h.indepFun_entries (fun _ : Unit ↦ (a, b))
      (fun p : {p : n × n // s(p.1, p.2) ≠ s(a, b)} ↦ p.val) fun _ p ↦ p.property.symm).comp
      (measurable_pi_apply ()) hψ
  · refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j ↦ ?_
    rw [he]
    split_ifs
    · simp
    · exact Matrix.norm_apply_le_norm _

/-- A centred factor that depends only on the removed entry. -/
@[blueprint "lem:independent-centred-factor"
  (title := /-- Independent factors -/)
  (statement := /-- Let $p$ and $q$ be independent and integrable. Then $pq$ is integrable and $\mathbb E(p-\mathbb Ep)q=0$. -/)
  (proof := /-- The expectation of the product is the product of the expectations. -/)
  (latexEnv := "lemma")]
private theorem integral_sub_mul_eq_zero [IsProbabilityMeasure P] {p q : Ω → ℂ}
    (hpq : IndepFun p q P) (hp : Integrable p P) (hq : Integrable q P) {c : ℂ}
    (hc : ∫ ω, p ω ∂P = c) :
    Integrable (fun ω ↦ (p ω - c) * q ω) P ∧ ∫ ω, (p ω - c) * q ω ∂P = 0 := by
  have h : IndepFun (fun ω ↦ p ω - c) q P := hpq.comp (measurable_id.sub_const c) measurable_id
  have hi : Integrable (fun ω ↦ p ω - c) P := hp.sub (integrable_const c)
  refine ⟨h.integrable_mul hi hq, ?_⟩
  rw [h.integral_fun_mul_eq_mul_integral hi.1 hq.1, integral_sub hp (integrable_const c), hc]
  simp

/-- The terms of first and second order have expectation zero. The two cases are an off-diagonal and a
diagonal entry. -/
@[blueprint "lem:cumulant-expansion-cancel"
  (title := /-- Cancellation of the first two orders -/)
  (statement := /-- Let $x$ be centred with $\mathbb E|x|^2=v$, and independent of $p$ and of $q$, which are integrable. Suppose that $\kappa=1$, $\sigma=v$, $\tau=\mathbb Ex^2$, or that $\kappa=\frac12$, $\sigma+\tau=v$, $x$ is real and $p=q$. Then $Q=\kappa x(xp+\bar xq)-\sigma q-\tau p$ is integrable and $\mathbb EQ=0$. -/)
  (proof := /-- Apply \cref{lem:independent-centred-factor} to $(|x|^2-v)q$ and $(x^2-\tau)p$, or to $(|x|^2-v)p$. -/)
  (latexEnv := "lemma")]
private theorem second_order_eq_zero [IsProbabilityMeasure P] {x p q : Ω → ℂ} {κ σ v : ℝ} {τ : ℂ}
    (hx : MemLp x 2 P) (hv : ∫ ω, ‖x ω‖ ^ 2 ∂P = v)
    (hpar : κ = 1 ∧ σ = v ∧ τ = ∫ ω, x ω * x ω ∂P ∨
      κ = 2⁻¹ ∧ (σ : ℂ) + τ = v ∧ (∀ ω, conj (x ω) = x ω) ∧ p = q)
    (hxp : IndepFun x p P) (hxq : IndepFun x q P) (hp : Integrable p P) (hq : Integrable q P) :
    Integrable (fun ω ↦ κ * (x ω * (x ω * p ω + conj (x ω) * q ω)) - σ * q ω - τ * p ω) P ∧
      ∫ ω, (κ * (x ω * (x ω * p ω + conj (x ω) * q ω)) - σ * q ω - τ * p ω) ∂P = 0 := by
  have hconj (ω : Ω) : x ω * conj (x ω) = ((‖x ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have m₂ : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P := hx.integrable_norm_pow two_ne_zero
  have ev : ∫ ω, ((‖x ω‖ ^ 2 : ℝ) : ℂ) ∂P = v := by rw [integral_complex_ofReal, hv]
  have hφ : Measurable fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  rcases hpar with ⟨rfl, rfl, hτ⟩ | ⟨rfl, hστ, hr, rfl⟩
  · have mm : Integrable (fun ω ↦ x ω * x ω) P :=
      m₂.mono' (hx.aestronglyMeasurable.mul hx.aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [norm_mul, pow_two])
    obtain ⟨z₂, z₂'⟩ := integral_sub_mul_eq_zero (hxq.comp hφ measurable_id) m₂.ofReal hq ev
    obtain ⟨z₃, z₃'⟩ := integral_sub_mul_eq_zero
      (hxp.comp (φ := fun x ↦ x * x) (by fun_prop) measurable_id) mm hp hτ.symm
    have e : (fun ω ↦ ((1 : ℝ) : ℂ) * (x ω * (x ω * p ω + conj (x ω) * q ω)) - σ * q ω - τ * p ω) =
        fun ω ↦ (((‖x ω‖ ^ 2 : ℝ) : ℂ) - σ) * q ω + (x ω * x ω - τ) * p ω := by
      funext ω
      rw [← hconj ω]
      push_cast
      ring
    rw [e]
    exact ⟨z₂.add z₃, (integral_add z₂ z₃).trans (by rw [z₂', z₃', add_zero])⟩
  · obtain ⟨z₂, z₂'⟩ := integral_sub_mul_eq_zero (hxp.comp hφ measurable_id) m₂.ofReal hp ev
    have e : (fun ω ↦ ((2⁻¹ : ℝ) : ℂ) * (x ω * (x ω * p ω + conj (x ω) * p ω)) - σ * p ω -
        τ * p ω) = fun ω ↦ (((‖x ω‖ ^ 2 : ℝ) : ℂ) - v) * p ω := by
      funext ω
      rw [← hconj ω, ← hστ, hr]
      push_cast
      ring
    rw [e]
    exact ⟨z₂, z₂'⟩

/-- The expansion in terms of abstract random variables: `γ`, `p`, `q` stand for `g(X)`, `∂_ab g(X)`,
`∂_ba g(X)`, and `γ₀`, `p₀`, `q₀` for the values at the matrix without the entry. -/
@[blueprint "lem:cumulant-expansion-abstract"
  (title := /-- The expansion for random variables -/)
  (statement := /-- In the situation of \cref{lem:cumulant-expansion-cancel} with $p_0,q_0$ in place of $p,q$, let $x$ also be independent of the integrable variable $\gamma_0$, and let $x\gamma,p,q$ be integrable, with $p=q$ in the second case. Suppose that $|\gamma-\gamma_0-\kappa(xp_0+\bar xq_0)|\le M|x|^2$, $|p-p_0|\le M|x|$, $|q-q_0|\le M|x|$ and $M\ge0$ almost surely. Then $|\mathbb Ex\gamma-\sigma\mathbb Eq-\tau\mathbb Ep|\le\mathbb E(|x|^3+2v|x|)M$. -/)
  (proof := /-- By \cref{lem:cumulant-expansion-cancel,lem:independent-centred-factor} one may subtract $x\gamma_0$ and $\kappa x(xp_0+\bar xq_0)-\sigma q_0-\tau p_0$ inside the expectation. The rest is at most $|x|\cdot M|x|^2+2vM|x|$, since $|\tau|\le v$ in the first case and $\sigma+\tau=v$ in the second. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_of_expansion [IsProbabilityMeasure P] {x γ γ₀ p p₀ q q₀ : Ω → ℂ}
    {κ σ v : ℝ} {τ : ℂ} {M : Ω → ℝ} (hx : MemLp x 2 P) (hx0 : ∫ ω, x ω ∂P = 0)
    (hv : ∫ ω, ‖x ω‖ ^ 2 ∂P = v)
    (hpar : κ = 1 ∧ σ = v ∧ τ = ∫ ω, x ω * x ω ∂P ∨
      κ = 2⁻¹ ∧ (σ : ℂ) + τ = v ∧ (∀ ω, conj (x ω) = x ω) ∧ p₀ = q₀ ∧ p = q)
    (hxγ : IndepFun x γ₀ P) (hxp : IndepFun x p₀ P) (hxq : IndepFun x q₀ P)
    (iγ : Integrable (fun ω ↦ x ω * γ ω) P) (iγ₀ : Integrable γ₀ P) (ip : Integrable p P)
    (ip₀ : Integrable p₀ P) (iq : Integrable q P) (iq₀ : Integrable q₀ P)
    (hb : ∀ᵐ ω ∂P, ‖γ ω - γ₀ ω - κ * (x ω * p₀ ω + conj (x ω) * q₀ ω)‖ ≤ M ω * ‖x ω‖ ^ 2 ∧
      ‖p ω - p₀ ω‖ ≤ M ω * ‖x ω‖ ∧ ‖q ω - q₀ ω‖ ≤ M ω * ‖x ω‖)
    (hMi : Integrable (fun ω ↦ (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) * M ω) P) :
    ‖∫ ω, x ω * γ ω ∂P - σ * ∫ ω, q ω ∂P - τ * ∫ ω, p ω ∂P‖ ≤
      ∫ ω, (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) * M ω ∂P := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun ω ↦ by positivity
  obtain ⟨z₁, z₁'⟩ := integral_sub_mul_eq_zero hxγ (hx.integrable one_le_two) iγ₀ hx0
  obtain ⟨z₂, z₂'⟩ := second_order_eq_zero hx hv
    (hpar.imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hxp hxq ip₀ iq₀
  have hL : Integrable (fun ω ↦ x ω * γ ω - σ * q ω) P := iγ.sub (iq.const_mul _)
  have key : ∫ ω, x ω * γ ω ∂P - σ * ∫ ω, q ω ∂P - τ * ∫ ω, p ω ∂P =
      ∫ ω, (x ω * γ ω - σ * q ω - τ * p ω - ((x ω - 0) * γ₀ ω +
        (κ * (x ω * (x ω * p₀ ω + conj (x ω) * q₀ ω)) - σ * q₀ ω - τ * p₀ ω))) ∂P := by
    refine Eq.symm ((integral_sub (hL.sub (ip.const_mul τ)) (z₁.add z₂)).trans ?_)
    have e₁ := integral_add z₁ z₂
    rw [z₁', z₂', add_zero] at e₁
    refine (congrArg₂ _ (integral_sub hL (ip.const_mul τ)) e₁).trans ?_
    rw [integral_sub iγ (iq.const_mul _), integral_const_mul, integral_const_mul, sub_zero]
  rw [key]
  refine norm_integral_le_of_norm_le hMi ?_
  filter_upwards [hb] with ω ⟨e₁, e₂, e₃⟩
  have e₄ : ‖σ * (q ω - q₀ ω) + τ * (p ω - p₀ ω)‖ ≤ 2 * (v * (M ω * ‖x ω‖)) := by
    rcases hpar with ⟨-, h₃, h₄⟩ | ⟨-, h₃, -, h₄, h₅⟩
    · have hτ : ‖τ‖ ≤ v := by
        rw [h₄, ← hv]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul, pow_two]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, h₃, Real.norm_of_nonneg hv0, two_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left e₃ hv0) (mul_le_mul hτ e₂ (norm_nonneg _) hv0)
    · rw [h₄, h₅, ← add_mul, h₃, norm_mul, norm_real, Real.norm_of_nonneg hv0]
      have := mul_le_mul_of_nonneg_left e₃ hv0
      have h0 : 0 ≤ v * (M ω * ‖x ω‖) := mul_nonneg hv0 ((norm_nonneg _).trans e₃)
      linarith
  have e₅ := mul_le_mul_of_nonneg_left e₁ (norm_nonneg (x ω))
  rw [← norm_mul] at e₅
  calc _ = ‖x ω * (γ ω - γ₀ ω - κ * (x ω * p₀ ω + conj (x ω) * q₀ ω)) -
        (σ * (q ω - q₀ ω) + τ * (p ω - p₀ ω))‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add e₅ e₄)
    _ = _ := by ring

/-- The expansion for a function that is smooth on the space of all matrices. -/
@[blueprint "lem:cumulant-expansion-global"
  (title := /-- Integration by parts for globally smooth functions -/)
  (statement := /-- Let $X$ be of Wigner type, \cref{def:wigner-type}, $\mathbb E\|X\|^{k+1}<\infty$, $x=X_{ab}$ and $v=\mathbb E|x|^2$. Let $\sigma=v$, $\tau=\mathbb Ex^2$ if $a\ne b$, and $\sigma+\tau=v$ if $a=b$. Let $g$ be twice continuously differentiable over $\mathbb R$ on the space of all matrices, and let $g$ and its entry derivatives, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ at Hermitian matrices $A$. Let $M$ be a function on the probability space such that almost surely the second derivative of $u\mapsto g(X+\Delta_{ab}(u))$, \cref{def:hermitian-single}, has norm at most $M$ for all $|u|\le|x|$. Then $\big|\mathbb Exg(X)-\sigma\mathbb E\partial_{ba}g(X)-\tau\mathbb E\partial_{ab}g(X)\big|\le\mathbb E\big[(|x|^3+2v|x|)M\big]$, if the right-hand side is integrable. -/)
  (proof := /-- Let $B$ be the matrix of \cref{lem:wigner-entry-removed}. Apply \cref{lem:cumulant-expansion-abstract} to $x=X_{ab}$ and the values of $g$, $\partial_{ab}g$, $\partial_{ba}g$ at $X$ and at $B$. The bounds are those of \cref{lem:entry-expansion}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_apply_mul_sub_le_of_contDiff (h : IsWignerType X P) {a b : n} {σ : ℝ}
    {τ : ℂ} (hoff : a ≠ b → σ = varianceMatrix X P a b ∧ τ = ∫ ω, X ω a b * X ω a b ∂P)
    (hdiag : a = b → (σ : ℂ) + τ = varianceMatrix X P a b) {g : Matrix n n ℂ → ℂ}
    (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖g A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ i j, ‖entryDeriv g A i j‖ ≤ K * (1 + ‖A‖) ^ k)
    (hX : MemLp X (k + 1 : ℕ) P) {M : Ω → ℝ}
    (hM : ∀ᵐ ω ∂P, ∀ u : ℂ, ‖u‖ ≤ ‖X ω a b‖ →
      ‖iteratedFDeriv ℝ 2 (fun u ↦ g (X ω + hermitianSingle a b u)) u‖ ≤ M ω)
    (hMi : Integrable (fun ω ↦
      (‖X ω a b‖ ^ 3 + 2 * varianceMatrix X P a b * ‖X ω a b‖) * M ω) P) :
    ‖∫ ω, X ω a b * g (X ω) ∂P - σ * ∫ ω, entryDeriv g (X ω) b a ∂P -
        τ * ∫ ω, entryDeriv g (X ω) a b ∂P‖ ≤
      ∫ ω, (‖X ω a b‖ ^ 3 + 2 * varianceMatrix X P a b * ‖X ω a b‖) * M ω ∂P := by
  have := h.isProbabilityMeasure
  set v := varianceMatrix X P a b with hv
  have hv0 : 0 ≤ v := varianceMatrix_nonneg X P a b
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = if a = b then 2⁻¹ else 1 := ⟨_, rfl⟩
  have hκ01 : 0 ≤ κ ∧ κ ≤ 1 := by rw [hκ]; split_ifs <;> norm_num
  obtain ⟨hBh, hBm, hind, hBX⟩ := removeEntry h a b hκ
  set B : Ω → Matrix n n ℂ := fun ω ↦ X ω - hermitianSingle a b (κ • X ω a b) with hBdef
  have hXm : Measurable X := .of_eval_matrix _ h.measurable
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h₀ 0 isHermitian_zero)
  have hdm (i j : n) : Measurable fun A ↦ entryDeriv g A i j := by
    have := (hg.continuous_fderiv (by norm_num))
    simp only [entryDeriv]
    exact ((this.clm_apply continuous_const).add
      ((this.clm_apply continuous_const).const_smul I)).measurable
  -- integrability
  have hpow : Integrable (fun ω ↦ (1 + ‖X ω‖) ^ (k + 1)) P := by
    have := ((memLp_const (1 : ℝ)).add hX.norm).integrable_norm_pow k.succ_ne_zero
    refine this.congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
  have hgrow {φ : Matrix n n ℂ → ℂ} (hφ : Measurable φ)
      (hb : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖φ A‖ ≤ K * (1 + ‖A‖) ^ k) :
      Integrable (fun ω ↦ φ (X ω)) P ∧ Integrable (fun ω ↦ φ (B ω)) P ∧
        Integrable (fun ω ↦ X ω a b * φ (X ω)) P := by
    have e (ω : Ω) : (1 + ‖X ω‖) ^ k ≤ (1 + ‖X ω‖) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (X ω)]) k.le_succ
    refine ⟨(hpow.const_mul K).mono' (hφ.comp hXm).aestronglyMeasurable (.of_forall fun ω ↦ ?_),
      (hpow.const_mul K).mono' (hφ.comp hBm).aestronglyMeasurable (.of_forall fun ω ↦ ?_),
      (hpow.const_mul K).mono' ((h.measurable a b).mul (hφ.comp hXm)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)⟩
    · exact (hb _ (h.isHermitian ω)).trans (mul_le_mul_of_nonneg_left (e ω) hK)
    · refine (hb _ (hBh ω)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (e ω)) hK)
      exact pow_le_pow_left₀ (by positivity) (by linarith [hBX ω]) k
    · rw [norm_mul]
      calc _ ≤ (1 + ‖X ω‖) * (K * (1 + ‖X ω‖) ^ k) :=
            mul_le_mul ((Matrix.norm_apply_le_norm (X ω)).trans (by linarith))
              (hb _ (h.isHermitian ω)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  obtain ⟨-, iB, iX⟩ := hgrow hg.continuous.measurable h₀
  obtain ⟨jX, jB, -⟩ := hgrow (hdm a b) fun A hA ↦ h₁ A hA a b
  obtain ⟨jX', jB', -⟩ := hgrow (hdm b a) fun A hA ↦ h₁ A hA b a
  have ind {ψ : Matrix n n ℂ → ℂ} (hψ : Measurable ψ) :
      IndepFun (fun ω ↦ X ω a b) (fun ω ↦ ψ (B ω)) P := hind.comp measurable_id hψ
  refine norm_sub_le_of_expansion (κ := κ) (h.memLp_two a b) (h.integral_eq_zero a b) rfl ?_
    (ind hg.continuous.measurable) (ind (hdm a b)) (ind (hdm b a)) iX iB jX jB jX' jB' ?_ hMi
  · by_cases hab : a = b
    · subst hab
      exact .inr ⟨by simp [hκ], hdiag rfl, fun ω ↦ (h.isHermitian ω).apply a a, rfl, rfl⟩
    · exact .inl ⟨by simp [hκ, hab], hoff hab⟩
  · filter_upwards [hM] with ω hω
    exact expansion_apply hg (X ω) a b hκ01.1 hκ01.2 (X ω a b) hω

/-- **Integration by parts for matrices of Wigner type.** Let `v = 𝔼 |X a b| ^ 2`, and let `σ`, `τ` be the
covariance parameters of the entry `(a, b)`: for `a ≠ b` they are `v` and `𝔼 (X a b) ^ 2`, and for
`a = b` only `σ + τ = v` is required. Let `g` be twice continuously differentiable at Hermitian
matrices, where `g` and its entry derivatives grow at most like the `k`-th power of the norm.
If `M` bounds the second derivative of `g` when the entry `(a, b)` is changed by at most `|X a b|`,
then `𝔼 X_ab g(X)` differs from `σ 𝔼 ∂_ba g(X) + τ 𝔼 ∂_ab g(X)` by at most
`𝔼 (|X a b| ^ 3 + 2 v |X a b|) M`. -/
@[blueprint "thm:cumulant-expansion"
  (title := /-- Integration by parts for matrices of Wigner type -/)
  (statement := /-- Let $X$ be of Wigner type, \cref{def:wigner-type}, $\mathbb E\|X\|^{k+1}<\infty$, $x=X_{ab}$ and $v=\mathbb E|x|^2$. Let $\sigma=v$, $\tau=\mathbb Ex^2$ if $a\ne b$, and $\sigma+\tau=v$ if $a=b$. Let $g$ be twice continuously differentiable over $\mathbb R$ at all Hermitian matrices, and let $g$ and its entry derivatives, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ there. Let $M$ be a function on the probability space such that almost surely the second derivative of $u\mapsto g(X+\Delta_{ab}(u))$, \cref{def:hermitian-single}, has norm at most $M$ for all $|u|\le|x|$. Then $\big|\mathbb Exg(X)-\sigma\mathbb E\partial_{ba}g(X)-\tau\mathbb E\partial_{ab}g(X)\big|\le\mathbb E\big[(|x|^3+2v|x|)M\big]$, if the right-hand side is integrable. -/)
  (proof := /-- Let $L$ be the projection onto the Hermitian matrices of \cref{lem:hermitian-part-map}. The function $g\circ L$ is smooth everywhere and has the same values and entry derivatives as $g$ at Hermitian matrices. Apply \cref{lem:cumulant-expansion-global}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.norm_integral_apply_mul_sub_le (h : IsWignerType X P) {a b : n} {σ : ℝ}
    {τ : ℂ} (hoff : a ≠ b → σ = varianceMatrix X P a b ∧ τ = ∫ ω, X ω a b * X ω a b ∂P)
    (hdiag : a = b → (σ : ℂ) + τ = varianceMatrix X P a b) {g : Matrix n n ℂ → ℂ}
    (hg : ∀ A : Matrix n n ℂ, A.IsHermitian → ContDiffAt ℝ 2 g A) {K : ℝ} {k : ℕ}
    (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖g A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ i j, ‖entryDeriv g A i j‖ ≤ K * (1 + ‖A‖) ^ k)
    (hX : MemLp X (k + 1 : ℕ) P) {M : Ω → ℝ}
    (hM : ∀ᵐ ω ∂P, ∀ u : ℂ, ‖u‖ ≤ ‖X ω a b‖ →
      ‖iteratedFDeriv ℝ 2 (fun u ↦ g (X ω + hermitianSingle a b u)) u‖ ≤ M ω)
    (hMi : Integrable (fun ω ↦
      (‖X ω a b‖ ^ 3 + 2 * varianceMatrix X P a b * ‖X ω a b‖) * M ω) P) :
    ‖∫ ω, X ω a b * g (X ω) ∂P - σ * ∫ ω, entryDeriv g (X ω) b a ∂P -
        τ * ∫ ω, entryDeriv g (X ω) a b ∂P‖ ≤
      ∫ ω, (‖X ω a b‖ ^ 3 + 2 * varianceMatrix X P a b * ‖X ω a b‖) * M ω ∂P := by
  obtain ⟨L, hL, hL', -⟩ := exists_continuousLinearMap_hermitianPart (n := n)
  have hgL : ContDiff ℝ 2 fun A ↦ g (L A) := contDiff_iff_contDiffAt.2 fun A ↦
    (hg _ (hL A)).comp A L.contDiff.contDiffAt
  have e (A : Matrix n n ℂ) (hA : A.IsHermitian) (i j : n) :
      entryDeriv (fun A ↦ g (L A)) A i j = entryDeriv g A i j := by
    have hd : fderiv ℝ (fun A ↦ g (L A)) A = (fderiv ℝ g A).comp L := by
      have := ((hg _ (hL A)).differentiableAt (by norm_num)).hasFDerivAt.comp A L.hasFDerivAt
      rw [hL' A hA] at this
      exact this.fderiv
    rw [(entryDeriv_eq_hermitianSingle _ A i j).1, (entryDeriv_eq_hermitianSingle _ A i j).1, hd]
    simp only [ContinuousLinearMap.comp_apply, hL' _ (isHermitian_hermitianSingle i j _)]
  have hX' (ω : Ω) := h.isHermitian ω
  have := norm_integral_apply_mul_sub_le_of_contDiff h hoff hdiag hgL (K := K) (k := k)
    (fun A hA ↦ by rw [hL' A hA]; exact h₀ A hA)
    (fun A hA i j ↦ by rw [e A hA]; exact h₁ A hA i j) hX (M := M) (by
      filter_upwards [hM] with ω hω u hu
      simpa only [hL' _ ((hX' ω).add (isHermitian_hermitianSingle a b _))] using hω u hu) hMi
  simpa only [hL' _ (hX' _), e _ (hX' _)] using this

end RandomMatrix

end
