/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Architect
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth steps and their derivatives

Mathlib's `Real.smoothTransition` is a smooth function that is `0` on `(-∞, 0]` and `1` on `[1, ∞)`.
Its derivatives vanish outside `[0, 1]`, so they are bounded.

## Main statements

* `exists_isSmoothStep` gives steps of any positive width, with bounds on two derivatives.
* `IsSmoothStep.sub` constructs an interval cutoff from two steps.
* `Real.smoothTransition.iteratedDeriv_eq_zero`: the derivatives vanish outside `[0, 1]`.
* `Real.smoothTransition.exists_forall_abs_iteratedDeriv_le`: the derivatives are bounded.

## Tags

smooth step, cutoff function
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real.smoothTransition

/-- The derivatives of the smooth step vanish outside `[0, 1]`. -/
@[blueprint "lem:smooth-transition-derivative-zero"
  (title := /-- Derivatives of the smooth step outside the unit interval -/)
  (statement := /-- Let $\theta\colon\mathbb R\to[0,1]$ be the smooth step with $\theta=0$ on $(-\infty,0]$ and $\theta=1$ on $[1,\infty)$. Then $\theta^{(i)}(t)=0$ for $i\ge1$ and $t\notin[0,1]$. -/)
  (proof := /-- $\theta$ is constant near $t$. -/)
  (latexEnv := "lemma")]
theorem iteratedDeriv_eq_zero {i : ℕ} (hi : i ≠ 0) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    iteratedDeriv i Real.smoothTransition t = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ c := by
    rcases lt_or_ge t 0 with h | h
    · exact ⟨0, by filter_upwards [gt_mem_nhds h] with u hu using zero_of_nonpos hu.le⟩
    · have h1 : 1 < t := not_le.1 fun h' ↦ ht ⟨h, h'⟩
      exact ⟨1, by filter_upwards [lt_mem_nhds h1] with u hu using one_of_one_le hu.le⟩
  rw [hc.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hi]

/-- The derivatives of the smooth step up to a given order are bounded. -/
@[blueprint "lem:smooth-transition-derivative-bound"
  (title := /-- Bounded derivatives of the smooth step -/)
  (statement := /-- Let $\theta$ be the smooth step of \cref{lem:smooth-transition-derivative-zero}. For every $m$ there is $C\ge1$ with $\|\theta^{(i)}\|_\infty\le C$ for all $i\le m$. -/)
  (proof := /-- $0\le\theta\le1$. For $i\ge1$ the function $\theta^{(i)}$ is continuous and vanishes outside $[0,1]$ by \cref{lem:smooth-transition-derivative-zero}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_abs_iteratedDeriv_le (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ t, |iteratedDeriv i Real.smoothTransition t| ≤ C := by
  have hb (i : ℕ) : ∃ C : ℝ, ∀ t, |iteratedDeriv i Real.smoothTransition t| ≤ C := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine ⟨1, fun t ↦ ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (nonneg t)]
      exact le_one t
    · exact ((Real.smoothTransition.contDiff (n := i)).continuous_iteratedDeriv i
        (by simp)).bounded_above_of_compact_support
          (.intro isCompact_Icc fun _ ↦ iteratedDeriv_eq_zero hi)
  choose C hC using hb
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |C i|, ?_, fun i hi t ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m + 1)) ↦ abs_nonneg (C i)]
  · have := Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
    linarith [hC i t, le_abs_self (C i)]

end Real.smoothTransition

/-! ## Steps of arbitrary width -/

/-- `p` is a step of width `η` at `c`: it is zero to the left of `c`, one to the right of `c + η`,
and has derivatives `q` and `q'` bounded by `K / η` and `K / η ^ 2`. For `η ≤ 0` the two
endpoint requirements are incompatible. -/
@[blueprint "def:smooth-step"
  (title := /-- Smooth steps -/)
  (statement := /-- Let $K,c\in\mathbb R$ and $\eta>0$. A step of width $\eta$ at $c$ is a twice continuously differentiable $p\colon\mathbb R\to[0,1]$ with $p=0$ on $(-\infty,c]$, $p=1$ on $[c+\eta,\infty)$, $|p'|\le K/\eta$ and $|p''|\le K/\eta^2$. In particular $p'=p''=0$ outside $[c,c+\eta]$. -/)]
structure IsSmoothStep (K c η : ℝ) (p q q' : ℝ → ℝ) : Prop where
  hasDerivAt (x : ℝ) : HasDerivAt p (q x) x
  hasDerivAt_deriv (x : ℝ) : HasDerivAt q (q' x) x
  continuous_deriv2 : Continuous q'
  deriv_eq_zero : ∀ x ∉ Icc c (c + η), q x = 0
  deriv2_eq_zero : ∀ x ∉ Icc c (c + η), q' x = 0
  abs_deriv_le (x : ℝ) : |q x| ≤ K / η
  abs_deriv2_le (x : ℝ) : |q' x| ≤ K / η ^ 2
  mem_Icc (x : ℝ) : p x ∈ Icc 0 1
  eq_zero : ∀ x ≤ c, p x = 0
  eq_one : ∀ x, c + η ≤ x → p x = 1

/-- The derivative of a step is continuous. -/
@[blueprint "lem:smooth-step-continuous"
  (title := /-- Continuity of the derivative of a step -/)
  (statement := /-- The derivative of a step as in \cref{def:smooth-step} is continuous. -/)
  (proof := /-- It is differentiable. -/)
  (latexEnv := "lemma")]
theorem IsSmoothStep.continuous_deriv {K c η : ℝ} {p q q' : ℝ → ℝ}
    (h : IsSmoothStep K c η p q q') : Continuous q :=
  continuous_iff_continuousAt.2 fun x ↦ (h.hasDerivAt_deriv x).continuousAt

/-- The difference of two steps is a cutoff. -/
@[blueprint "lem:step-difference"
  (title := /-- Difference of two steps -/)
  (statement := /-- Let $p_1,p_2$ be steps of widths $\eta_1,\eta_2>0$ at $c_1,c_2$ as in \cref{def:smooth-step}, with $c_1+\eta_1\le c_2$. Then $f=p_1-p_2$ is continuous with values in $[0,1]$, $f=1$ on $[c_1+\eta_1,c_2]$ and $f=0$ outside $[c_1,c_2+\eta_2]$. -/)
  (proof := /-- To the left of $c_2$ we have $p_2=0$, and to the right of $c_1+\eta_1$ we have $p_1=1$. -/)
  (latexEnv := "lemma")]
theorem IsSmoothStep.sub {K c₁ c₂ η₁ η₂ : ℝ} {p₁ q₁ q₁' p₂ q₂ q₂' : ℝ → ℝ}
    (h₁ : IsSmoothStep K c₁ η₁ p₁ q₁ q₁') (h₂ : IsSmoothStep K c₂ η₂ p₂ q₂ q₂')
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hc : c₁ + η₁ ≤ c₂) :
    (Continuous fun x ↦ p₁ x - p₂ x) ∧ (∀ x, p₁ x - p₂ x ∈ Icc 0 1) ∧
      (∀ x ∈ Icc (c₁ + η₁) c₂, p₁ x - p₂ x = 1) ∧ ∀ x ∉ Icc c₁ (c₂ + η₂), p₁ x - p₂ x = 0 := by
  refine ⟨continuous_iff_continuousAt.2 fun x ↦
    ((h₁.hasDerivAt x).sub (h₂.hasDerivAt x)).continuousAt, fun x ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rcases le_total x c₂ with h | h
    · simpa only [h₂.eq_zero x h, sub_zero] using h₁.mem_Icc x
    · rw [h₁.eq_one x (hc.trans h)]
      constructor <;> linarith [(h₂.mem_Icc x).1, (h₂.mem_Icc x).2]
  · rw [h₁.eq_one x hx.1, h₂.eq_zero x hx.2, sub_zero]
  · rcases lt_or_ge x c₁ with h | h
    · rw [h₁.eq_zero x h.le, h₂.eq_zero x (by linarith), sub_zero]
    · have h' : c₂ + η₂ < x := not_le.1 fun h' ↦ hx ⟨h, h'⟩
      rw [h₁.eq_one x (by linarith), h₂.eq_one x h'.le, sub_self]

/-- Steps of every width exist, with one constant. -/
@[blueprint "lem:smooth-step"
  (title := /-- Existence of smooth steps -/)
  (statement := /-- There is $K\ge0$ such that for all $c\in\mathbb R$ and $\eta>0$ there is a step of width $\eta$ at $c$ as in \cref{def:smooth-step}. -/)
  (proof := /-- Rescale the smooth step on $[0,1]$. Its first two derivatives are bounded by \cref{lem:smooth-transition-derivative-bound}, and vanish outside $[0,1]$ by \cref{lem:smooth-transition-derivative-zero}. -/)
  (latexEnv := "lemma")]
theorem exists_isSmoothStep : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ) {η : ℝ}, 0 < η →
    ∃ p q q' : ℝ → ℝ, IsSmoothStep K c η p q q' := by
  let φ := Real.smoothTransition
  have hφ : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv' (n := 1)
  have hφ'' : Continuous (deriv (deriv φ)) := hφ'.continuous_deriv le_rfl
  have h1 : ∀ x ∉ Icc (0 : ℝ) 1, deriv φ x = 0 := fun x hx ↦ by
    simpa using Real.smoothTransition.iteratedDeriv_eq_zero one_ne_zero hx
  have h2 : ∀ x ∉ Icc (0 : ℝ) 1, deriv (deriv φ) x = 0 := fun x hx ↦ by
    simpa [iteratedDeriv_succ] using Real.smoothTransition.iteratedDeriv_eq_zero two_ne_zero hx
  obtain ⟨K, hK1, hK⟩ := Real.smoothTransition.exists_forall_abs_iteratedDeriv_le 2
  have hK₁ (x : ℝ) : |deriv φ x| ≤ K := by simpa using hK 1 one_le_two x
  have hK₂ (x : ℝ) : |deriv (deriv φ) x| ≤ K := by simpa [iteratedDeriv_succ] using hK 2 le_rfl x
  refine ⟨K, zero_le_one.trans hK1, fun c η hη ↦ ?_⟩
  have hs (x : ℝ) : HasDerivAt (fun x ↦ (x - c) / η) η⁻¹ x := by
    simpa using ((hasDerivAt_id x).sub_const c).div_const η
  have hout {x : ℝ} (hx : x ∉ Icc c (c + η)) : (x - c) / η ∉ Icc (0 : ℝ) 1 := fun h ↦ hx (by
    rw [mem_Icc, le_div_iff₀ hη, div_le_iff₀ hη] at h
    constructor <;> linarith [h.1, h.2])
  refine ⟨fun x ↦ φ ((x - c) / η), fun x ↦ deriv φ ((x - c) / η) * η⁻¹,
    fun x ↦ deriv (deriv φ) ((x - c) / η) * η⁻¹ * η⁻¹, fun x ↦ ?_, fun x ↦ ?_, by fun_prop,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact ((hφ.differentiable (by simp)) _).hasDerivAt.comp x (hs x)
  · exact (((hφ'.differentiable (by simp)) _).hasDerivAt.comp x (hs x)).mul_const _
  · simp [h1 _ (hout hx)]
  · simp [h2 _ (hout hx)]
  · rw [abs_mul, abs_of_pos (inv_pos.2 hη), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hK₁ _) hη.le
  · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hη), mul_assoc, ← sq, inv_pow,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hK₂ _) (sq_nonneg _)
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))

end
