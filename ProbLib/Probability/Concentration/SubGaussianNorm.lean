/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import ProbLib.Probability.Concentration.SubExponential

/-!
# The Euclidean norm of a sub-Gaussian vector

The norm of a vector with `n` independent sub-Gaussian coordinates of variance one is close to `√n`,
with a tail bound independent of `n` for a fixed common proxy. The coordinates need not have the same law.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_le_abs_sum_sq_sub_le`: Bernstein's inequality for the sum
  of the squares.
* `ProbabilityTheory.iIndepFun.measureReal_le_abs_norm_sub_sqrt_card_le`: the norm.

## References

* [R. Vershynin, *High-Dimensional Probability*][vershynin2018], §3.1

## Tags

sub-Gaussian, Euclidean norm, concentration
-/

public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}
  {c : ℝ≥0}

/-- **Sum of squares of independent sub-Gaussian variables.** The variances are arbitrary. If `c = 0`
or if there are no variables and `ε = 0`, the bound is `2`. -/
@[blueprint "thm:sum-squares-subgaussian"
  (title := /-- Sum of squares of independent sub-Gaussian variables -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent and sub-Gaussian with variance proxy $c\ge0$. For every $\varepsilon\ge0$, with $x/0=0$, $\mathbb P\Bigl(\Bigl|\sum_iX_i^2-\sum_i\mathbb EX_i^2\Bigr|\ge\varepsilon\Bigr)\le2\exp\Bigl(-\frac{\varepsilon^2}{28c^2n+8c\varepsilon}\Bigr)$. -/)
  (proof := /-- The variables $X_i^2-\mathbb EX_i^2$ are independent and sub-exponential with parameters $(14c^2,4c)$ by \cref{thm:subgaussian-product}. Apply \cref{thm:bernstein-subexponential}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_le_abs_sum_sq_sub_le (hX : iIndepFun X P)
    (hc : ∀ i, HasSubgaussianMGF (X i) c P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i, X i ω ^ 2 - ∑ i, ∫ ω', X i ω' ^ 2 ∂P|} ≤
      2 * exp (-ε ^ 2 / (28 * c ^ 2 * Fintype.card ι + 8 * c * ε)) := by
  have := hX.isProbabilityMeasure
  have h := HasSubexponentialMGF.measureReal_abs_sum_mul_ge_le_of_iIndepFun
    (hX.comp (fun i x ↦ x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) fun i ↦ by fun_prop) (s := Finset.univ)
    (v := fun _ ↦ 14 * c ^ 2) (b := fun _ ↦ 4 * c)
    (fun i _ ↦ by simpa only [Function.comp_def, ← sq, NNReal.sqrt_sq] using
      (hc i).hasSubexponentialMGF_mul_sub_integral (hc i)) (a := fun _ ↦ 1) (B := 4 * c)
    (fun i _ ↦ by simp) hε
  simp only [Function.comp_apply, one_mul, Finset.sum_sub_distrib] at h
  refine h.trans_eq ?_
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_ofNat]
  congr 3
  ring

/-- **Norm of a sub-Gaussian vector.** Let `X` be a vector of independent sub-Gaussian variables with
variance one and variance proxy `c`. For `t ≥ 0` the probability of `|‖X‖ - √|ι|| ≥ t` is at most
`2 * exp (-t ^ 2 / (36 * c ^ 2))`. With no coordinates, `‖X‖ = √|ι| = 0`. -/
@[blueprint "thm:subgaussian-vector-norm"
  (title := /-- Norm of a sub-Gaussian vector -/)
  (statement := /-- Let $X=(X_1,\dots,X_n)$ have independent coordinates with $\mathbb EX_i^2=1$ that are sub-Gaussian with variance proxy $c$. For every $t\ge0$, $\mathbb P\bigl(\bigl|\|X\|-\sqrt n\bigr|\ge t\bigr)\le2\exp\bigl(-\frac{t^2}{36c^2}\bigr)$. -/)
  (proof := /-- With $x/0=0$, the bound for $t=0$ is $2$. For $t>0$ and $n=0$ the event is empty. Otherwise, if $|\|X\|-\sqrt n|\ge t$, then $|\|X\|^2-n|\ge\varepsilon=\max(t\sqrt n,t^2)$. Use \cref{thm:sum-squares-subgaussian}. Here $28c^2n+8c\varepsilon\le36c^2\varepsilon^2/t^2$, since $n\le\varepsilon^2/t^2$, $\varepsilon\le\varepsilon^2/t^2$, and $c\ge1$ by \cref{lem:subgaussian-subexponential,lem:subexponential-variance}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_le_abs_norm_sub_sqrt_card_le (hX : iIndepFun X P)
    (hc : ∀ i, HasSubgaussianMGF (X i) c P) (h1 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |‖(WithLp.toLp 2 (X · ω) : EuclideanSpace ℝ ι)‖ - √(Fintype.card ι)|} ≤
      2 * exp (-t ^ 2 / (36 * c ^ 2)) := by
  have := hX.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht
  · have := measureReal_le_one (μ := P)
      (s := {ω | 0 ≤ |‖(WithLp.toLp 2 (X · ω) : EuclideanSpace ℝ ι)‖ - √(Fintype.card ι)|})
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero]
    linarith
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h0 : {ω | t ≤ |‖(WithLp.toLp 2 (X · ω) : EuclideanSpace ℝ ι)‖ - √(Fintype.card ι)|} =
        ∅ := by
      ext ω
      simp [EuclideanSpace.norm_eq, ht]
    rw [h0, measureReal_empty]
    positivity
  have hc1 : (1 : ℝ) ≤ c := by
    rw [← h1 i]
    exact ((hc i).hasSubexponentialMGF 0).integral_sq_le
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : √n ^ 2 = n := sq_sqrt (by positivity)
  set ε := max (t * √n) (t ^ 2)
  have hε : 0 < ε := lt_max_of_lt_right (by positivity)
  have hsub : {ω | t ≤ |‖(WithLp.toLp 2 (X · ω) : EuclideanSpace ℝ ι)‖ - √n|} ⊆
      {ω | ε ≤ |∑ i, X i ω ^ 2 - ∑ i, ∫ ω', X i ω' ^ 2 ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set z := ‖(WithLp.toLp 2 (X · ω) : EuclideanSpace ℝ ι)‖ with hz
    have hz0 : 0 ≤ z := norm_nonneg _
    have hzz : ∑ i, X i ω ^ 2 = z ^ 2 := by rw [hz, EuclideanSpace.real_norm_sq_eq]
    have h2 : ∑ i, ∫ ω', X i ω' ^ 2 ∂P = √n ^ 2 := by simp [h1, hn, n]
    have hn0 := sqrt_nonneg n
    have h3 : |z - √n| ≤ z + √n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hzz, h2, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z + √n), mul_comm]
    refine max_le ?_ ?_
    · gcongr
      linarith
    · rw [sq]
      gcongr
      exact hω.trans h3
  refine (measureReal_mono hsub).trans
    ((hX.measureReal_le_abs_sum_sq_sub_le hc hε.le).trans ?_)
  gcongr 2 * exp ?_
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : t ^ 2 * n ≤ ε ^ 2 := by
    rw [← hn, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
  have h3 : t ^ 2 * ε ≤ ε ^ 2 := by
    rw [sq ε]
    gcongr
    exact le_max_right _ _
  calc t ^ 2 * (28 * c ^ 2 * n + 8 * c * ε)
      = 28 * c ^ 2 * (t ^ 2 * n) + 8 * c * (t ^ 2 * ε) := by ring
    _ ≤ 28 * c ^ 2 * ε ^ 2 + 8 * (c * c) * ε ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) hc1
    _ = ε ^ 2 * (36 * c ^ 2) := by ring

end ProbabilityTheory

end
