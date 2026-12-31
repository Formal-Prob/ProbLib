/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Architect
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import ProbLib.Analysis.CompactMoments

/-!
# The method of moments for limits with bounded support

If a probability measure `ν` on the line is carried by `[-S, S]`, then finitely many moments
control the integral of a given bounded continuous function: for every `ε` there are `m` and `δ`,
depending on the function and on `S` only, such that every probability measure whose first `m`
moments are `δ`-close to those of `ν` has an `ε`-close integral. The approximating measure need not
have bounded support. The statement compares two measures, so that `ν` may vary, and it can be
applied to random measures, because it is not a statement about limits.

## Main statements

* `MeasureTheory.exists_forall_abs_integral_sub_le_of_moments`: the quantitative comparison.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_moments`: convergence of moments implies
  weak convergence.
* `MeasureTheory.Measure.ext_of_integral_pow_eq`: a probability measure with bounded support is
  determined by its moments.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010]

## Tags

method of moments, moment problem, weak convergence
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory

/-- A bounded continuous function is approximated by a polynomial, up to a small constant and a
small multiple of a high even power that is negligible on `[-S, S]`. -/
@[blueprint "lem:polynomial-approx-majorant"
  (title := /-- Polynomial approximation on the whole line -/)
  (statement := /-- Let $f$ be bounded and continuous on $\mathbb R$, $S\ge0$ and $\eta>0$. There are a polynomial $p$, an integer $j$ and $K\ge0$ with $\deg p\le2j$, $|f(x)-p(x)|\le\eta+K\bigl(\frac x{S+1}\bigr)^{2j}$ for every real $x$, and $K\bigl(\frac S{S+1}\bigr)^{2j}\le\eta$. -/)
  (proof := /-- Take $p$ from Weierstrass' theorem on $[-R,R]$ with $R=S+1$. For $|x|\ge R$ one has $|f(x)|+|p(x)|\le K(|x|/R)^{\deg p}$ with $K=\sup|f|+\sum_i|p_i|R^i$. Take $j\ge\deg p$ so large that the last inequality holds. -/)
  (latexEnv := "lemma")]
private theorem exists_polynomial_abs_sub_le (f : ℝ →ᵇ ℝ) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ (p : ℝ[X]) (j : ℕ) (K : ℝ), 0 ≤ K ∧ p.natDegree ≤ 2 * j ∧
      (∀ x, |f x - p.eval x| ≤ η + K * (x / (S + 1)) ^ (2 * j)) ∧
      K * (S / (S + 1)) ^ (2 * j) ≤ η := by
  set R := S + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f f.continuous.continuousOn η hη
  set K := ‖f‖ + ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * R ^ i with hK
  have hK0 : 0 ≤ K := by positivity
  have hq0 : 0 ≤ S / R := by positivity
  have hq1 : S / R < 1 := by rw [div_lt_one hR0]; linarith
  have hlim : Tendsto (fun j : ℕ ↦ K * ((S / R) ^ 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (S / R))
      (pow_lt_one₀ hq0 hq1 two_ne_zero)).const_mul K
  obtain ⟨j, hj, hdj⟩ :=
    ((hlim.eventually_le_const hη).and (eventually_ge_atTop p.natDegree)).exists
  refine ⟨p, j, K, hK0, by lia, fun x ↦ ?_, by rwa [pow_mul]⟩
  have hsq : 0 ≤ (x / R) ^ (2 * j) := by rw [pow_mul]; positivity
  rcases le_total |x| R with hx | hx
  · have := (hp x (abs_le.1 hx)).le
    rw [abs_sub_comm] at this
    nlinarith [mul_nonneg hK0 hsq]
  · have hx1 : 1 ≤ |x| / R := (one_le_div hR0).2 hx
    have hpow (i : ℕ) (hi : i ≤ 2 * j) : (|x| / R) ^ i ≤ (x / R) ^ (2 * j) := by
      refine (pow_le_pow_right₀ hx1 hi).trans_eq ?_
      rw [← abs_of_pos hR0, ← abs_div, abs_of_pos hR0, pow_mul, pow_mul, sq_abs]
    have hpe : |p.eval x| ≤ (∑ i ∈ range (p.natDegree + 1), |p.coeff i| * R ^ i) *
        (x / R) ^ (2 * j) := by
      rw [eval_eq_sum_range, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
      have hi' : i ≤ 2 * j := by have := mem_range.1 hi; lia
      calc |p.coeff i * x ^ i| = |p.coeff i| * R ^ i * (|x| / R) ^ i := by
            rw [abs_mul, abs_pow, div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow i hi') (by positivity)
    have hfx : |f x| ≤ ‖f‖ * (x / R) ^ (2 * j) := by
      have h1 := hpow 0 (by lia)
      rw [pow_zero] at h1
      exact (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (norm_nonneg f) h1)
    calc |f x - p.eval x| ≤ |f x| + |p.eval x| := abs_sub _ _
      _ ≤ K * (x / R) ^ (2 * j) := by rw [hK, add_mul]; exact add_le_add hfx hpe
      _ ≤ _ := by linarith

/-- The integral of a polynomial in terms of the moments, and the error of the polynomial
approximation after integration. -/
@[blueprint "lem:polynomial-approx-integral"
  (title := /-- Integrated polynomial approximation -/)
  (statement := /-- Let $f$ be bounded and continuous, $p$ a polynomial with $\deg p\le2j$, and $|f(x)-p(x)|\le\eta+K(x/R)^{2j}$ for all real $x$. If the moments of the probability measure $\rho$ up to the order $2j$ are finite, then $\int p\,d\rho=\sum_ip_i\int x^i\,d\rho$ and $\bigl|\int f\,d\rho-\int p\,d\rho\bigr|\le\eta+KR^{-2j}\int x^{2j}\,d\rho$. -/)
  (proof := /-- Linearity and monotonicity of the integral. -/)
  (latexEnv := "lemma")]
private theorem integral_eval_eq_and_abs_sub_le {f : ℝ →ᵇ ℝ} {p : ℝ[X]} {j : ℕ} {K R η : ℝ}
    (hdeg : p.natDegree ≤ 2 * j) (hfp : ∀ x, |f x - p.eval x| ≤ η + K * (x / R) ^ (2 * j))
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ∀ k ≤ 2 * j, Integrable (fun x : ℝ ↦ x ^ k) ρ) :
    ∫ x, p.eval x ∂ρ = ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂ρ ∧
      |∫ x, f x ∂ρ - ∫ x, p.eval x ∂ρ| ≤ η + K / R ^ (2 * j) * ∫ x, x ^ (2 * j) ∂ρ := by
  have hi (i : ℕ) (hi : i ∈ range (p.natDegree + 1)) :
      Integrable (fun x : ℝ ↦ p.coeff i * x ^ i) ρ :=
    (hρ i (by have := mem_range.1 hi; lia)).const_mul _
  have hpi : Integrable (fun x ↦ p.eval x) ρ := by
    simp_rw [eval_eq_sum_range]; exact integrable_finsetSum _ hi
  refine ⟨?_, ?_⟩
  · simp_rw [eval_eq_sum_range]
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun i _ ↦ integral_const_mul _ _
  · rw [← integral_sub (f.integrable ρ) hpi]
    have hmi := (hρ _ le_rfl).const_mul (K / R ^ (2 * j))
    refine (norm_integral_le_of_norm_le (f := fun x ↦ f x - p.eval x)
      (g := fun x ↦ η + K / R ^ (2 * j) * x ^ (2 * j))
      ((integrable_const _).add hmi) (.of_forall fun x ↦ ?_)).trans_eq ?_
    · refine (hfp x).trans_eq ?_
      rw [div_pow]
      ring
    · rw [integral_add (integrable_const _) hmi, integral_const_mul]
      simp

/-- **Finitely many moments control the integral of a bounded continuous function**, if one of the
two probability measures is carried by `[-S, S]`. The number `m` of moments and the precision `δ`
depend on the function, on `S` and on `ε` only. -/
@[blueprint "thm:moments-control-integral"
  (title := /-- Finitely many moments control integrals -/)
  (statement := /-- Let $f$ be bounded and continuous on $\mathbb R$, $S\in\mathbb R$ and $\varepsilon>0$. There are $m\in\mathbb N$ and $\delta>0$ such that the following holds for all probability measures $\mu,\nu$ on $\mathbb R$ with $\nu(\mathbb R\setminus[-S,S])=0$. If for every $k\le m$ the $k$-th moment of $\mu$ is finite and $\bigl|\int x^k\,d\mu-\int x^k\,d\nu\bigr|\le\delta$, then $\bigl|\int f\,d\mu-\int f\,d\nu\bigr|\le\varepsilon$. -/)
  (proof := /-- Take $p$, $j$, $K$ from \cref{lem:polynomial-approx-majorant} for $\eta=\varepsilon/8$, and $m=2j$. By \cref{lem:polynomial-approx-integral} the difference for $f$ is at most the difference for $p$ plus the integrals of the majorant against $\mu$ and $\nu$. Against $\nu$ this is at most $2\eta$, by \cref{lem:moment-compact-bound}. Against $\mu$ it is larger by at most $K\delta$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_integral_sub_le_of_moments (f : ℝ →ᵇ ℝ) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν], ν (Set.Icc (-S) S)ᶜ = 0 →
      (∀ k ≤ m, Integrable (fun x : ℝ ↦ x ^ k) μ) →
      (∀ k ≤ m, |∫ x, x ^ k ∂μ - ∫ x, x ^ k ∂ν| ≤ δ) →
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ε := by
  obtain ⟨p, j, K, hK0, hdeg, hfp, hKj⟩ :=
    exists_polynomial_abs_sub_le f (abs_nonneg S) (by positivity : 0 < ε / 8)
  set R := |S| + 1 with hR
  have hR1 : 1 ≤ R := by linarith [abs_nonneg S]
  set L := ∑ i ∈ range (p.natDegree + 1), |p.coeff i| with hL
  have hL0 : 0 ≤ L := by positivity
  set δ := ε / (2 * (K + L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨2 * j, δ, hδ0, fun μ ν _ _ hν hμi hμν ↦ ?_⟩
  have hνi (k : ℕ) := integrable_pow_of_compl_Icc hν k
  obtain ⟨hμp, hμf⟩ := integral_eval_eq_and_abs_sub_le hdeg hfp μ hμi
  obtain ⟨hνp, hνf⟩ := integral_eval_eq_and_abs_sub_le hdeg hfp ν fun k _ ↦ hνi k
  have hc0 : 0 ≤ K / R ^ (2 * j) := by positivity
  have hcK : K / R ^ (2 * j) ≤ K := div_le_self hK0 (one_le_pow₀ hR1)
  have hν2 : K / R ^ (2 * j) * ∫ x, x ^ (2 * j) ∂ν ≤ ε / 8 := by
    have h := (le_abs_self _).trans (abs_integral_pow_le_of_compl_Icc hν (2 * j))
    rw [probReal_univ, mul_one, pow_mul, ← sq_abs, ← pow_mul] at h
    refine (mul_le_mul_of_nonneg_left h hc0).trans (le_of_eq_of_le ?_ hKj)
    rw [div_pow]; ring
  have hμ2 : K / R ^ (2 * j) * ∫ x, x ^ (2 * j) ∂μ ≤ ε / 8 + K * δ := by
    have h := (abs_le.1 (hμν _ le_rfl)).2
    nlinarith [mul_le_mul_of_nonneg_left h hc0, mul_le_mul_of_nonneg_right hcK hδ0.le]
  have hpp : |∫ x, p.eval x ∂μ - ∫ x, p.eval x ∂ν| ≤ L * δ := by
    rw [hμp, hνp, ← sum_sub_distrib, hL, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hμν i (by have := mem_range.1 hi; lia)) (abs_nonneg _)
  have hKL : (K + L) * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [abs_le] at *
  constructor <;> nlinarith

/-- **Method of moments.** If all moments of the probability measures `μs i` converge to those of a
probability measure with bounded support, then `μs` converges weakly. -/
@[blueprint "thm:method-of-moments"
  (title := /-- Method of moments -/)
  (statement := /-- Let $\mu$ be a probability measure on $\mathbb R$ with bounded support and $(\mu_i)$ probability measures with finite moments. If $\int x^k\,d\mu_i\to\int x^k\,d\mu$ along a filter for every $k$, then $\mu_i\to\mu$ weakly. -/)
  (proof := /-- By \cref{thm:moments-control-integral} the integral of a bounded continuous function is controlled by finitely many moments. -/)
  (latexEnv := "theorem")]
theorem ProbabilityMeasure.tendsto_of_tendsto_moments {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {S : ℝ}
    (hμ : (μ : Measure ℝ) (Set.Icc (-S) S)ᶜ = 0)
    (hi : ∀ i k, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (∫ x, x ^ k ∂μ))) :
    Tendsto μs l (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, δ, hδ, hm⟩ := exists_forall_abs_integral_sub_le_of_moments f S (half_pos hε)
  have hev : ∀ᶠ i in l, ∀ k ∈ Finset.range (m + 1),
      |∫ x, x ^ k ∂(μs i : Measure ℝ) - ∫ x, x ^ k ∂(μ : Measure ℝ)| ≤ δ :=
    (Filter.eventually_all_finset _).2 fun k _ ↦
      (Metric.tendsto_nhds.1 (h k) δ hδ).mono fun i hi ↦ le_of_lt hi
  filter_upwards [hev] with i hi'
  exact (hm _ _ hμ (fun k _ ↦ hi i k) fun k hk ↦
    hi' k (by simpa [Nat.lt_succ_iff] using hk)).trans_lt (half_lt_self hε)

/-- **Moment determinacy.** A probability measure with bounded support is determined by its moments
among all probability measures with finite moments. -/
@[blueprint "cor:moment-determinacy"
  (title := /-- Moment determinacy -/)
  (statement := /-- Let $\mu,\nu$ be probability measures on $\mathbb R$ with finite moments, $\nu$ with bounded support. If $\int x^k\,d\mu=\int x^k\,d\nu$ for all $k$, then $\mu=\nu$. -/)
  (proof := /-- By \cref{thm:moments-control-integral} the integrals of every bounded continuous function agree. -/)
  (latexEnv := "corollary")]
theorem Measure.ext_of_integral_pow_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : ℝ} (hν : ν (Set.Icc (-S) S)ᶜ = 0)
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  obtain ⟨m, δ, hδ, hm⟩ := exists_forall_abs_integral_sub_le_of_moments f S hε
  rw [zero_add]
  exact hm μ ν hν (fun k _ ↦ hi k) fun k _ ↦ by rw [h, sub_self, abs_zero]; exact hδ.le

end MeasureTheory

end
