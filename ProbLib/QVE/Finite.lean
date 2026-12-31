/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Measure
public import ProbLib.QVE.Profile

import Architect
import ProbLib.Analysis.Stieltjes.DensityBound
import ProbLib.Probability.Kernel.MatrixReversible

/-!
# Variance matrices as profiles

The theory of the quadratic vector equation is stated for profiles over a probability space. A matrix
`s` of size `N × N` with entries between `0` and `C / N` is the case of the uniform measure and the
profile `N * s`, see `QVE.profileKernel_uniformOn`. This file translates bounds for the entries into the
hypotheses of the theory, with constants that do not depend on `N`.

## Main statements

* `QVE.isProfile_card_mul_of_le_div_card`: the upper bound gives a profile with bound `C`.
* `QVE.solution_toKernel_smul`: the equation under a change of scale.
* `QVE.eventually_half_le_average_im_solution`: a lower bound for the density of states bounds the
  average of `Im m` near the real axis.
* `QVE.abs_le_add_two_mul_sqrt_of_frequently_le_average_im`: points above which the average of `Im m`
  does not vanish satisfy `|τ| ≤ a₀ + 2 √C`, if the shift is bounded by `a₀`.
* `QVE.solution_toKernel_spec`: the equation for a matrix, and lower bounds for `Im m`.

## Tags

quadratic vector equation, variance matrix, profile, density of states
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {C ρ : ℝ} {z : ℂ}

/-- A non-negative symmetric matrix with entries at most `C / N` is a profile with bound `C` for the
uniform measure, after multiplication by `N`. -/
@[blueprint "lem:flat-matrix-profile"
  (title := /-- Flat matrices are profiles -/)
  (statement := /-- Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$. Then $(i,j)\mapsto Ns_{ij}$ is a profile for the uniform measure with bound $C$, \cref{def:qve-profile}. -/)
  (proof := /-- The entries of $Ns$ are at most $C$, so every row has norm at most $C$ in $L^2$ of the uniform measure. -/)
  (latexEnv := "lemma")]
theorem QVE.isProfile_card_mul_of_le_div_card (h0 : ∀ i j, 0 ≤ s i j)
    (hC : ∀ i j, s i j ≤ C / Fintype.card n) (hs : ∀ i j, s i j = s j i) :
    IsProfile (uniformOn univ) (fun i j ↦ Fintype.card n * s i j) C.toNNReal where
  measurable := by fun_prop
  eLpNorm_le i := by
    have : Nonempty n := ⟨i⟩
    refine (eLpNorm_le_of_ae_bound (C := C) .of_discrete (.of_forall fun j ↦ ?_)).trans ?_
    · have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
      have h1 := hC i j
      rw [le_div_iff₀ hN] at h1
      rw [Real.norm_of_nonneg (by have := h0 i j; positivity)]
      linarith
    · simp [ENNReal.ofReal]
  nonneg i j := by have := h0 i j; positivity
  symm i j := by rw [hs i j]

namespace QVE

/-- The equation for a matrix `s` and a shift `a`, the sign of the solution, and the bound
`Im z * ‖m i‖ ^ 2 ≤ Im (m i)`. -/
@[blueprint "lem:qve-solution-matrix"
  (title := /-- The solution for a matrix -/)
  (statement := /-- Let $s$ be a matrix with non-negative entries, $a$ a real vector, $\operatorname{Im}z>0$ and $m$ the solution of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$. Then $m_i(z+a_i+\sum_js_{ij}m_j)=-1$, $\operatorname{Im}m_i>0$ and $\operatorname{Im}z\,|m_i|^2\le\operatorname{Im}m_i$ for all $i$. -/)
  (proof := /-- \cref{prop:qve-finite,thm:qve-solution-spec}. For the last bound take the imaginary part of $-\frac1{m_i}=z+a_i+\sum_js_{ij}m_j$. -/)
  (latexEnv := "lemma")]
theorem solution_toKernel_spec (h0 : ∀ i j, 0 ≤ s i j) (a : n → ℝ) (hz : 0 < z.im) (i : n) :
    solution s.toKernel a z i * (z + a i + ∑ j, (s i j : ℂ) * solution s.toKernel a z j) = -1 ∧
      0 < (solution s.toKernel a z i).im ∧
      z.im * ‖solution s.toKernel a z i‖ ^ 2 ≤ (solution s.toKernel a z i).im := by
  obtain ⟨h1, h2⟩ := (isSolution_toKernel_iff h0).1
    (isSolution_solution s.toKernel (a := a) .of_discrete hz)
  set m := solution s.toKernel a z
  have hm : m i ≠ 0 := fun h ↦ by have := h1 i; simp [h] at this
  have h3 := h2 i
  refine ⟨by rw [← h3]; field_simp, h1 i, ?_⟩
  have h4 := congrArg Complex.im h3
  rw [Complex.neg_im, Complex.inv_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.im_sum] at h4
  simp only [Complex.im_ofReal_mul] at h4
  have h5 : 0 ≤ ∑ j, s i j * (m j).im :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h0 i j) (h1 j).le
  have h6 : 0 < Complex.normSq (m i) := Complex.normSq_pos.2 hm
  rw [← Complex.normSq_eq_norm_sq, ← le_div_iff₀ h6]
  rw [neg_div, neg_neg] at h4
  linarith

/-- **Change of scale.** Multiplying a random matrix by `c > 0` multiplies its variances by `c ^ 2`, and
the solution of the equation at `c * z` with shift `c • a` is then `c⁻¹` times the solution at `z` with
shift `a`. -/
@[blueprint "lem:qve-scaling"
  (title := /-- The equation under a change of scale -/)
  (statement := /-- Let $s$ be a matrix with non-negative entries, $c>0$ and $\operatorname{Im}z>0$. The solutions $m_{s,a}$ of \cref{def:qve-the-solution} for the kernel of $s$ and a real shift $a$ satisfy $m_{c^2s,ca}(cz)=c^{-1}m_{s,a}(z)$. -/)
  (proof := /-- The right-hand side solves the equation for $c^2s$ and $ca$ at $cz$, \cref{prop:qve-finite}. Solutions are unique, \cref{lem:qve-solution-eq}. -/)
  (latexEnv := "lemma")]
theorem solution_toKernel_smul (h0 : ∀ i j, 0 ≤ s i j) (a : n → ℝ) {c : ℝ} (hc : 0 < c)
    (hz : 0 < z.im) (i : n) :
    solution (c ^ 2 • s).toKernel (c • a) (c * z) i = (c : ℂ)⁻¹ * solution s.toKernel a z i := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm := (isSolution_toKernel_iff h0).1 (isSolution_solution s.toKernel (a := a)
    .of_discrete hz)
  have h1 : IsSolution (c ^ 2 • s).toKernel (c • a) (c * z)
      fun i ↦ (c : ℂ)⁻¹ * solution s.toKernel a z i := by
    refine (isSolution_toKernel_iff fun i j ↦ ?_).2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have := h0 i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      positivity
    · rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
      have := hm.1 i
      positivity
    · have h2 := hm.2 i
      rw [mul_inv, inv_inv, ← mul_neg, h2, mul_add, mul_add, Finset.mul_sum]
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
  exact congrFun (h1.eq_solution (by simpa using mul_pos hc hz)).symm i

/-- **Positive density of states.** If the density of states is at least `ρ` on an interval of positive
length, then above every point of the interval, end points included, the average of `Im m` is at least
`ρ / 2` near the real axis. This is the hypothesis of `QVE.exists_forall_le_integral_im_of_primitive`. -/
@[blueprint "lem:qve-average-of-density"
  (title := /-- The average of $\operatorname{Im}m$ above an interval of positive density -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix, and let $m(z)$ be the solution of \cref{def:qve-the-solution} for its kernel without shift. Suppose that the density of states, \cref{def:density-of-states}, is at least $\rho\,dt$ on $[a,b]$, where $a<b$. If $\tau\in[a,b]$, then $\frac1N\sum_i\operatorname{Im}m_i(\tau+i\eta)\ge\frac\rho2$ for all sufficiently small $\eta>0$. -/)
  (proof := /-- The average is the imaginary part of the Stieltjes transform of the density of states, \cref{thm:density-of-states-transform}. Apply \cref{lem:stieltjes-density-lower}. -/)
  (latexEnv := "lemma")]
theorem eventually_half_le_average_im_solution {a b τ : ℝ} (hab : a < b)
    (h : ENNReal.ofReal ρ • volume.restrict (Icc a b) ≤
      densityOfStates s.toKernel 0 (uniformOn univ)) (hτ : τ ∈ Icc a b) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ρ / 2 ≤
      (Fintype.card n : ℝ)⁻¹ * ∑ i, (solution s.toKernel 0 (τ + η * Complex.I) i).im := by
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (b - a) / 2 by linarith)] with η hη
  have h1 := half_le_im_resolventTransform h hτ hη.1 hη.2
  rw [resolventTransform_densityOfStates measurable_zero _ (by simpa using hη.1),
    integral_uniformOn_univ, Complex.smul_im, Complex.im_sum, smul_eq_mul] at h1
  exact h1

/-- **Positive density only inside the support.** Let the row sums of `s` be at most `C` and let the shift `a`
be bounded by `a₀`. If the average of `Im m` above `τ` is at least `r > 0` for arbitrarily small heights, then
`|τ| ≤ a₀ + 2 √C`. -/
@[blueprint "lem:qve-average-in-support"
  (title := /-- Positive density only inside the support -/)
  (statement := /-- Let $s$ be a matrix with non-negative entries and row sums at most $C$, let $a$ be a real vector with $|a_i|\le a_0$, and let $m(z)$ be the solution of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$. Let $r>0$. If $\frac1N\sum_i\operatorname{Im}m_i(\tau+i\eta)\ge r$ for arbitrarily small $\eta>0$, then $|\tau|\le a_0+2\sqrt C$. -/)
  (proof := /-- If $|\tau|>a_0+2\sqrt C$, then $\operatorname{Im}m_i(\tau+i\eta)\le4\eta/((|\tau|-a_0)^2-4C)$ by \cref{prop:qve-solution-im-outside}, and this tends to $0$. -/)
  (latexEnv := "lemma")]
theorem abs_le_add_two_mul_sqrt_of_frequently_le_average_im (h0 : ∀ i j, 0 ≤ s i j)
    (hC : ∀ i, ∑ j, s i j ≤ C) {a : n → ℝ} {a₀ : ℝ} (ha : ∀ i, |a i| ≤ a₀) {r τ : ℝ} (hr : 0 < r)
    (h : ∃ᶠ η : ℝ in 𝓝[>] 0, r ≤
      (Fintype.card n : ℝ)⁻¹ * ∑ i, (solution s.toKernel a (τ + η * Complex.I) i).im) :
    |τ| ≤ a₀ + 2 * √C := by
  by_contra! hτ
  obtain ⟨η₀, hη₀, -⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · simp at hη₀
    linarith
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun j _ ↦ h0 i₀ j).trans (hC i₀)
  have hδ : 0 < (|τ| - a₀) ^ 2 - 4 * C := by nlinarith [Real.sq_sqrt hC0, Real.sqrt_nonneg C]
  obtain ⟨η, hη, hη0, hη1⟩ := (h.and_eventually (Ioo_mem_nhdsGT
    (show 0 < r * ((|τ| - a₀) ^ 2 - 4 * C) / 4 by positivity))).exists
  have him : ((τ : ℂ) + η * Complex.I).im = η := by simp
  have hle : |τ| ≤ ‖(τ : ℂ) + η * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((τ : ℂ) + η * Complex.I)
  have h1 (i : n) : (solution s.toKernel a (τ + η * Complex.I) i).im ≤
      4 * η / ((|τ| - a₀) ^ 2 - 4 * C) := by
    refine (im_solution_le_of_lt_norm (A := a₀) (M := C) .of_discrete ha
      (fun i ↦ by rw [Matrix.measureReal_toKernel_univ h0]; exact hC i) (by rwa [him])
      (hτ.trans_le hle) i).trans ?_
    rw [him]
    have h2 : |τ| - a₀ ≤ ‖(τ : ℂ) + η * Complex.I‖ - a₀ := by linarith
    gcongr
    linarith [Real.sqrt_nonneg C]
  have h2 : (Fintype.card n : ℝ)⁻¹ * ∑ i, (solution s.toKernel a (τ + η * Complex.I) i).im ≤
      4 * η / ((|τ| - a₀) ^ 2 - 4 * C) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h1 i)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN.ne']
  have h3 : 4 * η / ((|τ| - a₀) ^ 2 - 4 * C) < r := by
    rw [div_lt_iff₀ hδ]
    linarith
  linarith

end QVE

end
