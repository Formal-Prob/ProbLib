/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Profile

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Size of bounded solutions

Let `m` be a solution of the quadratic vector equation at a point `z` of the closed upper half-plane,
with `Im m ≥ 0` and `‖m x‖ ≤ Φ`. If the kernel is given by a uniformly primitive variance profile,
then all values `‖m x‖` are comparable to `1 / (1 + ‖z‖)`, and all values `Im (m x)` are comparable
to their average. The constants depend only on `Φ` and on the model parameters: the bound `M` of the
profile, the constants `ρ` and `L` of primitivity, and a bound `A` for the shift.

## Main statements

* `QVE.IsBoundedSolution.pow_mul_integral_im_le`, `QVE.IsBoundedSolution.im_le`: lower and upper
  bounds for `Im m` in terms of its average, with explicit constants.
* `QVE.exists_forall_isBoundedSolution_bounds`: the comparison with constants chosen before the data.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 5.4 and Proposition 5.3 (i), (ii).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

section Kernel

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {d g m : X → ℂ}
  {Φ c : ℝ}

/-- A solution in the upper half-plane is a bounded solution for each of its bounds. -/
-- leanbrowse: supporting = reformulation
@[blueprint "lem:qve-solution-bounded-solution"
  (title := /-- Solutions in the open half-plane -/)
  (statement := /-- If $\operatorname{Im}z>0$ and $m$ solves the equation, \cref{def:qve-solution}, with $|m|\le\Phi$, then $m$ is a bounded solution, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- Use \cref{lem:qve-solution-perturbed}. -/)
  (latexEnv := "lemma")]
theorem IsSolution.isBoundedSolution (hz : 0 < z.im) (hm : IsSolution κ a z m)
    (hΦ : ∀ x, ‖m x‖ ≤ Φ) : IsBoundedSolution κ a Φ z m :=
  ⟨hm.isPerturbedSolution, hz.le, fun x ↦ (hm.im_pos x).le, hΦ⟩

/-- The imaginary part of a bounded solution. -/
-- leanbrowse: supporting = imaginary part
@[blueprint "lem:qve-bounded-im"
  (title := /-- Imaginary part of a bounded solution -/)
  (statement := /-- For a finite kernel $\kappa$ and a bounded solution $m$, \cref{def:qve-bounded-solution}, $\operatorname{Im}m_x=|m_x|^2\bigl(\operatorname{Im}z+\int\operatorname{Im}m\,d\kappa_x\bigr)$ for every $x$. -/)
  (proof := /-- This is \cref{lem:qve-perturbed-im} with error zero. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.im_eq [IsFiniteKernel κ] (hm : IsBoundedSolution κ a Φ z m) (x : X) :
    (m x).im = ‖m x‖ ^ 2 * (z.im + ∫ y, (m y).im ∂κ x) := by
  simpa using hm.toIsPerturbedSolution.im_eq x

/-- The imaginary part dominates `Im z` and the kernel applied to it. -/
-- leanbrowse: supporting = lower bounds
@[blueprint "lem:qve-bounded-im-lower"
  (title := /-- Lower bounds from the equation -/)
  (statement := /-- Let $m$ be a bounded solution for a finite kernel $\kappa$, \cref{def:qve-bounded-solution}, and $0\le c\le|m_x|$ for all $x$. Then $c^2\operatorname{Im}z\le\operatorname{Im}m_x$ and $c^2\int\operatorname{Im}m\,d\kappa_x\le\operatorname{Im}m_x$ for all $x$. -/)
  (proof := /-- Drop one of the two non-negative terms in \cref{lem:qve-bounded-im}. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.sq_mul_le_im [IsFiniteKernel κ] (hm : IsBoundedSolution κ a Φ z m)
    (hc : 0 ≤ c) (hcm : ∀ x, c ≤ ‖m x‖) (x : X) :
    c ^ 2 * z.im ≤ (m x).im ∧ c ^ 2 * ∫ y, (m y).im ∂κ x ≤ (m x).im := by
  have h0 : 0 ≤ ∫ y, (m y).im ∂κ x := integral_nonneg hm.im_nonneg
  have h1 : c ^ 2 ≤ ‖m x‖ ^ 2 := pow_le_pow_left₀ hc (hcm x) 2
  rw [hm.im_eq x]
  exact ⟨mul_le_mul h1 (by linarith) hm.im_param_nonneg (by positivity),
    mul_le_mul h1 (by linarith [hm.im_param_nonneg]) h0 (by positivity)⟩

/-- The imaginary part of a bounded solution is superharmonic for the kernel `‖m‖² κ`. -/
-- leanbrowse: supporting = superharmonicity
@[blueprint "lem:qve-bounded-superharmonic"
  (title := /-- Superharmonicity of the imaginary part -/)
  (statement := /-- Let $\kappa$ be finite and $m$ a bounded solution, \cref{def:qve-bounded-solution}. Then $|m_x|^2\int\operatorname{Im}m\,d\kappa_x\le\operatorname{Im}m_x$ for all $x$. -/)
  (proof := /-- In \cref{lem:qve-bounded-im} the term with $\operatorname{Im}z$ is non-negative. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.norm_sq_mul_integral_im_le [IsFiniteKernel κ]
    (hm : IsBoundedSolution κ a Φ z m) (x : X) :
    ‖m x‖ ^ 2 * ∫ y, (m y).im ∂κ x ≤ (m x).im := by
  have h := hm.im_eq x
  nlinarith [mul_nonneg (sq_nonneg ‖m x‖) hm.im_param_nonneg]

/-- **Lower bound for the imaginary part** in terms of its average. -/
@[blueprint "lem:qve-im-harnack"
  (title := /-- Lower bound by the average -/)
  (statement := /-- Let the finite kernel $\kappa$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $m$ be a bounded solution, \cref{def:qve-bounded-solution}, and $0\le c\le|m_x|$ for all $x$. Then $c^{2(L-1)}\rho\int\operatorname{Im}m\,d\pi\le\int\operatorname{Im}m\,d\kappa_x$ and $c^{2L}\rho\int\operatorname{Im}m\,d\pi\le\operatorname{Im}m_x$ for every $x$. -/)
  (proof := /-- Apply \cref{lem:uniformly-primitive-harnack} to $\operatorname{Im}m$, with the constant $c^2$ from \cref{lem:qve-bounded-im-lower}, and use \cref{lem:qve-bounded-im-lower} once more. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.pow_mul_integral_im_le [IsFiniteKernel κ] {π : Measure X} {ρ : ℝ≥0∞}
    {L : ℕ} (hp : κ.IsUniformlyPrimitive π ρ L) (hm : IsBoundedSolution κ a Φ z m)
    (hc : 0 ≤ c) (hcm : ∀ x, c ≤ ‖m x‖) (x : X) :
    (c ^ 2) ^ (L - 1) * (ρ.toReal * ∫ y, (m y).im ∂π) ≤ ∫ y, (m y).im ∂κ x ∧
      (c ^ 2) ^ L * (ρ.toReal * ∫ y, (m y).im ∂π) ≤ (m x).im := by
  have h1 := hp.pow_mul_integral_le (Complex.measurable_im.comp hm.measurable) hm.im_nonneg
    ⟨Φ, fun x ↦ ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hm.norm_le x)⟩
    (sq_nonneg c) (fun x ↦ (hm.sq_mul_le_im hc hcm x).2) x
  refine ⟨h1, le_trans ?_ (hm.sq_mul_le_im hc hcm x).2⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Upper bound for the solution** where the average of its imaginary part is positive. For `L = 1`
the bound does not involve `c`. -/
@[blueprint "lem:qve-norm-mul-average-le"
  (title := /-- Upper bound by the inverse average -/)
  (statement := /-- In the setting of \cref{lem:qve-im-harnack}, $|m_x|\,c^{2(L-1)}\rho\int\operatorname{Im}m\,d\pi\le1$ for every $x$. -/)
  (proof := /-- By \cref{lem:qve-bounded-im} and $\operatorname{Im}m_x\le|m_x|$ one has $|m_x|\int\operatorname{Im}m\,d\kappa_x\le1$. Insert \cref{lem:qve-im-harnack}. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.norm_mul_integral_im_le_one [IsFiniteKernel κ] {π : Measure X}
    {ρ : ℝ≥0∞} {L : ℕ} (hp : κ.IsUniformlyPrimitive π ρ L) (hm : IsBoundedSolution κ a Φ z m)
    (hc : 0 ≤ c) (hcm : ∀ x, c ≤ ‖m x‖) (x : X) :
    ‖m x‖ * ((c ^ 2) ^ (L - 1) * (ρ.toReal * ∫ y, (m y).im ∂π)) ≤ 1 := by
  have h0 : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  refine (mul_le_mul_of_nonneg_left (hm.pow_mul_integral_im_le hp hc hcm x).1 h0.le).trans ?_
  have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (m x))
  rw [hm.im_eq x, sq, mul_assoc] at h1
  have h2 := (mul_le_iff_le_one_right h0).1 h1
  nlinarith [mul_nonneg h0.le hm.im_param_nonneg]

end Kernel

section Profile

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {A Φ Λ : ℝ}

/-- A bounded solution is square integrable, with norm at most its bound. -/
-- leanbrowse: supporting = square integrability
@[blueprint "lem:qve-bounded-memlp"
  (title := /-- Bounded solutions are square integrable -/)
  (statement := /-- For a probability measure $\pi$ and a bounded solution $m$ with bound $\Phi$, \cref{def:qve-bounded-solution}, $m\in L^2(\pi)$ and $\|m\|_{L^2(\pi)}\le\Phi$. -/)
  (proof := /-- The measure has mass one. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.memLp_two {κ : Kernel X X} (hm : IsBoundedSolution κ a Φ z m) :
    MemLp m 2 π ∧ (eLpNorm m 2 π).toReal ≤ Φ := by
  obtain ⟨x⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ : 0 ≤ Φ := (norm_nonneg _).trans (hm.norm_le x)
  refine ⟨.of_bound hm.measurable.aestronglyMeasurable Φ (.of_forall hm.norm_le),
    ENNReal.toReal_le_of_le_ofReal hΦ ?_⟩
  simpa using eLpNorm_le_of_ae_bound (μ := π) (p := 2) (f := m)
    hm.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hm.norm_le)

/-- Two-sided bound for `1 / ‖m x‖` in terms of the `L²` norm of the solution. -/
@[blueprint "lem:qve-inverse-norm"
  (title := /-- Size of the reciprocal -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, $|a|\le A$, and let $m$ be a bounded solution, \cref{def:qve-bounded-solution}, for the kernel of $S$, with $\|m\|_{L^2(\pi)}\le\Lambda$. Then $1\le|m_x|(|z|+A+M\Lambda)$ and $|m_x|(|z|-A-M\Lambda)\le1$ for every $x$. -/)
  (proof := /-- The equation gives $1/|m_x|=|z+a_x+\int m\,d\kappa_x|$, and $|\int m\,d\kappa_x|\le M\Lambda$ by \cref{lem:l2-to-sup}. Use \cref{lem:profile-kernel-integral,lem:qve-bounded-memlp}. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.norm_mul_bounds (hS : IsProfile π S M) (ha : ∀ x, |a x| ≤ A)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hΛ : (eLpNorm m 2 π).toReal ≤ Λ) (x : X) :
    1 ≤ ‖m x‖ * (‖z‖ + A + M * Λ) ∧ ‖m x‖ * (‖z‖ - A - M * Λ) ≤ 1 := by
  have h0 : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  have hi : ‖∫ y, m y ∂profileKernel π S x‖ ≤ M * Λ := by
    rw [hS.integral_profileKernel]
    exact (hS.norm_integralTransform_le (hm.memLp_two (π := π)).1 x).trans (by gcongr)
  have ha' : ‖(a x : ℂ)‖ ≤ A := by simpa using ha x
  have h1 : ‖m x‖⁻¹ = ‖z + a x + ∫ y, m y ∂profileKernel π S x‖ := by
    have := congrArg norm (hm.neg_inv_eq x)
    simpa using this
  have h2 : ‖m x‖ * ‖z + a x + ∫ y, m y ∂profileKernel π S x‖ = 1 := by
    rw [← h1, mul_inv_cancel₀ h0.ne']
  refine ⟨h2.symm.trans_le (mul_le_mul_of_nonneg_left ?_ h0.le),
    (mul_le_mul_of_nonneg_left ?_ h0.le).trans_eq h2⟩
  · exact (norm_add₃_le).trans (by linarith)
  · have h3 := norm_sub_le (z + a x + ∫ y, m y ∂profileKernel π S x)
      (a x + ∫ y, m y ∂profileKernel π S x)
    have h4 := norm_add_le (a x : ℂ) (∫ y, m y ∂profileKernel π S x)
    rw [add_assoc, add_sub_cancel_right] at h3
    rw [add_assoc]
    linarith

/-- A bound for the self-energy of a bounded function, by its supremum and its average. -/
@[blueprint "lem:qve-self-energy-sq"
  (title := /-- Self-energy of a bounded function -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, and kernel $\kappa$, \cref{def:qve-profile-kernel}, and $u$ measurable with $0\le u\le s$. Then $(\int u\,d\kappa_x)^2\le M^2s\int u\,d\pi$ for every $x$. -/)
  (proof := /-- By \cref{lem:l2-to-sup} the left side is at most $M^2\int u^2\,d\pi$, and $u^2\le su$. -/)
  (latexEnv := "lemma")]
private theorem sq_integral_profileKernel_le (hS : IsProfile π S M) {v : X → ℝ} (hv : Measurable v)
    (hv₀ : ∀ x, 0 ≤ v x) {s : ℝ} (hs : ∀ x, v x ≤ s) (x : X) :
    (∫ y, v y ∂profileKernel π S x) ^ 2 ≤ M ^ 2 * (s * ∫ y, v y ∂π) := by
  have hb (x) : ‖v x‖ ≤ s := by rw [Real.norm_of_nonneg (hv₀ x)]; exact hs x
  have h2 : MemLp v 2 π := .of_bound hv.aestronglyMeasurable s (.of_forall hb)
  have h3 : (eLpNorm v 2 π).toReal ^ 2 ≤ s * ∫ y, v y ∂π := by
    have h4 := norm_toLp_ofReal_sq (𝕜 := ℝ) h2
    rw [Lp.norm_toLp] at h4
    refine h4.trans_le ?_
    rw [← integral_const_mul]
    refine integral_mono h2.integrable_sq ((Integrable.of_bound hv.aestronglyMeasurable s
      (.of_forall hb)).const_mul s) fun y ↦ ?_
    simp only [sq]
    exact mul_le_mul_of_nonneg_right (hs y) (hv₀ y)
  have h5 := hS.norm_integralTransform_le h2 x
  rw [hS.integral_profileKernel]
  calc _ = ‖integralTransform π S v x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
    _ ≤ (M * (eLpNorm v 2 π).toReal) ^ 2 := by gcongr
    _ = M ^ 2 * (eLpNorm v 2 π).toReal ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- **Upper bound for the imaginary part** in terms of its average and of `Im z`. -/
@[blueprint "lem:qve-im-upper"
  (title := /-- Upper bound by the average -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, and $m$ a bounded solution with bound $\Phi$, \cref{def:qve-bounded-solution}, for the kernel of $S$. Then $\operatorname{Im}m_x\le2\Phi^2\operatorname{Im}z+\Phi^4M^2\int\operatorname{Im}m\,d\pi$ for every $x$. -/)
  (proof := /-- Let $s=\sup_x\operatorname{Im}m_x$ and $r=\int\operatorname{Im}m\,d\pi$. By \cref{lem:qve-bounded-im,lem:qve-self-energy-sq}, $\operatorname{Im}m_x\le\Phi^2\operatorname{Im}z+\Phi^2M\sqrt{sr}\le\Phi^2\operatorname{Im}z+\frac12(s+\Phi^4M^2r)$. Take the supremum over $x$. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.im_le (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (x : X) :
    (m x).im ≤ 2 * Φ ^ 2 * z.im + Φ ^ 4 * M ^ 2 * ∫ y, (m y).im ∂π := by
  have := hS.isFiniteKernel
  have : Nonempty X := ⟨x⟩
  have hbd : BddAbove (Set.range fun x ↦ (m x).im) := ⟨Φ, by
    rintro _ ⟨x, rfl⟩
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hm.norm_le x)⟩
  set s := ⨆ x, (m x).im
  set r := ∫ y, (m y).im ∂π
  have hs (x) : (m x).im ≤ s := le_ciSup hbd x
  have hs₀ : 0 ≤ s := (hm.im_nonneg x).trans (hs x)
  have hr : 0 ≤ r := integral_nonneg hm.im_nonneg
  have key (x) : (m x).im ≤ Φ ^ 2 * z.im + (s + Φ ^ 4 * M ^ 2 * r) / 2 := by
    have h1 := sq_integral_profileKernel_le hS (Complex.measurable_im.comp hm.measurable)
      hm.im_nonneg hs x
    simp only [Function.comp_apply] at h1
    have hq : 0 ≤ ∫ y, (m y).im ∂profileKernel π S x := integral_nonneg hm.im_nonneg
    set q := ∫ y, (m y).im ∂profileKernel π S x
    have h2 : Φ ^ 2 * q ≤ (s + Φ ^ 4 * M ^ 2 * r) / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      calc (Φ ^ 2 * q) ^ 2 = Φ ^ 4 * q ^ 2 := by ring
        _ ≤ Φ ^ 4 * (M ^ 2 * (s * r)) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (s - Φ ^ 4 * M ^ 2 * r)]
    rw [hm.im_eq x]
    calc _ ≤ Φ ^ 2 * (z.im + q) := by
          have := hm.im_param_nonneg
          gcongr
          exact hm.norm_le x
      _ ≤ _ := by linarith
  have := ciSup_le key
  linarith [hs x]

/-- The imaginary part is comparable to its average as soon as all `‖m x‖` are comparable to `1 / t` with
`t ≥ 1`. The constants are explicit. -/
@[blueprint "lem:qve-im-comparable"
  (title := /-- Comparison of the imaginary part with its average -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, and $m$ a bounded solution, \cref{def:qve-bounded-solution}. Let $t,c_1\ge1$ and $c_2\ge0$ with $c_1^{-1}\le t|m_x|\le c_2$ for all $x$. Then $C^{-1}\int\operatorname{Im}m\,d\pi\le\operatorname{Im}m_x\le C\int\operatorname{Im}m\,d\pi$ with $C$ depending on $c_1,c_2,M,\rho,L$ only. -/)
  (proof := /-- Put $P=c_2/t$ and $c=(c_1t)^{-1}$. The upper bound follows from \cref{lem:qve-im-upper} and $c^2\operatorname{Im}z\le\operatorname{Im}m$, \cref{lem:qve-bounded-im-lower}. If $P^4M^2\le\frac12$, averaging \cref{lem:qve-im-upper} gives $\int\operatorname{Im}m\,d\pi\le4P^2\operatorname{Im}z$, which is the lower bound. Otherwise $t$ is bounded, and \cref{lem:qve-im-harnack} applies. The constant $\rho$ is finite by \cref{lem:uniformly-primitive-toreal-pos}. -/)
  (latexEnv := "lemma")]
private theorem im_comparable {ρ : ℝ≥0∞} {L : ℕ} (hS : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) {t c₁ c₂ : ℝ} (ht : 1 ≤ t) (hc₁ : 1 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (h1 : ∀ x, 1 ≤ c₁ * (t * ‖m x‖)) (h2 : ∀ x, t * ‖m x‖ ≤ c₂) (x : X) :
    (m x).im ≤ (4 * (c₁ * c₂) ^ 2 + c₂ ^ 4 * M ^ 2) * ∫ y, (m y).im ∂π ∧
      ∫ y, (m y).im ∂π ≤ (4 * (c₁ * c₂) ^ 2 +
        (((c₁ * (1 + 2 * c₂ ^ 4 * M ^ 2))⁻¹ ^ 2) ^ L * ρ.toReal)⁻¹) * (m x).im := by
  have := hS.isFiniteKernel
  have hρ := hp.toReal_pos
  set R := 1 + 2 * c₂ ^ 4 * (M : ℝ) ^ 2
  have hR : 0 < R := by positivity
  set c₃ := (((c₁ * R)⁻¹ ^ 2) ^ L * ρ.toReal)⁻¹
  have ht0 : 0 < t := by linarith
  have hP (x) : ‖m x‖ ≤ c₂ / t := by rw [le_div_iff₀ ht0, mul_comm]; exact h2 x
  have hc (x) : (c₁ * t)⁻¹ ≤ ‖m x‖ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [h1 x]
  have hm' : IsBoundedSolution (profileKernel π S) a (c₂ / t) z m := { hm with norm_le := hP }
  have hc0 : 0 ≤ (c₁ * t)⁻¹ := by positivity
  set r := ∫ y, (m y).im ∂π
  have hr : 0 ≤ r := integral_nonneg hm.im_nonneg
  have hiv : Integrable (fun y ↦ (m y).im) π := (hm.integrable π).im
  have hη (w : ℝ) (hw : (c₁ * t)⁻¹ ^ 2 * z.im ≤ w) :
      (c₂ / t) ^ 2 * z.im ≤ (c₁ * c₂) ^ 2 * w := by
    calc (c₂ / t) ^ 2 * z.im = (c₁ * c₂) ^ 2 * ((c₁ * t)⁻¹ ^ 2 * z.im) := by field_simp
      _ ≤ _ := by gcongr
  have hηr := hη r (by
    have := integral_mono (integrable_const _) hiv fun y ↦ (hm.sq_mul_le_im hc0 hc y).1
    simpa using this)
  have hηx := hη _ (hm.sq_mul_le_im hc0 hc x).1
  have hP4 : (c₂ / t) ^ 4 ≤ c₂ ^ 4 := by gcongr; exact div_le_self (by positivity) ht
  constructor
  · have h4 := hm'.im_le hS x
    have h5 : (c₂ / t) ^ 4 * M ^ 2 * r ≤ c₂ ^ 4 * M ^ 2 * r := by gcongr
    nlinarith [show 0 ≤ (c₁ * c₂) ^ 2 * r by positivity]
  · have hv := hm.im_nonneg x
    rcases le_total ((c₂ / t) ^ 4 * (M : ℝ) ^ 2) (1 / 2) with h | h
    · have h5 := integral_mono hiv (integrable_const _) fun y ↦ hm'.im_le hS y
      simp only [integral_const, probReal_univ, one_smul] at h5
      have h6 := mul_le_mul_of_nonneg_right h hr
      have h7 : 0 ≤ c₃ * (m x).im := by positivity
      change r ≤ _ + _ * r at h5
      linarith
    · have htR : t ≤ R := by
        have h5 : t ^ 4 ≤ 2 * c₂ ^ 4 * M ^ 2 := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by positivity)] at h
          linarith
        have h6 : t ≤ t ^ 4 := le_self_pow₀ ht (by norm_num)
        simp only [R]; linarith
      have h5 := (hm.pow_mul_integral_im_le hp (c := (c₁ * R)⁻¹) (by positivity)
        (fun y ↦ le_trans (by gcongr) (hc y)) x).2
      rw [← mul_assoc, ← le_inv_mul_iff₀ (by positivity)] at h5
      have h7 : 0 ≤ 4 * (c₁ * c₂) ^ 2 * (m x).im := by positivity
      linarith

end Profile

section Comparison

/-- **Size of bounded solutions.** With a constant that depends only on the model parameters `M`, `A`,
`ρ`, `L` and on the bound `Φ`, a bounded solution satisfies `‖m x‖ ∼ 1 / (1 + ‖z‖)`, and `Im (m x)`
is comparable to the average of `Im m`, uniformly in `x` and in `z`. -/
@[blueprint "prop:qve-bounds"
  (title := /-- Size of bounded solutions -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ such that the following holds for every probability space $(X,\pi)$, every profile $S$ with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, every shift with $|a|\le A$, every $z$ with $\operatorname{Im}z\ge0$ and every bounded solution $m$ at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. For all $x$, $C^{-1}\le(1+|z|)|m_x|\le C$ and $C^{-1}\int\operatorname{Im}m\,d\pi\le\operatorname{Im}m_x\le C\int\operatorname{Im}m\,d\pi$. -/)
  (proof := /-- The bounds for $|m_x|$ follow from \cref{lem:qve-inverse-norm,lem:qve-bounded-memlp}: if $|z|$ is large compared with $A+M\Phi$ use the equation, otherwise $|m_x|\le\Phi$. Then apply \cref{lem:qve-im-comparable} with $t=1+|z|$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isBoundedSolution_bounds (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → ∀ x,
        1 ≤ C * ((1 + ‖z‖) * ‖m x‖) ∧ (1 + ‖z‖) * ‖m x‖ ≤ C ∧
        ∫ y, (m y).im ∂π ≤ C * (m x).im ∧ (m x).im ≤ C * ∫ y, (m y).im ∂π := by
  set K := |A| + M * |Φ|
  have hK : 0 ≤ K := by positivity
  set c₁ := 1 + K
  set c₂ := 4 + 2 * (1 + K) * |Φ|
  set c₃ := (((c₁ * (1 + 2 * c₂ ^ 4 * (M : ℝ) ^ 2))⁻¹ ^ 2) ^ L * ρ.toReal)⁻¹
  have hc₁ : 1 ≤ c₁ := by simp only [c₁]; linarith
  have hc₂ : 4 ≤ c₂ := by simp only [c₂]; linarith [show 0 ≤ 2 * (1 + K) * |Φ| by positivity]
  have hc₃ : 0 ≤ c₃ := by positivity
  refine ⟨c₁ + c₂ + (4 * (c₁ * c₂) ^ 2 + c₂ ^ 4 * M ^ 2) + c₃, ?_, ?_⟩
  · linarith [show 0 ≤ 4 * (c₁ * c₂) ^ 2 + c₂ ^ 4 * (M : ℝ) ^ 2 by positivity]
  intro X _ π _ S a z m hS hp ha hm x
  have hE : 0 ≤ 4 * (c₁ * c₂) ^ 2 + c₂ ^ 4 * (M : ℝ) ^ 2 := by positivity
  set t := 1 + ‖z‖
  have ht : 1 ≤ t := by simp only [t]; linarith [norm_nonneg z]
  have hmΦ (x) : ‖m x‖ ≤ |Φ| := (hm.norm_le x).trans (le_abs_self _)
  have hΛ := ((hm.memLp_two (π := π)).2).trans (le_abs_self Φ)
  have hb (x) := hm.norm_mul_bounds hS (fun x ↦ (ha x).trans (le_abs_self A)) hΛ x
  -- lower bound for the modulus
  have h1 (x) : 1 ≤ c₁ * (t * ‖m x‖) := by
    refine (hb x).1.trans ?_
    have : ‖z‖ + |A| + M * |Φ| ≤ c₁ * t := by
      simp only [c₁, t]; nlinarith [mul_nonneg hK (norm_nonneg z)]
    nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (m x))]
  -- upper bound for the modulus
  have h2 (x) : t * ‖m x‖ ≤ c₂ := by
    have h0 := norm_nonneg (m x)
    rcases le_total t (2 * (1 + K)) with h | h
    · have := mul_le_mul h (hmΦ x) h0 (by positivity)
      linarith
    · have h3 := (hb x).2
      have h4 : t ≤ 4 * (‖z‖ - |A| - M * |Φ|) := by simp only [t, K] at h ⊢; linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 h0]
  obtain ⟨h3, h4⟩ := im_comparable hS hp hm ht hc₁ (by linarith) h1 h2 x
  have hr : 0 ≤ ∫ y, (m y).im ∂π := integral_nonneg hm.im_nonneg
  have hv := hm.im_nonneg x
  have h0 : 0 ≤ t * ‖m x‖ := by positivity
  refine ⟨(h1 x).trans (mul_le_mul_of_nonneg_right (by linarith) h0), (h2 x).trans (by linarith),
    h4.trans (mul_le_mul_of_nonneg_right ?_ hv), h3.trans (mul_le_mul_of_nonneg_right ?_ hr)⟩
  · linarith [show 0 ≤ c₂ ^ 4 * (M : ℝ) ^ 2 by positivity]
  · linarith

end Comparison

end QVE

end
