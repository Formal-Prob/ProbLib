/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Calculus of bounds for `Lᵖ` norms

Sums and products of functions whose `Lᵖ` norms are bounded by explicit real numbers. A finite bound
for `eLpNorm` contains the almost everywhere strong measurability of the function.
At positive integer exponents we identify powers of the real norm with absolute moments.
For products the exponent is halved from `2 * (2 * p)` to `2 * p`, the
form in which the bounds for linear and quadratic forms in `ProbLib.Probability.Concentration` are
stated.

## Main statements

* `MeasureTheory.eLpNorm_add_le_ofReal`, `MeasureTheory.eLpNorm_sum_le_ofReal`: sums.
* `MeasureTheory.eLpNorm_mul_le_ofReal`: products.
* `MeasureTheory.eLpNorm_sub_integral_le`: centring.
* `MeasureTheory.aestronglyMeasurable_of_eLpNorm_le`, `MeasureTheory.memLp_of_eLpNorm_le`:
  measurability and membership in `Lᵖ`.
* `MeasureTheory.eLpNorm_natCast_le_of_integral_norm_pow_le`: bounds on `∫ ‖f‖ ^ p`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι E 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [NormedRing 𝕜] {q : ℝ≥0∞}

/-- The norm of a sum of two functions. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:lp-add-bound"
  (title := /-- Bound for a sum -/)
  (statement := /-- If $q\ge1$, $\|f\|_q\le a$ and $\|g\|_q\le b$ with $a,b\ge0$, then $\|f+g\|_q\le a+b$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_add_le_ofReal (hq : 1 ≤ q) {f g : Ω → E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f q P ≤ ENNReal.ofReal a) (hg : eLpNorm g q P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ f ω + g ω) q P ≤ ENNReal.ofReal (a + b) :=
  (eLpNorm_add_le hq).trans ((add_le_add hf hg).trans_eq (ENNReal.ofReal_add ha hb).symm)

/-- The norm of a finite sum of functions. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:lp-sum-bound"
  (title := /-- Bound for a finite sum -/)
  (statement := /-- If $q\ge1$ and $\|f_i\|_q\le a_i$ with $a_i\ge0$ for the finitely many indices $i\in s$, then $\bigl\|\sum_{i\in s}f_i\bigr\|_q\le\sum_{i\in s}a_i$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_sum_le_ofReal (hq : 1 ≤ q) {s : Finset ι} {f : ι → Ω → E} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, eLpNorm (f i) q P ≤ ENNReal.ofReal (a i)) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) q P ≤ ENNReal.ofReal (∑ i ∈ s, a i) := by
  rw [ENNReal.ofReal_sum_of_nonneg ha, show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i by ext; simp]
  exact (eLpNorm_sum_le hq).trans (Finset.sum_le_sum hf)

/-- The norm of a constant function on a probability space. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:lp-const-bound"
  (title := /-- Bound for a constant -/)
  (statement := /-- On a probability space, if $q\ne0$ and $|c|\le b$, then the constant function $c$ satisfies $\|c\|_q\le b$. -/)
  (proof := /-- $\|c\|_q=|c|$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_const_le_ofReal [IsProbabilityMeasure P] (hq : q ≠ 0) {c : E} {b : ℝ}
    (h : ‖c‖ ≤ b) : eLpNorm (fun _ : Ω ↦ c) q P ≤ ENNReal.ofReal b := by
  rw [eLpNorm_const _ hq (NeZero.ne P), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- The norm of a product of two functions, by the Cauchy–Schwarz inequality. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:lp-mul-bound"
  (title := /-- Bound for a product -/)
  (statement := /-- If $p\ge1$ is an integer, $\|f\|_{4p}\le a$ and $\|g\|_{4p}\le b$ with $a\ge0$, then $\|fg\|_{2p}\le ab$. -/)
  (proof := /-- Hölder's inequality. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_mul_le_ofReal {p : ℕ} (hp : p ≠ 0) {f g : Ω → 𝕜} {a b : ℝ} (ha : 0 ≤ a)
    (hf : eLpNorm f ↑(2 * (2 * p)) P ≤ ENNReal.ofReal a)
    (hg : eLpNorm g ↑(2 * (2 * p)) P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ f ω * g ω) ↑(2 * p) P ≤ ENNReal.ofReal (a * b) := by
  have : ENNReal.HolderTriple ↑(2 * (2 * p)) ↑(2 * (2 * p)) ↑(2 * p) := ⟨by
    have h : ((2 * (2 * p) : ℕ) : ℝ≥0∞)⁻¹ = 2⁻¹ * ((2 * p : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_mul 2 (2 * p), Nat.cast_ofNat, ENNReal.mul_inv (by simp) (by simp)]
    rw [h, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ↑(2 * (2 * p))) (q := ↑(2 * (2 * p)))
    (by simp [Nat.pos_of_ne_zero hp])).trans (mul_le_mul' hf hg)

/-- A function whose `Lᵖ` norm is bounded by a real number is measurable, since the norm of a
function that is not measurable is infinite. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:measurable-of-norm-bound"
  (title := /-- Finite norms and measurability -/)
  (statement := /-- If $\|f\|_q\le c$ for a real number $c$, then $f$ is measurable up to a null set. This includes $q=0$. -/)
  (proof := /-- By convention the norm of a function that is not measurable is infinite. -/)
  (latexEnv := "lemma")]
theorem aestronglyMeasurable_of_eLpNorm_le {f : Ω → E} {c : ℝ}
    (h : eLpNorm f q P ≤ ENNReal.ofReal c) : AEStronglyMeasurable f P :=
  aestronglyMeasurable_of_eLpNorm_lt_top (h.trans_lt ENNReal.ofReal_lt_top)

/-- A function whose `Lᵖ` norm is bounded by a real number is almost everywhere measurable for the
Borel sets of its codomain. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:ae-measurable-of-norm-bound"
  (title := /-- Finite norms and Borel measurability -/)
  (statement := /-- If $f$ has values in a normed space with its Borel sets and $\|f\|_q\le c$ for a real number $c$, then $f$ agrees with a measurable function almost everywhere. -/)
  (proof := /-- \cref{lem:measurable-of-norm-bound}. -/)
  (latexEnv := "lemma")]
theorem aemeasurable_of_eLpNorm_le [MeasurableSpace E] [BorelSpace E] {f : Ω → E} {c : ℝ}
    (h : eLpNorm f q P ≤ ENNReal.ofReal c) : AEMeasurable f P :=
  (aestronglyMeasurable_of_eLpNorm_le h).aemeasurable

/-- For `q ≠ 0` a function whose `Lᵖ` norm is bounded by a real number is in `Lᵖ`. For `q = 0` this
fails on infinite measure spaces, since `MemLp f 0` asks for a support of finite measure. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:memlp-of-bound"
  (title := /-- Finite norms -/)
  (statement := /-- If $q\ne0$ and $\|f\|_q\le c$ for a real number $c$, then $f\in L^q$. -/)
  (proof := /-- Definition of $L^q$. -/)
  (latexEnv := "lemma")]
theorem memLp_of_eLpNorm_le {f : Ω → E} {c : ℝ} (hq : q ≠ 0)
    (h : eLpNorm f q P ≤ ENNReal.ofReal c) :
    MemLp f q P :=
  (memLp_iff_eLpNorm_of_ne_zero hq).2 (h.trans_lt ENNReal.ofReal_lt_top)

/-- Centring at most doubles the `Lᵖ` norm on a probability space, for `p ≥ 1`. -/
-- leanbrowse: supporting = bounds for norms
@[blueprint "lem:lp-centring"
  (title := /-- Centring in the norm of $L^p$ -/)
  (statement := /-- Let $P$ be a probability measure, $q\ge1$, and $f$ a function with values in a real normed space that is measurable up to a null set. Then $\|f-\int f\,dP\|_q\le2\|f\|_q$. -/)
  (proof := /-- Use the triangle inequality and $\|\int f\,dP\|\le\|f\|_1\le\|f\|_q$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_sub_integral_le [NormedSpace ℝ E] [IsProbabilityMeasure P] (hq : 1 ≤ q)
    {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    eLpNorm (fun ω ↦ f ω - ∫ x, f x ∂P) q P ≤ 2 * eLpNorm f q P := by
  refine (eLpNorm_sub_le hq).trans ?_
  rw [two_mul, eLpNorm_const _ (one_pos.trans_le hq).ne' (NeZero.ne P)]
  simp only [measure_univ, ENNReal.one_rpow, mul_one]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm f).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hf]
  exact eLpNorm_le_eLpNorm_of_exponent_le hq

/-- Markov's inequality for a function whose `L¹` norm is bounded by a real number. -/
-- leanbrowse: supporting = Markov's inequality
@[blueprint "lem:markov-from-norm"
  (title := /-- Markov's inequality -/)
  (statement := /-- If $\|f\|_1\le K$ with $K\ge0$ and $\delta>0$, then the set where $|f|\ge\delta$ has measure at most $K/\delta$. -/)
  (proof := /-- Markov's inequality. The function is integrable by \cref{lem:memlp-of-bound}. -/)
  (latexEnv := "lemma")]
theorem measureReal_ge_le_of_eLpNorm_one_le {f : Ω → E} {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : eLpNorm f 1 P ≤ ENNReal.ofReal K) : P.real {ω | δ ≤ ‖f ω‖} ≤ K / δ := by
  have h1 := memLp_of_eLpNorm_le one_ne_zero h
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ norm_nonneg (f ω))
    (memLp_one_iff_integrable.1 h1).norm δ
  rw [le_div_iff₀ hδ, mul_comm]
  refine h2.trans ?_
  rw [integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK h

/-- The `p`-th power of the `Lᵖ` norm for a natural exponent. -/
-- leanbrowse: supporting = norms with natural exponents
@[blueprint "lem:elpnorm-pow-nat"
  (title := /-- Norms with natural exponents -/)
  (statement := /-- For an integer $p\ge1$ and measurable $f$ one has $\|f\|_p^p=\int|f|^p$. -/)
  (proof := /-- Definition of the norm. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_natCast_pow_eq_lintegral {p : ℕ} (hp : p ≠ 0) {f : Ω → E}
    (hf : AEStronglyMeasurable f P) : eLpNorm f p P ^ p = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := p) (Nat.cast_ne_zero.2 hp) hf

/-- A bound for the `p`-th absolute moment in terms of the `p`-th power of a scale `s` gives a bound
for the `Lᵖ` norm. -/
@[blueprint "lem:elpnorm-of-moment"
  (title := /-- From moments to norms -/)
  (statement := /-- Let $p\ge1$ be an integer and $s\ge0$. If $\mathbb E|f|^p\le Cs^p$, the moment being finite, then $\|f\|_p\le\max(C,1)\,s$. -/)
  (proof := /-- By \cref{lem:elpnorm-pow-nat} $\|f\|_p^p\le Cs^p$, and $C\le\max(C,1)^p$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_natCast_le_of_integral_norm_pow_le {f : Ω → E} (hf : AEStronglyMeasurable f P)
    {p : ℕ} (hp : p ≠ 0) (hi : Integrable (fun ω ↦ ‖f ω‖ ^ p) P) {C s : ℝ} (hs : 0 ≤ s)
    (h : ∫ ω, ‖f ω‖ ^ p ∂P ≤ C * s ^ p) : eLpNorm f p P ≤ ENNReal.ofReal (max C 1 * s) := by
  have h1 : eLpNorm f p P ^ p = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂P) := by
    rw [eLpNorm_natCast_pow_eq_lintegral hp hf,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (ENNReal.pow_le_pow_left_iff hp).1 ?_
  rw [h1, ← ENNReal.ofReal_pow (by positivity), mul_pow]
  refine ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact (le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) hp)

/-- An absolute moment is the corresponding power of the real norm. -/
-- leanbrowse: supporting = moment conversion
@[blueprint "lem:moment-norm"
  (title := /-- Absolute moments -/)
  (statement := /-- For $f\in L^p$ and integer $p>0$, $\int\|f\|^p=\|f\|_p^p$. -/)
  (proof := /-- Take real values in \cref{lem:elpnorm-pow-nat}. -/)
  (latexEnv := "lemma")]
theorem lpNorm_natCast_pow {p : ℕ} (hp : p ≠ 0) {f : Ω → E}
    (hf : MemLp f p P) :
    lpNorm f p P ^ p = ∫ ω, ‖f ω‖ ^ p ∂P := by
  rw [← toReal_eLpNorm, ← ENNReal.toReal_pow,
    eLpNorm_natCast_pow_eq_lintegral hp hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      (f := fun ω ↦ ‖f ω‖ ^ p) (hf.aestronglyMeasurable.norm.pow p)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end MeasureTheory

end
