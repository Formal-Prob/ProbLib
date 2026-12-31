/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.DeformedStability

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.Gaussian.EigenvalueConcentration
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Spectral.ResolventEnergy
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.WeakQUE

/-!
# Concentration of the quadratic forms of one eigenvector

Let `H = diagonal V + √t U` with `V` regular near `E₀` and `U` a GUE or GOE matrix, and let `|w a| ≤ 1`.
For a unit eigenvector `v` of `H` with eigenvalue `λ` near `E₀`, the sum `∑ a, w a * |v a| ^ 2` is close
to a deterministic function `c(λ)`. The eigenvalue with a given label is concentrated on the scale
`√(t / N)`, so a deterministic grid of energies with step `η` suffices. At each energy of the grid weak
quantum unique ergodicity bounds the energy of the weight `w - c`, and the energy bounds the sum.

## Main definitions

* `RandomMatrix.eigenvectorMean`: the deterministic function `c`, as an average of `w`.

## Main statements

* `RandomMatrix.exists_abs_eigenvectorMean_sub_le`: `c` is Lipschitz with constant of order `1 / t`.
* `RandomMatrix.exists_abs_sum_mul_norm_sq_eigenvector_sub_le`: the bound for one eigenvector, with
  free heights and a free window.
* `RandomMatrix.exists_abs_sum_mul_norm_sq_eigenvector_sub_le_rpow`: the bound for powers of `N`.

## Tags

random matrix, eigenvector, quantum unique ergodicity, deformed semicircle law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ComplexConjugate NNReal Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] {V w : n → ℝ} {t : ℝ} {z : ℂ}

/-! ### The deterministic mean -/

/-- The average of the weights `w` with respect to `|M a| ^ 2`, where `M` is the deterministic
approximation of the Green function of `diagonal V + √t U` at `z`. It approximates `∑ a, w a |v a| ^ 2`
for unit eigenvectors `v` with eigenvalue near `z.re`. It is `0` if all `M a` vanish, in particular
for the empty index type. -/
@[blueprint "def:eigenvector-mean"
  (title := /-- Deterministic mean of a quadratic form -/)
  (statement := /-- For $V,w\in\mathbb R^N$, $c(z)=\frac{\sum_a|M_a|^2w_a}{\sum_a|M_a|^2}$ with $M_a=M_a(m(z))$ from \cref{def:deformed-diagonal} and $m(z)$ from \cref{def:deformed-transform}. -/)]
noncomputable def eigenvectorMean (V : n → ℝ) (t : ℝ) (z : ℂ) (w : n → ℝ) : ℝ :=
  (∑ a, ‖deformedDiag V t z (deformedTransform V t z) a‖ ^ 2 * w a) /
    ∑ a, ‖deformedDiag V t z (deformedTransform V t z) a‖ ^ 2

/-- A weighted average is bounded by the largest weight. -/
-- leanbrowse: supporting = size of the mean
@[blueprint "lem:eigenvector-mean-bound"
  (title := /-- Size of the mean -/)
  (statement := /-- If $|w_a|\le1$ for all $a$, then $|c(z)|\le1$, with $c$ from \cref{def:eigenvector-mean}. -/)
  (proof := /-- It is a weighted average. -/)
  (latexEnv := "lemma")]
theorem abs_eigenvectorMean_le (hw : ∀ a, |w a| ≤ 1) : |eigenvectorMean V t z w| ≤ 1 := by
  rw [eigenvectorMean, abs_div, abs_of_nonneg (a := ∑ a, _ ^ 2) (by positivity)]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ ↦ ?_)) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hw a)

/-- The sum of `|M a| ^ 2` is positive. -/
@[blueprint "lem:eigenvector-mean-denominator"
  (title := /-- The denominator of the mean for eigenvectors is positive -/)
  (statement := /-- For $N\ge1$, $t\ge0$ and $\operatorname{Im}z>0$, $\sum_a|M_a|^2>0$ with $M_a=M_a(m(z))$ from \cref{def:deformed-diagonal} and \cref{def:deformed-transform}. -/)
  (proof := /-- $\operatorname{Im}m(z)>0$ by \cref{thm:deformed-solution-exists}, so the denominators of $M_a$ do not vanish. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_sq_deformedDiag_pos [Nonempty n] (V : n → ℝ) (ht : 0 ≤ t) (hz : 0 < z.im) :
    0 < ∑ a, ‖deformedDiag V t z (deformedTransform V t z) a‖ ^ 2 := by
  have hm := (deformedTransform_spec V ht hz).1
  refine Finset.sum_pos (fun a _ ↦ ?_) Finset.univ_nonempty
  have := inv_ne_zero (sub_sub_mul_ne_zero (by positivity : 0 < z.im + t *
    (deformedTransform V t z).im) (V a))
  rw [deformedDiag]
  positivity

/-- The weights `w - c` are orthogonal to `|M| ^ 2`. -/
@[blueprint "lem:eigenvector-mean-orthogonal"
  (title := /-- The centred weight -/)
  (statement := /-- For $N\ge1$, $t\ge0$ and $\operatorname{Im}z>0$, $\sum_a|M_a|^2\frac{w_a-c(z)}2=0$, with $c$ and $M_a$ as in \cref{def:eigenvector-mean}. -/)
  (proof := /-- \cref{lem:eigenvector-mean-denominator}. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_sq_mul_sub_eigenvectorMean [Nonempty n] (ht : 0 ≤ t) (hz : 0 < z.im) :
    ∑ a, ‖deformedDiag V t z (deformedTransform V t z) a‖ ^ 2 *
      ((w a - eigenvectorMean V t z w) / 2) = 0 := by
  have h := (sum_norm_sq_deformedDiag_pos V ht hz).ne'
  simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [eigenvectorMean, mul_div_cancel₀ _ h, sub_self, zero_div]

/-- The mean as a quotient of two averages that are Lipschitz in the spectral parameter. -/
@[blueprint "lem:eigenvector-mean-quotient"
  (title := /-- The mean as a quotient -/)
  (statement := /-- For $N\ge1$, $t\ge0$ and $\operatorname{Im}z>0$, $c(z)\operatorname{Im}m(z)=\operatorname{Im}\frac1N\sum_aw_aM_a$, with $c$ and $M_a$ as in \cref{def:eigenvector-mean} and $m(z)$ from \cref{def:deformed-transform}. -/)
  (proof := /-- By \cref{lem:deformed-average-im,lem:deformed-diagonal-im} both sides are $(\operatorname{Im}z+t\operatorname{Im}m)\frac1N\sum_a|M_a|^2w_a$; use \cref{thm:deformed-solution-exists,lem:eigenvector-mean-denominator}. -/)
  (latexEnv := "lemma")]
private theorem eigenvectorMean_mul_im [Nonempty n] (ht : 0 ≤ t) (hz : 0 < z.im) :
    eigenvectorMean V t z w * (deformedTransform V t z).im = ((Fintype.card n : ℂ)⁻¹ *
      ∑ a, (w a : ℂ) * deformedDiag V t z (deformedTransform V t z) a).im := by
  have h := (sum_norm_sq_deformedDiag_pos V ht hz).ne'
  have h₁ := congrArg Complex.im (deformedTransform_spec V ht hz).2
  rw [im_average_deformedDiag] at h₁
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  set m := deformedTransform V t z
  have h₂ : ∑ a, ((w a : ℂ) * deformedDiag V t z m a).im =
      (z.im + t * m.im) * ∑ a, ‖deformedDiag V t z m a‖ ^ 2 * w a := by
    simp only [Complex.im_ofReal_mul, im_deformedDiag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h₂]
  calc _ = eigenvectorMean V t z w * ((z.im + t * m.im) *
        ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) := by rw [h₁]
    _ = _ := by
        rw [show eigenvectorMean V t z w = (∑ a, ‖deformedDiag V t z m a‖ ^ 2 * w a) /
          ∑ a, ‖deformedDiag V t z m a‖ ^ 2 from rfl]
        field_simp

/-- **The mean depends slowly on the energy.** For data `V` that are regular near `E₀` the mean
`eigenvectorMean V t (E + iη) w` is Lipschitz in `E` with constant `L / t`. -/
-- leanbrowse: supporting = lipschitz bound for the mean
@[blueprint "lem:eigenvector-mean-lipschitz"
  (title := /-- The mean depends slowly on the energy -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,L>0$ such that the following holds. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, $0<t\le c_1$, $t^2\le c_1\eta$, $\eta>0$, $\ell\le\eta\le c_1$ and $|w_a|\le1$. Then $|c(E+\mathrm i\eta)-c(E^\prime+\mathrm i\eta)|\le\frac Lt|E-E^\prime|$ for $|E-E_0|,|E^\prime-E_0|\le c_1$, with $c$ from \cref{def:eigenvector-mean}. -/)
  (proof := /-- In \cref{lem:eigenvector-mean-quotient} the averages depend on $E$ with constant $\frac1{st}$, by \cref{lem:deformed-transform-lipschitz,thm:deformed-stability,thm:deformed-solution-exists}, where $s$ bounds the stability factor below, and $\operatorname{Im}m$ is bounded below. Use \cref{lem:eigenvector-mean-bound}. -/)
  (latexEnv := "lemma")]
theorem exists_abs_eigenvectorMean_sub_le.{u} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ L > 0, ∀ {n : Type u} [Fintype n] [Nonempty n] {V w : n → ℝ} {E₀ ℓ t η E E' : ℝ},
      IsRegularNear V E₀ c₀ c C ℓ → 0 < t → t ≤ c₁ → t ^ 2 ≤ c₁ * η → 0 < η → ℓ ≤ η → η ≤ c₁ →
      |E - E₀| ≤ c₁ → |E' - E₀| ≤ c₁ → (∀ a, |w a| ≤ 1) →
      |eigenvectorMean V t ⟨E, η⟩ w - eigenvectorMean V t ⟨E', η⟩ w| ≤ L / t * |E - E'| := by
  obtain ⟨c₁, hc₁, _, _, C₁, hC₁, hb⟩ := exists_deformed_stability.{u} hc₀ hc hC
  have hs : 0 < C₁⁻¹ := by positivity
  set s := C₁⁻¹
  refine ⟨c₁, hc₁, 2 / (c * s), by positivity, ?_⟩
  intro n _ _ V w E₀ ℓ t η E E' hV ht ht₁ ht₂ hη hℓ hη₁ hE hE' hw
  set m := deformedTransform V t ⟨E, η⟩ with hmd
  set m' := deformedTransform V t ⟨E', η⟩ with hmd'
  obtain ⟨hm, he⟩ := deformedTransform_spec V ht.le (z := ⟨E, η⟩) hη
  obtain ⟨hm', he'⟩ := deformedTransform_spec V ht.le (z := ⟨E', η⟩) hη
  obtain ⟨h₁, -, hf, -⟩ := (hb V E₀ ℓ t ⟨E, η⟩ hV ht.le ht₁ ht₂ hη hℓ hη₁ hE).2 m hm he
  have hdiff {β : n → ℝ} (hβ : ∀ a, |β a| ≤ 1) :
      |((Fintype.card n : ℂ)⁻¹ * ∑ a, (β a : ℂ) * deformedDiag V t ⟨E', η⟩ m' a).im -
        ((Fintype.card n : ℂ)⁻¹ * ∑ a, (β a : ℂ) * deformedDiag V t ⟨E, η⟩ m a).im| ≤
          |E - E'| / (s * t) := by
    have h := norm_average_deformedDiag_sub_le hs ht hη hη hm hm' he he' hf
      (β := fun a ↦ (β a : ℂ)) fun a ↦ by rw [Complex.norm_real]; exact hβ a
    rw [← Complex.sub_im, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (Complex.abs_im_le_norm _).trans (h.trans_eq ?_)
    rw [show (⟨E', η⟩ - ⟨E, η⟩ : ℂ) = ((E' - E : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have d₁ := hdiff hw
  have d₂ := hdiff (β := 1) (by simp)
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at d₂
  rw [he, he'] at d₂
  rw [← eigenvectorMean_mul_im ht.le (z := ⟨E, η⟩) hη,
    ← eigenvectorMean_mul_im ht.le (z := ⟨E', η⟩) hη] at d₁
  set q := eigenvectorMean V t ⟨E, η⟩ w
  set q' := eigenvectorMean V t ⟨E', η⟩ w
  have hq' : |q'| ≤ 1 := abs_eigenvectorMean_le hw
  have key : |q - q'| * m.im ≤ 2 * (|E - E'| / (s * t)) := by
    rw [← abs_of_pos hm, ← abs_mul,
      show (q - q') * m.im = -(q' * m'.im - q * m.im) + q' * (m'.im - m.im) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, two_mul]
    exact add_le_add d₁ ((mul_le_of_le_one_left (abs_nonneg _) hq').trans d₂)
  calc |q - q'| ≤ 2 * (|E - E'| / (s * t)) / c := by
        rw [le_div_iff₀ hc]; exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans key
    _ = _ := by field_simp

variable [DecidableEq n]

/-! ### Eigenvectors and the energy -/

/-- The deviation of a quadratic form from a number `q`, in terms of the energy of `(w - q) / 2`. -/
@[blueprint "lem:eigenvector-energy-centred"
  (title := /-- Deviation from a number -/)
  (statement := /-- In the situation of \cref{lem:eigenvector-energy} let $w\in\mathbb R^N$ and $q\in\mathbb R$. Then $\big(\sum_aw_a|v_a|^2-q\big)^2\le16N\eta^2\mathcal E$, where $\mathcal E$ from \cref{def:resolvent-energy} is the energy of $\frac12(w-q)$. -/)
  (proof := /-- \cref{lem:eigenvector-energy} for $\alpha=\frac12(w-q)$, since $\sum_a|v_a|^2=1$. -/)
  (latexEnv := "lemma")]
private theorem sq_sum_mul_norm_sq_sub_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hz : 0 < z.im) {μ : ℝ} (hμ : |μ - z.re| ≤ z.im) {v : n → ℂ} (hv : H *ᵥ v = (μ : ℂ) • v)
    (hv1 : ∑ a, ‖v a‖ ^ 2 = 1) (w : n → ℝ) (q : ℝ) :
    (∑ a, w a * ‖v a‖ ^ 2 - q) ^ 2 ≤ 16 * Fintype.card n * z.im ^ 2 *
      resolventEnergy (fun a ↦ (((w a - q) / 2 : ℝ) : ℂ)) z H := by
  have h := norm_sum_mul_norm_sq_eigenvector_sq_le hH hz hμ hv hv1
    fun a ↦ (((w a - q) / 2 : ℝ) : ℂ)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum] at h
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have e : ∑ a, w a * ‖v a‖ ^ 2 - q = 2 * ∑ a, (w a - q) / 2 * ‖v a‖ ^ 2 := by
    rw [Finset.mul_sum]
    nth_rw 1 [← mul_one q, ← hv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [e, mul_pow]
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Matrix n n ℂ}

/-- Concentration of one eigenvalue, with the parameters of `√t U`. -/
@[blueprint "lem:deformed-eigenvalue-tail"
  (title := /-- Tail of one eigenvalue -/)
  (statement := /-- Let $D$ be Hermitian and $X$ a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, $|t_{ab}|\le t/N$, $t>0$. For $\rho\ge0$, $\mathbb P(|\lambda_k(D+X)-\mathbb E\lambda_k(D+X)|>\rho)\le2\exp(-\frac{N\rho^2}{4t})$. -/)
  (proof := /-- \cref{thm:sorted-eigenvalue-concentration} with $\sigma=\frac{2t}N$. -/)
  (latexEnv := "lemma")]
private theorem measureReal_lt_abs_sub_le_exp [Nonempty n] {τ D : Matrix n n ℂ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 < t)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (hD : D.IsHermitian) (k : Fin (Fintype.card n))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω | ρ < |(D + X ω).sortedEigenvalues k - ∫ ω', (D + X ω').sortedEigenvalues k ∂P|} ≤
      2 * Real.exp (-(Fintype.card n * ρ ^ 2 / (4 * t))) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hσ : ((2 * (t / Fintype.card n)).toNNReal : ℝ) = 2 * (t / Fintype.card n) :=
    Real.coe_toNNReal _ (by positivity)
  refine (hX.measureReal_lt_abs_sortedEigenvalues_sub_le hD
    (σ := (2 * (t / Fintype.card n)).toNNReal) (fun a b ↦ ?_) k hρ).trans_eq ?_
  · rw [hσ, abs_of_nonneg (div_nonneg ht.le hN.le), two_mul]
    exact add_le_add le_rfl (hτ a b)
  · rw [hσ]
    congr 2
    field_simp
    ring

omit [DecidableEq n] in
/-- The trivial bound, used on the exceptional event. -/
@[blueprint "lem:eigenvector-trivial-bound"
  (title := /-- Trivial bound for eigenvectors -/)
  (statement := /-- If $\sum_a|v_a|^2=1$ and $|w_a|\le1$, then $|\sum_aw_a|v_a|^2-c(z)|\le2$, with $c$ from \cref{def:eigenvector-mean}. -/)
  (proof := /-- \cref{lem:eigenvector-mean-bound}. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_eigenvectorMean_le_two {v : n → ℂ} (hv1 : ∑ a, ‖v a‖ ^ 2 = 1)
    (hw : ∀ a, |w a| ≤ 1) : |∑ a, w a * ‖v a‖ ^ 2 - eigenvectorMean V t z w| ≤ 2 := by
  have h : |∑ a, w a * ‖v a‖ ^ 2| ≤ 1 := by
    rw [← hv1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v a‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) (hw a)
  exact (abs_sub _ _).trans (by linarith [abs_eigenvectorMean_le (V := V) (t := t) (z := z) hw])

/-- An eigenvector with eigenvalue in the window is controlled by the energy at one of the points of the
grid. -/
@[blueprint "lem:eigenvector-energy-grid"
  (title := /-- Energies on the grid control the eigenvector -/)
  (statement := /-- Let $H$ be Hermitian, $Hv=\mu v$, $\sum_a|v_a|^2=1$, $|\mu-e|\le\rho$, $\eta>0$, and let $q$ be a real function. There is an integer $j$ with $|j|\le\lceil\rho/\eta\rceil$ such that $x=e+j\eta$ satisfies $|\mu-x|\le\eta$ and $\big(\sum_aw_a|v_a|^2-q(x)\big)^2\le16N\eta^2\mathcal E$, where $\mathcal E$ from \cref{def:resolvent-energy} is the energy of $\frac12(w-q(x))$ at $x+\mathrm i\eta$. -/)
  (proof := /-- \cref{lem:energy-grid-point,lem:eigenvector-energy-centred}. -/)
  (latexEnv := "lemma")]
private theorem exists_grid_sq_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {μ e ρ η : ℝ} (hη : 0 < η) (hμ : |μ - e| ≤ ρ) {v : n → ℂ} (hv : H *ᵥ v = (μ : ℂ) • v)
    (hv1 : ∑ a, ‖v a‖ ^ 2 = 1) (w : n → ℝ) (q : ℝ → ℝ) :
    ∃ j ∈ Finset.Icc (-⌈ρ / η⌉) ⌈ρ / η⌉, |μ - (e + j * η)| ≤ η ∧
      (∑ a, w a * ‖v a‖ ^ 2 - q (e + j * η)) ^ 2 ≤ 16 * Fintype.card n * η ^ 2 *
        resolventEnergy (fun a ↦ (((w a - q (e + j * η)) / 2 : ℝ) : ℂ)) ⟨e + j * η, η⟩ H := by
  obtain ⟨j, hj, hj'⟩ := Real.exists_abs_sub_grid_le hη hμ
  exact ⟨j, hj, hj', sq_sum_mul_norm_sq_sub_le (z := ⟨e + j * η, η⟩) hH hη hj' hv hv1 w _⟩

/-- **Concentration of the quadratic forms of one eigenvector.** Let `H = diagonal V + √t U` with `V`
regular near `E₀` down to the scale `ℓ` and `U` a GUE or GOE matrix, let `λ k` be an ordered eigenvalue
of `H` and let `|w a| ≤ 1`. There is a random variable `Θ` with
`|∑ a, w a |v a| ^ 2 - c(λ k)| ≤ Θ` for every unit eigenvector `v` of `H` for `λ k`, also if `λ k` is a
multiple eigenvalue. Here `c(E) = eigenvectorMean V t (E + iη) w` is Lipschitz in `E`. The height `η`
and the half-width `ρ` of the window around `𝔼 λ k` are free. -/
@[blueprint "thm:eigenvector-concentration"
  (title := /-- Concentration for one eigenvector -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,L>0$, and for every $r\ge1$ a constant $K$, such that the following holds for all $N$. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, let $|w_a|\le1$, $H=\operatorname{diag}(V)+\sqrt tU$, and let $\lambda_k$ be an ordered eigenvalue of $H$, \cref{def:sorted-eigenvalues}. Suppose $0<t\le c_1$, $t^2\le c_1\eta_0$, $t\le N^2\eta_0^3$, $N\le(N\eta_0)^r$, $\eta_0>0$, $\ell\le\eta_0$, $4\eta_0\le\eta\le c_1$, $\rho\ge0$ and $|\mathbb E\lambda_k-E_0|+\rho+\eta\le c_1$. Write $c(E)$ for the mean at $E+\mathrm i\eta$ from \cref{def:eigenvector-mean}. Then $|c(E)-c(E^\prime)|\le\frac Lt|E-E^\prime|$ for $|E-E_0|,|E^\prime-E_0|\le c_1$, and there is a random variable $\Theta\ge0$ with $$\mathbb E\Theta\le K\Big(\frac{N\eta(\rho+\eta)}t\Big)^{1/2}+\frac{L\eta}t+4\exp\Big(-\frac{N\rho^2}{4t}\Big)$$ such that $|\sum_aw_a|v_a|^2-c(\lambda_k)|\le\Theta$ for every unit vector $v$ with $Hv=\lambda_kv$. -/)
  (proof := /-- The Lipschitz bound is \cref{lem:eigenvector-mean-lipschitz}. Take the grid $x_j=\mathbb E\lambda_k+j\eta$, $|j|\le\lceil\rho/\eta\rceil$, of \cref{lem:energy-grid-size}. At each $x_j$ the energy of $\frac12(w-c(x_j))$ has expectation at most $K/t$, by \cref{thm:weak-que,lem:eigenvector-mean-orthogonal,lem:eigenvector-mean-bound}. The sum $Z$ of these energies, times $16N\eta^2$, has expectation at most a constant times $\frac{N\eta(\rho+\eta)}t$, \cref{lem:expectation-sum-common-bound}. Apply \cref{lem:measurable-square-root-bound} to $Z$, $d=\frac{L\eta}t$ and the event $|\lambda_k-\mathbb E\lambda_k|>\rho$, whose probability is bounded in \cref{lem:deformed-eigenvalue-tail}. On this event use \cref{lem:eigenvector-trivial-bound}, and outside it \cref{lem:eigenvector-energy-grid}. See also \cref{lem:gaussian-ensemble-sqrt-smul,lem:real-diagonal-adjoint,lem:resolvent-energy-nonneg,lem:resolvent-energy-measurable,cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "theorem")]
theorem exists_abs_sum_mul_norm_sq_eigenvector_sub_le.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ L > 0, ∀ r : ℕ, r ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ}
      {V w : n → ℝ} {E₀ ℓ t η₀ η ρ β : ℝ} (k : Fin (Fintype.card n)),
      IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      0 < t → t ≤ c₁ → t ^ 2 ≤ c₁ * η₀ → t ≤ Fintype.card n ^ 2 * η₀ ^ 3 →
      Fintype.card n ≤ (Fintype.card n * η₀) ^ r → 0 < η₀ → ℓ ≤ η₀ → 4 * η₀ ≤ η → η ≤ c₁ →
      0 ≤ ρ → (∀ a, |w a| ≤ 1) →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      let mean := fun E : ℝ ↦ eigenvectorMean V t ⟨E, η⟩ w
      |∫ ω, (H ω).sortedEigenvalues k ∂P - E₀| + ρ + η ≤ c₁ →
      (∀ E E', |E - E₀| ≤ c₁ → |E' - E₀| ≤ c₁ → |mean E - mean E'| ≤ L / t * |E - E'|) ∧
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ ω, 0 ≤ Θ ω) ∧ Integrable Θ P ∧
        ∫ ω, Θ ω ∂P ≤ K * √(Fintype.card n * η * (ρ + η) / t) + L * (η / t) +
          4 * Real.exp (-(Fintype.card n * ρ ^ 2 / (4 * t))) ∧
        ∀ ω (v : n → ℂ), H ω *ᵥ v = ((H ω).sortedEigenvalues k : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
          |∑ a, w a * ‖v a‖ ^ 2 - mean ((H ω).sortedEigenvalues k)| ≤ Θ ω := by
  obtain ⟨d₁, hd₁, hQ⟩ := exists_integral_resolventEnergy_le.{u, v} hc₀ hc hC
  obtain ⟨d₂, hd₂, L, hL, hlip⟩ := exists_abs_eigenvectorMean_sub_le.{u} hc₀ hc hC
  refine ⟨min d₁ d₂, by positivity, L, hL, fun r hr ↦ ?_⟩
  obtain ⟨K, hK, hQ⟩ := hQ r hr
  refine ⟨√(48 * K), by positivity, ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ ℓ t η₀ η ρ _ k hU hV ht ht₁ ht₂ htη hNr hη₀ hℓ hη hη₁ hρ hw H mean hE
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hη0 : 0 < η := by linarith
  obtain ⟨m₁, m₂⟩ := And.intro (min_le_left d₁ d₂) (min_le_right d₁ d₂)
  have hmean (E E' : ℝ) (h : |E - E₀| ≤ min d₁ d₂) (h' : |E' - E₀| ≤ min d₁ d₂) :
      |mean E - mean E'| ≤ L / t * |E - E'| :=
    hlip hV ht (ht₁.trans m₂) (ht₂.trans (by gcongr; linarith)) hη0 (by linarith)
      (hη₁.trans m₂) (h.trans m₂) (h'.trans m₂) hw
  refine ⟨hmean, ?_⟩
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  have := hX.isProbabilityMeasure
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hHm : Measurable H := (Measurable.of_eval_matrix _ hX.measurable).const_add _
  set e := ∫ ω, (H ω).sortedEigenvalues k ∂P
  set J := Finset.Icc (-⌈ρ / η⌉) ⌈ρ / η⌉
  obtain ⟨hJ, hJc⟩ := Real.grid_bounds hη0 hρ
  -- The energies at the points of the grid.
  let Y : ℤ → Ω → ℝ := fun j ω ↦ resolventEnergy
    (fun a ↦ (((w a - mean (e + j * η)) / 2 : ℝ) : ℂ)) ⟨e + j * η, η⟩ (H ω)
  have hE' {j : ℤ} (hj : j ∈ J) : |e + j * η - E₀| ≤ min d₁ d₂ := by
    rw [add_sub_right_comm]; exact (abs_add_le _ _).trans (by linarith [hJ j hj])
  have hY (j : ℤ) (hj : j ∈ J) : Integrable (Y j) P ∧ ∫ ω, Y j ω ∂P ≤ K / t :=
    hQ hU hV ht (ht₁.trans m₁) (ht₂.trans (by gcongr)) htη hNr hη₀ hℓ hη (hη₁.trans m₁)
      ((hE' hj).trans m₁) (fun a ↦ by
        rw [abs_div, abs_two, div_le_one two_pos]
        linarith [abs_sub (w a) (mean (e + j * η)), hw a,
          abs_eigenvectorMean_le (V := V) (t := t) (z := ⟨e + j * η, η⟩) hw])
      (sum_norm_sq_mul_sub_eigenvectorMean ht.le hη0)
  have hY0 (j : ℤ) (ω : Ω) : 0 ≤ Y j ω := resolventEnergy_nonneg _ _ _
  obtain ⟨hYi, hYb⟩ := integral_mul_sum_le (b := 16 * Fintype.card n * η ^ 2) hY (by positivity)
    (by positivity) hJc
  obtain ⟨Θ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_measurable_bound (P := P)
    (Z := fun ω ↦ 16 * Fintype.card n * η ^ 2 * ∑ j ∈ J, Y j ω)
    (S := {ω | ρ < |(H ω).sortedEigenvalues k - e|})
    (B := 48 * K * (Fintype.card n * η * (ρ + η) / t)) (d := L * (η / t))
    ((Finset.measurable_fun_sum _ fun j _ ↦ measurable_resolventEnergy hHm _ _).const_mul _)
    (fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hY0 j ω))
    hYi (by positivity) (hYb.trans_eq (by field_simp; ring))
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((measurable_pi_apply k).comp (measurable_sortedEigenvalues.comp hHm)).sub_const _)))
    (by positivity)
  refine ⟨Θ, h₁, h₂, h₃, h₄.trans ?_, fun ω v hv hv1 ↦ ?_⟩
  · rw [Real.sqrt_mul (by positivity)]
    linarith [measureReal_lt_abs_sub_le_exp hX ht hτ hD k hρ]
  · by_cases h : ρ < |(H ω).sortedEigenvalues k - e|
    · exact (abs_sub_eigenvectorMean_le_two hv1 hw).trans (h₅ ω h)
    · obtain ⟨j, hj, hj', h₇⟩ := exists_grid_sq_le (hD.add (hX.isHermitian ω)) hη0 (not_lt.1 h) hv
        hv1 w mean
      have h₈ := h₆ ω _ (h₇.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hY0 j ω) hj) (by positivity)))
      have h₉ := hmean (e + j * η) ((H ω).sortedEigenvalues k) (hE' hj)
        ((abs_sub_le _ e _).trans (by linarith [not_lt.1 h]))
      refine (abs_sub_le _ (mean (e + j * η)) _).trans ((add_le_add le_rfl (h₉.trans ?_)).trans h₈)
      rw [abs_sub_comm, div_mul_eq_mul_div, mul_div_assoc]
      gcongr

/-! ### Powers of the dimension -/

/-- The hypotheses on the scales `t ≈ x ^ (-1 + δ)` and `η = x ^ (-1 + a δ)` for large dimension. -/
@[blueprint "lem:eigenvector-scales"
  (title := /-- The scales are admissible -/)
  (statement := /-- Let $0<\delta\le\frac12$, $\frac13<a<\frac12$ and $c_1>0$. There is $r\ge1$ such that for large $x$, with $\eta_0=\frac14x^{-1+a\delta}$, all $0<t\le\kappa x^{-1+\delta}$ satisfy $t\le c_1$, $t^2\le c_1\eta_0$, $t\le x^2\eta_0^3$ and $x\le(x\eta_0)^r$. -/)
  (proof := /-- Compare exponents with \cref{lem:smaller-power-negligible}. The third claim needs $\delta<3a\delta$, and the last one $ra\delta>1$. -/)
  (latexEnv := "lemma")]
private theorem eventually_scales {κ δ a c₁ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (ha : 1 / 3 < a) (ha' : a < 1 / 2) (hc : 0 < c₁) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ᶠ x : ℝ in atTop, ∀ t, 0 < t → t ≤ κ * x ^ (-1 + δ) →
      t ≤ c₁ ∧ t ^ 2 ≤ c₁ * (x ^ (-1 + a * δ) / 4) ∧ t ≤ x ^ 2 * (x ^ (-1 + a * δ) / 4) ^ 3 ∧
        x ≤ (x * (x ^ (-1 + a * δ) / 4)) ^ r := by
  have haδ : 0 < a * δ := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (a * δ))
  have hr0 : 0 < r := by exact_mod_cast (by positivity : 0 < 1 / (a * δ)).trans hr
  rw [div_lt_iff₀ haδ] at hr
  refine ⟨r, hr0.ne', ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    Real.eventually_mul_rpow_le (by linarith : -1 + δ < 0) (κ / c₁),
    Real.eventually_mul_rpow_le (by linarith : (-1 + δ) * 2 < -1 + a * δ) (4 * κ ^ 2 / c₁),
    Real.eventually_mul_rpow_le (by nlinarith : -1 + δ < 2 + (-1 + a * δ) * 3) (64 * κ),
    Real.eventually_mul_rpow_le (by linarith : 1 < a * δ * r) (4 ^ r)]
    with x h0 h₁ h₂ h₃ h₄ t ht htx
  have hη : 0 < x ^ (-1 + a * δ) := Real.rpow_pos_of_pos h0 _
  refine ⟨htx.trans ?_, ?_, htx.trans ?_, ?_⟩
  · rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hc] at h₁
  · rw [Real.rpow_mul h0.le, Real.rpow_two, div_mul_eq_mul_div, div_le_iff₀ hc] at h₂
    calc t ^ 2 ≤ (κ * x ^ (-1 + δ)) ^ 2 := by gcongr
      _ ≤ _ := by rw [mul_pow]; linarith
  · rw [Real.rpow_add h0 2, Real.rpow_mul h0.le, Real.rpow_two,
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h₃
    rw [div_pow]
    linarith
  · have e : x * x ^ (-1 + a * δ) = x ^ (a * δ) := by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add h0]; congr 1; ring
    rw [Real.rpow_one, Real.rpow_mul h0.le, Real.rpow_natCast] at h₄
    rw [← mul_div_assoc, e, div_pow, le_div_iff₀ (by positivity)]
    linarith

/-- The expected size of the energies at the points of the grid. -/
@[blueprint "lem:eigenvector-grid-term"
  (title := /-- The main term for powers -/)
  (statement := /-- Let $x\ge1$, $\eta=x^{-1+a\delta}$, $\rho^2=x^{2\varepsilon}\frac tx$, $\frac1t\le\kappa x^{1-\delta}$, $\varepsilon=(\frac12-a)\delta-2b$ and $2b\le(1-2a)\delta$. Then $\big(\frac{x\eta(\rho+\eta)}t\big)^{1/2}\le(2\kappa+1)^{1/2}x^{-b}$. -/)
  (proof := /-- $\frac{x\eta^2}t\le\kappa x^{(2a-1)\delta}$, and $\big(\frac{x\eta\rho}t\big)^2=\frac{x\eta^2}tx^{2\varepsilon}\le\kappa x^{-4b}$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_window_le {κ δ a b ε x t η ρ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (h1 : 1 ≤ x)
    (hη : 0 < η) (hinv : 1 / t ≤ κ * x ^ (1 - δ)) (hρ : ρ ^ 2 = x ^ (2 * ε) * (t / x))
    (hη' : η = x ^ (-1 + a * δ)) (hε : ε = (1 / 2 - a) * δ - 2 * b)
    (hb : 2 * b ≤ (1 - 2 * a) * δ) :
    √(x * η * (ρ + η) / t) ≤ √(2 * κ + 1) * x ^ (-b) := by
  have h0 : 0 < x := by linarith
  set q := x ^ (-b)
  have hq : 0 < q := Real.rpow_pos_of_pos h0 _
  have e₁ : x ^ (1 - δ) * (x * η ^ 2) = x ^ ((2 * a - 1) * δ) := by
    rw [hη', ← Real.rpow_two (x ^ _), ← Real.rpow_mul h0.le]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]
    congr 1; ring
  have e₂ : x ^ ((2 * a - 1) * δ) * x ^ (2 * ε) = (q ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast q, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    congr 1; push_cast; rw [hε]; ring
  have h₄ : x * η ^ 2 * (1 / t) ≤ κ * x ^ ((2 * a - 1) * δ) := by
    calc _ ≤ x * η ^ 2 * (κ * x ^ (1 - δ)) := by gcongr
      _ = _ := by rw [← e₁]; ring
  have h₅ : x ^ ((2 * a - 1) * δ) ≤ q ^ 2 := by
    rw [← Real.rpow_natCast q, ← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
  have h₆ : x * η * ρ / t ≤ (κ + 1) * q ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ = x * η ^ 2 * (1 / t) * x ^ (2 * ε) := by
          rw [div_pow, mul_pow _ ρ, hρ]; field_simp
      _ ≤ κ * x ^ ((2 * a - 1) * δ) * x ^ (2 * ε) := by gcongr
      _ = κ * (q ^ 2) ^ 2 := by rw [mul_assoc, e₂]
      _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith
  have h₇ : x * η * (ρ + η) / t ≤ (2 * κ + 1) * q ^ 2 := by
    calc _ = x * η * ρ / t + x * η ^ 2 * (1 / t) := by ring
      _ ≤ (κ + 1) * q ^ 2 + κ * q ^ 2 :=
        add_le_add h₆ (h₄.trans (mul_le_mul_of_nonneg_left h₅ hκ.le))
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt h₇).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]

/-- The size of the terms in the bound, for the half-width `ρ = x ^ ε * √(t / x)` of the window with
`ε = (1 / 2 - a) δ - 2 b`. -/
@[blueprint "lem:eigenvector-window"
  (title := /-- All terms for powers -/)
  (statement := /-- Let $\kappa>0$, $0<\delta\le\frac12$, $\frac13<a$, $0\le b<\frac12(\frac12-a)\delta$ and $c_1>0$. For large $x$ and all $t$ with $\kappa^{-1}x^{-1+\delta}\le t\le\kappa x^{-1+\delta}$ let $\eta=x^{-1+a\delta}$ and $\rho=x^{(1/2-a)\delta-2b}(t/x)^{1/2}$. Then $\rho,\eta\le c_1$, $\big(\frac{x\eta(\rho+\eta)}t\big)^{1/2}\le(2\kappa+1)^{1/2}x^{-b}$, $\frac\eta t\le\kappa x^{-b}$ and $8\exp(-\frac{x\rho^2}{4t})\le x^{-b}$. -/)
  (proof := /-- \cref{lem:smaller-power-negligible,lem:eigenvector-grid-term}; the exponential decays faster than every power. -/)
  (latexEnv := "lemma")]
private theorem eventually_window {κ δ a b c₁ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (ha : 1 / 3 < a) (hb : 0 ≤ b) (hb' : b < (1 / 2 - a) * δ / 2) (hc : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop, ∀ t, 0 < t → x ^ (-1 + δ) ≤ κ * t → t ≤ κ * x ^ (-1 + δ) →
      let η := x ^ (-1 + a * δ)
      let ρ := x ^ ((1 / 2 - a) * δ - 2 * b) * √(t / x)
      ρ ≤ c₁ ∧ η ≤ c₁ ∧ √(x * η * (ρ + η) / t) ≤ √(2 * κ + 1) * x ^ (-b) ∧
        η / t ≤ κ * x ^ (-b) ∧ 8 * Real.exp (-(x * ρ ^ 2 / (4 * t))) ≤ x ^ (-b) := by
  set ε := (1 / 2 - a) * δ - 2 * b with hε
  have hε0 : 0 < ε := by linarith
  have hεδ : ε ≤ 1 / 12 := by nlinarith
  have haδ : 0 < a * δ := by positivity
  have hexp : Tendsto (fun x : ℝ ↦ (x ^ (2 * ε)) ^ (b / (2 * ε)) *
      Real.exp (-(1 / 4) * x ^ (2 * ε))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)).comp
      (tendsto_rpow_atTop (by positivity))
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_mul_rpow_le (by linarith : 2 * ε + (-1 + δ) + -1 < 0) (κ / c₁ ^ 2),
    Real.eventually_mul_rpow_le (by nlinarith : -1 + a * δ < 0) (1 / c₁),
    hexp.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)] with x h1 h₁ h₂ h₃ t ht hxt htx η ρ
  have h0 : 0 < x := by linarith
  have hη : 0 < η := Real.rpow_pos_of_pos h0 _
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ^ 2 = x ^ (2 * ε) * (t / x) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm 2 ε, Real.rpow_mul h0.le, Real.rpow_two]
  have hinv : 1 / t ≤ κ * x ^ (1 - δ) := by
    rw [show 1 - δ = -(-1 + δ) by ring, Real.rpow_neg h0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ ht (Real.rpow_pos_of_pos h0 _), one_mul]
    exact hxt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ hc.le |>.2
    rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_neg_one, Real.rpow_zero, div_mul_eq_mul_div,
      div_le_one (by positivity)] at h₁
    calc ρ ^ 2 ≤ x ^ (2 * ε) * (κ * x ^ (-1 + δ) / x) := by rw [hρ]; gcongr
      _ = κ * (x ^ (2 * ε) * x ^ (-1 + δ) * x⁻¹) := by ring
      _ ≤ _ := h₁
  · rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hc, one_mul] at h₂
  · exact sqrt_window_le hκ ht h1 hη hinv hρ rfl hε (by linarith)
  · calc η / t = 1 / t * η := by ring
      _ ≤ κ * x ^ (1 - δ) * η := by gcongr
      _ = κ * x ^ (1 - δ + (-1 + a * δ)) := by rw [mul_assoc, Real.rpow_add h0]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith)) hκ.le
  · rw [← Real.rpow_mul h0.le, mul_div_cancel₀ _ (by positivity)] at h₃
    rw [show -(x * ρ ^ 2 / (4 * t)) = -(1 / 4) * x ^ (2 * ε) by rw [hρ]; field_simp,
      Real.rpow_neg h0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos h0 _)]
    linarith

/-- If a random variable is close to `E₀` with probability at least `1 / 2`, its centre is close to
`E₀`. -/
@[blueprint "lem:centre-from-half"
  (title := /-- Location of the centre -/)
  (statement := /-- If $\mathbb P(|Y-E_0|\le d)\ge\frac12$ and $\mathbb P(|Y-e|>\rho)<\frac12$, then $|e-E_0|\le d+\rho$. -/)
  (proof := /-- Otherwise the first event is contained in the second. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_half_le [IsFiniteMeasure P] {Y : Ω → ℝ} {e E₀ d ρ : ℝ}
    (h₁ : 1 / 2 ≤ P.real {ω | |Y ω - E₀| ≤ d}) (h₂ : P.real {ω | ρ < |Y ω - e|} < 1 / 2) :
    |e - E₀| ≤ d + ρ := by
  by_contra! h
  refine (h₁.trans (measureReal_mono fun ω hω ↦ ?_)).not_gt h₂
  have hω : |Y ω - E₀| ≤ d := hω
  have := abs_sub_le e (Y ω) E₀
  rw [abs_sub_comm e (Y ω)] at this
  exact (by linarith : ρ < |Y ω - e|)

/-- **Concentration of the quadratic forms of one eigenvector, for powers of the dimension.** Let
`H = diagonal V + √t U` be as in `exists_abs_sum_mul_norm_sq_eigenvector_sub_le`, of dimension `N`, with
`t` comparable to `N ^ (-1 + δ)`. Take the height `η = N ^ (-1 + a δ)` with `1 / 3 < a < 1 / 2`. If the
ordered eigenvalue `λ k` is near `E₀` with probability at least `1 / 2`, then the error `Θ` has
expectation at most `K N ^ (-b)`, for every `b < (1 / 2 - a) δ / 2` and all large `N`. For `a = 0.42`
these are the exponents `b < 0.04 δ`. -/
@[blueprint "thm:eigenvector-concentration-powers"
  (title := /-- Concentration for one eigenvector, powers of the dimension -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,L>0$ such that for $\kappa>0$, $0<\delta\le\frac12$, $\frac13<a<\frac12$ and $0\le b<\frac12(\frac12-a)\delta$ there are $K,N_0$ with the following property for all $N\ge N_0$. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, let $|w_a|\le1$, $H=\operatorname{diag}(V)+\sqrt tU$, and let $\lambda_k$ be an ordered eigenvalue of $H$, \cref{def:sorted-eigenvalues}. Let $\eta=N^{-1+a\delta}$, $4\ell\le\eta$, $\kappa^{-1}N^{-1+\delta}\le t\le\kappa N^{-1+\delta}$ and $\mathbb P(|\lambda_k-E_0|\le c_1)\ge\frac12$. Write $c(E)$ for the mean at $E+\mathrm i\eta$ from \cref{def:eigenvector-mean}. Then $|c(E)-c(E^\prime)|\le\frac Lt|E-E^\prime|$ for $|E-E_0|,|E^\prime-E_0|\le2c_1$, and there is a random variable $\Theta\ge0$ with $\mathbb E\Theta\le KN^{-b}$ such that $|\sum_aw_a|v_a|^2-c(\lambda_k)|\le\Theta$ for every unit vector $v$ with $Hv=\lambda_kv$. -/)
  (proof := /-- \cref{thm:eigenvector-concentration} with $\eta_0=\frac\eta4$ and $\rho=N^{(1/2-a)\delta-2b}(t/N)^{1/2}$. The hypotheses are \cref{lem:eigenvector-scales,lem:eigenvector-window}, and $\mathbb E\lambda_k$ is near $E_0$ by \cref{lem:centre-from-half,lem:deformed-eigenvalue-tail}. See also \cref{lem:gaussian-ensemble-sqrt-smul,lem:real-diagonal-adjoint}. -/)
  (latexEnv := "theorem")]
theorem exists_abs_sum_mul_norm_sq_eigenvector_sub_le_rpow.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ L > 0, ∀ {κ δ a b : ℝ}, 0 < κ → 0 < δ → δ ≤ 1 / 2 → 1 / 3 < a → a < 1 / 2 →
      0 ≤ b → b < (1 / 2 - a) * δ / 2 → ∃ K > 0, ∃ N₀ : ℕ, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
      {U : Ω → Matrix n n ℂ} {V w : n → ℝ} {E₀ ℓ t β : ℝ} (k : Fin (Fintype.card n)),
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      4 * ℓ ≤ (Fintype.card n : ℝ) ^ (-1 + a * δ) →
      (Fintype.card n : ℝ) ^ (-1 + δ) ≤ κ * t → t ≤ κ * (Fintype.card n : ℝ) ^ (-1 + δ) →
      (∀ a, |w a| ≤ 1) →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      let mean := fun E : ℝ ↦ eigenvectorMean V t ⟨E, (Fintype.card n : ℝ) ^ (-1 + a * δ)⟩ w
      1 / 2 ≤ P.real {ω | |(H ω).sortedEigenvalues k - E₀| ≤ c₁} →
      (∀ E E', |E - E₀| ≤ 2 * c₁ → |E' - E₀| ≤ 2 * c₁ → |mean E - mean E'| ≤ L / t * |E - E'|) ∧
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ ω, 0 ≤ Θ ω) ∧ Integrable Θ P ∧
        ∫ ω, Θ ω ∂P ≤ K * (Fintype.card n : ℝ) ^ (-b) ∧
        ∀ ω (v : n → ℂ), H ω *ᵥ v = ((H ω).sortedEigenvalues k : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
          |∑ a, w a * ‖v a‖ ^ 2 - mean ((H ω).sortedEigenvalues k)| ≤ Θ ω := by
  obtain ⟨d, hd, L, hL, h⟩ := exists_abs_sum_mul_norm_sq_eigenvector_sub_le.{u, v} hc₀ hc hC
  refine ⟨d / 4, by positivity, L, hL, ?_⟩
  intro κ δ a b hκ hδ hδ' ha ha' hb hb'
  obtain ⟨r, hr, hs⟩ := eventually_scales (κ := κ) hδ hδ' ha ha' hd
  obtain ⟨K, hK, h⟩ := h r hr
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (1 : ℝ)).and (hs.and (eventually_window hκ hδ hδ' ha hb hb'
      (by positivity : 0 < d / 4)))))
  refine ⟨K * √(2 * κ + 1) + L * κ + 1, by positivity, N₀, ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ ℓ t _ k hn hU hV hℓ hxt htx hw H mean hP
  obtain ⟨h1, hs, hwin⟩ := hN₀ _ hn
  have h0 : (0 : ℝ) < Fintype.card n := by linarith
  have ht : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos h0 _).trans_le hxt) hκ.le
  obtain ⟨s₁, s₂, s₃, s₄⟩ := hs t ht htx
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := hwin t ht hxt htx
  set η := (Fintype.card n : ℝ) ^ (-1 + a * δ)
  set ρ := (Fintype.card n : ℝ) ^ ((1 / 2 - a) * δ - 2 * b) * √(t / Fintype.card n)
  have hη : 0 < η := Real.rpow_pos_of_pos h0 _
  have hρ : 0 ≤ ρ := by positivity
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  have := hX.isProbabilityMeasure
  have hq : (Fintype.card n : ℝ) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have hloc := abs_sub_le_of_half_le (ρ := ρ) hP ((measureReal_lt_abs_sub_le_exp hX ht hτ
    (isHermitian_diagonal_ofReal V) k hρ).trans_lt (by linarith))
  obtain ⟨h₁, Θ, h₂, h₃, h₄, h₅, h₆⟩ := h (η := η) (ρ := ρ) k hU hV ht s₁ s₂ s₃ s₄
    (by positivity : 0 < η / 4) (by linarith) (by linarith) (by linarith) hρ hw
    ((add_le_add_left (add_le_add_left hloc ρ) η).trans (by linarith))
  refine ⟨fun E E' hE hE' ↦ h₁ E E' (by linarith) (by linarith), Θ, h₂, h₃, h₄, h₅.trans ?_, h₆⟩
  calc _ ≤ K * (√(2 * κ + 1) * (Fintype.card n : ℝ) ^ (-b)) +
        L * (κ * (Fintype.card n : ℝ) ^ (-b)) + (Fintype.card n : ℝ) ^ (-b) := by
        gcongr
        linarith [Real.exp_pos (-(Fintype.card n * ρ ^ 2 / (4 * t)))]
    _ = _ := by ring

end RandomMatrix

end
