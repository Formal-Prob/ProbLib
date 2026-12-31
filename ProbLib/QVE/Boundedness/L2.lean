/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Kernel.Invariance
public import ProbLib.QVE.Existence

import Architect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ProbLib.Analysis.FiberIntegral
import ProbLib.Probability.Kernel.Integrable
import ProbLib.Probability.Kernel.Reversible
import ProbLib.QVE.Basic

/-!
# Uniform bounds in the mean square

The solution `m` of the quadratic vector equation for a kernel that is reversible with respect to a
probability measure `π` is bounded in `L²(π)`

* by `2 / d` if `|z + a x| ≥ d > 0` for all `x`,
* by `ψ ^ (-1/2)`, for every shift `a` and every `z`, if the quadratic form of the kernel is at
  least `ψ (∫ w dπ)²` on non-negative functions `w`.

The second condition is assumption B2 of Ajanki, Erdős and Krüger. Their Lemma 6.7 has a larger
constant that depends on more parameters. The proof here tests the condition with `w = |m|²`.
Without shift, the first bound leaves only a neighborhood of `z = 0`, which is treated in
`ProbLib.QVE.Boundedness.Strip`.

## Main definitions

* `QVE.HasStrongDiagonal`: assumption B2.

## Main statements

* `QVE.eLpNorm_solution_le_of_le_norm_add`: the bound away from the values of `-a`.
* `QVE.HasStrongDiagonal.eLpNorm_solution_le`: the bound for all `z`.
* `QVE.hasStrongDiagonal_of_blocks`: a kernel that is bounded below on diagonal blocks.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 6

## Tags

quadratic vector equation, strong diagonal
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
  {π : Measure X} {ψ : ℝ}

/-- **Bound away from the values of `-a`.** If `|z + a x| ≥ d` for all `x`, the solution has norm at
most `2 / d` in `L²(π)`. -/
@[blueprint "cor:qve-l2-distance"
  (title := /-- Bound in the mean square away from the shift -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, let $a$ be measurable and $d>0$ with $|z+a_x|\ge d$ for all $x$. Then $\|m(z)\|_{L^2(\pi)}\le2/d$ for the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- Pointwise $d\,|m_x|\le|(z+a_x)m_x|$. Use \cref{thm:qve-l2}. -/)
  (latexEnv := "corollary")]
theorem eLpNorm_solution_le_of_le_norm_add [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) (ha : Measurable a) {d : ℝ} (hd : 0 < d) (hz : ∀ x, d ≤ ‖z + a x‖) :
    eLpNorm (solution κ a z) 2 π ≤ ENNReal.ofReal (2 / d) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := d⁻¹)
    (g := fun x ↦ (z + a x) * solution κ a z x) (measurable_solution κ a z).aestronglyMeasurable
    (.of_forall fun x ↦ ?_) 2).trans ?_
  · rw [norm_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← div_eq_inv_mul]
    exact (one_le_div hd).2 (hz x)
  · refine (mul_le_mul_right (eLpNorm_add_mul_solution_le hκ ha z) _).trans_eq ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

/-- The quadratic form of the kernel at `|m|²` is at most `∫ |m|² dπ`. -/
@[blueprint "lem:qve-form-norm-sq"
  (title := /-- The quadratic form at the squared modulus -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, and let $\operatorname{Im}z>0$. Every solution $m$ in the sense of \cref{def:qve-solution} satisfies $\int|m_x|^2\int|m_y|^2\,\kappa_x(dy)\,\pi(dx)\le\int|m|^2\,d\pi$. -/)
  (proof := /-- Let $v=\operatorname{Im}m$ and $g=|m|^4/v$. Then $|m_x|^2|m_y|^2\le\frac12(g_xv_y+g_yv_x)$. Integrate, use the symmetry of \cref{lem:reversible-integral}, and $g_x\int v\,d\kappa_x\le|m_x|^2$ from \cref{lem:qve-im-eq}. All functions are bounded by \cref{prop:qve-solution-norm}, and all integrals exist by \cref{lem:kernel-integrable-mul}. -/)
  (latexEnv := "lemma")]
theorem IsSolution.integral_norm_sq_mul_integral_norm_sq_le [IsFiniteKernel κ]
    [IsProbabilityMeasure π] (hκ : κ.IsReversible π) (hz : 0 < z.im) (hm : IsSolution κ a z m) :
    ∫ x, ‖m x‖ ^ 2 * ∫ y, ‖m y‖ ^ 2 ∂κ x ∂π ≤ ∫ x, ‖m x‖ ^ 2 ∂π := by
  have hmm := hm.measurable
  set v : X → ℝ := fun x ↦ (m x).im with hv
  set b : X → ℝ := fun x ↦ ‖m x‖ ^ 2 with hb
  set g : X → ℝ := fun x ↦ b x ^ 2 / v x with hg
  have hvm : Measurable v := by fun_prop
  have hbm : Measurable b := by fun_prop
  have hgm : Measurable g := by fun_prop
  have hv0 : ∀ x, 0 < v x := hm.im_pos
  have hb0 : ∀ x, 0 ≤ b x := fun x ↦ sq_nonneg _
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (sq_nonneg _) (hv0 x).le
  have hκv : ∀ x, 0 ≤ ∫ y, v y ∂κ x := fun x ↦ integral_nonneg fun y ↦ (hv0 y).le
  have hle : ∀ x, b x * (z.im + ∫ y, v y ∂κ x) = v x := fun x ↦ (hm.im_eq x).symm
  have hvb : ∀ x, ‖v x‖ ≤ z.im⁻¹ := fun x ↦ (Complex.abs_im_le_norm _).trans (hm.norm_le hz x)
  have hbb : ∀ x, ‖b x‖ ≤ z.im⁻¹ ^ 2 := fun x ↦ by
    rw [Real.norm_of_nonneg (hb0 x)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm.norm_le hz x) 2
  have hgκ : ∀ x, g x * ∫ y, v y ∂κ x ≤ b x := fun x ↦ by
    rw [hg, div_mul_eq_mul_div, div_le_iff₀ (hv0 x)]
    nlinarith [congrArg (b x * ·) (hle x), mul_nonneg (mul_nonneg (hb0 x) (hb0 x)) hz.le]
  have hgb : ∀ x, ‖g x‖ ≤ z.im⁻¹ * z.im⁻¹ ^ 2 := fun x ↦ by
    have h1 : b x / v x ≤ z.im⁻¹ := by
      rw [div_le_iff₀ (hv0 x), ← div_eq_inv_mul, le_div_iff₀ hz]
      nlinarith [hle x, mul_nonneg (hb0 x) (hκv x)]
    have h2 : g x = b x / v x * b x := by simp only [hg]; ring
    rw [h2, norm_mul]
    refine mul_le_mul ?_ (hbb x) (norm_nonneg _) (by positivity)
    rwa [Real.norm_of_nonneg (div_nonneg (hb0 x) (hv0 x).le)]
  have hi : ∀ {f : X → ℝ} {C : ℝ} (μ : Measure X) [IsFiniteMeasure μ], Measurable f →
      (∀ x, ‖f x‖ ≤ C) → Integrable f μ := fun μ _ hf hC ↦
    .of_bound hf.aestronglyMeasurable _ (.of_forall hC)
  have hint := fun {f h : X → ℝ} {C D : ℝ} (hf : Measurable f) (hh : Measurable h)
    (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖h x‖ ≤ D) ↦ κ.integrable_mul_integral π hf hh hC hD
  have hpt : ∀ x, b x * ∫ y, b y ∂κ x ≤ (g x * ∫ y, v y ∂κ x + v x * ∫ y, g y ∂κ x) / 2 := by
    intro x
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi _ hvm hvb).const_mul _) ((hi _ hgm hgb).const_mul _), ← integral_div]
    refine integral_mono ((hi _ hbm hbb).const_mul _)
      ((((hi _ hvm hvb).const_mul _).add ((hi _ hgm hgb).const_mul _)).div_const _) fun y ↦ ?_
    have h1 : g x * v x = b x ^ 2 := div_mul_cancel₀ _ (hv0 x).ne'
    have h2 : g y * v y = b y ^ 2 := div_mul_cancel₀ _ (hv0 y).ne'
    have h3 : (b x * b y) ^ 2 = (g x * v y) * (v x * g y) := by
      calc _ = b x ^ 2 * b y ^ 2 := by ring
        _ = _ := by rw [← h1, ← h2]; ring
    have h4 := mul_nonneg (hg0 x) (hv0 y).le
    have h5 := mul_nonneg (hv0 x).le (hg0 y)
    change b x * b y ≤ (g x * v y + v x * g y) / 2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (g x * v y - v x * g y)]
  calc _ ≤ ∫ x, (g x * ∫ y, v y ∂κ x + v x * ∫ y, g y ∂κ x) / 2 ∂π :=
        integral_mono (hint hbm hbm hbb hbb)
          (((hint hgm hvm hgb hvb).add (hint hvm hgm hvb hgb)).div_const _) hpt
    _ = ∫ x, g x * ∫ y, v y ∂κ x ∂π := by
        rw [integral_div, integral_add (hint hgm hvm hgb hvb) (hint hvm hgm hvb hgb),
          hκ.integral_mul hvm hgm hvb hgb]
        ring
    _ ≤ ∫ x, b x ∂π := integral_mono (hint hgm hvm hgb hvb) (hi _ hbm hbb) hgκ

/-- Assumption B2 of Ajanki, Erdős and Krüger: `∫ w (κ w) dπ ≥ ψ (∫ w dπ)²` for every bounded
measurable `w ≥ 0`. The definition is meant for `ψ > 0`, a finite kernel and a probability measure
`π`; for `ψ ≤ 0` it always holds. -/
@[blueprint "def:qve-strong-diagonal"
  (title := /-- Strong diagonal -/)
  (statement := /-- A kernel $\kappa$ on $X$ has a strong diagonal with constant $\psi$ with respect to $\pi$ if $\int w_x\int w_y\,\kappa_x(dy)\,\pi(dx)\ge\psi\left(\int w\,d\pi\right)^2$ for every bounded measurable $w\colon X\to[0,\infty)$. -/)]
def HasStrongDiagonal (κ : Kernel X X) (π : Measure X) (ψ : ℝ) : Prop :=
  ∀ w : X → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∃ C, ∀ x, w x ≤ C) →
    ψ * (∫ x, w x ∂π) ^ 2 ≤ ∫ x, w x * ∫ y, w y ∂κ x ∂π

/-- **Bound in `L²` for kernels with a strong diagonal.** Under assumption B2 the solution has norm
at most `ψ ^ (-1/2)` in `L²(π)`, for every measurable shift `a` and every `z`. -/
@[blueprint "thm:qve-l2-strong-diagonal"
  (title := /-- Bound in the mean square for a strong diagonal -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$ and has a strong diagonal with constant $\psi>0$, \cref{def:qve-strong-diagonal}. Let $a$ be measurable. Then $\|m(z)\|_{L^2(\pi)}\le\psi^{-1/2}$ for every $z\in\mathbb C$ and the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- For $\operatorname{Im}z\le0$ use \cref{lem:qve-solution-junk}. Otherwise test the condition with $w=|m|^2$, which is bounded by \cref{prop:qve-solution-norm}. By \cref{thm:qve-solution-spec,lem:qve-form-norm-sq}, $\psi\|m\|_2^4\le\|m\|_2^2$. -/)
  (latexEnv := "theorem")]
theorem HasStrongDiagonal.eLpNorm_solution_le [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (h : HasStrongDiagonal κ π ψ) (hκ : κ.IsReversible π) (hψ : 0 < ψ) (ha : Measurable a)
    (z : ℂ) : eLpNorm (solution κ a z) 2 π ≤ ENNReal.ofReal (√ψ)⁻¹ := by
  rcases le_or_gt z.im 0 with hz | hz
  · simp [solution_of_im_nonpos hz]
  have hm := isSolution_solution κ ha hz
  set m := solution κ a z
  have hL : MemLp m 2 π :=
    .of_bound hm.measurable.aestronglyMeasurable _ (.of_forall (hm.norm_le hz))
  have h1 := (h (fun x ↦ ‖m x‖ ^ 2) (hm.measurable.norm.pow_const 2) (fun x ↦ sq_nonneg _)
    ⟨z.im⁻¹ ^ 2, fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hm.norm_le hz x) 2⟩).trans
      (hm.integral_norm_sq_mul_integral_norm_sq_le hκ hz)
  have h0 : 0 ≤ ∫ x, ‖m x‖ ^ 2 ∂π := integral_nonneg fun x ↦ sq_nonneg _
  have h2 : ∫ x, ‖m x‖ ^ 2 ∂π ≤ ψ⁻¹ := by
    rcases h0.eq_or_lt with h0 | h0
    · exact h0 ▸ (inv_pos.2 hψ).le
    · rw [le_inv_comm₀ h0 hψ, le_inv_comm₀ hψ h0, ← one_div, le_div_iff₀ hψ]
      nlinarith
  rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt h2

/-- A kernel that dominates `φ • π` on the diagonal blocks of a finite measurable partition has a
strong diagonal, with constant `φ` divided by the number of blocks. The partition is given by the
fibers of a function `b`. -/
@[blueprint "lem:qve-strong-diagonal-blocks"
  (title := /-- Diagonal blocks -/)
  (statement := /-- Let $X=\bigcup_{i\le K}I_i$ be a measurable partition, $\pi$ a finite measure, $\varphi\ge0$ and $\kappa$ a finite kernel with $\kappa_x\ge\varphi\,\pi|_{I_i}$ for $x\in I_i$. Then $\kappa$ has a strong diagonal with constant $\varphi/K$, \cref{def:qve-strong-diagonal}. -/)
  (proof := /-- With $W_i=\int_{I_i}w\,d\pi$ the quadratic form is at least $\varphi\sum_iW_i^2$, by \cref{lem:integral-fibers}, and $\varphi\sum_iW_i^2\ge\frac\varphi K\left(\sum_iW_i\right)^2$. -/)
  (latexEnv := "lemma")]
theorem hasStrongDiagonal_of_blocks {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [IsFiniteKernel κ] [IsFiniteMeasure π] {b : X → ι}
    (hb : Measurable b) {φ : NNReal} (h : ∀ x, φ • π.restrict (b ⁻¹' {b x}) ≤ κ x) :
    HasStrongDiagonal κ π (φ / Fintype.card ι) := by
  intro w hwm hw0 ⟨C, hC⟩
  have hwC : ∀ x, ‖w x‖ ≤ C := fun x ↦ by rw [Real.norm_of_nonneg (hw0 x)]; exact hC x
  have hi : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable w μ := fun μ _ ↦
    .of_bound hwm.aestronglyMeasurable C (.of_forall hwC)
  set W : ι → ℝ := fun i ↦ ∫ x in b ⁻¹' {i}, w x ∂π with hW
  have hmeas : ∀ i, MeasurableSet (b ⁻¹' {i}) := fun i ↦ hb (measurableSet_singleton i)
  have hWm : Measurable fun x ↦ W (b x) := (measurable_of_finite W).comp hb
  have hlow : ∀ x, φ * W (b x) ≤ ∫ y, w y ∂κ x := fun x ↦ by
    have := integral_mono_measure (h x) (.of_forall hw0) (hi _)
    rwa [integral_smul_nnreal_measure] at this
  have hWi : Integrable (fun x ↦ w x * (φ * W (b x))) π := by
    refine (hi π).mul_bdd (c := ∑ i, ‖φ * W i‖) (hWm.const_mul _).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    exact Finset.single_le_sum (f := fun i ↦ ‖φ * W i‖) (fun i _ ↦ norm_nonneg _)
      (Finset.mem_univ (b x))
  have hκi := κ.integrable_mul_integral π hwm hwm hwC hwC
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := W)
  calc φ / Fintype.card ι * (∫ x, w x ∂π) ^ 2 = φ / Fintype.card ι * (∑ i, W i) ^ 2 := by
        rw [sum_setIntegral_fiber hb (hi π)]
    _ ≤ φ * ∑ i, W i ^ 2 := by
        rcases isEmpty_or_nonempty ι with hι | hι
        · simp
        have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ this, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ φ.coe_nonneg
        rwa [mul_comm]
    _ = ∑ i, ∫ x in b ⁻¹' {i}, w x * (φ * W (b x)) ∂π := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [setIntegral_congr_fun (g := fun x ↦ w x * (φ * W i)) (hmeas i) fun x hx ↦ by
          simp only [show b x = i from hx], integral_mul_const]
        ring
    _ = ∫ x, w x * (φ * W (b x)) ∂π := sum_setIntegral_fiber hb hWi
    _ ≤ _ := integral_mono hWi hκi fun x ↦ mul_le_mul_of_nonneg_left (hlow x) (hw0 x)

end QVE

end
