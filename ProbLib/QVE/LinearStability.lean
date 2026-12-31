/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.FlatMatrix
public import ProbLib.Probability.Kernel.UniformlyPrimitive
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Existence

import Architect
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Bounds
import ProbLib.QVE.Finite
import ProbLib.QVE.Stability

/-!
# Linear stability in terms of Hermitian matrices

Let `s` be a matrix of variances, `a` a real shift and `m` the solution of the quadratic vector
equation for them. The diagonal of the Green function of a Hermitian matrix solves this equation up
to an error, `QVE.diagonalError`. The equation is linearly stable at a spectral parameter if, close
to `m`, the distance of the diagonal to `m` is at most a constant times the error. This file defines
the notion and derives it from the stability theorems of `ProbLib.QVE.Stability` for uniformly
primitive matrices where the density is positive. There is no random matrix in this file. The local
law from linear stability is `ProbLib.RandomMatrix.LocalLaw.LinearStability`. For a criterion
without primitivity see `ProbLib.QVE.LinearStabilityCriterion`.

## Main definitions

* `QVE.IsLinearlyStable`: linear stability at one spectral parameter.

## Main statements

* `QVE.exists_forall_isLinearlyStable_of_le_average`: linear stability, with a shift, where the
  solution is bounded and the average of `Im m` is bounded below.
* `QVE.exists_forall_isLinearlyStable_of_isBulkPoint`: linear stability in the bulk.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

quadratic vector equation, stability, Green function, bulk
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace QVE

universe u

/-- **Linear stability of the quadratic vector equation at one spectral parameter `z`**, in terms of
Hermitian matrices. The solution `m` for the variance matrix `s` and the shift `a` is bounded by
`Φ`, and for every Hermitian matrix `A` whose Green function has a diagonal closer to `m` than `lam`

* the distance is at most `K` times the largest error in the equation;
* averages of the distance with weights `w` are averages of the errors with weights `t`, up to the
  square of the largest error. The weights `t` do not depend on `A`.

For `lam < 0 ≤ K` and a nonempty index set the last two conditions hold trivially. -/
@[blueprint "def:matrix-linear-stable"
  (title := /-- Linear stability for a variance matrix -/)
  (statement := /-- Let $s$ be a real $N\times N$ matrix, $a$ a real vector and $z\in\mathbb C$, and let $m$ be the solution of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$. The equation is linearly stable at $z$ with constants $\Phi,\lambda,K$ if $|m_k(z)|\le\Phi$ for all $k$ and the following holds for all Hermitian matrices with Green function $G$ and errors $d$, \cref{def:diagonal-error}, for the shift $a$, with $|d_k|\le D$ and $|G_{kk}(z)-m_k(z)|\le\lambda$ for all $k$. (1) $|G_{kk}(z)-m_k(z)|\le KD$ for all $k$. (2) For weights $|w_k|\le B$ there are weights $|t_k|\le K|B|$, not depending on the Hermitian matrix, with $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))-\frac1N\sum_kt_kd_k\bigr|\le K|B|D^2$. -/)]
structure IsLinearlyStable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (s : Matrix n n ℝ) (a : n → ℝ) (Φ lam K : ℝ) (z : ℂ) : Prop where
  norm_solution_le : ∀ k, ‖solution s.toKernel a z k‖ ≤ Φ
  norm_sub_le : ∀ {A : Matrix n n ℂ} {D : ℝ}, A.IsHermitian →
    (∀ k, ‖diagonalError s a A z k‖ ≤ D) →
    (∀ k, ‖greenFunction A z k k - solution s.toKernel a z k‖ ≤ lam) →
    ∀ k, ‖greenFunction A z k k - solution s.toKernel a z k‖ ≤ K * D
  average : ∀ {w : n → ℂ} {B : ℝ}, (∀ k, ‖w k‖ ≤ B) → ∃ t : n → ℂ, (∀ k, ‖t k‖ ≤ K * |B|) ∧
    ∀ {A : Matrix n n ℂ} {D : ℝ}, A.IsHermitian → (∀ k, ‖diagonalError s a A z k‖ ≤ D) →
      (∀ k, ‖greenFunction A z k k - solution s.toKernel a z k‖ ≤ lam) →
      ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w k * (greenFunction A z k k -
          solution s.toKernel a z k) -
        (Fintype.card n : ℂ)⁻¹ * ∑ k, t k * diagonalError s a A z k‖ ≤ K * |B| * D ^ 2

/-- At a point of the upper half-plane where the equation is linearly stable, the solution is a
bounded solution. -/
-- leanbrowse: supporting = the bound for the solution as a structure
@[blueprint "lem:matrix-linear-stable-bounded"
  (title := /-- Linear stability and bounded solutions -/)
  (statement := /-- If the equation is linearly stable at $z$ with constants $\Phi,\lambda,K$, \cref{def:matrix-linear-stable}, and $\operatorname{Im}z>0$, then its solution is a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- \cref{thm:qve-solution-spec}. -/)
  (latexEnv := "lemma")]
theorem IsLinearlyStable.isBoundedSolution {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ}
    {Φ lam K : ℝ} {z : ℂ} (h : IsLinearlyStable s a Φ lam K z) (hz : 0 < z.im) :
    IsBoundedSolution s.toKernel a Φ z (solution s.toKernel a z) := by
  have h1 := isSolution_solution s.toKernel (a := a) .of_discrete hz
  exact ⟨h1.isPerturbedSolution, hz.le, fun k ↦ (h1.im_pos k).le, h.norm_solution_le⟩

/-- **Linear stability where the density is positive.** Let `s` be flat with constant `C` and
uniformly primitive with constants `p` and `L`, and let the shift `a` be bounded by `a₀`. Suppose
that at `z` the solution `m` is bounded by `Φ` and the average of `Im m` is at least `r > 0`. Then
the equation is linearly stable at `z`. The constants are chosen before the dimension, the matrices
and `z`. -/
@[blueprint "prop:stability-matrix"
  (title := /-- Linear stability where the density is positive -/)
  (statement := /-- For all $C,p,a_0,\Phi\in\mathbb R$, $L\in\mathbb N$ and $r>0$ there are $\lambda>0$ and $K\ge0$ with the following property. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, let $a$ be a real vector with $|a_k|\le a_0$, let $\operatorname{Im}z>0$, and let $m$ be the solution of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$. Suppose that $|m_k(z)|\le\Phi$ for all $k$ and that $\frac1N\sum_i\operatorname{Im}m_i(z)\ge r$. Then the equation is linearly stable at $z$ with constants $\Phi,\lambda,K$, \cref{def:matrix-linear-stable}. -/)
  (proof := /-- The matrix $Ns$ is a profile, \cref{lem:flat-matrix-profile}, and its kernel is uniformly primitive, \cref{lem:uniformly-primitive-iff}. The diagonal of $G$ solves the equation with errors $d$, \cref{lem:green-diagonal-perturbed}. Apply \cref{thm:qve-bulk-stability,thm:qve-averaged-stability}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isLinearlyStable_of_le_average (C p a₀ Φ : ℝ) (L : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ {m : Type u} [Fintype m] [DecidableEq m]
      [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → IsFlat s C → (∀ i j, s i j = s j i) →
      (∀ k, |a k| ≤ a₀) → 0 < z.im →
      (∀ k, ‖solution s.toKernel a z k‖ ≤ Φ) →
      r ≤ (Fintype.card m : ℝ)⁻¹ * ∑ k, (solution s.toKernel a z k).im →
      IsLinearlyStable s a Φ lam K z := by
  obtain ⟨l₁, C₁, hl₁, hC₁, hst⟩ := exists_forall_norm_sub_le_of_isPerturbedSolution.{u}
    C.toNNReal a₀ Φ (ENNReal.ofReal p) L
  obtain ⟨l₂, C₂, hl₂, hC₂, hav⟩ := exists_forall_norm_integral_sub_le.{u}
    C.toNNReal a₀ Φ (ENNReal.ofReal p) L
  refine ⟨min l₁ l₂ * r, C₁ / r ^ 2 + C₂ / r ^ 2 + C₂ / r ^ 6, by positivity,
    by positivity, fun {m _ _ _ _ s a z} hs hp hC hsymm ha hz hΦ hv ↦ ?_⟩
  have hne : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp only [univ_eq_empty, sum_empty, mul_zero] at hv
    linarith
  have hm := (isSolution_solution s.toKernel (a := a) .of_discrete hz).isBoundedSolution hz hΦ
  have hS := isProfile_card_mul_of_le_div_card hs hC hsymm
  have hprim := (Matrix.isUniformlyPrimitive_toKernel_iff hs).2 hp
  have h2 := @hst m _ (uniformOn Set.univ) _ (fun i j ↦ Fintype.card m * s i j) a z
  have h3 := @hav m _ (uniformOn Set.univ) _ (fun i j ↦ Fintype.card m * s i j) a z
  simp only [profileKernel_uniformOn] at h2 h3
  replace hv : r ≤ ∫ y, (solution s.toKernel a z y).im ∂uniformOn Set.univ := by
    simpa [integral_uniformOn_univ] using hv
  have hv0 := hr.trans_le hv
  set v := ∫ y, (solution s.toKernel a z y).im ∂uniformOn Set.univ
  have b₁ : C₁ / v ^ 2 ≤ C₁ / r ^ 2 := by gcongr
  have b₂ : C₂ / v ^ 2 ≤ C₂ / r ^ 2 := by gcongr
  have b₃ : C₂ / v ^ 6 ≤ C₂ / r ^ 6 := by gcongr
  have c₁ : 0 ≤ C₁ / r ^ 2 := by positivity
  have c₂ : 0 ≤ C₂ / r ^ 2 := by positivity
  have c₃ : 0 ≤ C₂ / r ^ 6 := by positivity
  have hl {l : ℝ} (h : min l₁ l₂ ≤ l) (h0 : 0 < l) : min l₁ l₂ * r ≤ l * v := by gcongr
  refine ⟨hΦ, fun {A D} hA hd hcl k ↦ ?_, fun {w B} hw ↦ ?_⟩
  · have hD : 0 ≤ D := (norm_nonneg _).trans (hd k)
    refine (h2 hS hprim ha hm hv0 (isPerturbedSolution_greenFunction hs hA hz) hd
      (fun x ↦ (hcl x).trans (hl (min_le_left _ _) hl₁)) k).trans ?_
    gcongr
    exact b₁.trans (by linarith)
  · obtain ⟨t, -, ht, h⟩ := h3 hS hprim ha hm hv0 .of_discrete
      fun k ↦ (hw k).trans (le_abs_self B)
    refine ⟨t, fun k ↦ (ht k).trans (by gcongr; exact b₂.trans (by linarith)),
      fun {A D} hA hd hcl ↦ ?_⟩
    have h4 := (h (isPerturbedSolution_greenFunction hs hA hz) hd
      fun x ↦ (hcl x).trans (hl (min_le_right _ _) hl₂)).trans
        (mul_le_mul_of_nonneg_right b₃ (by positivity))
    simp only [integral_uniformOn_univ, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
    linarith

/-- **Linear stability in the bulk.** Let `s` be flat with constant `C` and uniformly primitive with
constants `p` and `L`, let `0 < Im z ≤ 1`, and let `Re z` be in the bulk. Then `|z| ≤ R`, and the
equation is linearly stable at `z`. All constants are chosen before the dimension, the matrices and
the spectral parameter. -/
@[blueprint "prop:bulk-stability-matrix"
  (title := /-- Linear stability in the bulk -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$ and $r,\delta>0$ there are $\Phi,R$, $\lambda>0$ and $K\ge0$ with the following property. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, and let $0<\operatorname{Im}z\le1$. Suppose that $\operatorname{Re}z$ is in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. Then $|z|\le R$, and the equation without shift is linearly stable at $z$ with constants $\Phi,\lambda,K$, \cref{def:matrix-linear-stable}. -/)
  (proof := /-- By \cref{prop:qve-bulk-point-bounds} $z$ and $m$ are bounded, and the average of $\operatorname{Im}m$ is bounded below. Apply \cref{prop:stability-matrix} without shift. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isLinearlyStable_of_isBulkPoint (C p : ℝ) (L : ℕ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ Φ R lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ {m : Type u} [Fintype m] [DecidableEq m]
      [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → IsFlat s C → (∀ i j, s i j = s j i) →
      0 < z.im → z.im ≤ 1 → IsBulkPoint s r δ L z.re →
      ‖z‖ ≤ R ∧ IsLinearlyStable s 0 Φ lam K z := by
  obtain ⟨r₁, Φ, hr₁, hbd⟩ := exists_forall_isBulkPoint_bounds.{u} C p L hr hδ one_pos
  obtain ⟨lam, K, hlam, hK, hst⟩ := exists_forall_isLinearlyStable_of_le_average.{u} C p 0 Φ L hr₁
  refine ⟨Φ, 2 * √C + 1, lam, K, hlam, hK, fun {m _ _ _ _ s z} hs hp hC hsymm hz hz1 hb ↦ ?_⟩
  obtain ⟨hR, hm, hv⟩ := hbd hs hp hC hsymm hz hz1 hb
  have hne := hb.nonempty hr
  exact ⟨hR, hst hs hp hC hsymm (by simp) hz hm.norm_le
    (by simpa [integral_uniformOn_univ] using hv)⟩

end QVE

end
