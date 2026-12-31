/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.EdgeBound
import ProbLib.QVE.RightEdge.Transverse

/-!
# The quadratic equation for the mean at the edge

The certificate determines the square root coefficient at the edge.
Projecting the reciprocal remainder onto the positive null vector gives a scalar
quadratic equation with a cubic error. Continuity selects the small solution,
and positivity selects the square root.

## Main statements

* `RandomMatrix.IsRightEdge.scale_pow_mul_sum_eq_card` computes the scale from
  a normalized certificate.
* `RandomMatrix.exists_forall_expansion_of_edgeCertificate` gives uniform local bounds.

## Tags

quadratic vector equation, right edge, variance matrix
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : Matrix n n ℝ} {C p e Φ : ℝ}

/-- The constant trial vector bounds the inverse solution at every component. -/
-- leanbrowse: supporting = uniform reciprocals
@[blueprint "lem:edge-inverse-upper"
  (title := /-- Upper bound for the edge -/)
  (statement := /-- For \cref{def:variance-profile} with $L=1$ and a nonempty certificate of \cref{def:right-edge-certificate}, $u_i^{-1}\le e\le 1+|C|$. -/)
  (proof := /-- Use the constant trial vector in \cref{lem:right-edge-test-vector} and apply \cref{lem:flat-row-sum}. -/)
  (latexEnv := "lemma")]
theorem EdgeCertificate.inv_le_and_le (c : EdgeCertificate s e) (hs : IsVarianceProfile s C p 1)
    (i : n) : (c.u i)⁻¹ ≤ e ∧ e ≤ 1 + |C| := by
  obtain ⟨j, hj⟩ := exists_le_of_certificate hs.symm c (v := fun _ ↦ 1) (fun _ ↦ one_pos)
  simp only [div_one, mul_one] at hj
  refine ⟨?_, hj.trans (add_le_add le_rfl ((hs.isFlat.sum_le _).trans (le_abs_self _)))⟩
  refine le_trans ?_ (c.equation i).le
  rw [one_div]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ ↦ mul_nonneg (hs.nonneg _ _) (c.pos k).le)

/-- A single constant controls all the component factors in the projection. -/
-- leanbrowse: supporting = bounds for both certificates
@[blueprint "lem:edge-factors"
  (title := /-- Uniform factors -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. For every nonempty matrix of \cref{def:variance-profile} with $L=1$ and certificate of \cref{def:right-edge-certificate} with $u_i\le\Phi,\sum h_i=N$, the numbers $u_i,h_i,h_i/u_i$ belong to $[1/M,M]$ for a common $M\ge1$. -/)
  (proof := /-- Use \cref{lem:edge-inverse-upper,lem:edge-weight-bounds} and multiply the bounds on $h_i/u_i^2$ by $u_i$ and $u_i^2$. -/)
  (latexEnv := "lemma")]
theorem exists_edge_factors.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {s : Matrix n n ℝ} {e : ℝ}, IsVarianceProfile s C p 1 → ∀ c : EdgeCertificate s e,
      (∀ i, c.u i ≤ Φ) → (∑ i, c.h i) = (Fintype.card n : ℝ) →
      ∀ i, 1 / M ≤ c.u i ∧ c.u i ≤ M ∧ 1 / M ≤ c.h i ∧ c.h i ≤ M ∧
        1 / M ≤ c.h i / c.u i ∧ c.h i / c.u i ≤ M := by
  let U := 1 + |C|
  let l := 1 / U
  have hl : 0 < l := by unfold l U; positivity
  let M := max (max U |Φ|) (max (max (1 / (p * l)) (1 / (p * l ^ 2)))
    (max (|C| * |Φ|) (|C| * |Φ| ^ 2)))
  have hU : U ≤ M := le_max_of_le_left (le_max_left _ _)
  have hM : 1 ≤ M := (le_add_of_nonneg_right (abs_nonneg C)).trans hU
  refine ⟨M, hM, ?_⟩
  intro n _ _ _ s e hs c hc hn i
  have hu := c.pos i
  have h₁ : l ≤ c.u i := by
    rw [show l = U⁻¹ by simp [l], inv_le_comm₀ (by unfold U; positivity) hu]
    exact (c.inv_le_and_le hs i).1.trans (c.inv_le_and_le hs i).2
  have h₂ := (hc i).trans (le_abs_self _)
  obtain ⟨ha, hb⟩ := c.weight_bounds hs hn i
  have h₃ := (le_div_iff₀ (by positivity)).1 ha
  have h₄ := (div_le_iff₀ (by positivity)).1 (hb.trans (le_abs_self C))
  have hlo : 1 / M ≤ p * l ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hr : 1 / M ≤ p * l := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  refine ⟨(one_div_le_one_div_of_le (by unfold U; positivity) hU).trans h₁,
    h₂.trans (le_max_of_le_left (le_max_right _ _)), hlo.trans (le_trans ?_ h₃),
    h₄.trans (le_trans ?_ (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))),
    hr.trans ((le_div_iff₀ hu).2 (le_trans ?_ h₃)),
    le_trans ((div_le_iff₀ hu).2 (h₄.trans ?_))
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))⟩
  · gcongr
  · gcongr
  · rw [sq, ← mul_assoc]; gcongr
  · rw [sq, ← mul_assoc]; gcongr

variable [MeasurableSpace n] [DiscreteMeasurableSpace n]

/-! ### Projection of the reciprocal remainder -/

omit [DecidableEq n] in
/-- Pairing the linearised equation with the null vector eliminates its left side. -/
@[blueprint "lem:edge-projection"
  (title := /-- Projection identity -/)
  (statement := /-- For a symmetric matrix with certificate of \cref{def:right-edge-certificate}, $\sum h_i=N>0$, if $f_i/u_i^2-(Sf)_i=w-q_i$ then $w=\langle hq\rangle$. -/)
  (proof := /-- Interchange the sums and use symmetry and the linear equation. -/)
  (latexEnv := "lemma")]
private theorem project (hs : ∀ i j, s i j = s j i) (c : EdgeCertificate s e)
    (hn : ∑ i, c.h i = (Fintype.card n : ℝ)) {f q : n → ℂ} {w : ℂ}
    (hf : ∀ i, f i / (c.u i : ℂ) ^ 2 - ∑ j, (s i j : ℂ) * f j = w - q i) :
    w = ∫ i, (c.h i : ℂ) * q i ∂uniformOn Set.univ := by
  have hpair : ∑ i, (c.h i : ℂ) * ∑ j, (s i j : ℂ) * f j =
      ∑ i, (c.h i : ℂ) * (f i / (c.u i : ℂ) ^ 2) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    have h : ∑ j, (s i j : ℂ) * c.h j = c.h i / (c.u i : ℂ) ^ 2 := by
      exact_mod_cast c.linear i
    rw [show (c.h i : ℂ) * (f i / (c.u i : ℂ) ^ 2) =
      c.h i / (c.u i : ℂ) ^ 2 * f i by ring, ← h, sum_mul]
    exact sum_congr rfl fun j _ ↦ by rw [hs j i]; ring
  have h := sum_congr (s₁ := univ) rfl fun i _ ↦ congrArg (fun t ↦ (c.h i : ℂ) * t) (hf i)
  have hh : ∑ i, (c.h i : ℂ) = Fintype.card n := by exact_mod_cast hn
  simp only [mul_sub, sum_sub_distrib, hpair, sub_self, ← sum_mul, hh] at h
  rw [integral_uniformOn_univ, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← sub_eq_zero.mp h.symm, inv_mul_cancel_left₀ (by simp)]

/-- Exact subtraction of the equations at the edge and at a nearby point. -/
@[blueprint "lem:edge-reciprocal"
  (title := /-- Reciprocal remainder -/)
  (statement := /-- For \cref{def:variance-profile} with $L=1$, certificate of \cref{def:right-edge-certificate} and $\Im z\ge0$, let $f=m(z)+u$. Then $Lf=z-e-q$ where $q_i=f_i^2/(u_i^2(u_i-f_i))$ and $L=\mathrm{diag}(u^{-2})-S$. -/)
  (proof := /-- Use \cref{lem:variance-profile-finite-bound,lem:matrix-global-profile,lem:matrix-kernel-integral,thm:qve-extended-solves,lem:profile-finite} and subtract the certificate equation. -/)
  (latexEnv := "lemma")]
private theorem reciprocal (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e)
    {z : ℂ} (hz : 0 ≤ z.im) (i : n) :
    let f := fun j ↦ QVE.extendedSolution s.toKernel 0 z j + c.u j
    f i / (c.u i : ℂ) ^ 2 - ∑ j, (s i j : ℂ) * f j =
      z - e - f i ^ 2 / ((c.u i : ℂ) ^ 2 * (c.u i - f i)) := by
  have hm := QVE.isBoundedSolution_extendedSolution
    hs.isVarianceProfileWithBoundedSolution.hasBoundedSolution_profile trivial hz
  rw [QVE.profileKernel_uniformOn] at hm
  have hi := hm.neg_inv_eq i
  simp only [Matrix.integral_toKernel hs.nonneg, Complex.real_smul, Pi.zero_apply,
    Complex.ofReal_zero, add_zero] at hi
  have he : 1 / (c.u i : ℂ) + ∑ j, (s i j : ℂ) * c.u j = e := by exact_mod_cast c.equation i
  have hu : (c.u i : ℂ) ≠ 0 := by exact_mod_cast (c.pos i).ne'
  have hne := hm.ne_zero i
  dsimp only
  simp only [mul_add, sum_add_distrib, add_comm (QVE.extendedSolution s.toKernel 0 z i) (c.u i : ℂ)]
  rw [eq_sub_of_add_eq' hi.symm, eq_sub_of_add_eq' he]
  rw [show (c.u i : ℂ) - (c.u i + QVE.extendedSolution s.toKernel 0 z i) =
    -QVE.extendedSolution s.toKernel 0 z i by ring]
  field_simp
  ring


/-- The reciprocal remainder is quadratic when the displacement is small. -/
@[blueprint "lem:edge-remainder"
  (title := /-- Quadratic remainder -/)
  (statement := /-- For $M>0,u\ge1/M$, $\lvert f\rvert\le F\le1/(2M)$, $q=f^2/(u^2(u-f))$ satisfies $\lvert q\rvert\le2M^3F^2$. -/)
  (proof := /-- The reverse triangle inequality gives $\lvert u-f\rvert\ge1/(2M)$. -/)
  (latexEnv := "lemma")]
private theorem remainder_bound {M u F : ℝ} {f : ℂ} (hM : 0 < M) (hu : 1 / M ≤ u)
    (hf : ‖f‖ ≤ F) (hF : F ≤ 1 / (2 * M)) :
    ‖f ^ 2 / ((u : ℂ) ^ 2 * (u - f))‖ ≤ 2 * M ^ 3 * F ^ 2 := by
  have h := (by positivity : 0 < 1 / M).trans_le hu
  have he : 1 / (2 * M) ≤ ‖(u : ℂ) - f‖ := by
    have hi := norm_sub_norm_le (u : ℂ) f
    rw [Complex.norm_real, Real.norm_of_nonneg h.le] at hi
    rw [show 1 / (2 * M) = 1 / M / 2 by ring] at hF ⊢
    linarith
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg h.le]
  calc
    _ ≤ F ^ 2 / ((1 / M) ^ 2 * (1 / (2 * M))) := by gcongr
    _ = _ := by field_simp

/-- Replacing the displacement by its projection costs a cubic error. -/
@[blueprint "lem:edge-cubic-error"
  (title := /-- Cubic error -/)
  (statement := /-- Suppose $M>0$, $1/M\le u$, $0<h\le M$, $\lvert f\rvert,\lvert a\rvert\le F\le1/(2M)$ and $\lvert f-ha\rvert\le TF^2$ with $T\ge0$. Then $\lvert hq-(h/u)^3a^2\rvert\le (M^4T(1+M)+2M^5)F^3$ for the remainder of \cref{lem:edge-remainder}. -/)
  (proof := /-- Use $q=f^2/u^3+qf/u$, factor the difference of squares and apply \cref{lem:edge-remainder}. -/)
  (latexEnv := "lemma")]
private theorem cubic_error {M u h F T : ℝ} {f a : ℂ} (hM : 0 < M) (hu : 1 / M ≤ u)
    (hh : 0 < h) (hh' : h ≤ M) (hf : ‖f‖ ≤ F) (ha : ‖a‖ ≤ F) (hF : F ≤ 1 / (2 * M))
    (hT : 0 ≤ T) (ht : ‖f - h * a‖ ≤ T * F ^ 2) :
    let q := f ^ 2 / ((u : ℂ) ^ 2 * (u - f))
    ‖h * q - ((h / u : ℝ) : ℂ) ^ 3 * a ^ 2‖ ≤ (M ^ 4 * T * (1 + M) + 2 * M ^ 5) * F ^ 3 := by
  intro q
  have h₀ := (norm_nonneg _).trans hf
  have hu' := (by positivity : 0 < 1 / M).trans_le hu
  have hne : (u : ℂ) ≠ f := by
    intro he
    rw [← he, Complex.norm_real, Real.norm_of_nonneg hu'.le] at hf
    rw [show 1 / (2 * M) = 1 / M / 2 by ring] at hF
    linarith
  have hid : h * q - ((h / u : ℝ) : ℂ) ^ 3 * a ^ 2 =
      h * ((f - h * a) * (f + h * a) / (u : ℂ) ^ 3 + q * f / u) := by
    have : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    have := sub_ne_zero.mpr hne
    simp only [q, Complex.ofReal_div]
    field_simp
    ring
  have hsum : ‖f + h * a‖ ≤ F + M * F := by
    refine (norm_add_le _ _).trans (add_le_add hf ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    gcongr
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  refine (mul_le_mul hh' (norm_add_le _ _) (norm_nonneg _) hM.le).trans ?_
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu'.le]
  have hq : ‖q‖ ≤ 2 * M ^ 3 * F ^ 2 := remainder_bound hM hu hf hF
  calc
    _ ≤ M * (T * F ^ 2 * (F + M * F) / (1 / M) ^ 3 +
        2 * M ^ 3 * F ^ 2 * F / (1 / M)) := by gcongr
    _ = _ := by field_simp

/-- Uniform estimates on the projected equation in a small ball. -/
@[blueprint "lem:edge-scalar"
  (title := /-- The mean equation -/)
  (statement := /-- For fixed $C,p,\Phi$ with $p>0$ there are $K\ge1$ and $r>0$ such that for nonempty matrices of \cref{def:variance-profile} with $L=1$, certificates with $\sum h_i=N$ of \cref{def:right-edge-certificate} with $u_i\le\Phi$, and $\Im z\ge0$, put $f=m(z)+u$, $F=\max\lvert f_i\rvert$, $a=\langle f\rangle$, $B=\langle(h/u)^3\rangle$. If $F\le r$, then $K^{-1}\le B\le K$, $F\le K\lvert a\rvert$ and $\lvert z-e-Ba^2\rvert\le KF^3$. -/)
  (proof := /-- Use \cref{lem:edge-factors,lem:edge-reciprocal,lem:edge-projection,lem:edge-remainder,lem:integral-uniform} to bound the residual. Apply \cref{thm:edge-transverse}, absorb the quadratic error and average \cref{lem:edge-cubic-error}. -/)
  (latexEnv := "lemma")]
private theorem scalar_equation.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {e : ℝ},
      IsVarianceProfile s C p 1 → ∀ c : EdgeCertificate s e, (∀ i, c.u i ≤ Φ) →
      (∑ i, c.h i) = (Fintype.card n : ℝ) → ∀ z : ℂ, 0 ≤ z.im →
      let f := fun i ↦ QVE.extendedSolution s.toKernel 0 z i + c.u i
      let a := ∫ i, f i ∂uniformOn Set.univ
      let B := ∫ i, (c.h i / c.u i) ^ 3 ∂uniformOn Set.univ
      ‖f‖ ≤ r → 1 / K ≤ B ∧ B ≤ K ∧ ‖f‖ ≤ K * ‖a‖ ∧
        ‖z - e - B * a ^ 2‖ ≤ K * ‖f‖ ^ 3 := by
  obtain ⟨M, hM, factors⟩ := exists_edge_factors.{u} C p Φ hp
  obtain ⟨D, hD, transv⟩ := exists_forall_norm_sub_weight_mul_mean_le.{u} C p Φ hp
  let T := D * (M + 1) * (2 * M ^ 3)
  have hT : 0 < T := by unfold T; positivity
  let K := max (max (2 * M) (M ^ 3)) ((M ^ 4 * T * (1 + M) + 2 * M ^ 5))
  have hKM : 2 * M ≤ K := le_max_of_le_left (le_max_left _ _)
  have hKB : M ^ 3 ≤ K := le_max_of_le_left (le_max_right _ _)
  refine ⟨K, min (1 / (2 * M)) (1 / (2 * T)), by linarith, by positivity, ?_⟩
  intro n _ _ _ _ _ s e hs c hc hn z hz f a B hr
  let μ : Measure n := uniformOn Set.univ
  let q := fun i ↦ f i ^ 2 / ((c.u i : ℂ) ^ 2 * (c.u i - f i))
  have h := factors hs c hc hn
  have hf (i) : ‖f i‖ ≤ ‖f‖ := norm_le_pi_norm f i
  have hr₁ := (le_min_iff.mp hr).1
  have hq (i) : ‖q i‖ ≤ 2 * M ^ 3 * ‖f‖ ^ 2 :=
    remainder_bound (by positivity) (h i).1 (hf i) hr₁
  have hw : z - e = ∫ i, (c.h i : ℂ) * q i ∂μ :=
    project hs.symm c hn (f := f) (q := q) (reciprocal hs c hz)
  have hw' : ‖z - e‖ ≤ M * (2 * M ^ 3 * ‖f‖ ^ 2) := by
    rw [hw]
    have hb (i) : ‖(c.h i : ℂ) * q i‖ ≤ M * (2 * M ^ 3 * ‖f‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c.weight_pos i).le]
      exact mul_le_mul (h i).2.2.2.1 (hq i) (norm_nonneg _) (by positivity)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hb)
  have ht (i) : ‖f i - c.h i * a‖ ≤ T * ‖f‖ ^ 2 := by
    simp only [a, integral_uniformOn_univ, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
    refine (transv hs c hc hn f ((M + 1) * (2 * M ^ 3 * ‖f‖ ^ 2)) ?_ i).trans_eq
      (by unfold T; ring)
    intro j
    rw [show f j / (c.u j : ℂ) ^ 2 - ∑ k, (s j k : ℂ) * f k = z - e - q j from
      reciprocal hs c hz j]
    exact (norm_sub_le _ _).trans ((add_le_add hw' (hq j)).trans_eq (by ring))
  have ha : ‖a‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hf)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlo := integral_mono (μ := μ) (integrable_const ((1 / M) ^ 3))
      (.of_finite (f := fun i ↦ (c.h i / c.u i) ^ 3)) fun i ↦
        pow_le_pow_left₀ (by positivity) (h i).2.2.2.2.1 3
    refine (one_div_le_one_div_of_le (by positivity) hKB).trans ?_
    rw [integral_const, probReal_univ, one_smul, div_pow, one_pow] at hlo
    exact hlo
  · refine le_trans ?_ hKB
    have hi := integral_mono (μ := μ)
      (.of_finite (f := fun i ↦ (c.h i / c.u i) ^ 3)) (integrable_const (M ^ 3))
      fun i ↦ pow_le_pow_left₀ (div_nonneg (c.weight_pos i).le (c.pos i).le)
        (h i).2.2.2.2.2 3
    simpa using hi
  · have hnorm : ‖f‖ ≤ M * ‖a‖ + T * ‖f‖ ^ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      refine (norm_le_norm_add_norm_sub' (f i) (c.h i * a)).trans (add_le_add ?_ (ht i))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c.weight_pos i).le]
      exact mul_le_mul_of_nonneg_right (h i).2.2.2.1 (norm_nonneg _)
    have ht' := (le_div_iff₀ (by positivity)).1 (le_min_iff.mp hr).2
    linarith only [hnorm, mul_le_mul_of_nonneg_right ht' (norm_nonneg f),
      mul_le_mul_of_nonneg_right hKM (norm_nonneg a)]
  · rw [hw]
    unfold B
    rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_sub .of_finite .of_finite]
    have herr (i) := cubic_error (by positivity : 0 < M) (h i).1 (c.weight_pos i)
      (h i).2.2.2.1 (hf i) ha hr₁ hT.le (ht i)
    simp only [Complex.ofReal_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    simpa [q] using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall herr)


/-! ### Selecting the small solution -/

/-- Inside the small ball the cubic term can be absorbed. -/
@[blueprint "lem:edge-absorption"
  (title := /-- Absorption -/)
  (statement := /-- If $K>0$, $B\ge1/K$, $0\le F\le K\lvert a\rvert$, $2K^4F\le1$ and $\lvert w-Ba^2\rvert\le KF^3$, then $F\le\sqrt{2K^3}\sqrt{\lvert w\rvert}$. -/)
  (proof := /-- Bound $F^2$ by $K^3 B\lvert a\rvert^2$ and move the cubic error to the left. -/)
  (latexEnv := "lemma")]
private theorem absorb {F K B : ℝ} {a w : ℂ} (hK : 0 < K) (hB : 1 / K ≤ B)
    (hF : 0 ≤ F) (ha : F ≤ K * ‖a‖) (hr : F ≤ 1 / (2 * K ^ 4))
    (hw : ‖w - B * a ^ 2‖ ≤ K * F ^ 3) : F ≤ √(2 * K ^ 3) * √‖w‖ := by
  have h := norm_le_norm_add_norm_sub' ((B : ℂ) * a ^ 2) w
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    ((by positivity : 0 ≤ 1 / K).trans hB), norm_pow] at h
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hK).1 hB) (sq_nonneg ‖a‖)
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hr) (sq_nonneg F)
  rw [← Real.sqrt_mul (by positivity), Real.le_sqrt hF (by positivity)]
  have h₃ : ‖a‖ ^ 2 ≤ K * (‖w‖ + K * F ^ 3) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hw)) hK.le]
  linarith only [h₂, pow_le_pow_left₀ hF ha 2, mul_le_mul_of_nonneg_left h₃ (sq_nonneg K)]

/-- Continuity prevents the solution from crossing the boundary of the small ball. -/
@[blueprint "lem:edge-continuation"
  (title := /-- Continuation from the edge -/)
  (statement := /-- Under \cref{def:variance-profile} with $L=1$ in positive dimension, let $F(z)=\max_i\lvert m_i(z)+u_i\rvert$ for a certificate of \cref{def:right-edge-certificate}. If $r,D>0$ and $F\le r$ implies $F\le D\sqrt{\lvert z-e\rvert}$ on the closed upper half-plane, then $F\le r$ there for $\lvert z-e\rvert\le(r/(2D))^2$. -/)
  (proof := /-- Start at zero by \cref{thm:certificate-is-solution}. Use continuity from \cref{lem:variance-profile-finite-bound,lem:matrix-global-profile,thm:qve-extended-holder,lem:profile-finite} along the segment. -/)
  (latexEnv := "lemma")]
private theorem stay_small (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e)
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (h : ∀ z : ℂ, 0 ≤ z.im → let f := fun i ↦ QVE.extendedSolution s.toKernel 0 z i + c.u i
      ‖f‖ ≤ r → ‖f‖ ≤ D * √‖z - e‖)
    {z : ℂ} (hz : 0 ≤ z.im) (hd : ‖z - e‖ ≤ (r / (2 * D)) ^ 2) :
    ‖fun i ↦ QVE.extendedSolution s.toKernel 0 z i + (c.u i : ℂ)‖ ≤ r := by
  let w := fun t : ℝ ↦ (e : ℂ) + t * (z - e)
  let F := fun t ↦ ‖fun i ↦ QVE.extendedSolution s.toKernel 0 (w t) i + (c.u i : ℂ)‖
  have hw (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (w t).im := by
    simpa [w] using mul_nonneg ht.1 hz
  have hc : ContinuousOn F (Set.Icc 0 1) := by
    obtain ⟨_, hcont⟩ := QVE.exists_forall_holderOnWith_extendedSolution C.toNNReal 0
      (√(Fintype.card n / p)) (ENNReal.ofReal p) 1
    refine ContinuousOn.norm (continuousOn_pi.2 fun i ↦ ?_)
    have hi := (hcont
      hs.isVarianceProfileWithBoundedSolution.hasBoundedSolution_profile i).continuousOn
        (by positivity)
    rw [QVE.profileKernel_uniformOn] at hi
    exact (hi.comp (show Continuous w by unfold w; fun_prop).continuousOn fun t ht ↦
      ⟨trivial, hw t ht⟩).add
      continuousOn_const
  have h0 : F 0 = 0 := by simp [F, w, c.extendedSolution_eq hs]
  have h1 : F 1 ≤ r := by
    by_contra! ht
    obtain ⟨t, hmem, heq⟩ := intermediate_value_Icc zero_le_one hc
      (show r ∈ Set.Icc (F 0) (F 1) from ⟨h0.trans_le hr.le, ht.le⟩)
    have hsqrt : √‖w t - e‖ ≤ r / (2 * D) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans ?_ hd⟩
      simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hmem.2
    have hb : F t ≤ D * √‖w t - e‖ := h _ (hw t hmem) heq.le
    linarith [(le_div_iff₀ (by positivity)).1 hsqrt]
  simpa [F, w] using h1

/-- The imaginary part of the mean selects the positive square root. -/
@[blueprint "lem:edge-root"
  (title := /-- Choice of root -/)
  (statement := /-- If $B>0$, $x\ge0$, $\Im a\ge0$ and $\lvert-x-Ba^2\rvert\le H\sqrt{x}^3$, then $\lvert\Im a-\sqrt{x}/\sqrt B\rvert\le Hx/\sqrt B$. -/)
  (proof := /-- Factor the difference of squares after multiplying $a$ by $\sqrt B$. The factor with positive imaginary shift has modulus at least $\sqrt x$. -/)
  (latexEnv := "lemma")]
private theorem positive_root {B x H : ℝ} {a : ℂ} (hB : 0 < B) (hx : 0 ≤ x)
    (ha : 0 ≤ a.im) (hw : ‖-(x : ℂ) - B * a ^ 2‖ ≤ H * √x ^ 3) :
    |a.im - (√B)⁻¹ * √x| ≤ H / √B * x := by
  let b := (√B : ℂ) * a
  have h : ‖b - √x * Complex.I‖ * ‖b + √x * Complex.I‖ ≤ H * √x ^ 3 := by
    rw [← norm_mul]
    have heq : (b - √x * Complex.I) * (b + √x * Complex.I) = -(-(x : ℂ) - B * a ^ 2) := by
      rw [mul_comm, ← sq_sub_sq]
      simp only [b, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hB.le,
        Real.sq_sqrt hx]
      ring
    rwa [heq, norm_neg]
  have h₁ : |√B * a.im - √x| ≤ ‖b - √x * Complex.I‖ := by
    simpa [b] using Complex.abs_im_le_norm (b - √x * Complex.I)
  have h₂ : √x ≤ ‖b + √x * Complex.I‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    simp [b, mul_nonneg (Real.sqrt_nonneg B) ha]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (Real.sqrt_pos.2 hB),
    ← abs_mul, abs_of_pos (Real.sqrt_pos.2 hB), mul_sub, mul_inv_cancel_left₀ (by positivity)]
  rcases hx.eq_or_lt with rfl | hx
  · have hn : ‖(B : ℂ) * a ^ 2‖ ≤ 0 := by
      simpa only [Complex.ofReal_zero, neg_zero, zero_sub, norm_neg, Real.sqrt_zero,
        zero_pow (by decide : 3 ≠ 0), mul_zero] using hw
    have heq := norm_le_zero_iff.mp hn
    have hzero : a = 0 := by simpa [hB.ne'] using heq
    simp [hzero]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hx)
  exact (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (norm_nonneg _)).trans
    (h.trans_eq (by rw [pow_succ, Real.sq_sqrt hx.le, mul_assoc]))


/-- The mean equation on the negative real ray gives the density expansion. -/
@[blueprint "lem:edge-mean-density"
  (title := /-- Density along the real ray -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, edge $(e,\gamma)$ of \cref{def:right-edge} and certificate of \cref{def:right-edge-certificate}, assume $\lvert-x-Ba^2\rvert\le H\sqrt{x}^3$ on $[0,d]$, $d,B>0$, where $a=\langle m(e-x)+u\rangle$. Then $\gamma^3 B=1$ and $\lvert\pi\rho(e-x)-\gamma^{3/2}\sqrt x\rvert\le(H/\sqrt B)x$ there. -/)
  (proof := /-- The imaginary part is nonnegative by \cref{lem:variance-profile-finite-bound,lem:right-edge-boundary}. Apply \cref{lem:edge-root,lem:right-edge-sqrt-limit} to \cref{def:qve-density-at} and use uniqueness of the limit. -/)
  (latexEnv := "lemma")]
private theorem mean_density {γ B H d : ℝ} (hs : IsVarianceProfile s C p 1)
    (he : IsRightEdge s e γ) (c : EdgeCertificate s e) (hB : 0 < B) (hd : 0 < d)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) d,
      let a := ∫ i, QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i + (c.u i : ℂ)
        ∂uniformOn Set.univ
      ‖-(x : ℂ) - B * a ^ 2‖ ≤ H * √x ^ 3) :
    γ ^ 3 * B = 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) d,
      |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x) -
        γ ^ (3 / 2 : ℝ) * √x| ≤ H / √B * x := by
  let ρ := fun x ↦ Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x)
  have herr (x) (hx : x ∈ Set.Icc (0 : ℝ) d) :
      |ρ x - (√B)⁻¹ * √x| ≤ H / √B * x := by
    let f := fun i ↦ QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i + (c.u i : ℂ)
    have hi : (∫ i, f i ∂uniformOn Set.univ).im = ρ x := by
      rw [← RCLike.im_eq_complex_im, ← integral_im .of_finite]
      simp [f, ρ, QVE.densityAt, Real.pi_ne_zero]
    rw [← hi]
    apply positive_root hB hx.1 _ (h x hx)
    rw [hi]
    simp only [ρ, QVE.densityAt, mul_inv_cancel_left₀ Real.pi_ne_zero]
    exact integral_nonneg
      (hs.isVarianceProfileWithBoundedSolution.isBoundedSolution_extendedSolution _).im_nonneg
  have heq : γ ^ (3 / 2 : ℝ) = (√B)⁻¹ := by
    refine tendsto_nhds_unique he.tendsto_densityAt
      (tendsto_div_sqrt_of_abs_sub_le (C := H / √B) ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
      with x hx hx' using herr x ⟨le_of_lt hx, le_of_lt hx'⟩
  rw [heq]
  refine ⟨?_, herr⟩
  have hsq := congrArg (fun a : ℝ ↦ a ^ 2) heq
  have hpow : (γ ^ (3 / 2 : ℝ)) ^ 2 = γ ^ 3 := by
    rw [← Real.rpow_mul_natCast he.pos.le]
    norm_num
  simp only [hpow, inv_pow, Real.sq_sqrt hB.le] at hsq
  rw [hsq, inv_mul_cancel₀ hB.ne']

/-- The edge bound gives a square-root modulus and the density coefficient with linear error. -/
-- leanbrowse: supporting = local expansion
@[blueprint "lem:edge-expansion"
  (title := /-- Local expansion -/)
  (statement := /-- For fixed $C,p,\Phi$ with $p>0$, there are $A\ge1,d>0$ uniform for nonempty matrices of \cref{def:variance-profile} with $L=1$, edge $(e,\gamma)$ of \cref{def:right-edge} and certificate with $\sum h_i=N$ of \cref{def:right-edge-certificate} with $u_i\le\Phi$. Then $\gamma^3 B=1$, $B=\langle(h/u)^3\rangle\in[1/A,A]$, $\lvert\pi\rho(e-x)-\gamma^{3/2}\sqrt x\rvert\le Ax$ on $[0,d]$ and $\lvert m_i(z)+u_i\rvert\le A\sqrt{\lvert z-e\rvert}$ on the closed upper half disk of radius $d$. -/)
  (proof := /-- Use \cref{lem:edge-scalar,lem:edge-absorption,lem:edge-continuation} for the modulus, then \cref{lem:edge-mean-density}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_expansion_of_edgeCertificate.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A d : ℝ, 1 ≤ A ∧ 0 < d ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {e γ : ℝ},
      IsVarianceProfile s C p 1 → IsRightEdge s e γ → ∀ c : EdgeCertificate s e,
      (∀ i, c.u i ≤ Φ) → (∑ i, c.h i) = (Fintype.card n : ℝ) →
      let B := ∫ i, (c.h i / c.u i) ^ 3 ∂uniformOn Set.univ
      γ ^ 3 * B = 1 ∧ 1 / A ≤ B ∧ B ≤ A ∧
      (∀ x ∈ Set.Icc (0 : ℝ) d,
        |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x) -
          γ ^ (3 / 2 : ℝ) * √x| ≤ A * x) ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z - e‖ ≤ d →
        ∀ i, ‖QVE.extendedSolution s.toKernel 0 z i + (c.u i : ℂ)‖ ≤ A * √‖z - e‖ := by
  obtain ⟨K, r, hK, hr, scalar⟩ := scalar_equation.{u} C p Φ hp
  let D := √(2 * K ^ 3)
  let R := min r (1 / (2 * K ^ 4))
  let d := (R / (2 * D)) ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R; positivity
  have hd : 0 < d := by unfold d; positivity
  let A := max (max K D) (K * D ^ 3 / √(1 / K))
  have hKA : K ≤ A := le_max_of_le_left (le_max_left _ _)
  refine ⟨A, d, hK.trans hKA, hd, ?_⟩
  intro n _ _ _ _ _ s e γ hs he c hu hn B
  let f := fun z i ↦ QVE.extendedSolution s.toKernel 0 z i + (c.u i : ℂ)
  have small (z : ℂ) (hz : 0 ≤ z.im) (hf : ‖f z‖ ≤ R) : ‖f z‖ ≤ D * √‖z - e‖ := by
    obtain ⟨hl, -, ha, hw⟩ := scalar hs c hu hn z hz (le_min_iff.mp hf).1
    exact absorb (by positivity) hl (norm_nonneg _) ha (le_min_iff.mp hf).2 hw
  have close {z : ℂ} (hz : 0 ≤ z.im) (hz' : ‖z - e‖ ≤ d) : ‖f z‖ ≤ R :=
    stay_small hs c hR hD small hz hz'
  have h0 : ‖(e : ℂ) - e‖ ≤ d := by simpa using hd.le
  obtain ⟨hl, hh, -⟩ := scalar hs c hu hn e (by simp) (close (by simp) h0 |>.trans
    (min_le_left _ _))
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hl
  obtain ⟨heq, herr⟩ := mean_density hs he c hB hd (H := K * D ^ 3) (by
    intro x hx
    have hx' : ‖((e - x : ℝ) : ℂ) - e‖ = x := by
      rw [Complex.ofReal_sub, sub_right_comm, sub_self, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hf := close (by simp) (hx'.trans_le hx.2)
    have hw := (scalar hs c hu hn (e - x : ℝ) (by simp) (le_min_iff.mp hf).1).2.2.2
    have hm := small _ (by simp) hf
    rw [hx'] at hm
    have h := hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 3)
      (by positivity))
    simpa only [Complex.ofReal_sub, sub_right_comm, sub_self, zero_sub, mul_pow, mul_assoc] using h)
  refine ⟨heq, (one_div_le_one_div_of_le (by positivity) hKA).trans hl, hh.trans hKA,
    fun x hx ↦ (herr x hx).trans (mul_le_mul_of_nonneg_right ?_ hx.1), fun z hz hz' i ↦ ?_⟩
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt hl)) (le_max_right _ _)
  · exact (norm_le_pi_norm (f z) i).trans ((small z hz (close hz hz')).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) (Real.sqrt_nonneg _)))

/-- The cube of the scale is the reciprocal mean cube of the weight-to-solution ratio. -/
@[blueprint "thm:edge-scale-formula"
  (title := /-- Scale formula -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, $p>0$, edge $(e,\gamma)$ of \cref{def:right-edge} and certificate of \cref{def:right-edge-certificate} with $\sum h_i=N$, $\gamma^3\sum(h_i/u_i)^3=N$. -/)
  (proof := /-- Apply \cref{lem:edge-expansion,lem:integral-uniform} with the finite maximum of the components and evaluate the uniform integral. -/)
  (latexEnv := "theorem")]
theorem IsRightEdge.scale_pow_mul_sum_eq_card.{u} {C p : ℝ} (hp : 0 < p)
    {n : Type u} [Fintype n] [DecidableEq n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}
    {e γ : ℝ} (hs : IsVarianceProfile s C p 1)
    (he : IsRightEdge s e γ) (c : EdgeCertificate s e)
    (hn : ∑ i, c.h i = (Fintype.card n : ℝ)) :
    γ ^ (3 : ℕ) * (∑ i, (c.h i / c.u i) ^ 3) = (Fintype.card n : ℝ) := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ c.u univ_nonempty
  obtain ⟨_, _, _, _, h⟩ := exists_forall_expansion_of_edgeCertificate C p (c.u i) hp
  have heq := (h hs he c (fun j ↦ hi j (mem_univ _)) hn).1
  rw [integral_uniformOn_univ, smul_eq_mul] at heq
  field_simp at heq
  simpa only [div_pow] using heq

end RandomMatrix

end
