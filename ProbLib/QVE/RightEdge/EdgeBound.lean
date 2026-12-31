/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Boundedness.RowConcentration
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.QVE.Basic
import ProbLib.QVE.Boundedness.Criterion
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.ProfileBound

/-!
# The bound at the right edge

For a variance matrix with a positive lower entry bound, the diagonal bounds the solution
in each fixed dimension. This gives a right edge and a certificate there. Testing certificates
against each other identifies the edge, and strict convexity identifies the solution vector.
A mean-square estimate gives an edge test using only positive row differences. Concentration
in the full row distance or nearly equal row sums give bounds throughout the upper half-plane.

## Main statements

* `RandomMatrix.edgeBound_iff` characterizes the bound by the value at the largest support point.
* `RandomMatrix.exists_edgeBound_of_concentration` uses directed row distances.
* `RandomMatrix.solutionBoundedBy_of_rowConcentration` and
  `RandomMatrix.exists_forall_solutionBoundedBy_of_sum_sub_le` give global bounds.
* `RandomMatrix.EdgeCertificate.extendedSolution_eq` identifies the vector in any certificate.
* `RandomMatrix.IsVarianceProfile.exists_isRightEdge` gives the edge and its scale.
* `RandomMatrix.SolutionBoundedBy.edgeBound` passes a global bound to the edge.

## Tags

quadratic vector equation, edge, bounded solution
-/

public section

open MeasureTheory ProbabilityTheory

namespace RandomMatrix

section Identification

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {C p e Φ : ℝ}

/-! ### Existence in fixed dimension -/

variable [Nonempty n]

/-- Every variance matrix with entries bounded below by a positive constant has a right edge. -/
@[blueprint "thm:right-edge-exists"
  (title := /-- Existence of the right edge -/)
  (statement := /-- A nonempty variance matrix of \cref{def:variance-profile} with $L=1$ has a right edge and a scale, \cref{def:right-edge}. -/)
  (proof := /-- Apply \cref{thm:right-edge-existence} with the bound of \cref{lem:variance-profile-finite-bound}. -/)
  (latexEnv := "theorem")]
theorem IsVarianceProfile.exists_isRightEdge (hs : IsVarianceProfile s C p 1) :
    ∃ e γ, IsRightEdge s e γ := by
  obtain ⟨_, _, hex⟩ :=
    exists_forall_rightEdge C p √(Fintype.card n / p) hs.isUniformlyPrimitive.pos
  obtain ⟨e, γ, he, _⟩ := hex hs.isVarianceProfileWithBoundedSolution
  exact ⟨e, γ, he⟩

/-! ### Identification of certificates -/

/-- A certificate can occur only at the largest support point. -/
-- leanbrowse: supporting = uniqueness of the certificate location
@[blueprint "lem:certificate-greatest"
  (title := /-- Location of a certificate -/)
  (statement := /-- In positive dimension under \cref{def:variance-profile} with $L=1$, a certificate at $e$ in \cref{def:right-edge-certificate} makes $e$ the largest support point of \cref{def:matrix-density-of-states}. -/)
  (proof := /-- Obtain the right edge and a certificate there by \cref{thm:right-edge-exists,thm:right-edge-certificate,lem:variance-profile-finite-bound}. Test each vector in the other equation by \cref{lem:right-edge-test-vector}. -/)
  (latexEnv := "lemma")]
theorem EdgeCertificate.isGreatest (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e) :
    IsGreatest (densityOfStates s).support e := by
  obtain ⟨b, γ, hb⟩ := hs.exists_isRightEdge
  obtain ⟨d, _⟩ :=
    exists_rightEdge_certificate hs.isUniformlyPrimitive.pos
      hs.isVarianceProfileWithBoundedSolution hb
  obtain ⟨i, hi⟩ := exists_le_of_certificate hs.symm c d.pos
  obtain ⟨j, hj⟩ := exists_le_of_certificate hs.symm d c.pos
  rw [le_antisymm (hi.trans_eq (d.equation i)) (hj.trans_eq (c.equation j))]
  exact hb.isGreatest

/-- The solution vector of a certificate is minus the solution at the edge. -/
@[blueprint "thm:certificate-is-solution"
  (title := /-- Certificates give the solution at the edge -/)
  (statement := /-- Let $s$ be a nonempty variance matrix of \cref{def:variance-profile} with $L=1$ and $(u,h)$ a certificate at $e$, \cref{def:right-edge-certificate}. Then $m_i(e)=-u_i$ for all $i$ for \cref{def:qve-extended-solution}. -/)
  (proof := /-- Identify the edge by \cref{thm:right-edge-exists,lem:certificate-greatest}. By \cref{lem:variance-profile-finite-bound,lem:right-edge-negative,lem:right-edge-real}, $-m(e)$ is a positive solution. Its weighted excess in \cref{prop:right-edge-excess} vanishes, so every square vanishes. -/)
  (latexEnv := "theorem")]
theorem EdgeCertificate.extendedSolution_eq (hs : IsVarianceProfile s C p 1)
    (c : EdgeCertificate s e) (i : n) :
    QVE.extendedSolution s.toKernel 0 e i = -(c.u i : ℂ) := by
  obtain ⟨b, γ, hb⟩ := hs.exists_isRightEdge
  obtain rfl := (c.isGreatest hs).unique hb.isGreatest
  have bound := hs.isVarianceProfileWithBoundedSolution
  choose v hv hm using hb.exists_extendedSolution_eq_neg bound
  have hexcess := sum_mul_sub_eq_of_certificate hs.symm c.pos hv c.equation c.linear
  simp only [bound.one_div_add_sum_eq hm, sub_self, mul_zero, Finset.sum_const_zero] at hexcess
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    div_nonneg (mul_nonneg (c.weight_pos j).le (sq_nonneg _))
      (mul_nonneg (hv j).le (sq_nonneg _))).1 hexcess.symm i (Finset.mem_univ i)
  have heq : v i = c.u i := by
    by_contra hne
    exact (div_pos (mul_pos (c.weight_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (mul_pos (hv i) (sq_pos_of_pos (c.pos i)))).ne' hi
  rw [hm, heq]

/-- A bound throughout the upper half-plane holds at the largest support point. -/
@[blueprint "cor:global-to-edge-bound"
  (title := /-- From a global bound to the edge -/)
  (statement := /-- In positive dimension under \cref{def:variance-profile} with $L=1$, \cref{def:matrix-solution-bounded} implies \cref{def:edge-bound} with the same bound at the largest support point of \cref{def:matrix-density-of-states}. -/)
  (proof := /-- Identify the point by \cref{thm:right-edge-exists} and apply \cref{thm:right-edge-certificate}. -/)
  (latexEnv := "corollary")]
theorem SolutionBoundedBy.edgeBound (hΦ : SolutionBoundedBy s Φ) (hs : IsVarianceProfile s C p 1)
    (he : IsGreatest (densityOfStates s).support e) : EdgeBound s e Φ := by
  obtain ⟨b, γ, hb⟩ := hs.exists_isRightEdge
  obtain rfl := he.unique hb.isGreatest
  exact exists_rightEdge_certificate hs.isUniformlyPrimitive.pos ⟨hs, hΦ⟩ hb

/-- The edge bound is a bound for the solution at the largest point of the support. -/
@[blueprint "thm:edge-bound-iff"
  (title := /-- Meaning of the edge bound -/)
  (statement := /-- For a nonempty variance matrix of \cref{def:variance-profile} with $L=1$, \cref{def:edge-bound} holds at $e$ with $\Phi$ if and only if $e$ is the largest point of the support of \cref{def:matrix-density-of-states} and $|m_i(e)|\le\Phi$ for all $i$ in \cref{def:qve-extended-solution}. -/)
  (proof := /-- Use \cref{lem:certificate-greatest,thm:certificate-is-solution}. For the converse obtain a certificate by \cref{cor:global-to-edge-bound,lem:variance-profile-finite-bound}. -/)
  (latexEnv := "theorem")]
theorem edgeBound_iff (hs : IsVarianceProfile s C p 1) :
    EdgeBound s e Φ ↔ IsGreatest (densityOfStates s).support e ∧
      ∀ i, ‖QVE.extendedSolution s.toKernel 0 e i‖ ≤ Φ := by
  have norm_eq (c : EdgeCertificate s e) (i : n) :
      ‖QVE.extendedSolution s.toKernel 0 e i‖ = c.u i := by
    rw [c.extendedSolution_eq hs, norm_neg, Complex.norm_real, Real.norm_of_nonneg (c.pos i).le]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.isGreatest hs, fun i ↦ (norm_eq c i).trans_le (hc i)⟩
  · rintro ⟨he, hΦ⟩
    obtain ⟨c, _⟩ :=
      SolutionBoundedBy.edgeBound hs.isVarianceProfileWithBoundedSolution.norm_solution_le hs he
    exact ⟨c, fun i ↦ (norm_eq c i).symm.trans_le (hΦ i)⟩

end Identification

/-! ### Mean square of the edge vector -/

open Finset

section MeanSquare

variable {r e : ℝ} {n : Type*} [Fintype n] {s : Matrix n n ℝ}

/-- The quadratic term of the real equation has mean square at most one. -/
@[blueprint "lem:edge-quadratic-mean"
  (title := /-- Mean square of the quadratic term -/)
  (statement := /-- For a symmetric nonnegative matrix $s$ with a certificate $(u,h)$ at $e$ as in \cref{def:right-edge-certificate}, $\sum_i (u_i(su)_i)^2\le N$. -/)
  (proof := /-- Set $w_i=u_i^2/h_i$. Cauchy--Schwarz gives $(su)_i^2\le(sh)_i(sw)_i$. Multiply by $u_i^2$, sum and use symmetry and $sh=1/w$. -/)
  (latexEnv := "lemma")]
private theorem EdgeCertificate.sum_sq_mul_le (c : EdgeCertificate s e)
    (hs : ∀ i j, 0 ≤ s i j) (hsymm : ∀ i j, s i j = s j i) :
    ∑ i, (c.u i * ∑ j, s i j * c.u j) ^ 2 ≤ Fintype.card n := by
  let w := fun j ↦ c.u j ^ 2 / c.h j
  have cancel (i : n) : c.u i ^ 2 * (∑ j, s i j * c.h j) = c.h i := by
    rw [c.linear, mul_div_cancel₀ _ (sq_pos_of_pos (c.pos i)).ne']
  calc
    _ ≤ ∑ i, c.h i * ∑ j, s i j * w j := by
      refine sum_le_sum fun i _ ↦ ?_
      have cs : (∑ j, s i j * c.u j) ^ 2 ≤
          (∑ j, s i j * c.h j) * ∑ j, s i j * w j := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
          (fun j _ ↦ mul_nonneg (hs i j) (c.weight_pos j).le)
          (fun j _ ↦ mul_nonneg (hs i j) (div_nonneg (sq_nonneg _) (c.weight_pos j).le))
          fun j _ ↦ ?_
        rw [mul_pow, mul_mul_mul_comm, ← sq, show c.h j * w j = c.u j ^ 2 from
          mul_div_cancel₀ _ (c.weight_pos j).ne']
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans_eq (by rw [← mul_assoc, cancel])
    _ = ∑ _ : n, (1 : ℝ) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      simp_rw [← mul_assoc, ← sum_mul, hsymm _ j, mul_comm (c.h _), c.linear]
      unfold w
      rw [div_mul_div_cancel₀ (sq_pos_of_pos (c.pos j)).ne', div_self (c.weight_pos j).ne']
    _ = _ := by simp

variable [Nonempty n]

/-- A lower bound on the row sums bounds the edge from below. -/
@[blueprint "lem:edge-row-lower"
  (title := /-- Lower bound on the edge -/)
  (statement := /-- For a nonempty nonnegative matrix with row sums at least $r>0$, a certificate at $e$ in \cref{def:right-edge-certificate} implies $2\sqrt r\le e$. -/)
  (proof := /-- At a minimum of $u$ the equation gives $e\ge1/u_i+ru_i\ge2\sqrt r$. -/)
  (latexEnv := "lemma")]
private theorem EdgeCertificate.two_mul_sqrt_le (c : EdgeCertificate s e) (hr : 0 < r)
    (hs : ∀ i j, 0 ≤ s i j) (hrow : ∀ i, r ≤ ∑ j, s i j) : 2 * √r ≤ e := by
  obtain ⟨i, hi⟩ := Finite.exists_min c.u
  rw [← c.equation i]
  calc
    _ ≤ 1 / c.u i + r * c.u i := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (c.pos i)]
      nlinarith only [sq_nonneg (√r * c.u i - 1), congrArg (· * c.u i ^ 2) (Real.sq_sqrt hr.le)]
    _ ≤ _ := by
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_right (hrow i) (c.pos i).le).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi j) (hs i j)

/-- The reciprocal of the least row sum controls the mean square at the edge. -/
-- leanbrowse: supporting = mean square at the edge
@[blueprint "lem:edge-mean-square"
  (title := /-- Mean square at the edge -/)
  (statement := /-- For a nonempty symmetric nonnegative matrix with row sums at least $r>0$, any certificate as in \cref{def:right-edge-certificate} satisfies $\sum_i u_i^2\le N/r$. -/)
  (proof := /-- By \cref{lem:edge-row-lower}, $2\sqrt r\,u_i\le 1+u_i(su)_i$. Square, use $(1+x)^2\le 2(1+x^2)$ and sum by \cref{lem:edge-quadratic-mean}. -/)
  (latexEnv := "lemma")]
theorem EdgeCertificate.sum_sq_le (c : EdgeCertificate s e) (hr : 0 < r)
    (hs : ∀ i j, 0 ≤ s i j) (hsymm : ∀ i j, s i j = s j i)
    (hrow : ∀ i, r ≤ ∑ j, s i j) : ∑ i, c.u i ^ 2 ≤ Fintype.card n / r := by
  have point (i : n) :
      c.u i ^ 2 * r ≤ (1 + (c.u i * ∑ j, s i j * c.u j) ^ 2) / 2 := by
    have lower := (c.two_mul_sqrt_le hr hs hrow).trans_eq (c.equation i).symm
    have h := mul_le_mul_of_nonneg_left lower (c.pos i).le
    rw [mul_add, mul_div_cancel₀ _ (c.pos i).ne'] at h
    have hu := c.pos i
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le] at hsq
    nlinarith only [hsq, sq_nonneg (1 - c.u i * ∑ j, s i j * c.u j)]
  rw [le_div_iff₀ hr, sum_mul]
  refine (sum_le_sum fun i _ ↦ point i).trans ?_
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith [c.sum_sq_mul_le hs hsymm]

/-! ### Directed row distances -/

omit [Nonempty n] in
/-- Only the positive part of a row difference can increase the reciprocal. -/
@[blueprint "lem:edge-row-reciprocal"
  (title := /-- A one-sided estimate for reciprocals -/)
  (statement := /-- For a certificate $(u,h)$ of \cref{def:right-edge-certificate} with $\sum u_j^2\le N/r$, $r>0$, we have $\sqrt r(1/u_k-1/u_i)\le\sqrt{N\sum_j(s_{ij}-s_{kj})_+^2}$. -/)
  (proof := /-- Subtract the real equations, discard negative summands and apply Cauchy--Schwarz. -/)
  (latexEnv := "lemma")]
private theorem EdgeCertificate.div_sub_div_le (c : EdgeCertificate s e) (hr : 0 < r)
    (hu : ∑ i, c.u i ^ 2 ≤ Fintype.card n / r) (i k : n) :
    √r / c.u k - √r / c.u i ≤
      √(Fintype.card n * ∑ j, (max (s i j - s k j) 0) ^ 2) := by
  let d := fun j ↦ max (s i j - s k j) 0
  have diff : 1 / c.u k - 1 / c.u i ≤ ∑ j, d j * c.u j := by
    have eq : 1 / c.u k - 1 / c.u i = ∑ j, s i j * c.u j - ∑ j, s k j * c.u j := by
      linarith [c.equation i, c.equation k]
    rw [eq, ← sum_sub_distrib]
    exact sum_le_sum fun j _ ↦ by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (c.pos j).le
  rw [div_eq_mul_one_div, div_eq_mul_one_div √r, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left diff (Real.sqrt_nonneg _)).trans ?_
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hr.le]
  calc
    _ ≤ r * ((∑ j, d j ^ 2) * ∑ j, c.u j ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ d c.u) hr.le
    _ = (∑ j, c.u j ^ 2) * r * ∑ j, d j ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).1 hu) (sum_nonneg fun _ _ ↦ sq_nonneg _)

end MeanSquare

/-- Concentration of the rows in the directed distance bounds the solution at the edge. -/
@[blueprint "thm:edge-of-concentration"
  (title := /-- Directed row concentration -/)
  (statement := /-- Let $s$ be nonempty as in \cref{def:variance-profile} with $L=1$, with row sums at least $r>0$. Put $d_{ik}^2=N\sum_j(s_{ij}-s_{kj})_+^2$, $d_{ik}\ge0$. If $t>0$ and $\sum_k(t^{-1}+d_{ik})^{-2}\ge N/r^2$ for every $i$, then \cref{def:edge-bound} holds at some $e$ with $\Phi=t\sqrt r$. -/)
  (proof := /-- Obtain a certificate by \cref{thm:right-edge-exists,lem:variance-profile-finite-bound,thm:right-edge-certificate}. If $u_i>t\sqrt r$, then $u_k>\sqrt r/(t^{-1}+d_{ik})$ by \cref{lem:edge-row-reciprocal}. Square and sum to contradict \cref{lem:edge-mean-square}. -/)
  (latexEnv := "theorem")]
theorem exists_edgeBound_of_concentration {C p r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {s : Matrix n n ℝ}
    (hs : IsVarianceProfile s C p 1) (hrow : ∀ i, r ≤ ∑ j, s i j)
    (hconc : ∀ i, (Fintype.card n : ℝ) / r ^ 2 ≤
      ∑ k, (t⁻¹ + √(Fintype.card n * ∑ j, (max (s i j - s k j) 0) ^ 2))⁻¹ ^ 2) :
    ∃ e, EdgeBound s e (t * √r) := by
  let _ : MeasurableSpace n := ⊤
  obtain ⟨e, γ, he⟩ := hs.exists_isRightEdge
  obtain ⟨c, _⟩ :=
    exists_rightEdge_certificate hs.isUniformlyPrimitive.pos
      hs.isVarianceProfileWithBoundedSolution he
  have hu := c.sum_sq_le hr hs.nonneg hs.symm hrow
  refine ⟨e, c, fun i ↦ ?_⟩
  by_contra! hi
  have hi' : √r / c.u i < t⁻¹ := by
    rw [div_lt_iff₀ (c.pos i), lt_inv_mul_iff₀ ht]
    exact hi
  apply hu.not_gt
  calc
    _ = r * (Fintype.card n / r ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hconc i) hr.le
    _ < _ := by
      rw [mul_sum]
      refine sum_lt_sum_of_nonempty univ_nonempty fun k _ ↦ ?_
      let a := t⁻¹ + √(Fintype.card n * ∑ j, (max (s i j - s k j) 0) ^ 2)
      have hlt : √r * a⁻¹ < c.u k := by
        rw [mul_inv_lt_iff₀ (by unfold a; positivity), mul_comm, ← div_lt_iff₀ (c.pos k)]
        unfold a
        linarith only [c.div_sub_div_le hr hu i k, hi']
      simpa only [mul_pow, Real.sq_sqrt hr.le] using
        pow_lt_pow_left₀ hlt (by unfold a; positivity) two_ne_zero

/-! ### Bounds throughout the upper half-plane -/

open scoped NNReal

/-- A single strict crossing for the full row distances bounds the solution everywhere. -/
@[blueprint "thm:bounded-of-concentration"
  (title := /-- Row concentration for a global bound -/)
  (statement := /-- Let $s$ be nonempty as in \cref{def:variance-profile} with $L=1$. If the squared concentration of \cref{def:qve-row-concentration} for the uniform measure, zero shift and profile $Ns$ exceeds $p^{-2}$ at $t\ge0$, then \cref{def:matrix-solution-bounded} holds with $\Phi=t\sqrt p$. -/)
  (proof := /-- Use \cref{lem:flat-matrix-profile,lem:profile-finite,lem:profile-kernel-finite,lem:profile-kernel-reversible}. Primitivity gives one diagonal block by \cref{lem:uniformly-primitive-iff,lem:qve-strong-diagonal-blocks}. Apply \cref{thm:qve-l2-strong-diagonal,thm:qve-solution-spec,prop:qve-l2-to-sup} with $\Lambda=1/\sqrt p$ and zero shift. -/)
  (latexEnv := "theorem")]
theorem solutionBoundedBy_of_rowConcentration {C p : ℝ} {t : ℝ≥0} {n : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n]
    {s : Matrix n n ℝ} (hs : IsVarianceProfile s C p 1)
    (ht : ENNReal.ofReal (p⁻¹) ^ 2 <
      QVE.rowConcentration (uniformOn Set.univ) 0 (fun i j ↦ Fintype.card n * s i j) t) :
    SolutionBoundedBy s (t * √p) := by
  have hp := hs.isUniformlyPrimitive.pos
  have hS := QVE.isProfile_card_mul_of_le_div_card hs.nonneg hs.isFlat hs.symm
  have := hS.isFiniteKernel
  have hdiag : QVE.HasStrongDiagonal s.toKernel (uniformOn Set.univ) p := by
    have h := (Matrix.isUniformlyPrimitive_toKernel_iff hs.nonneg).2 hs.isUniformlyPrimitive
    have hblock := QVE.hasStrongDiagonal_of_blocks (κ := s.toKernel) (π := uniformOn Set.univ)
      (b := fun _ : n ↦ ()) measurable_const (φ := p.toNNReal) fun i ↦ by
        simpa using! h.smul_le_pow i
    simpa [Real.coe_toNNReal _ hp.le] using hblock
  intro z hz i
  rw [← QVE.profileKernel_uniformOn] at hdiag ⊢
  refine ((QVE.isSolution_solution _ measurable_zero hz).norm_le_div_of_lt_rowConcentration hS
    (Λ := ((√p)⁻¹).toNNReal) (t := t)
    (by simp [hp]) (hdiag.eLpNorm_solution_le hS.isReversible hp measurable_zero z)
    (.inl rfl) ?_ i).trans_eq ?_
  · refine lt_of_eq_of_lt ?_ ht
    change ENNReal.ofReal (√p)⁻¹ ^ 4 = _
    rw [show 4 = 2 * 2 by rfl, pow_mul, ← ENNReal.ofReal_pow (by positivity), inv_pow,
      Real.sq_sqrt hp.le]
  · rw [Real.coe_toNNReal _ (by positivity), div_inv_eq_mul]

/-- Nearly equal row sums give a global bound, uniformly in the dimension. -/
@[blueprint "thm:bounded-of-row-sums"
  (title := /-- Nearly equal row sums -/)
  (statement := /-- For each $C$ and $p>0$ there is $\delta>0$ such that every nonempty matrix of \cref{def:variance-profile} with $L=1$ whose row sums differ by at most $\delta$ satisfies \cref{def:matrix-solution-bounded} with $\Phi=1/\sqrt p+1$. -/)
  (proof := /-- Let $d_i$ be the deficit of row $i$ from the largest row sum, divided by $N$. Adding $d_i+d_j$ makes all masses equal and at least $p$ by \cref{lem:matrix-kernel-mass}. Apply \cref{cor:qve-constant-mass-bound} there and return to the original matrix by \cref{thm:profile-bound}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_solutionBoundedBy_of_sum_sub_le.{u} (C p : ℝ) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfile s C p 1 →
      (∀ i k, (∑ j, s i j) - (∑ j, s k j) ≤ δ) → SolutionBoundedBy s ((√p)⁻¹ + 1) := by
  obtain ⟨_, r₀, _, hr₀, perturb⟩ :=
    exists_forall_solutionBoundedBy_of_row_distance.{u} (C + 2) p (√p)⁻¹ hp
  let δ := min 1 (r₀ / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro n _ _ _ _ _ s hs hspread
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  have hlo (i j : n) : p / Fintype.card n ≤ s i j := by
    simpa using hs.isUniformlyPrimitive.div_card_le_pow i j
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ ∑ j, s i j
  let R := ∑ j, s k j
  let d := fun i ↦ (R - ∑ j, s i j) / Fintype.card n
  have hd (i) : 0 ≤ d i := div_nonneg (sub_nonneg.2 (hk i)) hN.le
  have hsum (x : ℝ) : ∑ _ : n, x / Fintype.card n = x := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']
  have hR : p ≤ R + ∑ i, d i :=
    (hsum p).symm.trans_le ((sum_le_sum fun j _ ↦ hlo k j).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hd i)))
  let T := Matrix.of fun i j ↦ s i j + (d i + d j)
  have hT (i j) : s i j ≤ T i j := le_add_of_nonneg_right (add_nonneg (hd i) (hd j))
  have hdiff (i j) : T i j - s i j ≤ 2 * δ / Fintype.card n := by
    simp only [T, Matrix.of_apply, add_sub_cancel_left, d, ← add_div, two_mul]
    exact div_le_div_of_nonneg_right (add_le_add (hspread k i) (hspread k j)) hN.le
  have flat : Matrix.IsFlat T (C + 2) := by
    intro i j
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show δ ≤ 1 from min_le_left _ _) zero_le_two) hN.le
    rw [add_div]
    linarith only [h, hs.isFlat i j, hdiff i j]
  have h0 (i j) := (hs.nonneg i j).trans (hT i j)
  have mass (i) : (T.toKernel i).real Set.univ = R + ∑ j, d j := by
    rw [Matrix.measureReal_toKernel_univ h0]
    simp only [T, Matrix.of_apply, sum_add_distrib, d, hsum]
    ring
  have hb : IsVarianceProfileWithBoundedSolution T (C + 2) p 1 (√p)⁻¹ := by
    refine ⟨⟨h0, flat, ⟨hp, one_ne_zero, ?_⟩, ?_⟩, fun z _ i ↦ ?_⟩
    · intro i j
      rw [pow_one]
      exact (hlo i j).trans (hT i j)
    · intro i j
      simp only [T, Matrix.of_apply, hs.symm i j, add_comm (d i)]
    · exact (QVE.norm_solution_le_of_const_mass (hp.trans_le hR) mass z i).trans
        (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hR))
  have dist (i) : ∑ j, |T i j - s i j| ≤ 2 * δ := by
    refine (sum_le_sum fun j _ ↦ ?_).trans_eq (hsum (2 * δ))
    rw [abs_of_nonneg (sub_nonneg.2 (hT i j))]
    exact hdiff i j
  exact (perturb hb hs.symm hlo (fun i j ↦ (hT i j).trans (flat i j)) dist (by positivity)
    (by linarith [show δ ≤ r₀ / 2 from min_le_right _ _])).1.norm_solution_le

end RandomMatrix

end
