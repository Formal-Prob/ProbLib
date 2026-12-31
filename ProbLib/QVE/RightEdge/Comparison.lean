/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.RightEdge.Shape

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.StabilityOutside

/-!
# Positive vectors and comparison at the right edge

The right edge gives two positive vectors that control its displacement under a
change of variances. Weighting the tangent inequality for the reciprocal by the
square root coefficients cancels the linear terms.

## Main statements

* `RandomMatrix.exists_rightEdge_certificate` constructs the two positive vectors.
* `RandomMatrix.abs_sub_le_of_certificates` controls the displacement by the row distance.
* `RandomMatrix.IsRightEdge.one_le_mul_scale_pow` bounds the scale from below.

## Main definitions

* `RandomMatrix.EdgeCertificate` packages the two vectors and their equations.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
  [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {C p Φ e γ : ℝ} {L : ℕ}

/-! ### Real values at and above the edge -/

/-- Each component is supported to the left of the right edge. -/
-- leanbrowse: supporting = exterior integrals
@[blueprint "lem:right-edge-ae"
  (title := /-- Component support -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge}, $y\le e$ almost surely for every component measure. -/)
  (proof := /-- Use the common support in \cref{cor:qve-spectral-support,lem:matrix-global-profile,lem:profile-finite}. -/)
  (latexEnv := "lemma")]
theorem IsRightEdge.ae_le (he : IsRightEdge s e γ)
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) (i : n) :
    ∀ᵐ y ∂QVE.spectralMeasure s.toKernel 0 i, y ≤ e := by
  have h := QVE.support_spectralMeasure_eq hs.hasBoundedSolution_profile i
  rw [QVE.profileKernel_uniformOn] at h
  filter_upwards [Measure.support_mem_ae] with y hy
  exact he.isGreatest.2 (h ▸ hy)

/-- Above the edge the solution is real, and its negative is the integral of `1 / (x - y)`. -/
-- leanbrowse: supporting = exterior integrals
@[blueprint "lem:right-edge-transform"
  (title := /-- Exterior transform -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge}, $m_i(x)=-\int(x-y)^{-1}\,d\sigma_i(y)$ for $x>e$. -/)
  (proof := /-- Use the distance $x-e$ in \cref{lem:qve-extended-outside} by \cref{lem:right-edge-ae}, then apply \cref{lem:stieltjes-apply}. -/)
  (latexEnv := "lemma")]
theorem IsRightEdge.extendedSolution_eq_neg_integral (he : IsRightEdge s e γ)
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) {x : ℝ} (hx : e < x) (i : n) :
    QVE.extendedSolution s.toKernel 0 x i =
      -((∫ y, 1 / (x - y) ∂QVE.spectralMeasure s.toKernel 0 i : ℝ) : ℂ) := by
  rw [QVE.extendedSolution_eq_resolventTransform measurable_zero (by simp) (sub_pos.2 hx),
    resolventTransform_eq_integral_inv, ← integral_complex_ofReal, ← integral_neg]
  · refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Complex.ofReal_inv, Complex.ofReal_sub, one_div,
      ← inv_neg, neg_sub]
  · filter_upwards [he.ae_le hs i] with y hy
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (sub_le_sub_left hy x).trans (le_abs_self _)

/-- The boundary solution is continuous along the real line. -/
-- leanbrowse: supporting = passage to the edge
@[blueprint "lem:right-edge-continuous"
  (title := /-- Continuity along the real line -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution}, $m_i$ is continuous on the real line. -/)
  (proof := /-- Restrict \cref{thm:qve-extended-holder} for \cref{lem:matrix-global-profile,lem:profile-finite}. -/)
  (latexEnv := "lemma")]
theorem IsVarianceProfileWithBoundedSolution.continuous_extendedSolution
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) (i : n) :
    Continuous fun x : ℝ ↦ QVE.extendedSolution s.toKernel 0 x i := by
  obtain ⟨K, h⟩ := QVE.exists_forall_holderOnWith_extendedSolution C.toNNReal 0 Φ
    (ENNReal.ofReal p) L
  have hc := (h hs.hasBoundedSolution_profile i).continuousOn (by positivity)
  rw [QVE.profileKernel_uniformOn] at hc
  exact hc.comp_continuous Complex.continuous_ofReal (by simp)

/-- At a real parameter the extension satisfies the QVE. -/
-- leanbrowse: supporting = real and imaginary equations
@[blueprint "lem:right-edge-boundary"
  (title := /-- Boundary equation -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution}, the extension at real $x$ solves the equation with bound $\Phi$. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves,lem:matrix-global-profile,lem:profile-finite}. -/)
  (latexEnv := "lemma")]
theorem IsVarianceProfileWithBoundedSolution.isBoundedSolution_extendedSolution
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) (x : ℝ) :
    QVE.IsBoundedSolution s.toKernel 0 Φ x (QVE.extendedSolution s.toKernel 0 x) := by
  simpa only [QVE.profileKernel_uniformOn] using
    QVE.isBoundedSolution_extendedSolution hs.hasBoundedSolution_profile trivial (z := x) (by simp)

/-- The real equation for the negative of a real boundary value. -/
-- leanbrowse: supporting = real equation
@[blueprint "lem:right-edge-real"
  (title := /-- Real equation -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution}, if $m(x)=-u$ is real then $1/u_i+(su)_i=x$. -/)
  (proof := /-- Substitute into \cref{lem:right-edge-boundary} and evaluate the matrix integral. -/)
  (latexEnv := "lemma")]
theorem IsVarianceProfileWithBoundedSolution.one_div_add_sum_eq
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) {x : ℝ} {u : n → ℝ}
    (hu : ∀ i, QVE.extendedSolution s.toKernel 0 x i = -(u i : ℂ)) (i : n) :
    1 / u i + ∑ j, s i j * u j = x := by
  have h := (hs.isBoundedSolution_extendedSolution x).neg_inv_eq i
  rw [Matrix.integral_toKernel hs.nonneg] at h
  simp only [hu, inv_neg, neg_neg, Pi.zero_apply, Complex.ofReal_zero, add_zero,
    Complex.real_smul, mul_neg, Finset.sum_neg_distrib] at h
  rw [one_div, ← eq_sub_iff_add_eq]
  exact_mod_cast (show ((u i : ℂ)⁻¹) = x - ∑ j, (s i j : ℂ) * u j by
    simpa only [sub_eq_add_neg] using h)

/-- At the edge every component is strictly negative. -/
-- leanbrowse: supporting = identification of the certificate
@[blueprint "lem:right-edge-negative"
  (title := /-- Sign at the edge -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge}, $m_i(e)$ is real and strictly negative. -/)
  (proof := /-- By \cref{lem:right-edge-transform,lem:right-edge-ae} the exterior values are real and nonpositive. Pass to the limit by \cref{lem:right-edge-continuous} and exclude zero by \cref{lem:right-edge-boundary}. -/)
  (latexEnv := "lemma")]
theorem IsRightEdge.exists_extendedSolution_eq_neg (he : IsRightEdge s e γ)
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) (i : n) :
    ∃ a : ℝ, 0 < a ∧ QVE.extendedSolution s.toKernel 0 e i = -(a : ℂ) := by
  let m := fun x : ℝ ↦ QVE.extendedSolution s.toKernel 0 x i
  have ht : Tendsto m (𝓝[>] e) (𝓝 (m e)) :=
    ((hs.continuous_extendedSolution i).tendsto e).mono_left nhdsWithin_le_nhds
  have hre : (m e).re ≤ 0 := by
    refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : e < x)
    simp only [Function.comp_apply, m, he.extendedSolution_eq_neg_integral hs hx, Complex.neg_re,
      Complex.ofReal_re, neg_nonpos]
    refine integral_nonneg_of_ae ?_
    filter_upwards [he.ae_le hs i] with y hy
    exact one_div_nonneg.2 (sub_nonneg.2 (hy.trans hx.le))
  have him : (m e).im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : e < x)
    simp [m, he.extendedSolution_eq_neg_integral hs hx]
  have hreal : m e = -((-(m e).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨-(m e).re, lt_of_le_of_ne (neg_nonneg.2 hre) ?_, hreal⟩
  intro hz
  exact (hs.isBoundedSolution_extendedSolution e).ne_zero i (hreal.trans (by rw [← hz]; simp))

/-- The imaginary part divided by the square root solves the linearised equation in the limit. -/
@[blueprint "lem:right-edge-linear"
  (title := /-- Linearised equation -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution}, if $m(e)=-u$ is real and $\Im m_i(e-x)/\sqrt x\to h_i$ for every $i$ as $x\downarrow0$, then $(sh)_i=h_i/u_i^2$. -/)
  (proof := /-- Divide \cref{lem:qve-bounded-im} for \cref{lem:right-edge-boundary} by $\sqrt x$ and pass to the limit using \cref{lem:right-edge-continuous}. -/)
  (latexEnv := "lemma")]
private theorem linear_eq_of_tendsto (hs : IsVarianceProfileWithBoundedSolution s C p L Φ)
    {u h : n → ℝ} (hu : ∀ i, QVE.extendedSolution s.toKernel 0 e i = -(u i : ℂ))
    (ht : ∀ i, Tendsto (fun x : ℝ ↦ (QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i).im / √x)
      (𝓝[>] 0) (𝓝 (h i))) (i : n) : ∑ j, s i j * h j = h i / (u i) ^ 2 := by
  have hm : Tendsto (fun x : ℝ ↦ QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i)
      (𝓝[>] 0) (𝓝 (-(u i : ℂ))) := by
    rw [← hu]
    exact ((hs.continuous_extendedSolution i).tendsto e).comp (by
      simpa using (tendsto_const_nhds (x := e)).sub
        (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
  have hne := (hs.isBoundedSolution_extendedSolution e).ne_zero i
  rw [hu] at hne
  have hl := (ht i).div (hm.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hl
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦
    (ht j).const_mul (s i j)) (hl.congr' ?_)
  filter_upwards with x
  have hb := hs.isBoundedSolution_extendedSolution (e - x)
  rw [Pi.div_apply, hb.im_eq, Matrix.integral_toKernel hs.nonneg, Complex.ofReal_im, zero_add,
    div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hb.ne_zero i)))]
  simp only [Finset.sum_div, smul_eq_mul, mul_div_assoc]

/-! ### Positive certificates -/

/-- At the right edge of a bounded profile there is a certificate, and its solution vector is
bounded by `Φ`. -/
@[blueprint "thm:right-edge-certificate"
  (title := /-- Positive vectors at the edge -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge} with $p>0$ and fixed $L$, there is a certificate of \cref{def:right-edge-certificate} whose first vector satisfies $u_i\le\Phi$. -/)
  (proof := /-- Take $u=-m(e)$ by \cref{lem:right-edge-negative,lem:right-edge-boundary,lem:right-edge-real}. Use the coefficients of \cref{lem:right-edge-components} in \cref{lem:right-edge-sqrt-limit,lem:right-edge-linear}. -/)
  (latexEnv := "theorem")]
theorem exists_rightEdge_certificate (hp : 0 < p)
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) (he : IsRightEdge s e γ) :
    ∃ c : EdgeCertificate s e, ∀ i, c.u i ≤ Φ := by
  choose u hu hm using he.exists_extendedSolution_eq_neg hs
  obtain ⟨A, hA, hexp⟩ := exists_forall_rightEdge_components C ⟨p, hp.le⟩ Φ L
  obtain ⟨h, hh, herr⟩ := hexp hs he.isGreatest
  refine ⟨⟨u, h, hu, fun i ↦ lt_of_lt_of_le (by positivity) (hh i).1, hs.one_div_add_sum_eq hm,
    linear_eq_of_tendsto hs hm fun i ↦ tendsto_div_sqrt_of_abs_sub_le
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).mono fun x (hx : 0 < x) ↦
        herr i x hx.le)⟩, fun i ↦ ?_⟩
  change u i ≤ Φ
  simpa [hm, abs_of_pos (hu i)] using (hs.isBoundedSolution_extendedSolution e).norm_le i

/-! ### Comparison by convexity -/

section Comparison

variable {ι : Type*} [Fintype ι] {S T : Matrix ι ι ℝ} {u h v : ι → ℝ} {b r : ℝ}

/-- The weighted excess is exactly the remainder in the tangent inequality. -/
@[blueprint "prop:right-edge-excess"
  (title := /-- Weighted excess -/)
  (statement := /-- For symmetric $S$ with $1/u_i+(Su)_i=e$ and $(Sh)_i=h_i/u_i^2$, and positive $u,v$, the sum $\sum_i h_i(1/v_i+(Sv)_i-e)$ equals $\sum_i h_i(v_i-u_i)^2/(v_i u_i^2)$. -/)
  (proof := /-- Move $S$ across the pairing with $h$ and expand the reciprocal. -/)
  (latexEnv := "proposition")]
theorem sum_mul_sub_eq_of_certificate (hs : ∀ i j, S i j = S j i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (he : ∀ i, 1 / u i + ∑ j, S i j * u j = e)
    (hh : ∀ i, ∑ j, S i j * h j = h i / (u i) ^ 2) :
    ∑ i, h i * (1 / v i + ∑ j, S i j * v j - e) =
      ∑ i, h i * (v i - u i) ^ 2 / (v i * (u i) ^ 2) := by
  have pair (w : ι → ℝ) :
      ∑ i, h i * ∑ j, S i j * w j = ∑ i, h i / (u i) ^ 2 * w i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hh, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hs j i]; ring
  simp_rw [show ∀ i, h i * (1 / v i + ∑ j, S i j * v j - e) =
    h i * (1 / v i + ∑ j, S i j * v j - (1 / u i + ∑ j, S i j * u j)) by
      intro i; rw [he]]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, pair]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hu i
  have := hv i
  field_simp
  ring

/-- The row distance controls the change of the matrix product on a positive vector. -/
-- leanbrowse: supporting = comparing the certificate equations
@[blueprint "lem:edge-row-change"
  (title := /-- Change of a row -/)
  (statement := /-- For real matrices on a finite set with row differences of absolute sum at most $r$ and $0<v_i\le\Phi$, $\lvert(Sv)_i-(Tv)_i\rvert\le\Phi r$. -/)
  (proof := /-- Bound each summand by $\Phi\lvert S_{ij}-T_{ij}\rvert$. -/)
  (latexEnv := "lemma")]
theorem abs_row_sub_le (hv : ∀ i, 0 < v i) (hΦ : ∀ i, v i ≤ Φ)
    (hr : ∀ i, ∑ j, |S i j - T i j| ≤ r) (i : ι) :
    |∑ j, S i j * v j - ∑ j, T i j * v j| ≤ Φ * r := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hr i) ((hv i).le.trans (hΦ i))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sub_mul, abs_mul, abs_of_pos (hv j), mul_comm Φ]
  exact mul_le_mul_of_nonneg_left (hΦ j) (abs_nonneg _)

variable [Nonempty ι]

/-- Every positive trial vector has at least one row whose value reaches the edge. -/
-- leanbrowse: supporting = variational comparison
@[blueprint "lem:right-edge-test-vector"
  (title := /-- Test by a positive vector -/)
  (statement := /-- In positive dimension let $S$ be symmetric with a certificate $(u,h)$ at $e$ as in \cref{def:right-edge-certificate}. For every $v>0$ there is an index $i$ with $e\le 1/v_i+(Sv)_i$. -/)
  (proof := /-- If every row fell short then the sum on the left of \cref{prop:right-edge-excess} would be negative, whereas the right side is nonnegative. -/)
  (latexEnv := "lemma")]
theorem exists_le_of_certificate (hs : ∀ i j, S i j = S j i)
    (c : EdgeCertificate S e)
    (hv : ∀ i, 0 < v i) : ∃ i, e ≤ 1 / v i + ∑ j, S i j * v j := by
  obtain ⟨u, h, hu, hh, he, hlin⟩ := c
  by_contra! hlt
  have hneg (i : ι) : h i * (1 / v i + ∑ j, S i j * v j - e) < 0 :=
    mul_neg_of_pos_of_neg (hh i) (sub_neg.2 (hlt i))
  have hsum := Finset.sum_neg (s := Finset.univ) (fun i _ ↦ hneg i) Finset.univ_nonempty
  rw [sum_mul_sub_eq_of_certificate hs hu hv he hlin] at hsum
  exact hsum.not_ge (Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (hh i).le (sq_nonneg _)) (mul_nonneg (hv i).le (sq_nonneg _)))

/-- Test one certificate in the equation for another matrix. -/
-- leanbrowse: supporting = one-sided comparison
@[blueprint "lem:right-edge-test"
  (title := /-- One-sided comparison -/)
  (statement := /-- In positive dimension, given a certificate $(u,h)$ at $e$ for symmetric $S$ as in \cref{def:right-edge-certificate}, a positive vector $v\le\Phi$ with $1/v+Tv=b$, and $\sum_j|S_{ij}-T_{ij}|\le r$ for each $i$, one has $e-b\le\Phi r$. -/)
  (proof := /-- Use the row from \cref{lem:right-edge-test-vector} and apply \cref{lem:edge-row-change}. -/)
  (latexEnv := "lemma")]
theorem sub_le_of_certificate (hs : ∀ i j, S i j = S j i)
    (c : EdgeCertificate S e) (hv : ∀ i, 0 < v i) (hΦ : ∀ i, v i ≤ Φ)
    (hb : ∀ i, 1 / v i + ∑ j, T i j * v j = b)
    (hr : ∀ i, ∑ j, |S i j - T i j| ≤ r) : e - b ≤ Φ * r := by
  obtain ⟨i, hi⟩ := exists_le_of_certificate hs c hv
  have hrow := (le_abs_self _).trans (abs_row_sub_le hv hΦ hr i)
  linarith [hb i]

/-- Two positive certificates give a sharp bound for the change of the edge. -/
@[blueprint "prop:right-edge-comparison"
  (title := /-- Lipschitz bound for the location -/)
  (statement := /-- In positive dimension, given certificates $(u,h),(v,k)$ as in \cref{def:right-edge-certificate} for symmetric $S,T$ at $e,b$ with $u,v\le\Phi$ and $\sum_j|S_{ij}-T_{ij}|\le r$ for each $i$, $\lvert e-b\rvert\le\Phi r$. -/)
  (proof := /-- Apply \cref{lem:right-edge-test} in both directions. -/)
  (latexEnv := "proposition")]
theorem abs_sub_le_of_certificates (hs : ∀ i j, S i j = S j i) (ht : ∀ i j, T i j = T j i)
    (c : EdgeCertificate S e) (d : EdgeCertificate T b)
    (hc : ∀ i, c.u i ≤ Φ) (hd : ∀ i, d.u i ≤ Φ)
    (hr : ∀ i, ∑ j, |S i j - T i j| ≤ r) : |e - b| ≤ Φ * r := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_of_certificate hs c d.pos hd d.equation hr,
    sub_le_of_certificate ht d c.pos hc c.equation
      (fun i ↦ by simpa only [abs_sub_comm (T i _) (S i _)] using hr i)⟩

end Comparison

/-! ### Lower bounds for the location and scale -/

/-- Each row sum is at most the square of the certified edge. -/
@[blueprint "lem:right-edge-row"
  (title := /-- Lower bound from one row -/)
  (statement := /-- If $S$ is nonnegative with a certificate at $e$ as in \cref{def:right-edge-certificate}, then $\sqrt{\sum_j S_{ij}}\le e$ for every row. -/)
  (proof := /-- The certificate gives $1/u_j\le e$ and hence $1\le u_j e$. Sum against row $i$ and use the equation again. -/)
  (latexEnv := "lemma")]
theorem EdgeCertificate.sqrt_sum_le {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (c : EdgeCertificate S e) (hs : ∀ i j, 0 ≤ S i j) (i : ι) :
    √(∑ j, S i j) ≤ e := by
  have hu (j : ι) : 1 / c.u j ≤ e :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hs j k) (c.pos k).le)).trans_eq (c.equation j)
  have he := (one_div_pos.2 (c.pos i)).le.trans (hu i)
  apply Real.sqrt_le_iff.mpr
  refine ⟨he, ?_⟩
  calc
    ∑ j, S i j ≤ ∑ j, S i j * (e * c.u j) := Finset.sum_le_sum fun j _ ↦
      le_mul_of_one_le_right (hs i j) ((div_le_iff₀ (c.pos j)).mp (hu j))
    _ = e * ∑ j, S i j * c.u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    _ ≤ e ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
        (one_div_pos.2 (c.pos i)).le).trans_eq (c.equation i)) he

/-- The real part of the reciprocal loses a quadratic term in the imaginary part. -/
@[blueprint "lem:right-edge-reciprocal-loss"
  (title := /-- Error in the real reciprocal -/)
  (statement := /-- Suppose $0<|z|\le\Phi$, $|z|\le-2\Re z$ and $0\le\Im z\le |z|^2 D$. Then $1/(-\Re z)+\Re(1/z)\le 2\Phi D^2$. -/)
  (proof := /-- The left side is $(\Im z)^2/((-\Re z)|z|^2)$. Bound the numerator by $|z|^4D^2$. -/)
  (latexEnv := "lemma")]
private theorem reciprocal_loss_le {z : ℂ} {D : ℝ} (hz : 0 < ‖z‖) (hΦ : ‖z‖ ≤ Φ)
    (hr : ‖z‖ ≤ 2 * -z.re) (hi : 0 ≤ z.im) (hd : z.im ≤ ‖z‖ ^ 2 * D) :
    1 / -z.re + (z⁻¹).re ≤ 2 * Φ * D ^ 2 := by
  have hv : 0 < -z.re := by linarith
  calc
    _ = z.im ^ 2 / (-z.re * ‖z‖ ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      field_simp
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    _ ≤ (‖z‖ ^ 2 * D) ^ 2 / (-z.re * ‖z‖ ^ 2) := by gcongr
    _ = ‖z‖ / -z.re * ‖z‖ * D ^ 2 := by field_simp
    _ ≤ 2 * Φ * D ^ 2 := by
      have : ‖z‖ / -z.re ≤ 2 := (div_le_iff₀ hv).mpr hr
      gcongr

/-- Test the certificate on the negative real parts of a boundary solution. -/
@[blueprint "lem:right-edge-depth"
  (title := /-- Depth below the edge -/)
  (statement := /-- Assume \cref{def:matrix-bounded-solution} and a certificate at $e$ as in \cref{def:right-edge-certificate}. If the boundary solution at $y$ satisfies $|m_i|<-2\Re m_i$ for every $i$, then $e-y\le 2\Phi(C\langle\Im m\rangle)^2$. -/)
  (proof := /-- Apply \cref{lem:right-edge-test-vector} to $-\Re m$. The real equation gives the error in \cref{lem:right-edge-reciprocal-loss}. Bound $\Im m_i$ by $|m_i|^2 C\langle\Im m\rangle$ using \cref{lem:qve-bounded-im,lem:matrix-kernel-integral,lem:integral-uniform}. -/)
  (latexEnv := "lemma")]
private theorem edge_depth_le (hs : IsVarianceProfileWithBoundedSolution s C p L Φ)
    (c : EdgeCertificate s e) {y : ℝ} {m : n → ℂ} (hm : QVE.IsBoundedSolution s.toKernel 0 Φ y m)
    (hr : ∀ i, ‖m i‖ < 2 * -(m i).re) :
    e - y ≤ 2 * Φ * (C * ∫ j, (m j).im ∂uniformOn Set.univ) ^ 2 := by
  have hv (i : n) : 0 < -(m i).re := by linarith [hr i, norm_nonneg (m i)]
  obtain ⟨i, hi⟩ := exists_le_of_certificate hs.symm c hv
  have him : (m i).im ≤ ‖m i‖ ^ 2 * (C * ∫ j, (m j).im ∂uniformOn Set.univ) := by
    rw [hm.im_eq, Complex.ofReal_im, zero_add, Matrix.integral_toKernel hs.nonneg,
      integral_uniformOn_univ, smul_eq_mul, ← mul_assoc C, ← div_eq_mul_inv C,
      Finset.mul_sum Finset.univ _ (C / Fintype.card n)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hs.isFlat i j) (hm.im_nonneg j)) (sq_nonneg _)
  have hre := congrArg Complex.re (hm.neg_inv_eq i)
  rw [Matrix.integral_toKernel hs.nonneg] at hre
  simp only [Pi.zero_apply, Complex.ofReal_zero, add_zero, Complex.neg_re, Complex.add_re,
    Complex.ofReal_re, Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul] at hre
  simp only [mul_neg, Finset.sum_neg_distrib] at hi
  exact le_trans (by linarith : e - y ≤ 1 / -(m i).re + ((m i)⁻¹).re)
    (reciprocal_loss_le (norm_pos_iff.mpr (hm.ne_zero i)) (hm.norm_le i)
      (hr i).le (hm.im_nonneg i) him)

/-- A solution bound gives a quantitative lower bound on the cube of the edge scale. -/
@[blueprint "prop:right-edge-scale-lower"
  (title := /-- Lower bound for the scale -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge} with $p>0$, one has $1\le 2\Phi C^2\gamma^3$. -/)
  (proof := /-- By \cref{lem:right-edge-negative,lem:right-edge-continuous} the sign condition in \cref{lem:right-edge-depth} holds just to the left of $e$. Use \cref{thm:right-edge-certificate,lem:right-edge-boundary}, divide by the depth and take the limit using \cref{def:qve-density-at}. -/)
  (latexEnv := "proposition")]
theorem IsRightEdge.one_le_mul_scale_pow (he : IsRightEdge s e γ)
    (hp : 0 < p) (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) :
    1 ≤ 2 * Φ * C ^ 2 * γ ^ 3 := by
  obtain ⟨c, -⟩ := exists_rightEdge_certificate hp hs he
  let m := fun x : ℝ ↦ QVE.extendedSolution s.toKernel 0 (e - x : ℝ)
  have hsign : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, ‖m x i‖ < 2 * -(m x i).re := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc : Continuous (fun x ↦ m x i) :=
      (hs.continuous_extendedSolution i).comp (continuous_const.sub continuous_id)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    refine (isOpen_lt hc.norm
      (continuous_const.mul (Complex.continuous_re.comp hc).neg)).eventually_mem ?_
    obtain ⟨a, ha, h⟩ := he.exists_extendedSolution_eq_neg hs i
    change ‖m 0 i‖ < 2 * -(m 0 i).re
    simp [m, h, abs_of_pos ha, ha]
  have ht := (he.tendsto_densityAt.pow 2).const_mul (2 * Φ * C ^ 2)
  rw [← Real.rpow_mul_natCast he.pos.le, show (3 / 2 : ℝ) * (↑(2 : ℕ)) = 3 by norm_num,
    Real.rpow_ofNat] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [hsign, self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
  have h := edge_depth_le hs c (hs.isBoundedSolution_extendedSolution (e - x)) hx
  rw [sub_sub_cancel, mul_pow] at h
  simp only [QVE.densityAt, mul_inv_cancel_left₀ Real.pi_ne_zero, div_pow,
    Real.sq_sqrt hx0.le, ← mul_div_assoc, le_div_iff₀ hx0, one_mul]
  exact h.trans_eq (by ring)

end RandomMatrix

end
