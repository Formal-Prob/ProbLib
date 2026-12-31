/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProbLib.LinearAlgebra.Weyl

import Architect
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Hellmann–Feynman formula without simplicity

Let `A(t)` be a differentiable path of Hermitian matrices. If the ordered eigenvalue `λ_k(A(t))` is
differentiable at `t₀`, then its derivative is `⟪v, A'(t₀) v⟫` for some unit eigenvector `v` of
`A(t₀)` with eigenvalue `λ_k(A(t₀))`. The eigenvalue may be degenerate. In that case `v` cannot be
chosen freely in the eigenspace.

An absolutely continuous path has almost everywhere differentiable ordered eigenvalues, because
these are Lipschitz functions of the matrix. This gives an integrated formula with no assumption on
the spectrum.

## Main statements

* `Matrix.exists_eigenvector_of_hasDerivAt`: the derivative of an ordered eigenvalue along a path.
* `Matrix.IsHermitian.exists_eigenvector_integral_eq_sub`: the integrated formula along an
  absolutely continuous path.
* `Matrix.IsHermitian.exists_eigenvector_integral_eq_sub_of_hasDerivAt`: the integrated formula
  along a `C¹` path.

## Tags

eigenvalue, Hellmann–Feynman, perturbation theory, absolutely continuous
-/

public section

open Filter MeasureTheory RCLike Set Topology
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every ordered eigenvalue has a unit eigenvector. -/
-- leanbrowse: supporting = unit eigenvectors
@[blueprint "lem:unit-eigenvector"
  (title := /-- Unit eigenvectors -/)
  (statement := /-- For a Hermitian matrix $A$ and every index $k$ there is a unit vector $v$ with $Av=\lambda_k(A)v$. -/)
  (proof := /-- Take the vector of the eigenbasis with this index, see \cref{lem:eigenvector-equation}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.exists_unit_eigenvector {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧ toEuclideanLin A v = (hA.eigenvalues₀ k : 𝕜) • v := by
  refine ⟨hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k),
    hA.eigenvectorBasis.norm_eq_one _, ?_⟩
  rw [hA.toEuclideanLin_eigenvectorBasis, eigenvalues, Equiv.symm_apply_apply]

/-- The action of a matrix on Euclidean space is jointly continuous. -/
@[blueprint "lem:matrix-action-continuous"
  (title := /-- Joint continuity of the action -/)
  (statement := /-- If $M_i\to M$ in $\mathbb K^{n\times n}$ and $x_i\to x$ in $\mathbb K^n$ along a filter, then $M_ix_i\to Mx$. -/)
  (proof := /-- The coordinates of $Mx$ are polynomials in the entries of $M$ and $x$. -/)
  (latexEnv := "lemma")]
private theorem tendsto_toEuclideanLin {ι : Type*} {l : Filter ι} {M : ι → Matrix n n 𝕜}
    {M₀ : Matrix n n 𝕜} {x : ι → EuclideanSpace 𝕜 n} {x₀ : EuclideanSpace 𝕜 n}
    (hM : Tendsto M l (𝓝 M₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i ↦ toEuclideanLin (M i) (x i)) l (𝓝 (toEuclideanLin M₀ x₀)) := by
  have h : Continuous fun p : Matrix n n 𝕜 × EuclideanSpace 𝕜 n ↦
      WithLp.toLp 2 (p.1 *ᵥ WithLp.ofLp p.2) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  simp only [toLpLin_apply]
  exact (h.tendsto (M₀, x₀)).comp (hM.prodMk_nhds hx)

/-- **Hellmann–Feynman formula without simplicity.** Let `A` be a path of matrices that is Hermitian
near `t₀` and has derivative `B` at `t₀`. If the ordered eigenvalue of index `k` has derivative `d`
at `t₀`, then `d = ⟪v, B v⟫` for some unit eigenvector `v` of `A t₀` for this eigenvalue. -/
@[blueprint "thm:hellmann-feynman"
  (title := /-- Hellmann--Feynman formula without simplicity -/)
  (statement := /-- Let $t\mapsto A(t)\in\mathbb K^{n\times n}$ be Hermitian for $t$ near $t_0$ and differentiable at $t_0$ with derivative $B$. Let $\lambda_k$ be the ordered eigenvalues of \cref{def:sorted-eigenvalues}. If $t\mapsto\lambda_k(A(t))$ is differentiable at $t_0$ with derivative $d$, then there is a unit vector $v$ with $A(t_0)v=\lambda_k(A(t_0))v$ and $\langle v,Bv\rangle=d$. The eigenvalue need not be simple. -/)
  (proof := /-- Let $v_t$ be unit eigenvectors of $A(t)$ for $\lambda_k(A(t))$, from \cref{lem:unit-eigenvector,lem:sorted-eigenvalues-hermitian}. By compactness $v_t\to v$ along an ultrafilter of $t\to t_0$, $t\ne t_0$. The eigenvector equation passes to the limit by \cref{lem:matrix-action-continuous}. Pair the equation for $v_t$ with $v$: $\frac{\lambda_k(A(t))-\lambda_k(A(t_0))}{t-t_0}\langle v,v_t\rangle=\langle v,\frac{A(t)-A(t_0)}{t-t_0}v_t\rangle$. Let $t\to t_0$. -/)
  (latexEnv := "theorem")]
theorem exists_eigenvector_of_hasDerivAt {A : ℝ → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t₀ d : ℝ}
    {k : Fin (Fintype.card n)} (hA : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian) (hAB : HasDerivAt A B t₀)
    (hd : HasDerivAt (fun t ↦ (A t).sortedEigenvalues k) d t₀) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧
      toEuclideanLin (A t₀) v = ((A t₀).sortedEigenvalues k : 𝕜) • v ∧
      ⟪v, toEuclideanLin B v⟫_𝕜 = d := by
  set l : ℝ → ℝ := fun t ↦ (A t).sortedEigenvalues k
  have hex (t : ℝ) : ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧
      ((A t).IsHermitian → toEuclideanLin (A t) v = (l t : 𝕜) • v) := by
    by_cases ht : (A t).IsHermitian
    · obtain ⟨v, hv, h⟩ := ht.exists_unit_eigenvector k
      exact ⟨v, hv, fun _ ↦ by simpa only [l, ht.sortedEigenvalues_eq] using h⟩
    · obtain ⟨v, hv, -⟩ := (isHermitian_zero (n := n) (α := 𝕜)).exists_unit_eigenvector k
      exact ⟨v, hv, fun h ↦ absurd h ht⟩
  choose v hv hvA using hex
  set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] t₀)
  have hU : (U : Filter ℝ) ≤ 𝓝[≠] t₀ := Ultrafilter.of_le _
  have hU' : (U : Filter ℝ) ≤ 𝓝 t₀ := hU.trans nhdsWithin_le_nhds
  obtain ⟨w, hw, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).ultrafilter_le_nhds'
    (U.map v) (Ultrafilter.mem_map.2 (univ_mem' fun t ↦ by simp [hv t]))
  replace hlim : Tendsto v U (𝓝 w) := hlim
  replace hw : ‖w‖ = 1 := by simpa using hw
  have hAc : Tendsto A U (𝓝 (A t₀)) :=
    (HasDerivAt.continuousAt (F := n → n → 𝕜) hAB).tendsto.mono_left hU'
  have hlc : Tendsto (fun t ↦ (l t : 𝕜)) U (𝓝 (l t₀ : 𝕜)) :=
    (continuous_ofReal.tendsto _).comp (hd.continuousAt.tendsto.mono_left hU')
  have hw₀ : toEuclideanLin (A t₀) w = (l t₀ : 𝕜) • w := by
    refine tendsto_nhds_unique (tendsto_toEuclideanLin hAc hlim) ((hlc.smul hlim).congr' ?_)
    filter_upwards [hU' hA] with t ht using (hvA t ht).symm
  refine ⟨w, hw, hw₀, ?_⟩
  have h₁ : Tendsto (fun t ↦ ⟪w, toEuclideanLin (slope A t₀ t) (v t)⟫_𝕜) U
      (𝓝 ⟪w, toEuclideanLin B w⟫_𝕜) :=
    tendsto_const_nhds.inner (tendsto_toEuclideanLin
      ((HasDerivAt.tendsto_slope (F := n → n → 𝕜) hAB).mono_left hU) hlim)
  have h₂ : Tendsto (fun t ↦ ((slope l t₀ t : ℝ) : 𝕜) * ⟪w, v t⟫_𝕜) U (𝓝 (d * ⟪w, w⟫_𝕜)) :=
    ((continuous_ofReal.tendsto _).comp (hd.tendsto_slope.mono_left hU)).mul
      (tendsto_const_nhds.inner hlim)
  rw [inner_self_eq_norm_sq_to_K, hw, ofReal_one, one_pow, mul_one] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [hU' hA] with t ht
  have hs : ⟪w, toEuclideanLin (A t₀) (v t)⟫_𝕜 = (l t₀ : 𝕜) * ⟪w, v t⟫_𝕜 := by
    rw [← isSymmetric_toEuclideanLin_iff.2 hA.self_of_nhds, hw₀, inner_smul_left, conj_ofReal]
  rw [slope_def_module, slope_def_module, RCLike.real_smul_eq_coe_smul (K := 𝕜)
    (t - t₀)⁻¹ (A t - A t₀), map_smul, map_sub,
    LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right, hvA t ht, hs,
    inner_smul_right, smul_eq_mul, ofReal_mul, ofReal_sub]
  ring

/-- The ordered eigenvalues are absolutely continuous along a path of Hermitian matrices with
absolutely continuous entries. -/
@[blueprint "lem:eigenvalue-absolutely-continuous"
  (title := /-- Absolute continuity of eigenvalues -/)
  (statement := /-- Let $A(t)$, $t\in[a,b]$, be Hermitian with absolutely continuous entries. Then $t\mapsto\lambda_k(A(t))$, defined in \cref{def:sorted-eigenvalues}, is absolutely continuous on $[a,b]$. -/)
  (proof := /-- By \cref{cor:eigenvalue-frobenius,lem:sorted-eigenvalues-hermitian}, $|\lambda_k(A(s))-\lambda_k(A(t))|\le\sum_{ij}|A_{ij}(s)-A_{ij}(t)|$. -/)
  (latexEnv := "lemma")]
theorem absolutelyContinuousOnInterval_sortedEigenvalues {A : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hA : ∀ t ∈ uIcc a b, (A t).IsHermitian)
    (hac : ∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ A t i j) a b)
    (k : Fin (Fintype.card n)) :
    AbsolutelyContinuousOnInterval (fun t ↦ (A t).sortedEigenvalues k) a b := by
  have hdist {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist ((A s).sortedEigenvalues k) ((A t).sortedEigenvalues k) ≤
        ∑ i, ∑ j, dist (A s i j) (A t i j) := by
    rw [(hA s hs).sortedEigenvalues_eq, (hA t ht).sortedEigenvalues_eq, Real.dist_eq]
    refine abs_le_of_sq_le_sq (((hA s hs).sq_eigenvalues₀_sub_le (hA t ht) k).trans ?_)
      (by positivity)
    simp only [dist_eq_norm, ← Fintype.sum_prod_type']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦ hac i j
  simp only [Finset.sum_const_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun E hE ↦ ?_
  refine (Finset.sum_le_sum fun i hi ↦ hdist (hE.1 i hi).1 (hE.1 i hi).2).trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- **Integrated Hellmann–Feynman formula.** Along a path of Hermitian matrices with absolutely
continuous entries, the increment of an ordered eigenvalue is the integral of `⟪v t, A'(t) (v t)⟫`,
where `v t` is a suitable unit eigenvector of `A t` for this eigenvalue. The path is differentiable
almost everywhere, and `deriv A` is its derivative there. The integrand is almost everywhere the
derivative of the eigenvalue. The eigenvectors `v t` are not claimed to be measurable in `t`, but
the integrand is integrable. -/
@[blueprint "thm:hellmann-feynman-integrated"
  (title := /-- Integrated Hellmann--Feynman formula -/)
  (statement := /-- Let $A(t)$, $t\in[a,b]$, be Hermitian matrices with absolutely continuous entries, and let $\lambda_k$ be as in \cref{def:sorted-eigenvalues}. For every $k$ there are unit vectors $v(t)$ with $A(t)v(t)=\lambda_k(A(t))v(t)$ for all $t\in[a,b]$, such that $\frac{d}{dt}\lambda_k(A(t))=\operatorname{Re}\langle v(t),A'(t)v(t)\rangle$ for almost every $t\in[a,b]$, the function $t\mapsto\operatorname{Re}\langle v(t),A'(t)v(t)\rangle$ is integrable and $\lambda_k(A(b))-\lambda_k(A(a))=\int_a^b\operatorname{Re}\langle v(t),A'(t)v(t)\rangle\,dt$. No simplicity of eigenvalues is assumed. -/)
  (proof := /-- By \cref{lem:eigenvalue-absolutely-continuous} the function $\lambda_k(A(t))$ is absolutely continuous. Hence it is differentiable almost everywhere and is the integral of its derivative. The entries of $A$ are differentiable almost everywhere as well. At a common point of differentiability choose $v(t)$ from \cref{thm:hellmann-feynman}, elsewhere from \cref{lem:unit-eigenvector}. The two forms of the eigenvalues agree by \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.exists_eigenvector_integral_eq_sub {A : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hA : ∀ t ∈ uIcc a b, (A t).IsHermitian)
    (hac : ∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ A t i j) a b)
    (k : Fin (Fintype.card n)) :
    ∃ v : ℝ → EuclideanSpace 𝕜 n,
      (∀ t (ht : t ∈ uIcc a b), ‖v t‖ = 1 ∧
        toEuclideanLin (A t) (v t) = ((hA t ht).eigenvalues₀ k : 𝕜) • v t) ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun t ↦ (A t).sortedEigenvalues k)
        (re ⟪v t, toEuclideanLin (deriv A t) (v t)⟫_𝕜) t) ∧
      IntervalIntegrable (fun t ↦ re ⟪v t, toEuclideanLin (deriv A t) (v t)⟫_𝕜) volume a b ∧
      ∫ t in a..b, re ⟪v t, toEuclideanLin (deriv A t) (v t)⟫_𝕜 =
        (hA b right_mem_uIcc).eigenvalues₀ k - (hA a left_mem_uIcc).eigenvalues₀ k := by
  set l : ℝ → ℝ := fun t ↦ (A t).sortedEigenvalues k
  have hl : AbsolutelyContinuousOnInterval l a b :=
    absolutelyContinuousOnInterval_sortedEigenvalues hA hac k
  have hex (t : ℝ) : ∃ v : EuclideanSpace 𝕜 n,
      (∀ ht : t ∈ uIcc a b, ‖v‖ = 1 ∧
        toEuclideanLin (A t) v = ((hA t ht).eigenvalues₀ k : 𝕜) • v) ∧
      (t ∈ Ioo (min a b) (max a b) → DifferentiableAt ℝ l t →
        (∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) t) →
        HasDerivAt l (re ⟪v, toEuclideanLin (deriv A t) v⟫_𝕜) t) := by
    by_cases ht : t ∈ uIcc a b
    swap
    · exact ⟨0, fun h ↦ absurd h ht, fun h ↦ absurd (Ioo_subset_Icc_self h) ht⟩
    by_cases h : t ∈ Ioo (min a b) (max a b) ∧ DifferentiableAt ℝ l t ∧
      ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) t
    · obtain ⟨h₁, h₂, h₃⟩ := h
      have hAd : HasDerivAt A (deriv A t) t :=
        ((differentiableAt_pi (E := ℝ) (F' := fun _ ↦ n → 𝕜)).2
          fun i ↦ differentiableAt_pi.2 (h₃ i)).hasDerivAt
      obtain ⟨v, hv, hvA, hvd⟩ := exists_eigenvector_of_hasDerivAt
        (eventually_of_mem (Icc_mem_nhds h₁.1 h₁.2) hA) hAd h₂.hasDerivAt
      rw [(hA t ht).sortedEigenvalues_eq] at hvA
      exact ⟨v, fun _ ↦ ⟨hv, hvA⟩, fun _ _ _ ↦ by simpa only [hvd, ofReal_re] using h₂.hasDerivAt⟩
    · obtain ⟨v, hv⟩ := (hA t ht).exists_unit_eigenvector k
      exact ⟨v, fun _ ↦ hv, fun h₁ h₂ h₃ ↦ absurd ⟨h₁, h₂, h₃⟩ h⟩
  choose v hv hvd using hex
  have hae : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt l (re ⟪v t, toEuclideanLin (deriv A t) (v t)⟫_𝕜) t := by
    have hent : ∀ᵐ t, ∀ i j, t ∈ uIcc a b → DifferentiableAt ℝ (fun t ↦ A t i j) t :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
        (hac i j).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hne : ∀ᵐ t, t ≠ max a b := by simp [ae_iff, measure_singleton]
    filter_upwards [hl.ae_differentiableAt, hent, hne] with t h₁ h₂ h₃ ht
    have ht' : t ∈ uIcc a b := Ioc_subset_Icc_self ht
    exact hvd t ⟨ht.1, ht.2.lt_of_ne h₃⟩ (h₁ ht') fun i j ↦ h₂ i j ht'
  have hae' := hae.mono fun t ht hmem ↦ (ht hmem).deriv
  refine ⟨v, hv, hae, ?_, ?_⟩
  · refine hl.intervalIntegrable_deriv.congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 hae'
  · rw [← intervalIntegral.integral_congr_ae hae', hl.integral_deriv_eq_sub]
    simp only [l, (hA b right_mem_uIcc).sortedEigenvalues_eq,
      (hA a left_mem_uIcc).sortedEigenvalues_eq]

/-- **Integrated Hellmann–Feynman formula** along a `C¹` path of Hermitian matrices with derivative
`A'`. -/
@[blueprint "cor:hellmann-feynman-integrated-smooth"
  (title := /-- Integrated Hellmann--Feynman formula, $C^1$ paths -/)
  (statement := /-- Let $A(t)$ be Hermitian for $t\in[a,b]$, differentiable at each such $t$ with derivative $A'(t)$, and let $A'$ be continuous on $[a,b]$. For every $k$ there are unit vectors $v(t)$ with $A(t)v(t)=\lambda_k(A(t))v(t)$ for all $t\in[a,b]$ such that $\frac{d}{dt}\lambda_k(A(t))=\operatorname{Re}\langle v(t),A'(t)v(t)\rangle$ for almost every $t\in[a,b]$, with $\lambda_k$ as in \cref{def:sorted-eigenvalues}, and $t\mapsto\operatorname{Re}\langle v(t),A'(t)v(t)\rangle$ is integrable and has integral $\lambda_k(A(b))-\lambda_k(A(a))$ over $[a,b]$. -/)
  (proof := /-- The entries are Lipschitz on $[a,b]$ by the mean value inequality, hence absolutely continuous. Apply \cref{thm:hellmann-feynman-integrated}. -/)
  (latexEnv := "corollary")]
theorem IsHermitian.exists_eigenvector_integral_eq_sub_of_hasDerivAt {A A' : ℝ → Matrix n n 𝕜}
    {a b : ℝ} (hA : ∀ t ∈ uIcc a b, (A t).IsHermitian)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt A (A' t) t) (hc : ContinuousOn A' (uIcc a b))
    (k : Fin (Fintype.card n)) :
    ∃ v : ℝ → EuclideanSpace 𝕜 n,
      (∀ t (ht : t ∈ uIcc a b), ‖v t‖ = 1 ∧
        toEuclideanLin (A t) (v t) = ((hA t ht).eigenvalues₀ k : 𝕜) • v t) ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun t ↦ (A t).sortedEigenvalues k)
        (re ⟪v t, toEuclideanLin (A' t) (v t)⟫_𝕜) t) ∧
      IntervalIntegrable (fun t ↦ re ⟪v t, toEuclideanLin (A' t) (v t)⟫_𝕜) volume a b ∧
      ∫ t in a..b, re ⟪v t, toEuclideanLin (A' t) (v t)⟫_𝕜 =
        (hA b right_mem_uIcc).eigenvalues₀ k - (hA a left_mem_uIcc).eigenvalues₀ k := by
  have hent (i j : n) (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t ↦ A t i j) (A' t i j) t :=
    hasDerivAt_pi.1 ((hasDerivAt_pi (E' := fun _ ↦ n → 𝕜)).1 (hd t ht) i) j
  have hac (i j : n) : AbsolutelyContinuousOnInterval (fun t ↦ A t i j) a b := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((continuous_apply_apply i j).comp_continuousOn hc)
    refine ((convex_uIcc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C.toNNReal)
      (fun t ht ↦ (hent i j t ht).hasDerivWithinAt) fun t ht ↦ ?_).absolutelyContinuousOnInterval
    exact NNReal.le_toNNReal_of_coe_le (hC t ht)
  obtain ⟨v, hv, hae, hi, h⟩ := exists_eigenvector_integral_eq_sub hA hac k
  have hcongr : EqOn (fun t ↦ re ⟪v t, toEuclideanLin (deriv A t) (v t)⟫_𝕜)
      (fun t ↦ re ⟪v t, toEuclideanLin (A' t) (v t)⟫_𝕜) (uIcc a b) := fun t ht ↦ by
    have h : deriv A t = A' t := (hd t ht).deriv
    simp only [h]
  refine ⟨v, hv, hae.mono fun t ht hmem ↦ ?_, hi.congr (hcongr.mono uIoc_subset_uIcc), ?_⟩
  · simpa only [hcongr (uIoc_subset_uIcc hmem)] using ht hmem
  rw [← h, intervalIntegral.integral_congr hcongr]

end Matrix

end
