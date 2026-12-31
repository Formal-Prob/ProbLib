/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum

import Architect
import Mathlib.Analysis.Matrix.Order
import ProbLib.LinearAlgebra.CourantFischer

/-!
# Singular values: variational formula, perturbation and approximate isometries

Mathlib defines `LinearMap.singularValues T : ℕ →₀ ℝ` for a linear map `T : E → F` between
finite-dimensional inner product spaces over `ℝ` or `ℂ`. The values `σ₀ ≥ σ₁ ≥ ⋯` are the square
roots of the eigenvalues of `T* T`, and `σₖ = 0` for `k ≥ dim E`. This file proves the variational
formula and its consequences.

The singular values of a matrix `A` with `n` columns are `(Matrix.toEuclideanLin A).singularValues`.
For `n ≥ 1` the last value `σₙ₋₁` is the infimum of `‖A x‖` over unit vectors `x`.

## Main statements

* `LinearMap.le_singularValues_iff`, `LinearMap.singularValues_le_iff`: for `k < dim E`, `σₖ ≥ c` if and only if
  `‖T x‖ ≥ c ‖x‖` on a subspace of dimension `k + 1`, and the dual statement.
* `LinearMap.isGreatest_iInf_norm`, `LinearMap.isLeast_iSup_norm`: the variational formulas.
* `LinearMap.singularValues_zero_eq_norm`, `LinearMap.singularValues_finrank_sub_one_eq_iInf`: the
  first singular value is the operator norm, the last one is the infimum over unit vectors.
* `LinearMap.abs_singularValues_sub_le`: `|σₖ(S) - σₖ(T)| ≤ ‖S - T‖`.
* `LinearMap.le_singularValues_comp`: lower bounds for products.
* `Matrix.lipschitzWith_singularValues`: every label is `1`-Lipschitz in the operator norm.
* `Matrix.spectrum_conjTranspose_mul_self`: the spectrum of `Aᴴ * A` is the set of the squares of
  the first `n` singular values.
* `Matrix.norm_conjTranspose_mul_self_sub_one_le_iff`: `‖Aᴴ * A - 1‖ ≤ ε` if and only if
  `|σₖ² - 1| ≤ ε` for all `k < n`. See also `Matrix.abs_singularValues_sub_one_le`.

## References

* [R. A. Horn, C. R. Johnson, *Matrix Analysis*, Section 7.3][horn_johnson2013]

## Tags

singular value, operator norm, min-max, Weyl inequality, approximate isometry
-/

@[expose] public section

open Module (finrank)
open RCLike
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (S T : E →ₗ[𝕜] F)

/-- The quadratic form of `T* T` at `x` is `‖T x‖²`. -/
@[blueprint "lem:form-adjoint-comp-self"
  (title := /-- Quadratic form of $T^*T$ -/)
  (statement := /-- For a linear map $T$ between finite-dimensional inner product spaces, $\operatorname{Re}\langle T^*Tx,x\rangle=\|Tx\|^2$. -/)
  (proof := /-- Move $T^*$ to the other side of the inner product. -/)
  (latexEnv := "lemma")]
private theorem re_inner_adjoint_comp_self (x : E) :
    re ⟪(adjoint T ∘ₗ T) x, x⟫_𝕜 = ‖T x‖ ^ 2 := by
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq]

/-- **Singular values, max–min half.** For `k < dim E`, the singular value `σₖ` is at least `c` if
and only if `‖T x‖ ≥ c ‖x‖` on some subspace of dimension `k + 1`. The number `c` may be negative;
then both sides hold. -/
@[blueprint "thm:le-singular-values-iff"
  (title := /-- Lower bounds for singular values -/)
  (statement := /-- Let $T:E\to F$ be linear between finite-dimensional inner product spaces, with singular values $\sigma_0\ge\sigma_1\ge\dots$, let $k<\dim E$ and $c\in\mathbb R$. Then $\sigma_k\ge c$ if and only if there is a subspace $W\subseteq E$ of dimension $k+1$ with $\|Tx\|\ge c\|x\|$ for all $x\in W$. -/)
  (proof := /-- For $c\ge0$ apply \cref{thm:le-eigenvalues-iff} to $T^*T$ and $c^2$; the form of $T^*T$ is given by \cref{lem:form-adjoint-comp-self}. For $c<0$ both sides hold, the second by the case $c=0$. -/)
  (latexEnv := "theorem")]
theorem le_singularValues_iff {k : ℕ} (hk : k < finrank 𝕜 E) {c : ℝ} :
    c ≤ T.singularValues k ↔
      ∃ W : Submodule 𝕜 E, finrank 𝕜 W = k + 1 ∧ ∀ x ∈ W, c * ‖x‖ ≤ ‖T x‖ := by
  have key {c : ℝ} (hc : 0 ≤ c) : c ≤ T.singularValues k ↔
      ∃ W : Submodule 𝕜 E, finrank 𝕜 W = k + 1 ∧ ∀ x ∈ W, c * ‖x‖ ≤ ‖T x‖ := by
    rw [← sq_le_sq₀ hc (T.singularValues_nonneg k), T.sq_singularValues_fin rfl ⟨k, hk⟩,
      T.isSymmetric_adjoint_comp_self.le_eigenvalues_iff rfl]
    simp only [re_inner_adjoint_comp_self, ← mul_pow]
    refine exists_congr fun W ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    exact sq_le_sq₀ (by positivity) (norm_nonneg _)
  obtain hc | hc := le_total 0 c
  · exact key hc
  · obtain ⟨W, hW, -⟩ := (key le_rfl).1 (T.singularValues_nonneg k)
    exact iff_of_true (hc.trans (T.singularValues_nonneg k)) ⟨W, hW, fun x _ ↦
      (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg x)).trans (norm_nonneg _)⟩

/-- **Singular values, min–max half.** For `c ≥ 0`, the singular value `σₖ` is at most `c` if and
only if `‖T x‖ ≤ c ‖x‖` on some subspace of dimension `dim E - k`. For `k ≥ dim E` both sides
hold. -/
@[blueprint "thm:singular-values-le-iff"
  (title := /-- Upper bounds for singular values -/)
  (statement := /-- Let $T:E\to F$ be linear between finite-dimensional inner product spaces, with singular values $\sigma_0\ge\sigma_1\ge\dots$, and let $c\ge0$. Then $\sigma_k\le c$ if and only if there is a subspace $W\subseteq E$ of dimension $\max(\dim E-k,0)$ with $\|Tx\|\le c\|x\|$ for all $x\in W$. -/)
  (proof := /-- Apply \cref{thm:eigenvalues-le-iff} to $T^*T$ and $c^2$; the form of $T^*T$ is given by \cref{lem:form-adjoint-comp-self}. For $k\ge\dim E$ take $W=0$. -/)
  (latexEnv := "theorem")]
theorem singularValues_le_iff (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    T.singularValues k ≤ c ↔
      ∃ W : Submodule 𝕜 E, finrank 𝕜 W = finrank 𝕜 E - k ∧ ∀ x ∈ W, ‖T x‖ ≤ c * ‖x‖ := by
  obtain hk | hk := le_or_gt (finrank 𝕜 E) k
  · rw [T.singularValues_of_finrank_le hk, Nat.sub_eq_zero_of_le hk]
    exact iff_of_true hc ⟨⊥, by simp, by simp⟩
  rw [← sq_le_sq₀ (T.singularValues_nonneg k) hc, T.sq_singularValues_fin rfl ⟨k, hk⟩,
    T.isSymmetric_adjoint_comp_self.eigenvalues_le_iff rfl]
  simp only [re_inner_adjoint_comp_self, ← mul_pow]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  exact sq_le_sq₀ (norm_nonneg _) (by positivity)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Normalize a nonzero vector in a subspace and factor its length out of `‖T x‖`. -/
@[blueprint "lem:unit-vector-scaling"
  (title := /-- Scaling to unit vectors -/)
  (statement := /-- For $0\ne x\in W$ in a subspace $W$ there is a unit vector $u\in W$ with $\|Tx\|=\|Tu\|\|x\|$. -/)
  (proof := /-- Take $u=x/\|x\|$. -/)
  (latexEnv := "lemma")]
private theorem exists_unit_norm_eq (W : Submodule 𝕜 E) {x : E} (hx : x ∈ W) (hx0 : x ≠ 0) :
    ∃ u : {u : W // ‖u‖ = 1}, ‖T x‖ = ‖T (u : W)‖ * ‖x‖ := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨⟨⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, W.smul_mem _ hx⟩, ?_⟩, ?_⟩
  · simp [norm_smul, h]
  · simp [norm_smul]
    field_simp

/-- **Variational formula for singular values, max–min form.** For `k < dim E`, the singular value
`σₖ` is the largest value, over subspaces of dimension `k + 1`, of the infimum of `‖T x‖` over the
unit vectors of the subspace. -/
@[blueprint "thm:singular-values-max-min"
  (title := /-- Variational formula for singular values, max--min form -/)
  (statement := /-- Let $T:E\to F$ be linear between finite-dimensional inner product spaces and $k<\dim E$. Then $\sigma_k=\max_{\dim W=k+1}\inf_{x\in W,\|x\|=1}\|Tx\|$, and the maximum is attained. -/)
  (proof := /-- By \cref{lem:unit-vector-scaling}, a number $c$ is a lower bound for $\|Tx\|$ on the unit vectors of $W$ if and only if $\|Tx\|\ge c\|x\|$ on $W$. The claim is then \cref{thm:le-singular-values-iff}. -/)
  (latexEnv := "theorem")]
theorem isGreatest_iInf_norm {k : ℕ} (hk : k < finrank 𝕜 E) :
    IsGreatest (Set.range fun W : {W : Submodule 𝕜 E // finrank 𝕜 W = k + 1} ↦
      ⨅ x : {x : W.val // ‖x‖ = 1}, ‖T (x : W.val)‖) (T.singularValues k) := by
  have key (W : {W : Submodule 𝕜 E // finrank 𝕜 W = k + 1}) :
      ⨅ x : {x : W.val // ‖x‖ = 1}, ‖T (x : W.val)‖ ≤ T.singularValues k := by
    refine (T.le_singularValues_iff hk).2 ⟨W, W.property, fun x hx ↦ ?_⟩
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    obtain ⟨u, hu⟩ := T.exists_unit_norm_eq W.val hx hx0
    rw [hu]
    gcongr
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ u
  refine ⟨?_, Set.forall_mem_range.2 key⟩
  obtain ⟨W, hW, h⟩ := (T.le_singularValues_iff hk).1 le_rfl
  refine ⟨⟨W, hW⟩, (key ⟨W, hW⟩).antisymm ?_⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := 𝕜) (by omega)
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  have : Nonempty {x : W // ‖x‖ = 1} :=
    ⟨(T.exists_unit_norm_eq W y.property (by simpa using hy)).choose⟩
  exact le_ciInf fun x ↦ by
    simpa [show ‖((x : W) : E)‖ = 1 from x.property] using h _ x.val.property

/-- **Variational formula for singular values, min–max form.** The singular value `σₖ` is the
smallest value, over subspaces of dimension `dim E - k`, of the supremum of `‖T x‖` over the unit
vectors of the subspace. For `k ≥ dim E` the only such subspace is `0`, and both sides are `0`. -/
@[blueprint "thm:singular-values-min-max"
  (title := /-- Variational formula for singular values, min--max form -/)
  (statement := /-- Let $T:E\to F$ be linear between finite-dimensional inner product spaces and $k\ge0$. Then $\sigma_k=\min_{\dim W=\max(\dim E-k,0)}\sup_{x\in W,\|x\|=1}\|Tx\|$, and the minimum is attained. The supremum of the empty set is $0$. -/)
  (proof := /-- By \cref{lem:unit-vector-scaling}, a number $c\ge0$ is an upper bound for $\|Tx\|$ on the unit vectors of $W$ if and only if $\|Tx\|\le c\|x\|$ on $W$. The claim is then \cref{thm:singular-values-le-iff}. -/)
  (latexEnv := "theorem")]
theorem isLeast_iSup_norm (k : ℕ) :
    IsLeast (Set.range fun W : {W : Submodule 𝕜 E // finrank 𝕜 W = finrank 𝕜 E - k} ↦
      ⨆ x : {x : W.val // ‖x‖ = 1}, ‖T (x : W.val)‖) (T.singularValues k) := by
  have key (W : {W : Submodule 𝕜 E // finrank 𝕜 W = finrank 𝕜 E - k}) :
      T.singularValues k ≤ ⨆ x : {x : W.val // ‖x‖ = 1}, ‖T (x : W.val)‖ := by
    refine (T.singularValues_le_iff k (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).2
      ⟨W, W.property, fun x hx ↦ ?_⟩
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    obtain ⟨u, hu⟩ := T.exists_unit_norm_eq W.val hx hx0
    rw [hu]
    gcongr
    refine le_ciSup (f := fun x : {x : W.val // ‖x‖ = 1} ↦ ‖T (x : W.val)‖)
      ⟨‖T.toContinuousLinearMap‖, Set.forall_mem_range.2 fun y ↦ ?_⟩ u
    exact T.toContinuousLinearMap.unit_le_opNorm _ (le_of_eq y.property)
  refine ⟨?_, Set.forall_mem_range.2 key⟩
  obtain ⟨W, hW, h⟩ := (T.singularValues_le_iff k (T.singularValues_nonneg k)).1 le_rfl
  refine ⟨⟨W, hW⟩, le_antisymm ?_ (key ⟨W, hW⟩)⟩
  exact Real.iSup_le (fun x ↦ by
    simpa [show ‖((x : W) : E)‖ = 1 from x.property] using h _ x.val.property)
    (T.singularValues_nonneg k)

/-- The first singular value is the operator norm. If `E` is trivial, both are `0`. -/
@[blueprint "thm:singular-values-zero"
  (title := /-- The first singular value -/)
  (statement := /-- For a linear map $T$ between finite-dimensional inner product spaces, $\sigma_0(T)=\|T\|$. -/)
  (proof := /-- The only subspace of dimension $\dim E$ is $E$. By \cref{thm:singular-values-le-iff} with $k=0$ and $c\ge0$, $\sigma_0\le c$ if and only if $\|Tx\|\le c\|x\|$ for all $x$. -/)
  (latexEnv := "theorem")]
theorem singularValues_zero_eq_norm : T.singularValues 0 = ‖T.toContinuousLinearMap‖ := by
  refine le_antisymm ((T.singularValues_le_iff 0 (norm_nonneg _)).2
    ⟨⊤, by simp, fun x _ ↦ T.toContinuousLinearMap.le_opNorm x⟩) ?_
  refine T.toContinuousLinearMap.opNorm_le_bound (T.singularValues_nonneg 0) fun x ↦ ?_
  obtain ⟨W, hW, h⟩ := (T.singularValues_le_iff 0 (T.singularValues_nonneg 0)).1 le_rfl
  obtain rfl := Submodule.eq_top_of_finrank_eq (hW.trans (Nat.sub_zero _))
  exact h x Submodule.mem_top

/-- Every singular value is at most the operator norm. -/
-- leanbrowse: supporting = upper bound for singular values
@[blueprint "lem:singular-values-le-norm"
  (title := /-- Singular values are at most the norm -/)
  (statement := /-- For every $k$, $\sigma_k(T)\le\|T\|$. -/)
  (proof := /-- The singular values decrease, and $\sigma_0=\|T\|$ by \cref{thm:singular-values-zero}. -/)
  (latexEnv := "lemma")]
theorem singularValues_le_norm (k : ℕ) : T.singularValues k ≤ ‖T.toContinuousLinearMap‖ :=
  (T.singularValues_antitone k.zero_le).trans_eq T.singularValues_zero_eq_norm

/-- The last singular value is at least `c` if and only if `‖T x‖ ≥ c ‖x‖` for all `x`. The space
`E` has to be nontrivial, since otherwise `T.singularValues (dim E - 1)` is `0`. -/
@[blueprint "lem:last-singular-value-iff"
  (title := /-- Lower bounds for the last singular value -/)
  (statement := /-- Let $T:E\to F$ be linear with $n=\dim E\ge1$. Then $\sigma_{n-1}\ge c$ if and only if $\|Tx\|\ge c\|x\|$ for all $x\in E$. -/)
  (proof := /-- This is \cref{thm:le-singular-values-iff} for $k=n-1$, since the only subspace of dimension $n$ is $E$. -/)
  (latexEnv := "lemma")]
theorem le_singularValues_finrank_sub_one_iff [Nontrivial E] {c : ℝ} :
    c ≤ T.singularValues (finrank 𝕜 E - 1) ↔ ∀ x, c * ‖x‖ ≤ ‖T x‖ := by
  have hn : 0 < finrank 𝕜 E := Module.finrank_pos
  rw [T.le_singularValues_iff (Nat.sub_lt hn one_pos),
    show finrank 𝕜 E - 1 + 1 = finrank 𝕜 E by omega]
  refine ⟨fun ⟨W, hW, h⟩ x ↦ ?_, fun h ↦ ⟨⊤, finrank_top .., fun x _ ↦ h x⟩⟩
  obtain rfl := Submodule.eq_top_of_finrank_eq hW
  exact h x Submodule.mem_top

/-- The last singular value bounds `T` from below: `σₙ₋₁ ‖x‖ ≤ ‖T x‖`, where `n = dim E`. -/
-- leanbrowse: supporting = lower bound on vector norms
@[blueprint "lem:last-singular-value-bound"
  (title := /-- The last singular value bounds the map from below -/)
  (statement := /-- With $n=\dim E$ and $n-1$ truncated at zero, $\sigma_{n-1}\|x\|\le\|Tx\|$ for all $x\in E$. -/)
  (proof := /-- For $n\ge1$ take $c=\sigma_{n-1}$ in \cref{lem:last-singular-value-iff}. For $n=0$ the only vector is $0$. -/)
  (latexEnv := "lemma")]
theorem singularValues_finrank_sub_one_mul_norm_le (x : E) :
    T.singularValues (finrank 𝕜 E - 1) * ‖x‖ ≤ ‖T x‖ := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp [Subsingleton.elim x 0]
  · exact T.le_singularValues_finrank_sub_one_iff.1 le_rfl x

/-- The last singular value is the infimum of `‖T x‖` over the unit vectors. If `E` is trivial, both
are `0`. If `dim F < dim E`, both are `0` as well, since `T` is not injective. -/
@[blueprint "thm:last-singular-value"
  (title := /-- The last singular value -/)
  (statement := /-- Let $T:E\to F$ be linear and $n=\dim E$. Then $\sigma_{n-1}(T)=\inf_{\|x\|=1}\|Tx\|$, where $n-1$ is truncated at zero and the empty infimum is $0$. -/)
  (proof := /-- The bound $\le$ is \cref{lem:last-singular-value-bound}. For the other one use \cref{lem:last-singular-value-iff}, where the bound for unit vectors extends to all $x$ by \cref{lem:unit-vector-scaling}. -/)
  (latexEnv := "theorem")]
theorem singularValues_finrank_sub_one_eq_iInf :
    T.singularValues (finrank 𝕜 E - 1) = ⨅ x : {x : E // ‖x‖ = 1}, ‖T x‖ := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · have : IsEmpty {x : E // ‖x‖ = 1} :=
      ⟨fun x ↦ by simpa [Subsingleton.elim x.val 0] using x.property⟩
    rw [Real.iInf_of_isEmpty,
      T.singularValues_of_finrank_le (by simp [Module.finrank_zero_of_subsingleton])]
  refine le_antisymm ?_ (T.le_singularValues_finrank_sub_one_iff.2 fun x ↦ ?_)
  · obtain ⟨y, hy⟩ := exists_ne (0 : E)
    obtain ⟨u, -⟩ := T.exists_unit_norm_eq ⊤ (Submodule.mem_top (x := y)) hy
    have : Nonempty {x : E // ‖x‖ = 1} := ⟨⟨u.val, u.property⟩⟩
    exact le_ciInf fun x ↦ by
      simpa [x.property] using T.singularValues_finrank_sub_one_mul_norm_le x
  · obtain rfl | hx := eq_or_ne x 0
    · simp
    obtain ⟨u, hu⟩ := T.exists_unit_norm_eq ⊤ (Submodule.mem_top (x := x)) hx
    rw [hu]
    gcongr
    exact ciInf_le (f := fun x : {x : E // ‖x‖ = 1} ↦ ‖T x‖)
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨u.val, u.property⟩

/-- Left composition multiplies each singular value by at least the least singular value of
the outer map. For the last label this gives the product bound for least singular values. -/
@[blueprint "thm:singular-values-composition"
  (title := /-- Lower bound for the singular values of a composition -/)
  (statement := /-- For linear maps $T:E\to F$ and $U:F\to G$ of finite-dimensional inner product spaces and every $k$, $\sigma_{\dim F-1}(U)\sigma_k(T)\le\sigma_k(UT)$. In dimension zero the last value is taken to be zero. -/)
  (proof := /-- On the subspace from \cref{thm:le-singular-values-iff} for $T$, apply \cref{lem:last-singular-value-bound} to $Tx$. Beyond the last label both sides vanish. -/)
  (latexEnv := "theorem")]
theorem le_singularValues_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (U : F →ₗ[𝕜] G) (k : ℕ) :
    U.singularValues (finrank 𝕜 F - 1) * T.singularValues k ≤ (U ∘ₗ T).singularValues k := by
  obtain hk | hk := lt_or_ge k (finrank 𝕜 E)
  · obtain ⟨W, hW, h⟩ := (T.le_singularValues_iff hk).1 le_rfl
    refine ((U ∘ₗ T).le_singularValues_iff hk).2 ⟨W, hW, fun x hx ↦ ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h x hx) (U.singularValues_nonneg _)).trans
      (U.singularValues_finrank_sub_one_mul_norm_le (T x))
  · simp [singularValues_of_finrank_le _ hk]

/-- **Weyl's inequality for singular values.** Each singular value is `1`-Lipschitz in the operator
norm. -/
@[blueprint "thm:singular-values-lipschitz"
  (title := /-- Perturbation of singular values -/)
  (statement := /-- For linear maps $S,T:E\to F$ between finite-dimensional inner product spaces and every $k$, $|\sigma_k(S)-\sigma_k(T)|\le\|S-T\|$. -/)
  (proof := /-- For $k\ge\dim E$ both singular values vanish. Otherwise \cref{thm:le-singular-values-iff} gives a subspace of dimension $k+1$ with $\|Sx\|\ge\sigma_k(S)\|x\|$. On it $\|Tx\|\ge(\sigma_k(S)-\|S-T\|)\|x\|$, so $\sigma_k(T)\ge\sigma_k(S)-\|S-T\|$. Exchange $S$ and $T$. -/)
  (latexEnv := "theorem")]
theorem abs_singularValues_sub_le (k : ℕ) :
    |S.singularValues k - T.singularValues k| ≤ ‖(S - T).toContinuousLinearMap‖ := by
  obtain hk | hk := le_or_gt (finrank 𝕜 E) k
  · simp [singularValues_of_finrank_le _ hk]
  have key (S T : E →ₗ[𝕜] F) :
      S.singularValues k - ‖(S - T).toContinuousLinearMap‖ ≤ T.singularValues k := by
    obtain ⟨W, hW, h⟩ := (S.le_singularValues_iff hk).1 le_rfl
    refine (T.le_singularValues_iff hk).2 ⟨W, hW, fun x hx ↦ ?_⟩
    have h₁ : ‖S x - T x‖ ≤ ‖(S - T).toContinuousLinearMap‖ * ‖x‖ :=
      (S - T).toContinuousLinearMap.le_opNorm x
    linarith [h x hx, norm_sub_norm_le (S x) (T x)]
  have h : ‖(T - S).toContinuousLinearMap‖ = ‖(S - T).toContinuousLinearMap‖ := by
    rw [← neg_sub S T, map_neg, norm_neg]
  exact abs_sub_le_iff.2 ⟨by linarith [key S T], by linarith [key T S]⟩

end LinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The eigenvalues of `Aᴴ * A`, in decreasing order, are the squares of the singular values. -/
@[blueprint "lem:gram-eigenvalues"
  (title := /-- Singular values and eigenvalues of $A^*A$ -/)
  (statement := /-- Let $A$ be a matrix over $\mathbb R$ or $\mathbb C$ with $n$ columns. For $0\le i<n$, $\lambda_i(A^*A)=\sigma_i(A)^2$. -/)
  (proof := /-- The operator of $A^*A$ is $T^*T$ for the operator $T$ of $A$, and $\sigma_i=\sqrt{\lambda_i(T^*T)}$ by definition. -/)
  (latexEnv := "lemma")]
theorem eigenvalues₀_conjTranspose_mul_self (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
      (toEuclideanLin A).singularValues i ^ 2 := by
  classical
  rw [LinearMap.sq_singularValues_fin _ finrank_euclideanSpace]
  have h : toEuclideanLin (Aᴴ * A) = (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin A := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toLpLin_mul_same]
  simp only [IsHermitian.eigenvalues₀, h]

/-- **Weyl's inequality for singular values** of matrices. -/
@[blueprint "cor:matrix-singular-values-lipschitz"
  (title := /-- Perturbation of singular values of matrices -/)
  (statement := /-- For matrices $A,B$ over $\mathbb R$ or $\mathbb C$ of the same size and every $k$, $|\sigma_k(A)-\sigma_k(B)|\le\|A-B\|$. -/)
  (proof := /-- Apply \cref{thm:singular-values-lipschitz} to the operators of $A$ and $B$. -/)
  (latexEnv := "corollary")]
theorem lipschitzWith_singularValues (k : ℕ) :
    LipschitzWith 1 (fun A : Matrix m n 𝕜 ↦ (toEuclideanLin A).singularValues k) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, l2_opNorm_def, LinearEquiv.trans_apply,
    map_sub]
  exact (toEuclideanLin A).abs_singularValues_sub_le (toEuclideanLin B) k

/-- The spectrum of `Aᴴ * A` consists of the squares of the singular values with labels below the
number of columns. It is empty if `A` has no column. -/
@[blueprint "thm:gram-spectrum"
  (title := /-- Spectrum of $A^*A$ -/)
  (statement := /-- Let $A$ be a matrix over $\mathbb R$ or $\mathbb C$ with $n$ columns. The spectrum of $A^*A$ is $\{\sigma_k(A)^2:0\le k<n\}$. -/)
  (proof := /-- The spectrum of a Hermitian matrix is the set of its eigenvalues. Use \cref{lem:gram-eigenvalues}. -/)
  (latexEnv := "theorem")]
theorem spectrum_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    spectrum ℝ (Aᴴ * A) =
      (fun k ↦ (toEuclideanLin A).singularValues k ^ 2) '' Set.Iio (Fintype.card n) := by
  rw [(isHermitian_conjTranspose_mul_self A).spectrum_real_eq_range_eigenvalues]
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, IsHermitian.eigenvalues,
    eigenvalues₀_conjTranspose_mul_self]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, Fin.is_lt _, hi⟩, fun ⟨k, hk, h⟩ ↦
    ⟨Fintype.equivOfCardEq (Fintype.card_fin _) ⟨k, hk⟩, by simpa using h⟩⟩

/-- The square of the last singular value is the smallest point of the spectrum of `Aᴴ * A`. -/
@[blueprint "cor:gram-spectrum-least"
  (title := /-- Smallest point of the spectrum of $A^*A$ -/)
  (statement := /-- If $A$ has $n\ge1$ columns, then $\min\operatorname{spec}(A^*A)=\sigma_{n-1}(A)^2$. -/)
  (proof := /-- By \cref{thm:gram-spectrum}, since the singular values decrease. -/)
  (latexEnv := "corollary")]
theorem isLeast_spectrum_conjTranspose_mul_self [Nonempty n] (A : Matrix m n 𝕜) :
    IsLeast (spectrum ℝ (Aᴴ * A))
      ((toEuclideanLin A).singularValues (Fintype.card n - 1) ^ 2) := by
  have hn : 0 < Fintype.card n := Fintype.card_pos
  rw [spectrum_conjTranspose_mul_self]
  refine ⟨⟨_, Nat.sub_lt hn one_pos, rfl⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (LinearMap.singularValues_antitone _ (Nat.le_sub_one_of_lt hk)) 2

/-- The square of the first singular value is the largest point of the spectrum of `Aᴴ * A`. -/
@[blueprint "cor:gram-spectrum-greatest"
  (title := /-- Largest point of the spectrum of $A^*A$ -/)
  (statement := /-- If $A$ has at least one column, then $\max\operatorname{spec}(A^*A)=\sigma_0(A)^2$. -/)
  (proof := /-- By \cref{thm:gram-spectrum}, since the singular values decrease. -/)
  (latexEnv := "corollary")]
theorem isGreatest_spectrum_conjTranspose_mul_self [Nonempty n] (A : Matrix m n 𝕜) :
    IsGreatest (spectrum ℝ (Aᴴ * A)) ((toEuclideanLin A).singularValues 0 ^ 2) := by
  rw [spectrum_conjTranspose_mul_self]
  refine ⟨⟨0, Fintype.card_pos, rfl⟩, ?_⟩
  rintro _ ⟨k, -, rfl⟩
  exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (LinearMap.singularValues_antitone _ k.zero_le) 2

/-- Real scalar multiplication for the Euclidean operator norm, including empty matrices. -/
-- leanbrowse: supporting = scalar restriction for functional calculus
@[blueprint "def:matrix-real-op-algebra"
  (title := /-- Real algebra structure for the operator norm -/)
  (statement := /-- Square matrices over $\mathbb R$ or $\mathbb C$ with the Euclidean operator norm form a normed real algebra under entrywise real scalar multiplication. -/)]
noncomputable abbrev l2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix n n 𝕜) where
  norm_smul_le r B := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r B, norm_smul, RCLike.norm_ofReal,
      Real.norm_eq_abs]

/-- The distance of `Aᴴ * A` to the identity is controlled by the squares of the singular values
with labels below the number of columns. -/
@[blueprint "thm:gram-sub-one-iff"
  (title := /-- Distance of $A^*A$ to the identity -/)
  (statement := /-- Let $A$ be a matrix over $\mathbb R$ or $\mathbb C$ with $n$ columns and $\varepsilon\ge0$. Then $\|A^*A-1\|\le\varepsilon$ if and only if $|\sigma_k(A)^2-1|\le\varepsilon$ for all $0\le k<n$. -/)
  (proof := /-- By the functional calculus in \cref{def:matrix-real-op-algebra}, the norm bound is equivalent to $|x-1|\le\varepsilon$ for every spectral point $x$ of $A^*A$. Use \cref{thm:gram-spectrum}. -/)
  (latexEnv := "theorem")]
theorem norm_conjTranspose_mul_self_sub_one_le_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖Aᴴ * A - 1‖ ≤ ε ↔
      ∀ k < Fintype.card n, |(toEuclideanLin A).singularValues k ^ 2 - 1| ≤ ε := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA : IsSelfAdjoint (Aᴴ * A) := isHermitian_conjTranspose_mul_self A
  have h : cfc (fun x : ℝ ↦ x - 1) (Aᴴ * A) = Aᴴ * A - 1 := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ 1) (Aᴴ * A), cfc_id' ℝ (Aᴴ * A), cfc_const_one ℝ (Aᴴ * A)]
  rw [← h, norm_cfc_le_iff _ _ hε, spectrum_conjTranspose_mul_self]
  simp [Real.norm_eq_abs]

/-- If `‖Aᴴ * A - 1‖ ≤ max δ δ²`, then the singular values with labels below the number of columns
are within `δ` of `1`. -/
@[blueprint "cor:approximate-isometry"
  (title := /-- Singular values of an approximate isometry -/)
  (statement := /-- Let $A$ be a matrix over $\mathbb R$ or $\mathbb C$ with $n$ columns and $\delta\ge0$. If $\|A^*A-1\|\le\max(\delta,\delta^2)$, then $|\sigma_k(A)-1|\le\delta$ for all $0\le k<n$. -/)
  (proof := /-- For $s\ge0$, $|s^2-1|=|s-1|(s+1)\ge\max(|s-1|,|s-1|^2)$. If $|\sigma_k-1|>\delta$, then $|\sigma_k^2-1|>\max(\delta,\delta^2)$, against \cref{thm:gram-sub-one-iff}. -/)
  (latexEnv := "corollary")]
theorem abs_singularValues_sub_one_le (A : Matrix m n 𝕜) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖Aᴴ * A - 1‖ ≤ max δ (δ ^ 2)) {k : ℕ} (hk : k < Fintype.card n) :
    |(toEuclideanLin A).singularValues k - 1| ≤ δ := by
  have h₁ := (A.norm_conjTranspose_mul_self_sub_one_le_iff (hδ.trans (le_max_left _ _))).1 h k hk
  have hs := (toEuclideanLin A).singularValues_nonneg k
  set s := (toEuclideanLin A).singularValues k
  rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s + 1)]
    at h₁
  by_contra! hlt
  have h₂ : |s - 1| ≤ s + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine h₁.not_gt (max_lt ?_ ?_)
  · nlinarith [abs_nonneg (s - 1)]
  · nlinarith [abs_nonneg (s - 1)]

end Matrix
