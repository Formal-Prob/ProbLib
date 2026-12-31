/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import Architect
import Mathlib.Analysis.Matrix.Order
import ProbLib.LinearAlgebra.CourantFischer
import ProbLib.LinearAlgebra.SingularValues
import ProbLib.LinearAlgebra.Weyl

/-!
# The Davis–Kahan theorem

For Hermitian matrices let `P_A` select eigenvalues of `A` in `s` and `P_B` those of `B` in `t`.
Suppose the selected eigenvalues of `A` lie within `r` of `c` and the unselected eigenvalues of `B`
are at least `r + δ` from `c`, with `δ > 0`. The one-sided bound is
`‖P_A (1 - P_B)‖ ≤ ‖A - B‖ / δ`.

The spectral projection of `a` for a set `s ⊆ ℝ` is `cfc (s.indicator 1) a`, in Mathlib's continuous
functional calculus. It is the projection if the indicator function is continuous on the spectrum of
`a`, that is, if the part of the spectrum in `s` is open and closed in the spectrum. For a Hermitian
matrix this always holds, since the spectrum is finite. If it fails, Mathlib's `cfc` is `0`, and the
inequalities below are true for a trivial reason.

## Main statements

* `norm_cfc_indicator_mul_cfc_indicator_le`: **Davis–Kahan** in an algebra with an isometric
  functional calculus, for a part of the spectrum of `a` in a ball and a part of the spectrum of `b`
  outside a larger ball.
* `norm_cfc_indicator_mul_cfc_indicator_le_of_le_of_le`: the version for two half-lines.
* `Matrix.IsHermitian.norm_cfc_indicator_mul_one_sub_le`: the bound `‖P_A (1 - P_B)‖ ≤ ‖A - B‖ / δ`
  for Hermitian matrices.
* `LinearMap.IsSymmetric.sqrt_one_sub_sq_norm_inner_le`,
  `LinearMap.IsSymmetric.exists_norm_sub_smul_le`: the sine of the angle between eigenvectors of the
  same label is at most `2 ‖S - T‖ / δ`, and after multiplication by a scalar of modulus one their
  distance is at most `2 √2 ‖S - T‖ / δ`. Here `δ` is a gap of the eigenvalues of `S` alone.
* `Matrix.IsHermitian.sqrt_one_sub_sq_norm_inner_eigenvectorBasis_le`: the matrix version.

## References

* [R. Vershynin, *High-Dimensional Probability*, Section 4.1][vershynin2018]

## Sources

The idea to reduce to a ball and its complement by a shift is taken from StatsMLlib
(https://github.com/Lean-MoDS/StatsMLlib), commit edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f, file
`StatsMLlib/LinearAlgebra/Matrix/Perturbation.lean`, copyright (c) 2026 Yuanhe Zhang, authors
Yuanhe Zhang, Jason D. Lee, Fanghui Liu. The statements and proofs here are different.

## Tags

Davis–Kahan theorem, spectral projection, eigenvector, perturbation
-/

public section

open Module (finrank)
open RCLike
open scoped InnerProductSpace

section Algebra

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a b : A} {s t : Set ℝ} {c r δ μ : ℝ}

/-- Invert `b - c` on the spectral subspace for `t` when `|x - c| ≥ ρ > 0` there. -/
@[blueprint "lem:partial-inverse"
  (title := /-- Inverse on a spectral subspace -/)
  (statement := /-- Let $b$ be self-adjoint, $Q=1_t(b)$ with $1_t$ continuous on the spectrum of $b$, and suppose $|x-c|\ge\rho>0$ for all $x\in t$ in the spectrum. There is an $h$ with $(b-c)h=Q$, $Qh=h$ and $\|h\|\le1/\rho$. -/)
  (proof := /-- Take $h=\varphi(b)$ with $\varphi(x)=1_t(x)(x-c)/\max(\rho^2,(x-c)^2)$. This function is continuous on the spectrum, where it equals $1/(x-c)$ on $t$ and zero elsewhere. -/)
  (latexEnv := "lemma")]
private theorem exists_mul_eq_cfc_indicator (hb : IsSelfAdjoint b) {ρ : ℝ} (hρ : 0 < ρ)
    (htc : ContinuousOn (t.indicator (1 : ℝ → ℝ)) (spectrum ℝ b))
    (ht : ∀ x ∈ spectrum ℝ b, x ∈ t → ρ ≤ |x - c|) :
    ∃ h : A, (b - algebraMap ℝ A c) * h = cfc (t.indicator 1) b ∧
      cfc (t.indicator 1) b * h = h ∧ ‖h‖ ≤ 1 / ρ := by
  set φ : ℝ → ℝ := fun x ↦ t.indicator 1 x * ((x - c) / max (ρ ^ 2) ((x - c) ^ 2)) with hφ
  have hpos (x : ℝ) : 0 < max (ρ ^ 2) ((x - c) ^ 2) := lt_max_of_lt_left (by positivity)
  have hφc : ContinuousOn φ (spectrum ℝ b) := by
    refine htc.mul (Continuous.continuousOn ?_)
    exact (by fun_prop : Continuous fun x ↦ x - c).div (by fun_prop) fun x ↦ (hpos x).ne'
  have hmax {x : ℝ} (hx : x ∈ spectrum ℝ b) (hxt : x ∈ t) :
      max (ρ ^ 2) ((x - c) ^ 2) = (x - c) ^ 2 := by
    refine max_eq_right ?_
    rw [← sq_abs (x - c)]
    exact pow_le_pow_left₀ hρ.le (ht x hx hxt) 2
  have hne {x : ℝ} (hx : x ∈ spectrum ℝ b) (hxt : x ∈ t) : x - c ≠ 0 :=
    abs_pos.1 (hρ.trans_le (ht x hx hxt))
  refine ⟨cfc φ b, ?_, ?_, norm_cfc_le (by positivity) fun x hx ↦ ?_⟩
  · have h : cfc (fun x ↦ x - c) b = b - algebraMap ℝ A c := by
      rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ c) b, cfc_id' ℝ b, cfc_const c b]
    rw [← h, ← cfc_mul (fun x ↦ x - c) φ b (by fun_prop) hφc]
    refine cfc_congr fun x hx ↦ ?_
    by_cases hxt : x ∈ t
    · have := hne hx hxt
      simp only [hφ, hmax hx hxt, Set.indicator_of_mem hxt, Pi.one_apply]
      field_simp
    · simp [hφ, hxt]
  · rw [← cfc_mul _ φ b htc hφc]
    refine cfc_congr fun x hx ↦ ?_
    by_cases hxt : x ∈ t <;> simp [hφ, hxt]
  · by_cases hxt : x ∈ t
    · have h₀ := abs_pos.2 (hne hx hxt)
      simp only [hφ, hmax hx hxt, Set.indicator_of_mem hxt, Pi.one_apply, one_mul,
        Real.norm_eq_abs, abs_div, abs_pow]
      rw [sq, div_mul_cancel_left₀ h₀.ne', ← one_div]
      exact one_div_le_one_div_of_le hρ (ht x hx hxt)
    · simp [hφ, hxt, hρ.le]

/-- **Davis–Kahan theorem.** Suppose `|x - c| ≤ r` on the spectrum of `a` in `s` and
`|x - c| ≥ r + δ` on that of `b` in `t`, with `δ > 0`. Then `‖P_a(s) P_b(t)‖ ≤ ‖a - b‖ / δ`.
An indicator discontinuous on its spectrum gives `0` by the convention for `cfc`. -/
@[blueprint "thm:davis-kahan"
  (title := /-- Davis--Kahan theorem -/)
  (statement := /-- Let $a,b$ be self-adjoint elements of a normed real algebra with a star ring structure and an isometric continuous functional calculus for self-adjoint elements, $s,t\subseteq\mathbb R$, $c,r\in\mathbb R$ and $\delta>0$. Suppose $|x-c|\le r$ for $x\in\operatorname{spec}(a)\cap s$ and $|x-c|\ge r+\delta$ for $x\in\operatorname{spec}(b)\cap t$. Interpreting each indicator discontinuous on its corresponding spectrum as zero, $\|1_s(a)1_t(b)\|\le\|a-b\|/\delta$. -/)
  (proof := /-- Put $P=1_s(a)$ and $Q=1_t(b)$. If $r<0$ then $P=0$, and if either indicator is discontinuous on its spectrum the product vanishes. Otherwise let $h$ be as in \cref{lem:partial-inverse} with $\rho=r+\delta$. Then $PQ=P(b-c)h=P(b-a)h+P(a-c)h$. The last term is $K(PQ)h$ with $K=(a-c)P$ and $\|K\|\le r$. So $\|PQ\|\le(\|a-b\|+r\|PQ\|)/(r+\delta)$. -/)
  (latexEnv := "theorem")]
theorem norm_cfc_indicator_mul_cfc_indicator_le (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hδ : 0 < δ) (hs : ∀ x ∈ spectrum ℝ a, x ∈ s → |x - c| ≤ r)
    (ht : ∀ x ∈ spectrum ℝ b, x ∈ t → r + δ ≤ |x - c|) :
    ‖cfc (s.indicator (1 : ℝ → ℝ)) a * cfc (t.indicator (1 : ℝ → ℝ)) b‖ ≤ ‖a - b‖ / δ := by
  have h₀ : 0 ≤ ‖a - b‖ / δ := by positivity
  by_cases hsc : ContinuousOn (s.indicator (1 : ℝ → ℝ)) (spectrum ℝ a)
  swap; · simpa [cfc_apply_of_not_continuousOn a hsc] using h₀
  by_cases htc : ContinuousOn (t.indicator (1 : ℝ → ℝ)) (spectrum ℝ b)
  swap; · simpa [cfc_apply_of_not_continuousOn b htc] using h₀
  obtain hr | hr := lt_or_ge r 0
  · have : cfc (s.indicator (1 : ℝ → ℝ)) a = 0 := by
      rw [← cfc_zero ℝ a]
      exact cfc_congr fun x hx ↦ Set.indicator_of_notMem
        (fun hxs ↦ ((abs_nonneg _).trans (hs x hx hxs)).not_gt hr) _
    simpa [this] using h₀
  have hρ : 0 < r + δ := by positivity
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_mul_eq_cfc_indicator hb hρ htc ht
  set P := cfc (s.indicator (1 : ℝ → ℝ)) a
  set Q := cfc (t.indicator (1 : ℝ → ℝ)) b
  set K := cfc (fun x ↦ s.indicator 1 x * (x - c)) a
  have hP : ‖P‖ ≤ 1 := norm_cfc_le zero_le_one fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [hx]
  have hK : ‖K‖ ≤ r := norm_cfc_le hr fun x hx ↦ by
    by_cases hxs : x ∈ s
    · simpa [hxs] using hs x hx hxs
    · simpa [hxs] using hr
  have hK₁ : P * (a - algebraMap ℝ A c) = K := by
    have : cfc (fun x ↦ x - c) a = a - algebraMap ℝ A c := by
      rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ c) a, cfc_id' ℝ a, cfc_const c a]
    rw [← this, ← cfc_mul _ (fun x ↦ x - c) a hsc (by fun_prop)]
  have hK₂ : K * P = K := by
    rw [← cfc_mul (fun x ↦ s.indicator 1 x * (x - c)) (s.indicator 1) a
      (hsc.mul (by fun_prop)) hsc]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  have key : P * Q = P * (b - a) * h + K * (P * Q) * h := by
    calc P * Q = P * (b - a) * h + P * (a - algebraMap ℝ A c) * h := by rw [← h₁]; noncomm_ring
      _ = P * (b - a) * h + K * (P * Q) * h := by
        rw [hK₁, ← mul_assoc K, hK₂, mul_assoc K, h₂]
  have h₄ : ‖P * Q‖ ≤ 1 * ‖a - b‖ * (1 / (r + δ)) + r * ‖P * Q‖ * (1 / (r + δ)) := by
    conv_lhs => rw [key]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev a b]
      exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr))
    · exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr))
  rw [← add_mul, mul_one_div, le_div_iff₀ hρ] at h₄
  rw [le_div_iff₀ hδ]
  linarith

/-- **Davis–Kahan theorem for half-lines.** If `x ≥ μ + δ` on the spectrum of `a` in `s` and
`x ≤ μ` on that of `b` in `t`, with `δ > 0`, then `‖P_a(s) P_b(t)‖ ≤ ‖a - b‖ / δ`. -/
@[blueprint "cor:davis-kahan-half-lines"
  (title := /-- Davis--Kahan theorem for half-lines -/)
  (statement := /-- Let $a,b$ be self-adjoint elements of a normed real algebra with a star ring structure and an isometric continuous functional calculus for self-adjoint elements, $s,t\subseteq\mathbb R$, $\mu\in\mathbb R$ and $\delta>0$. Suppose $x\ge\mu+\delta$ for $x\in\operatorname{spec}(a)\cap s$ and $x\le\mu$ for $x\in\operatorname{spec}(b)\cap t$. Interpreting each indicator discontinuous on its corresponding spectrum as zero, $\|1_s(a)1_t(b)\|\le\|a-b\|/\delta$. -/)
  (proof := /-- Let $M$ be an upper bound for the spectrum of $a$. Apply \cref{thm:davis-kahan} with $c=M$ and $r=M-\mu-\delta$. -/)
  (latexEnv := "corollary")]
theorem norm_cfc_indicator_mul_cfc_indicator_le_of_le_of_le (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (hδ : 0 < δ) (hs : ∀ x ∈ spectrum ℝ a, x ∈ s → μ + δ ≤ x)
    (ht : ∀ x ∈ spectrum ℝ b, x ∈ t → x ≤ μ) :
    ‖cfc (s.indicator (1 : ℝ → ℝ)) a * cfc (t.indicator (1 : ℝ → ℝ)) b‖ ≤ ‖a - b‖ / δ := by
  obtain ⟨M, hM⟩ := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a).bddAbove
  refine norm_cfc_indicator_mul_cfc_indicator_le (c := M) (r := M - μ - δ) ha hb hδ
    (fun x hx hxs ↦ ?_) fun x hx hxt ↦ ?_
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hM hx))]
    linarith [hs x hx hxs]
  · rw [abs_sub_comm]
    linarith [ht x hx hxt, le_abs_self (M - x)]

end Algebra

namespace Matrix.IsHermitian

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}
  {s t : Set ℝ} {c r δ : ℝ}

/-- The functional calculus of a Hermitian matrix acts on an eigenvector by the value at the
eigenvalue. For an indicator function of `s` this shows that `cfc (s.indicator 1) A` is the
orthogonal projection onto the span of the eigenvectors with eigenvalues in `s`. -/
-- leanbrowse: supporting = functional calculus on eigenvectors
@[blueprint "lem:cfc-eigenvector"
  (title := /-- Functional calculus on eigenvectors -/)
  (statement := /-- Let $A$ be Hermitian with orthonormal eigenvectors $u_i$ and eigenvalues $\lambda_i$. Then $f(A)u_i=f(\lambda_i)u_i$ for every $f:\mathbb R\to\mathbb R$. -/)
  (proof := /-- $f(A)=U\operatorname{diag}(f(\lambda_i))U^*$, where the columns of $U$ are the $u_i$. -/)
  (latexEnv := "lemma")]
theorem toEuclideanLin_cfc_eigenvectorBasis (hA : A.IsHermitian) (f : ℝ → ℝ) (i : n) :
    toEuclideanLin (cfc f A) (hA.eigenvectorBasis i) =
      (f (hA.eigenvalues i) : 𝕜) • hA.eigenvectorBasis i := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, toLpLin_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, hA.star_eigenvectorUnitary_mulVec]
  simp

/-- **Davis–Kahan theorem** for Hermitian matrices. Let the eigenvalues of `A` in `s` lie in the
ball of radius `r` around `c`. For `δ > 0` let the eigenvalues of `B` that are not in `t` lie outside the
open ball of radius `r + δ`. Then `‖P_A(s) (1 - P_B(t))‖ ≤ ‖A - B‖ / δ`, with the operator norm. -/
@[blueprint "thm:davis-kahan-matrix"
  (title := /-- Davis--Kahan theorem for Hermitian matrices -/)
  (statement := /-- Let $A,B$ be Hermitian matrices, $s,t\subseteq\mathbb R$, $c,r\in\mathbb R$ and $\delta>0$. Suppose the eigenvalues of $A$ in $s$ satisfy $|x-c|\le r$ and the eigenvalues of $B$ outside $t$ satisfy $|x-c|\ge r+\delta$. Let $P_A$ and $P_B$ be the orthogonal projections onto the spans of the eigenvectors of $A$ with eigenvalues in $s$ and of $B$ with eigenvalues in $t$. Then $\|P_A(1-P_B)\|\le\|A-B\|/\delta$. -/)
  (proof := /-- $1-P_B$ is the spectral projection of $B$ for the complement of $t$. The spectra are finite, so that every function is continuous on them. Apply \cref{thm:davis-kahan} in \cref{def:matrix-real-op-algebra}. -/)
  (latexEnv := "theorem")]
theorem norm_cfc_indicator_mul_one_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) (hδ : 0 < δ)
    (hs : ∀ x ∈ spectrum ℝ A, x ∈ s → |x - c| ≤ r)
    (ht : ∀ x ∈ spectrum ℝ B, x ∉ t → r + δ ≤ |x - c|) :
    ‖cfc (s.indicator (1 : ℝ → ℝ)) A * (1 - cfc (t.indicator (1 : ℝ → ℝ)) B)‖ ≤ ‖A - B‖ / δ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hB' : IsSelfAdjoint B := hB
  have h : 1 - cfc (t.indicator (1 : ℝ → ℝ)) B = cfc (tᶜ.indicator (1 : ℝ → ℝ)) B := by
    rw [← cfc_const_one ℝ B, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (t.indicator 1) B (by fun_prop)
      (B.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x ∈ t <;> simp [hx]
  rw [h]
  exact norm_cfc_indicator_mul_cfc_indicator_le hA hB hδ hs ht

end Matrix.IsHermitian

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {S T : E →ₗ[𝕜] E} {n : ℕ} {δ : ℝ}

/-- Let the eigenvalue of `S` with label `k` have distance at least `δ` from the other eigenvalues,
and let `u` be its eigenvector. The component of `v` orthogonal to `u` is controlled by the residual
`S v - λₖ v`. -/
@[blueprint "lem:residual-bound"
  (title := /-- Residual bound for eigenvectors -/)
  (statement := /-- Let $S$ be symmetric on a finite-dimensional space with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$. If $\delta\ge0$ and $|\lambda_k-\lambda_i|\ge\delta$ for all $i\ne k$, then $\delta^2(\|v\|^2-|\langle u_k,v\rangle|^2)\le\|Sv-\lambda_kv\|^2$ for all $v$. -/)
  (proof := /-- In the basis $u_i$ the right side is $\sum_i(\lambda_i-\lambda_k)^2|\langle u_i,v\rangle|^2$ and the left side is $\delta^2\sum_{i\ne k}|\langle u_i,v\rangle|^2$. -/)
  (latexEnv := "lemma")]
theorem sq_mul_sub_sq_norm_inner_le (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) {k : Fin n}
    (hδ : 0 ≤ δ) (hgap : ∀ i ≠ k, δ ≤ |hS.eigenvalues hn k - hS.eigenvalues hn i|) (v : E) :
    δ ^ 2 * (‖v‖ ^ 2 - ‖⟪hS.eigenvectorBasis hn k, v⟫_𝕜‖ ^ 2) ≤
      ‖S v - (hS.eigenvalues hn k : 𝕜) • v‖ ^ 2 := by
  set u := hS.eigenvectorBasis hn
  have h (i : Fin n) : ‖⟪u i, S v - (hS.eigenvalues hn k : 𝕜) • v⟫_𝕜‖ ^ 2 =
      |hS.eigenvalues hn k - hS.eigenvalues hn i| ^ 2 * ‖⟪u i, v⟫_𝕜‖ ^ 2 := by
    rw [inner_sub_right, ← hS (u i) v, hS.apply_eigenvectorBasis, inner_smul_left, inner_smul_right,
      conj_ofReal, ← sub_mul, norm_mul, ← ofReal_sub, norm_ofReal, abs_sub_comm, mul_pow]
  rw [← u.sum_sq_norm_inner_right v, ← u.sum_sq_norm_inner_right (S v - _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [h]
  gcongr
  exact hgap i (Finset.ne_of_mem_erase hi)

/-- **Davis–Kahan theorem for eigenvectors.** Let the eigenvalue of `S` with label `k` have distance
at least `δ > 0` from the other eigenvalues of `S`, and let `v` be a unit eigenvector of `T` for the
eigenvalue of `T` with the same label. The sine of the angle between the two eigenvectors is at most
`2 ‖S - T‖ / δ`. Nothing is assumed on the gaps of `T`. -/
@[blueprint "thm:davis-kahan-eigenvector"
  (title := /-- Davis--Kahan theorem for eigenvectors -/)
  (statement := /-- Let $S,T$ be symmetric on an $n$-dimensional space with ordered eigenvalues $\lambda_i(S)$, $\lambda_i(T)$. Let $\delta>0$ and $|\lambda_k(S)-\lambda_i(S)|\ge\delta$ for all $i\ne k$. If $u$ is the unit eigenvector of $S$ for $\lambda_k(S)$ and $v$ is a unit vector with $Tv=\lambda_k(T)v$, then $\sqrt{1-|\langle u,v\rangle|^2}\le2\|S-T\|/\delta$. -/)
  (proof := /-- $\|Sv-\lambda_k(S)v\|\le\|(S-T)v\|+|\lambda_k(T)-\lambda_k(S)|\le2\|S-T\|$ by \cref{lem:weyl-operator-norm}. Use \cref{lem:residual-bound}. -/)
  (latexEnv := "theorem")]
theorem sqrt_one_sub_sq_norm_inner_le (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {k : Fin n} (hδ : 0 < δ)
    (hgap : ∀ i ≠ k, δ ≤ |hS.eigenvalues hn k - hS.eigenvalues hn i|) {v : E} (hv : ‖v‖ = 1)
    (hTv : T v = (hT.eigenvalues hn k : 𝕜) • v) :
    √(1 - ‖⟪hS.eigenvectorBasis hn k, v⟫_𝕜‖ ^ 2) ≤ 2 * ‖(S - T).toContinuousLinearMap‖ / δ := by
  have h₁ : ‖S v - (hS.eigenvalues hn k : 𝕜) • v‖ ≤ 2 * ‖(S - T).toContinuousLinearMap‖ := by
    have h : S v - (hS.eigenvalues hn k : 𝕜) • v =
        (S - T) v - ((hS.eigenvalues hn k - hT.eigenvalues hn k : ℝ) : 𝕜) • v := by
      rw [LinearMap.sub_apply, hTv, ofReal_sub, sub_smul]
      abel
    have h₂ : ‖(S - T) v‖ ≤ ‖(S - T).toContinuousLinearMap‖ :=
      (S - T).toContinuousLinearMap.unit_le_opNorm v hv.le
    have h₃ : ‖((hS.eigenvalues hn k - hT.eigenvalues hn k : ℝ) : 𝕜) • v‖ ≤
        ‖(S - T).toContinuousLinearMap‖ := by
      rw [norm_smul, hv, mul_one, norm_ofReal]
      exact hS.abs_eigenvalues_sub_le hT hn k
    rw [h, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₂ h₃)
  have h₂ := (hS.sq_mul_sub_sq_norm_inner_le hn hδ.le hgap v).trans
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  simpa [hv] using h₂

/-- **Davis–Kahan theorem for eigenvectors**, distance form. In the setting of
`LinearMap.IsSymmetric.sqrt_one_sub_sq_norm_inner_le` there is a scalar `z` of modulus one such that
`‖v - z u‖ ≤ 2 √2 ‖S - T‖ / δ`. Over `ℝ` the scalar is a sign. -/
@[blueprint "cor:davis-kahan-distance"
  (title := /-- Distance of eigenvectors -/)
  (statement := /-- In the setting of \cref{thm:davis-kahan-eigenvector} there is a scalar $z$ with $|z|=1$ and $\|v-zu\|\le2\sqrt2\|S-T\|/\delta$. -/)
  (proof := /-- Let $z$ be a scalar of modulus one with $\langle u,v\rangle=|\langle u,v\rangle|z$. Then $\|v-zu\|^2=2-2|\langle u,v\rangle|\le2(1-|\langle u,v\rangle|^2)$. Use \cref{thm:davis-kahan-eigenvector}. -/)
  (latexEnv := "corollary")]
theorem exists_norm_sub_smul_le (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {k : Fin n} (hδ : 0 < δ)
    (hgap : ∀ i ≠ k, δ ≤ |hS.eigenvalues hn k - hS.eigenvalues hn i|) {v : E} (hv : ‖v‖ = 1)
    (hTv : T v = (hT.eigenvalues hn k : 𝕜) • v) :
    ∃ z : 𝕜, ‖z‖ = 1 ∧ ‖v - z • hS.eigenvectorBasis hn k‖ ≤
      2 * √2 * ‖(S - T).toContinuousLinearMap‖ / δ := by
  have h := hS.sqrt_one_sub_sq_norm_inner_le hT hn hδ hgap hv hTv
  set u := hS.eigenvectorBasis hn k
  have hu : ‖u‖ = 1 := (hS.eigenvectorBasis hn).orthonormal.1 k
  obtain ⟨z, hz, hz'⟩ : ∃ z : 𝕜, ‖z‖ = 1 ∧ ‖⟪u, v⟫_𝕜‖ * z = ⟪u, v⟫_𝕜 := by
    obtain h₀ | h₀ := eq_or_ne ⟪u, v⟫_𝕜 0
    · exact ⟨1, by simp, by simp [h₀]⟩
    · have h₁ : (‖⟪u, v⟫_𝕜‖ : 𝕜) ≠ 0 := by simpa using h₀
      exact ⟨⟪u, v⟫_𝕜 / ‖⟪u, v⟫_𝕜‖, by simp [h₀], mul_div_cancel₀ _ h₁⟩
  have h₁ : ‖⟪u, v⟫_𝕜‖ ≤ 1 := (norm_inner_le_norm u v).trans (by rw [hu, hv, one_mul])
  have h₂ : ‖v - z • u‖ ^ 2 = 2 - 2 * ‖⟪u, v⟫_𝕜‖ := by
    have h₃ : re ⟪v, z • u⟫_𝕜 = ‖⟪u, v⟫_𝕜‖ := by
      rw [← inner_conj_symm, inner_smul_left, ← hz', mul_left_comm, mul_comm (starRingEnd 𝕜 z),
        RCLike.mul_conj, hz]
      simp [hz]
    rw [norm_sub_sq (𝕜 := 𝕜), h₃, hv, norm_smul, hz, hu]
    ring
  refine ⟨z, hz, ?_⟩
  calc ‖v - z • u‖ ≤ √(2 * (1 - ‖⟪u, v⟫_𝕜‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg ⟪u, v⟫_𝕜])
    _ = √2 * √(1 - ‖⟪u, v⟫_𝕜‖ ^ 2) := Real.sqrt_mul zero_le_two _
    _ ≤ √2 * (2 * ‖(S - T).toContinuousLinearMap‖ / δ) := by gcongr
    _ = _ := by ring

end LinearMap.IsSymmetric

namespace Matrix.IsHermitian

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} {δ : ℝ}

/-- **Davis–Kahan theorem for eigenvectors** of Hermitian matrices. If the eigenvalue of `A` with
label `k` has distance at least `δ > 0` from the other eigenvalues of `A`, then the sine of the
angle between the eigenvectors of `A` and `B` with label `k` is at most `2 ‖A - B‖ / δ`. No gap in `B` is required. -/
@[blueprint "cor:davis-kahan-eigenvector-matrix"
  (title := /-- Davis--Kahan theorem for eigenvectors of Hermitian matrices -/)
  (statement := /-- Let $A,B$ be Hermitian matrices with orthonormal eigenvectors $u_i(A)$, $u_i(B)$ for the ordered eigenvalues. If $\delta>0$ and $|\lambda_k(A)-\lambda_i(A)|\ge\delta$ for all $i\ne k$, then $\sqrt{1-|\langle u_k(A),u_k(B)\rangle|^2}\le2\|A-B\|/\delta$. -/)
  (proof := /-- Apply \cref{thm:davis-kahan-eigenvector} to the operators of $A$ and $B$. -/)
  (latexEnv := "corollary")]
theorem sqrt_one_sub_sq_norm_inner_eigenvectorBasis_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : n} (hδ : 0 < δ) (hgap : ∀ i ≠ k, δ ≤ |hA.eigenvalues k - hA.eigenvalues i|) :
    √(1 - ‖⟪hA.eigenvectorBasis k, hB.eigenvectorBasis k⟫_𝕜‖ ^ 2) ≤ 2 * ‖A - B‖ / δ := by
  set e : n ≃ Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h := (isSymmetric_toEuclideanLin_iff.2 hA).sqrt_one_sub_sq_norm_inner_le
    (isSymmetric_toEuclideanLin_iff.2 hB) finrank_euclideanSpace (k := e k) hδ
    (fun i hi ↦ by
      simpa [IsHermitian.eigenvalues, IsHermitian.eigenvalues₀, e] using
        hgap (e.symm i) (fun h ↦ hi (by rw [← h, e.apply_symm_apply])))
    (hB.eigenvectorBasis.orthonormal.1 k) (hB.toEuclideanLin_eigenvectorBasis k)
  rw [← map_sub] at h
  have hk : hA.eigenvectorBasis k = (isSymmetric_toEuclideanLin_iff.2 hA).eigenvectorBasis
      finrank_euclideanSpace (e k) := by
    rw [IsHermitian.eigenvectorBasis, OrthonormalBasis.reindex_apply]
  rw [hk]
  exact h

end Matrix.IsHermitian
