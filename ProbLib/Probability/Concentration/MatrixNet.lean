/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ProbLib.LinearAlgebra.EpsilonNet

/-!
# Operator norms of random matrices by the net argument

The operator norm of a matrix is controlled by its bilinear form, or its quadratic form if it is
Hermitian, on a finite set of vectors. A union bound turns a tail estimate for the forms at fixed
unit vectors into one for the norm. The bounds hold for any finite measure.

## Main statements

* `ProbabilityTheory.measureReal_lt_l2_opNorm_le_of_hasSubgaussianMGF`: a random real or complex
  `m × n` matrix whose real bilinear projections have sub-Gaussian proxy `v` has norm at most
  `8 * √(v * (d * (|m| + |n|) + u))` outside an event of measure at most `exp (-u)`
  for `u ≥ 0`, where `d` is the real dimension of the scalars.
* `ProbabilityTheory.measureReal_lt_l2_opNorm_le_of_re_inner`: the union bound for the bilinear form
  of a random real or complex matrix.
* `ProbabilityTheory.measureReal_lt_l2_opNorm_le_of_quadratic`: the union bound for the quadratic
  form of a random complex Hermitian matrix.

## References

* [R. Vershynin, *High-Dimensional Probability*, §4.4]

## Tags

epsilon-net, operator norm, random matrix, sub-Gaussian
-/

public section

open MeasureTheory Real Module
open scoped NNReal InnerProductSpace Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Union bound for a real or complex matrix.** For `τ,p ≥ 0` suppose
`P(Re ⟪x, M y⟫ > τ) ≤ p` for all unit vectors `x,y`. Then
`P(‖M‖ > 4 * τ) ≤ 5 ^ (d * (|m| + |n|)) * p`, where `d` is the real dimension of the scalars. -/
@[blueprint "thm:matrix-norm-union-rclike"
  (title := /-- Union bound for the norm of a random real or complex matrix -/)
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and $d=\dim_{\mathbb R}\mathbb K$. On a space of finite measure $P$ let $M$ be a random $m\times n$ matrix over $\mathbb K$ and $\tau,p\ge0$ with $P(\operatorname{Re}\langle x,My\rangle>\tau)\le p$ for all unit vectors $x,y$. Then $P(\|M\|>4\tau)\le5^{d(m+n)}p$, in the operator norm. -/)
  (proof := /-- The nets of \cref{lem:half-net} have at most $5^{dm}$ and $5^{dn}$ points. If $\operatorname{Re}\langle x,My\rangle\le\tau$ for all points of the nets, then $\|M\|\le4\tau$ by \cref{lem:norm-from-nets}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_le_of_re_inner {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure P]
    {M : Ω → Matrix m n 𝕜} {τ p : ℝ} (hτ : 0 ≤ τ) (hp0 : 0 ≤ p)
    (hM : ∀ (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n), ‖x‖ = 1 → ‖y‖ = 1 →
      P.real {ω | τ < RCLike.re ⟪x, (M ω).toEuclideanLin y⟫_𝕜} ≤ p) :
    P.real {ω | 4 * τ < ‖M ω‖} ≤
      5 ^ (finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n)) * p := by
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  obtain ⟨s, hs1, hsc, hs⟩ := exists_finset_half_net (EuclideanSpace 𝕜 m)
  obtain ⟨t, ht1, htc, ht⟩ := exists_finset_half_net (EuclideanSpace 𝕜 n)
  rw [← finrank_mul_finrank ℝ 𝕜, finrank_euclideanSpace] at hsc htc
  have hsub : {ω | 4 * τ < ‖M ω‖} ⊆
      ⋃ q ∈ s ×ˢ t, {ω | τ < RCLike.re ⟪q.1, (M ω).toEuclideanLin q.2⟫_𝕜} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, Finset.mem_product,
      Prod.forall, and_imp] at hcon hω
    have h4 := ContinuousLinearMap.opNorm_le_of_nets
      (LinearMap.toContinuousLinearMap (M ω).toEuclideanLin) (s := s) (t := t) one_half_lt_one
      one_half_pos.le one_half_lt_one hs ht hτ fun x hx y hy ↦ hcon x y hx hy
    refine absurd (hω.trans_le (h4 : ‖M ω‖ ≤ _)) (not_lt.2 (le_of_eq ?_))
    ring
  calc P.real {ω | 4 * τ < ‖M ω‖}
      ≤ P.real (⋃ q ∈ s ×ˢ t, {ω | τ < RCLike.re ⟪q.1, (M ω).toEuclideanLin q.2⟫_𝕜}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ s ×ˢ t, P.real {ω | τ < RCLike.re ⟪q.1, (M ω).toEuclideanLin q.2⟫_𝕜} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ (s ×ˢ t).card • p := Finset.sum_le_card_nsmul _ _ _ fun q hq ↦ by
        rw [Finset.mem_product] at hq
        exact hM _ _ (hs1 _ hq.1) (ht1 _ hq.2)
    _ ≤ _ := by
        rw [nsmul_eq_mul, Finset.card_product, mul_add, pow_add]
        gcongr
        exact_mod_cast Nat.mul_le_mul hsc htc

/-- **Norm of a real or complex matrix with sub-Gaussian bilinear form.** Let `M` be a random
`m × n` matrix such that `Re ⟪x, M y⟫` is sub-Gaussian with variance proxy `v` for all unit vectors
`x` and `y`, and let `d` be the real dimension of the scalars. For `u ≥ 0`,
`‖M‖ ≤ 8 * √(v * (d * (|m| + |n|) + u))` outside an event of measure at most `exp (-u)`.
The entries need not be independent. -/
@[blueprint "thm:subgaussian-matrix-norm-rclike"
  (title := /-- Norm of a real or complex matrix with sub-Gaussian bilinear form -/)
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and $d=\dim_{\mathbb R}\mathbb K$. On a space of finite measure $P$ let $M$ be a random $m\times n$ matrix over $\mathbb K$ such that $\operatorname{Re}\langle x,My\rangle$ is sub-Gaussian with variance proxy $v$ for all unit vectors $x,y$. Then $P\big(\|M\|>8\sqrt{v(d(m+n)+u)}\big)\le e^{-u}$ for all $u\ge0$, in the operator norm. -/)
  (proof := /-- Put $\tau=2\sqrt{v(d(m+n)+u)}$. For $v>0$ the Chernoff bound gives measure at most $e^{-2(d(m+n)+u)}$ for $\operatorname{Re}\langle x,My\rangle\ge\tau$. If $v=0$, the forms vanish almost surely. Apply \cref{thm:matrix-norm-union-rclike} and $5\le e^2$. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_le_of_hasSubgaussianMGF {𝕜 : Type*} [RCLike 𝕜]
    [IsFiniteMeasure P] {M : Ω → Matrix m n 𝕜} {v : ℝ≥0}
    (hM : ∀ (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n), ‖x‖ = 1 → ‖y‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ RCLike.re ⟪x, (M ω).toEuclideanLin y⟫_𝕜) v P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 8 * √(v * (finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n) + u)) < ‖M ω‖} ≤
      exp (-u) := by
  set d : ℝ := finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n) with hd'
  have hd : 0 ≤ d := by positivity
  set τ : ℝ := 2 * √(v * (d + u)) with hτd
  -- the tail of the form at two fixed unit vectors
  have key (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      P.real {ω | τ < RCLike.re ⟪x, (M ω).toEuclideanLin y⟫_𝕜} ≤ exp (-(2 * (d + u))) := by
    rcases eq_or_ne v 0 with rfl | hv
    · have h := (hM x y hx hy).ae_eq_zero_of_hasSubgaussianMGF_zero
      have h0 : P {ω | τ < RCLike.re ⟪x, (M ω).toEuclideanLin y⟫_𝕜} = 0 :=
        measure_mono_null (fun ω hω ↦ ((by positivity : 0 ≤ τ).trans_lt hω).ne') (ae_iff.1 h)
      rw [measureReal_def, h0]
      exact (exp_pos _).le
    have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hτ : τ ^ 2 = 4 * (v * (d + u)) := by
      rw [hτd, mul_pow, sq_sqrt (by positivity)]
      norm_num
    have h := (hM x y hx hy).measure_ge_le (ε := τ) (by positivity)
    refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ hω.le)
      (measure_ne_top _ _)).trans (h.trans_eq ?_)
    rw [hτ]
    congr 1
    field_simp
    ring
  have h5 : (5 : ℝ) ^ (finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n)) ≤ exp (2 * d) := by
    have h5 : (5 : ℝ) ≤ exp 2 := by
      calc (5 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
        _ ≤ exp 1 ^ 2 := by gcongr; exact exp_one_gt_d9.le
        _ = exp 2 := by rw [← exp_natCast_mul]; norm_num
    calc _ ≤ exp 2 ^ (finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n)) := by gcongr
      _ = exp (2 * d) := by rw [← exp_natCast_mul, hd']; congr 1; push_cast; ring
  calc P.real {ω | 8 * √(v * (d + u)) < ‖M ω‖} = P.real {ω | 4 * τ < ‖M ω‖} := by
        rw [hτd, ← mul_assoc]; norm_num
    _ ≤ _ := measureReal_lt_l2_opNorm_le_of_re_inner (by positivity) (exp_pos _).le key
    _ ≤ exp (2 * d) * exp (-(2 * (d + u))) := by gcongr
    _ ≤ exp (-u) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)

/-- **Union bound for a complex Hermitian matrix.** For `τ,p ≥ 0` suppose
`P(|Re ⟪M x, x⟫| > τ) ≤ p` for every unit vector `x`. Then `P(‖M‖ > 32 * τ) ≤ 25 ^ |m| * p`. -/
@[blueprint "thm:hermitian-matrix-norm-union"
  (title := /-- Union bound for the norm of a random Hermitian matrix -/)
  (statement := /-- On a space of finite measure $P$ let $M$ be a random complex Hermitian $m\times m$ matrix and $\tau,p\ge0$ with $P(|\langle Mx,x\rangle|>\tau)\le p$ for every unit vector $x$. Then $P(\|M\|>32\tau)\le25^m p$, in the operator norm. -/)
  (proof := /-- Union bound over the net of \cref{lem:half-net}, combined with \cref{lem:norm-from-net-quadratic}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_le_of_quadratic [DecidableEq m] [IsFiniteMeasure P]
    {M : Ω → Matrix m m ℂ}
    (hH : ∀ ω, (M ω).IsHermitian) {τ p : ℝ} (hτ : 0 ≤ τ) (hp0 : 0 ≤ p)
    (hM : ∀ x : EuclideanSpace ℂ m, ‖x‖ = 1 →
      P.real {ω | τ < |(⟪(M ω).toEuclideanLin x, x⟫_ℂ).re|} ≤ p) :
    P.real {ω | 32 * τ < ‖M ω‖} ≤ 25 ^ Fintype.card m * p := by
  obtain ⟨s, hs1, hsc, hs⟩ := exists_finset_half_net (EuclideanSpace ℂ m)
  rw [finrank_real_of_complex, finrank_euclideanSpace, pow_mul] at hsc
  have hsub : {ω | 32 * τ < ‖M ω‖} ⊆
      ⋃ x ∈ s, {ω | τ < |(⟪(M ω).toEuclideanLin x, x⟫_ℂ).re|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon hω
    exact absurd hω (not_lt.2 (ContinuousLinearMap.opNorm_le_of_net_of_isSymmetric
      (LinearMap.toContinuousLinearMap (M ω).toEuclideanLin)
      (Matrix.isSymmetric_toEuclideanLin_iff.2 (hH ω)) (s := s) hs1 hs hτ hcon))
  calc P.real {ω | 32 * τ < ‖M ω‖}
      ≤ P.real (⋃ x ∈ s, {ω | τ < |(⟪(M ω).toEuclideanLin x, x⟫_ℂ).re|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ s, P.real {ω | τ < |(⟪(M ω).toEuclideanLin x, x⟫_ℂ).re|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ s.card • p := Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ hM x (hs1 x hx)
    _ ≤ _ := by rw [nsmul_eq_mul]; gcongr; exact_mod_cast hsc

end ProbabilityTheory

end
