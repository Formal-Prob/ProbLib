/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ErrorScale
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.RandomMatrix.LocalLaw.CubicBootstrap
import ProbLib.RandomMatrix.LocalLaw.LargeHeight
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence

/-!
# The local law on the whole spectrum

For a Wigner-type matrix we prove entrywise and averaged local laws at `z` assuming
a bound on the solution only above `Re z`. Cubic stability on this line gives two
admissible errors, one valid everywhere and one for the linear regime.
We use the vertical bootstrap up to height one and the large-height estimates above it.
The dimension threshold is uniform in the matrix, the spectral parameter and the weights.

## Main definitions

* `RandomMatrix.IsErrorScale`: the scales `e` for which the law holds.

## Main statements

* `RandomMatrix.overwhelminglyLikely_localLaw_of_isErrorScale`: the law for stable variance matrices
  and an admissible scale.
* `RandomMatrix.isErrorScale_errorSize`, `RandomMatrix.isErrorScale_linearErrorSize`: admissibility
  of the two error scales.
* `RandomMatrix.overwhelminglyLikely_localLaw`, `RandomMatrix.overwhelminglyLikely_localLaw_linear`:
  the two forms of the law for families of matrices.
* `RandomMatrix.exists_forall_localLaw`, `RandomMatrix.exists_forall_localLaw_linear`: the same for
  one matrix, with a threshold for `N` that is chosen before the matrix, `z` and the weights.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 1.7

## Tags

random matrix, local law, Green function, Wigner-type matrix, edge, cusp
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory CubicEquation
open scoped Topology

namespace RandomMatrix

universe u v

/-! ### The two error scales -/

section Scale

variable {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {R r K γ γ' : ℝ} {w t t' : ℂ → n → ℂ} {z : ℂ}

/-- **Admissible scales.** The properties of a scale `e` of the averaged error that the proof of the
local law at `z` needs. The scale lies between `1 / N`, divided by the height if this is at least
`1`, and a negative power of `N`. At every point `x` above `z` the cubic polynomial of the bad
component dominates the averaged errors for arguments `T` that are larger than `e` by a factor `τ`.
At `z` the averaged errors for `T = e` are at most of order `e`. For `Im z > 1` the condition
`critical` is empty. -/
@[blueprint "def:error-scale"
  (title := /-- Admissible scales of the averaged error -/)
  (statement := /-- Let $s$ be a real $N\times N$ matrix with the scales $v,B_x,A$ of \cref{def:matrix-average-im,def:matrix-quadratic-scale,def:matrix-linear-scale}, let $z\in\mathbb C$ and $\delta,B\in\mathbb R$. A number $e\ge0$ is an admissible scale at $z$ with constants $\delta,B$ if: (1) $(N\max\{1,\operatorname{Im}z\})^{-1}\le Be$ and $e\le BN^{-\delta}$; (2) if $\operatorname{Re}x=\operatorname{Re}z$, $\operatorname{Im}z\le\operatorname{Im}x\le1$, $B\le\tau\le N^\delta$ and $\tau e\le T$, then $\tau\big(\frac{v(x)+T}{N\operatorname{Im}x}+\frac1{(N\operatorname{Im}x)^2}\big)\le B\big(T^3+B_x(x)T^2+A(x)T\big)$; (3) $\frac{v(z)+e}{N\operatorname{Im}z}+\frac1{(N\operatorname{Im}z)^2}\le Be$. -/)]
structure IsErrorScale (s : Matrix n n ℝ) (z : ℂ) (δ B e : ℝ) : Prop where
  nonneg : 0 ≤ e
  inv_le : (Fintype.card n * max 1 z.im)⁻¹ ≤ B * e
  le_rpow : e ≤ B * (Fintype.card n : ℝ) ^ (-δ)
  critical : ∀ x : ℂ, x.re = z.re → z.im ≤ x.im → x.im ≤ 1 → ∀ τ T : ℝ, B ≤ τ →
    τ ≤ (Fintype.card n : ℝ) ^ δ → τ * e ≤ T →
      τ * ((averageIm s x + T) / (Fintype.card n * x.im) + ((Fintype.card n * x.im) ^ 2)⁻¹) ≤
        B * (T ^ 3 + quadraticScale s x * T ^ 2 + linearScale s x * T)
  self : (averageIm s z + e) / (Fintype.card n * z.im) + ((Fintype.card n * z.im) ^ 2)⁻¹ ≤ B * e

omit [DecidableEq n] [DiscreteMeasurableSpace n] in
/-- The linear scale is at most the squared critical scale. -/
@[blueprint "lem:matrix-linear-critical"
  (title := /-- The linear scale is at most the squared critical scale -/)
  (statement := /-- For positive height and positive average imaginary part, $A\le\omega^2$ in \cref{def:matrix-linear-scale,def:matrix-critical-scale}. -/)
  (proof := /-- Apply \cref{lem:cubic-linear-size-le}. -/)
  (latexEnv := "lemma")]
private theorem linearScale_le_sq (hz : 0 < z.im) (hv : 0 < averageIm s z) :
    linearScale s z ≤ criticalScale s z ^ 2 :=
  linearSize_le_sq (div_pos hz hv).le hv.le (abs_nonneg _)

/-- Points on the segment above `z` stay in the disc. -/
@[blueprint "lem:local-segment-norm"
  (title := /-- Norm on the vertical segment -/)
  (statement := /-- Above $z$ of positive height, up to height one, the norm is at most $\lVert z\rVert+1$. -/)
  (proof := /-- Bound the norm by the sum of the absolute coordinates. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_re_eq {x : ℂ} (hz : 0 < z.im) (hre : x.re = z.re) (h : z.im ≤ x.im)
    (h1 : x.im ≤ 1) : ‖x‖ ≤ ‖z‖ + 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im x).trans
    (add_le_add (hre ▸ Complex.abs_re_le_norm z) ?_)
  rwa [abs_of_pos (hz.trans_le h)]

/-- **The scale `min {x ^ (-1 / 2), 1 / (ω x)}` is admissible**, where `x = N * Im z`, for every
stable variance matrix. -/
@[blueprint "lem:error-scale-error-size"
  (title := /-- An admissible scale at every energy -/)
  (statement := /-- Let $s$ be a real $N\times N$ matrix, $N\ge1$, that is stable above $\operatorname{Re}z$ with constants $R,r,K$, \cref{def:matrix-cubic-stable}, $K\ge1$, and let $\gamma>0$, $\operatorname{Im}z\ge N^{-1+\gamma}$ and $|z|+1\le R$. Let $x=N\operatorname{Im}z$ and let $\omega$ be the scale of \cref{def:matrix-critical-scale}. Then $\min\{x^{-1/2},\frac1{\omega x}\}$, \cref{def:cubic-error-size}, is an admissible scale at $z$ with constants $\frac\gamma2$ and $12K^2$, \cref{def:error-scale}. -/)
  (proof := /-- Use \cref{lem:matrix-scales-pos,lem:power-le-local-parameter,lem:inv-sqrt-dimension-height,lem:local-segment-norm}. The scale $\omega$ is increasing in the height up to the factor $K$. Apply \cref{lem:cubic-error-size-comparison,lem:cubic-error-dominated,lem:cubic-error-self-consistent}. -/)
  (latexEnv := "lemma")]
theorem isErrorScale_errorSize (h : IsCubicStable s {z.re} R r K w t t') (hK : 1 ≤ K)
    (hN : 0 < Fintype.card n) (hγ : 0 < γ) (hz : (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im)
    (hR : ‖z‖ + 1 ≤ R) :
    IsErrorScale s z (γ / 2) (12 * K ^ 2)
      (errorSize (Fintype.card n * z.im) (criticalScale s z)) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  obtain ⟨hz0, hz2⟩ := inv_sqrt_mul_le hN hz
  have hx1 : 1 ≤ Fintype.card n * z.im :=
    (Real.one_le_rpow hN1 hγ.le).trans (Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 hz)
  have hzR : ‖z‖ ≤ R := by linarith
  obtain ⟨-, b2, -, b4⟩ := h.bounds z rfl hz0 hzR
  have hω := (scales_pos hz0 b2).2.2
  have hK0 : 0 < K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  -- Compare both terms of the minimum with the admissible lower and upper bounds.
  have he : 0 ≤ errorSize (Fintype.card n * z.im) (criticalScale s z) := by
    unfold errorSize; positivity
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · set m := max 1 z.im
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm2 : z.im ≤ m := le_max_right _ _
    have h1 : (K * (Fintype.card n * m))⁻¹ ≤
        errorSize (Fintype.card n * z.im) (criticalScale s z) := by
      refine le_min (inv_anti₀ (by positivity) ?_) (inv_anti₀ (by positivity) (by gcongr))
      calc √(Fintype.card n * z.im) ≤ Fintype.card n * z.im := Real.sqrt_le_self_iff.mpr (.inr hx1)
        _ ≤ Fintype.card n * m := by gcongr
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
    calc (Fintype.card n * m)⁻¹ = K * (K * (Fintype.card n * m))⁻¹ := by field_simp
      _ ≤ K * errorSize (Fintype.card n * z.im) (criticalScale s z) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · refine ((min_le_left _ _).trans hz2).trans (le_mul_of_one_le_left (by positivity) ?_)
    nlinarith
  · intro x hre him hx' τ T hτ _ hT
    have hx0 : 0 < x.im := hz0.trans_le him
    have hxR : ‖x‖ ≤ R := (norm_le_of_re_eq hz0 hre him hx').trans hR
    obtain ⟨-, c2, -, c4⟩ := h.bounds x hre hx0 hxR
    -- Transport the error up the vertical segment before applying the cubic bound.
    have hs := (h.scales_le z x rfl hz0 hre.symm him hxR).2.2.1
    have hX : (Fintype.card n : ℝ) * z.im ≤ Fintype.card n * x.im := by gcongr
    have hle := errorSize_le_of_le_mul (by positivity) hX hω hK hs
    have hτ1 : 1 ≤ τ / K := by rw [le_div_iff₀ hK0]; nlinarith
    have hτT : τ / K * errorSize (Fintype.card n * x.im) (criticalScale s x) ≤ T := by
      refine le_trans ?_ hT
      calc _ ≤ τ / K * (K * errorSize (Fintype.card n * z.im) (criticalScale s z)) := by gcongr
        _ = _ := by field_simp
    have hT0 : 0 ≤ T := le_trans (mul_nonneg (by nlinarith) he) hT
    have hq := (scales_pos hx0 c2).1
    have hl := (scales_pos hx0 c2).2.1
    have hcubic := mul_error_le_sum (div_pos hx0 c2).le c2.le (abs_nonneg _)
      (by positivity) c4 (hx1.trans hX) hτ1 hτT
    calc _ = K * (τ / K * ((averageIm s x + T) / (Fintype.card n * x.im) +
          ((Fintype.card n * x.im) ^ 2)⁻¹)) := by field_simp
      _ ≤ K * ((10 + 2 * K) * (T ^ 3 + quadraticScale s x * T ^ 2 + linearScale s x * T)) :=
        mul_le_mul_of_nonneg_left hcubic hK0.le
      _ = (10 * K + 2 * K ^ 2) * (T ^ 3 + quadraticScale s x * T ^ 2 + linearScale s x * T) := by
        ring
      _ ≤ _ := by gcongr; linarith
  · refine (error_le_mul_errorSize b2.le (abs_nonneg _) (by positivity) b4 hK hx1).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) he

/-- The scale of the linear regime is at least of order `1 / N`. -/
@[blueprint "lem:linear-scale-lower"
  (title := /-- Lower bound for the linear error -/)
  (statement := /-- For $N,K\ge1$, $0<\eta\le Kv$, $0<A\le K^2$, $N^{-1}\le K^3 E$ for $E$ of \cref{def:cubic-linear-error-size} at $N\eta,v,A$. -/)
  (proof := /-- Keep $v/(N\eta A)$ in the error. -/)
  (latexEnv := "lemma")]
private theorem inv_card_le_linearErrorSize {N : ℕ} {v A η : ℝ} (hN : 0 < N) (hη : 0 < η)
    (hK : 1 ≤ K) (hv : 0 < v) (hηv : η ≤ K * v) (hA0 : 0 < A) (hA : A ≤ K ^ 2) :
    (N : ℝ)⁻¹ ≤ K ^ 3 * linearErrorSize (N * η) v A := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : 0 < K := by linarith
  have he : 0 < linearErrorSize (N * η) v A := by unfold linearErrorSize; positivity
  have h1 : (K * N)⁻¹ ≤ v / (N * η) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (N * η) ≤ N * (K * v) := by rw [one_mul]; gcongr
      _ = _ := by ring
  have h2 : (K * N)⁻¹ ≤ K ^ 2 * linearErrorSize (N * η) v A := by
    calc _ ≤ v / (N * η) + ((N * η) ^ 2)⁻¹ := h1.trans (le_add_of_nonneg_right (by positivity))
      _ = A * linearErrorSize (N * η) v A := by unfold linearErrorSize; field_simp
      _ ≤ _ := by gcongr
  calc (N : ℝ)⁻¹ = K * (K * N)⁻¹ := by field_simp
    _ ≤ K * (K ^ 2 * linearErrorSize (N * η) v A) := by gcongr
    _ = _ := by ring

/-- The scale of the linear regime decreases with the height, up to a constant. -/
@[blueprint "lem:linear-scale-transport"
  (title := /-- Transport of the linear error -/)
  (statement := /-- If $0<X\le X'$, $v\ge0$, $v'X\le vX'$, $A,A'>0$ and $A\le KA'$, the error of \cref{def:cubic-linear-error-size} at $X',v',A'$ is at most $K$ times that at $X,v,A$. -/)
  (proof := /-- Compare the two summands after clearing the denominators. -/)
  (latexEnv := "lemma")]
private theorem linearErrorSize_le_of_le {x x' v v' A A' : ℝ} (hx : 0 < x) (hxx : x ≤ x')
    (hv : 0 ≤ v) (hvx : v' * x ≤ v * x') (hA : 0 < A) (hA' : 0 < A') (hAA : A ≤ K * A') :
    linearErrorSize x' v' A' ≤ K * linearErrorSize x v A := by
  have e1 : v' / x' ≤ v / x := (div_le_div_iff₀ (hx.trans_le hxx) hx).2 hvx
  have e2 : (x' ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  have e3 : A'⁻¹ ≤ K * A⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hA' hA]
    linarith
  unfold linearErrorSize
  rw [div_eq_mul_inv, div_eq_mul_inv _ A]
  calc _ ≤ (v / x + (x ^ 2)⁻¹) * (K * A⁻¹) := by gcongr
    _ = _ := by ring

/-- The averaged errors at `z` for the scale of the linear regime. -/
@[blueprint "lem:linear-scale-self"
  (title := /-- Errors at the linear scale -/)
  (statement := /-- For $X,K\ge1$, $v>0$ and $0<A\le K^2$, the error $E$ of \cref{def:cubic-linear-error-size} satisfies $(v+E)/X+X^{-2}\le2K^3 E$. -/)
  (proof := /-- The left side is $AE+E/X$. -/)
  (latexEnv := "lemma")]
private theorem error_le_mul_linearErrorSize {x v A : ℝ} (hx : 1 ≤ x) (hv : 0 < v) (hK : 1 ≤ K)
    (hA0 : 0 < A) (hA : A ≤ K ^ 2) :
    (v + linearErrorSize x v A) / x + (x ^ 2)⁻¹ ≤ 2 * K ^ 3 * linearErrorSize x v A := by
  have hx0 : 0 < x := by linarith
  have he : 0 < linearErrorSize x v A := by unfold linearErrorSize; positivity
  have e1 : v / x + (x ^ 2)⁻¹ = A * linearErrorSize x v A := by
    unfold linearErrorSize; field_simp
  calc _ = A * linearErrorSize x v A + linearErrorSize x v A / x := by rw [← e1]; ring
    _ ≤ K ^ 2 * linearErrorSize x v A + 1 * linearErrorSize x v A := by
        gcongr
        rw [one_mul]
        exact div_le_self he.le hx
    _ = (K ^ 2 + 1) * linearErrorSize x v A := by ring
    _ ≤ _ := by gcongr; nlinarith [one_le_pow₀ hK (n := 2)]

/-- The cubic polynomial at a point `x` above `z` dominates the averaged errors, for the scale of
the linear regime. This is the condition `critical` of `IsErrorScale`. -/
@[blueprint "lem:linear-scale-critical"
  (title := /-- The linear term controls the errors above the target -/)
  (statement := /-- For $N,K\ge1$ assume \cref{def:matrix-cubic-stable} on the line through $z$. Let $x$ be above $z$, both of positive height and norm at most $R$, and write $X_w=N\operatorname{Im}w$. If $0<\tau\le N^{\gamma'}\le A_zX_z$ and $T\ge\tau E_z$ with $E_z$ from \cref{def:cubic-linear-error-size}, then $\tau((v_x+T)/X_x+X_x^{-2})\le 2KA_xT$. -/)
  (proof := /-- Apply \cref{lem:matrix-scales-pos,lem:linear-scale-transport} using the vertical comparisons, then \cref{lem:cubic-linear-error-dominated} with $\tau/K$. -/)
  (latexEnv := "lemma")]
private theorem mul_error_le_of_linearErrorSize (h : IsCubicStable s {z.re} R r K w t t')
    (hK : 1 ≤ K)
    (hN : 0 < Fintype.card n) (hz : 0 < z.im) (hR : ‖z‖ ≤ R)
    (hA : (Fintype.card n : ℝ) ^ γ' ≤ linearScale s z * (Fintype.card n * z.im)) {x : ℂ}
    (hre : x.re = z.re) (him : z.im ≤ x.im) (hxR : ‖x‖ ≤ R) {τ T : ℝ} (hτ : 0 < τ)
    (hτN : τ ≤ (Fintype.card n : ℝ) ^ γ')
    (hT : τ * linearErrorSize (Fintype.card n * z.im) (averageIm s z) (linearScale s z) ≤ T) :
    τ * ((averageIm s x + T) / (Fintype.card n * x.im) + ((Fintype.card n * x.im) ^ 2)⁻¹) ≤
      2 * K * (linearScale s x * T) := by
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast hN
  have hx0 : 0 < x.im := hz.trans_le him
  have hK0 : 0 < K := by linarith
  obtain ⟨-, b2, -, -⟩ := h.bounds z rfl hz hR
  obtain ⟨-, c2, -, -⟩ := h.bounds x hre hx0 hxR
  obtain ⟨-, hA0, -⟩ := scales_pos hz b2
  obtain ⟨-, hl, -⟩ := scales_pos hx0 c2
  obtain ⟨-, d1, -, -, d2⟩ := h.scales_le z x rfl hz hre.symm him hxR
  set v := averageIm s z
  set A := linearScale s z
  have he : 0 ≤ linearErrorSize (Fintype.card n * z.im) v A := by
    unfold linearErrorSize; positivity
  have hX : (Fintype.card n : ℝ) * z.im ≤ Fintype.card n * x.im := by gcongr
  have hle : linearErrorSize (Fintype.card n * x.im) (averageIm s x) (linearScale s x) ≤
      K * linearErrorSize (Fintype.card n * z.im) v A := by
    refine linearErrorSize_le_of_le (by positivity) hX b2.le ?_ hA0 hl d1
    calc averageIm s x * (Fintype.card n * z.im) =
        Fintype.card n * (averageIm s x * z.im) := by ring
      _ ≤ Fintype.card n * (v * x.im) := by gcongr
      _ = _ := by ring
  have hτT : τ / K * linearErrorSize (Fintype.card n * x.im) (averageIm s x) (linearScale s x) ≤
      T := by
    refine le_trans ?_ hT
    calc _ ≤ τ / K * (K * linearErrorSize (Fintype.card n * z.im) v A) := by gcongr
      _ = _ := by field_simp
  have hτA : τ / K ≤ linearScale s x * (Fintype.card n * x.im) := by
    rw [div_le_iff₀ hK0]
    calc τ ≤ A * (Fintype.card n * z.im) := hτN.trans hA
      _ ≤ (K * linearScale s x) * (Fintype.card n * x.im) := by gcongr
      _ = _ := by ring
  have key := mul_error_le_linear hl (by positivity) hτA ((mul_nonneg hτ.le he).trans hT) hτT
  calc _ = K * (τ / K * ((averageIm s x + T) / (Fintype.card n * x.im) +
        ((Fintype.card n * x.im) ^ 2)⁻¹)) := by field_simp
    _ ≤ K * (2 * (linearScale s x * T)) := mul_le_mul_of_nonneg_left key hK0.le
    _ = _ := by ring

/-- **The scale `(v / x + 1 / x ^ 2) / A` is admissible if `A x` is at least a power of `N`**, where
`x = N * Im z`, for every stable variance matrix. -/
@[blueprint "lem:error-scale-linear-error-size"
  (title := /-- An admissible scale where the linear term dominates -/)
  (statement := /-- In the situation of \cref{lem:error-scale-error-size} let $v,A$ be the scales of \cref{def:matrix-average-im,def:matrix-linear-scale}, and suppose that $Ax\ge N^{\gamma'}$. Then $\frac1A\big(\frac vx+\frac1{x^2}\big)$, \cref{def:cubic-linear-error-size}, is an admissible scale at $z$ with constants $\gamma'$ and $2K^3$. -/)
  (proof := /-- Use \cref{lem:matrix-scales-pos,lem:inv-sqrt-dimension-height,lem:power-le-local-parameter,lem:matrix-linear-critical,lem:linear-scale-lower} for the size bounds. Apply \cref{lem:local-segment-norm,lem:linear-scale-critical,lem:linear-scale-self} on the vertical segment and at its foot. -/)
  (latexEnv := "lemma")]
theorem isErrorScale_linearErrorSize (h : IsCubicStable s {z.re} R r K w t t') (hK : 1 ≤ K)
    (hN : 0 < Fintype.card n) (hγ : 0 < γ) (hz : (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im)
    (hR : ‖z‖ + 1 ≤ R)
    (hA : (Fintype.card n : ℝ) ^ γ' ≤ linearScale s z * (Fintype.card n * z.im)) :
    IsErrorScale s z γ' (2 * K ^ 3)
      (linearErrorSize (Fintype.card n * z.im) (averageIm s z) (linearScale s z)) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  obtain ⟨hz0, -⟩ := inv_sqrt_mul_le hN hz
  have hx1 : 1 ≤ Fintype.card n * z.im :=
    (Real.one_le_rpow hN1 hγ.le).trans (Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 hz)
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds z rfl hz0 (by linarith)
  obtain ⟨-, hA0, hω⟩ := scales_pos hz0 b2
  have hK0 : 0 < K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hAK : linearScale s z ≤ K ^ 2 := (linearScale_le_sq hz0 b2).trans (by gcongr)
  set v := averageIm s z
  set A := linearScale s z
  have he : 0 < linearErrorSize (Fintype.card n * z.im) v A := by
    unfold linearErrorSize; positivity
  refine ⟨he.le, ?_, ?_, ?_, ?_⟩
  · refine (inv_anti₀ hN0 (le_mul_of_one_le_right hN0.le (le_max_left _ _))).trans
      ((inv_card_le_linearErrorSize hN hz0 hK b2 b1 hA0 hAK).trans ?_)
    gcongr
    linarith [pow_pos hK0 3]
  · have h1 : (A * (Fintype.card n * z.im))⁻¹ ≤ (Fintype.card n : ℝ) ^ (-γ') := by
      rw [Real.rpow_neg hN0.le]
      exact inv_anti₀ (by positivity) hA
    have h2 : (Fintype.card n * z.im)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    calc linearErrorSize (Fintype.card n * z.im) v A =
        (v + (Fintype.card n * z.im)⁻¹) * (A * (Fintype.card n * z.im))⁻¹ := by
          unfold linearErrorSize; field_simp
      _ ≤ (K + 1) * (Fintype.card n : ℝ) ^ (-γ') := by gcongr
      _ ≤ _ := by gcongr; linarith
  · intro x hre him hx' τ T hτ hτN hT
    have hx0 : 0 < x.im := hz0.trans_le him
    have hxR : ‖x‖ ≤ R := (norm_le_of_re_eq hz0 hre him hx').trans hR
    obtain ⟨hq, hl, -⟩ := scales_pos hx0 (h.bounds x hre hx0 hxR).2.1
    have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
    have hT0 : 0 ≤ T := (mul_nonneg hτ0.le he.le).trans hT
    refine (mul_error_le_of_linearErrorSize h hK hN hz0 (by linarith) hA hre him hxR hτ0 hτN
      hT).trans ?_
    gcongr
    · exact hK2.trans hK3
    · exact le_add_of_nonneg_left (by positivity)
  · exact error_le_mul_linearErrorSize hx1 b2 hK hA0 hAK

end Scale

/-! ### Families of matrices -/

/-- The variance matrix inherits flatness and primitivity from the ensemble. -/
-- leanbrowse: supporting = translation to the matrix equation
@[blueprint "lem:primitive-wigner-variance-profile"
  (title := /-- The variance profile of a Wigner-type matrix -/)
  (statement := /-- The variance matrix of an ensemble satisfying \cref{def:primitive-wigner-type} satisfies \cref{def:variance-profile} with the same $C,p,L$. -/)
  (proof := /-- Combine \cref{lem:variance-nonneg,lem:wigner-variance-symmetric} with flatness and primitivity. -/)
  (latexEnv := "lemma")]
theorem IsPrimitiveWignerType.isVarianceProfile {n : Type u} {Ω : Type v}
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Matrix n n ℂ} {C p : ℝ} {L : ℕ} {μ : ℕ → ℝ}
    (hH : IsPrimitiveWignerType H P C p L μ) :
    IsVarianceProfile (varianceMatrix H P) C p L :=
  ⟨varianceMatrix_nonneg _ _, hH.isFlat, hH.isUniformlyPrimitive,
    hH.isWignerType.varianceMatrix_comm⟩

/-- The variance matrix of a Wigner-type matrix with bounded solution satisfies the assumptions on
the quadratic vector equation. -/
@[blueprint "lem:primitive-wigner-bounded-solution"
  (title := /-- The equation for a Wigner-type matrix -/)
  (statement := /-- Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, and let the solution for the variance matrix be bounded by $\Phi$ on the upper half-plane, \cref{def:matrix-solution-bounded}. Then the variance matrix satisfies \cref{def:matrix-bounded-solution} with constants $C,p,L,\Phi$. -/)
  (proof := /-- Combine \cref{lem:primitive-wigner-variance-profile} with the solution bound. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = collects the assumptions
theorem IsPrimitiveWignerType.isVarianceProfileWithBoundedSolution {n : Type u}
    {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
    [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ} {C p Φ : ℝ} {L : ℕ} {μ : ℕ → ℝ}
    (hH : IsPrimitiveWignerType H P C p L μ)
    (hb : SolutionBoundedBy (varianceMatrix H P) Φ) :
    IsVarianceProfileWithBoundedSolution (varianceMatrix H P) C p L Φ :=
  ⟨hH.isVarianceProfile, hb⟩

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C Φ R p γ γ' : ℝ} {L : ℕ} {μ : ℕ → ℝ} {y : ∀ i, n i → ℂ} {ε : ℝ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ)
  (hb : ∀ i, SolutionBoundedOn (varianceMatrix (H i) (P i)) {(z i).re} Φ)
  (hγ : 0 < γ) (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hR : ∀ i, ‖z i‖ ≤ R)
  (hy : ∀ i k, ‖y i k‖ ≤ 1) (hε : 0 < ε)

include hW hC hμ hR hy hε in
/-- The law for heights at least `1`. -/
@[blueprint "lem:local-law-above-one"
  (title := /-- The local law at large heights -/)
  (statement := /-- For flat Wigner-type families of positive dimension with uniform relative moment bounds, $\lVert z\rVert\le R$, $1\le\operatorname{Im}z\le Kv$, $K\ge1$, weights bounded by one and an admissible $e$ from \cref{def:error-scale} with $B\ge0$, the entry and weighted average errors are at most $N^\varepsilon(\sqrt{v/X}+X^{-1}+e)$ and $N^\varepsilon e$ with overwhelming probability for each $\varepsilon>0$, $X=N\operatorname{Im}z$. -/)
  (proof := /-- Use \cref{lem:sub-diagonal-zero,thm:local-law-large-height,thm:averaged-local-law-large-height}. Compare the bounds by \cref{lem:stoch-dominated-mono-const} and take all entries by \cref{lem:stoch-dominated-forall-pairs}. -/)
  (latexEnv := "lemma")]
private theorem localLaw_of_one_le_im {K B δ : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) {e : ι → ℝ}
    (hne : ∀ i, Nonempty (n i)) (hz1 : ∀ i, 1 ≤ (z i).im)
    (hv : ∀ i, (z i).im ≤ K * averageIm (varianceMatrix (H i) (P i)) (z i))
    (he : ∀ i, IsErrorScale (varianceMatrix (H i) (P i)) (z i) δ B (e i)) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + e i)) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * e i} := by
  have hR' (i : ι) : |(z i).re| ≤ R * (z i).im := by
    have h0 : 0 ≤ R := (norm_nonneg _).trans (hR i)
    exact ((Complex.abs_re_le_norm _).trans (hR i)).trans (le_mul_of_one_le_right h0 (hz1 i))
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by
    exact_mod_cast Fintype.card_pos_iff.2 (hne i)
  have h1 := stochDominated_norm_greenFunction_sub_solution_of_le_im (ι := Σ i, n i × n i)
    (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (z := fun q ↦ z q.1)
    (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
    (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) (a₀ := 0) (by simp) one_pos
    (fun q ↦ hz1 q.1) (fun q ↦ hR' q.1) (fun q ↦ q.2.1) fun q ↦ q.2.2
  have h2 := stochDominated_norm_average_sub_solution_of_le_im hW hC hμ
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) one_pos hz1 hR' hy
  have h1' := h1.mono_const (c := K)
    (Y' := fun q _ ↦ √(averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) /
      (Fintype.card (n q.1) * (z q.1).im))) (by linarith) (fun q ω ↦ Real.sqrt_nonneg _)
    fun q ω ↦ by
      have a1 := hN q.1
      have a2 := hz1 q.1
      have a3 := hv q.1
      have hzp : 0 < (z q.1).im := by linarith
      have hNp : (0 : ℝ) < Fintype.card (n q.1) := by linarith
      have hvp : 0 < averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) :=
        pos_of_mul_pos_right (hzp.trans_le a3) (by linarith)
      have b1 : (√(Fintype.card (n q.1)) * (z q.1).im)⁻¹ ≤ (√(Fintype.card (n q.1)))⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) a2)
      refine b1.trans ?_
      rw [← Real.sqrt_inv]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', inv_eq_one_div,
        div_le_div_iff₀ hNp (by positivity)]
      have : K * averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) ≤
          K ^ 2 * averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) := by gcongr; nlinarith
      nlinarith
  have h2' := h2.mono_const (Y' := fun i _ ↦ e i) hB (fun i ω ↦ (he i).nonneg) fun i ω ↦ by
    simpa only [max_eq_right (hz1 i)] using (he i).inv_le
  have h3 := StochDominated.forall_le_pairs
    (U := fun i k l ω ↦ ‖(greenFunction (H i ω) (z i) -
      diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) k l‖)
    (V := fun i _ ↦ √(averageIm (varianceMatrix (H i) (P i)) (z i) /
      (Fintype.card (n i) * (z i).im))) h1' hε
  refine (h3.inter (h2' ε hε)).mono fun i ω hω ↦ ⟨fun a b ↦ (hω.1 a b).trans ?_, hω.2⟩
  have a1 := (he i).nonneg
  have a2 : 0 ≤ (Fintype.card (n i) * (z i).im)⁻¹ := by
    have := hz1 i
    positivity
  gcongr
  linarith

/-- A smaller exponent `γ` is allowed. -/
@[blueprint "lem:local-height-exponent"
  (title := /-- Reducing the height exponent -/)
  (statement := /-- For $N\ge1$, $\eta\ge N^{-1+\gamma}$ implies $\eta\ge N^{-1+\min(\gamma,1)}$. -/)
  (proof := /-- Use monotonicity in the exponent. -/)
  (latexEnv := "lemma")]
private theorem rpow_min_le {N : ℕ} {η : ℝ} (hN : 0 < N) (h : (N : ℝ) ^ (-1 + γ) ≤ η) :
    (N : ℝ) ^ (-1 + min γ 1) ≤ η :=
  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by linarith [min_le_left γ 1])).trans h

include hW hC hμ hb hγ hz hR hy hε in
/-- **The local law with stability as a hypothesis.** Consider Wigner-type matrices of dimension `N`
with flat variance matrices, uniform relative moment bounds, and solutions `m` bounded by `Φ` above
`Re z`, and spectral parameters with `N ^ (-1 + γ) ≤ Im z` and `‖z‖ ≤ R`. Suppose that the variance
matrices are stable on that line in the sense of `IsCubicStable`, with constants that are uniform
over the family, and let `e` be admissible scales. Then, with overwhelming probability, the entries
of `G - diag m` are at most `N ^ ε * (√(v / (N Im z)) + (N Im z)⁻¹ + e)` and averages of `G - m` are
at most `N ^ ε * e`.

To apply this to another model one has to supply `hb`, `hst` and `he`. For uniformly primitive
variance matrices use `exists_forall_isCubicStable_of_solutionBoundedOn` for `hst`, then
`isErrorScale_errorSize` or `isErrorScale_linearErrorSize` for `he`. -/
@[blueprint "thm:local-law-of-cubic-stable"
  (title := /-- The local law for stable variance matrices -/)
  (statement := /-- Let $\gamma,\delta,\varepsilon,r>0$ and $B,K\ge1$. Consider a family of random matrices $H$ of dimension $N\ge1$ of Wigner type, \cref{def:wigner-type}, with flat variance matrices, \cref{def:flat}, and relative moment bounds, \cref{def:relative-moment-bounds}, with the same constants $C,\mu$. Suppose that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$ above $\operatorname{Re}z$, \cref{def:matrix-solution-bounded-on}, and that the variance matrices are stable there with constants $R+1,r,K$, \cref{def:matrix-cubic-stable}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$, $|z|\le R$ and $|y_k|\le1$, let $e$ be an admissible scale at $z$ with constants $\delta,B$, \cref{def:error-scale}, and let $v$ be the scale of \cref{def:matrix-average-im}. Then, with overwhelming probability, \cref{def:overwhelming}, $|G_{ab}(z)-m_a(z)\delta_{ab}|\le N^\varepsilon\big(\sqrt{\frac v{N\operatorname{Im}z}}+\frac1{N\operatorname{Im}z}+e\big)$ for all $a,b$, and $|\frac1N\sum_ky_k(G_{kk}(z)-m_k(z))|\le N^\varepsilon e$. -/)
  (proof := /-- Use \cref{lem:inv-sqrt-dimension-height}. Below height one apply \cref{lem:local-height-exponent,thm:local-law-abstract-scale}. Otherwise apply \cref{lem:local-law-above-one} with the height bound of \cref{def:matrix-cubic-stable}. Take the larger threshold. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_localLaw_of_isErrorScale [∀ i, Nonempty (n i)] {K B r δ : ℝ}
    {w t t' : ∀ i, ℂ → n i → ℂ} (hr : 0 < r) (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) {e : ι → ℝ}
    (hst : ∀ i, IsCubicStable (varianceMatrix (H i) (P i)) {(z i).re} (R + 1) r K
      (w i) (t i) (t' i))
    (he : ∀ i, IsErrorScale (varianceMatrix (H i) (P i)) (z i) δ B (e i)) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + e i)) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * e i} := by
  have hz0 (i : ι) : 0 < (z i).im :=
    (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have h1 := overwhelminglyLikely_localLaw_of_scale (ι := {i // (z i).im ≤ 1})
    (z := fun i ↦ z i) (fun i ↦ hW i)
    (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hb i) (fun i ↦ hst i) hK hr (fun i ↦ inferInstance)
    (lt_min hγ one_pos) (min_le_right _ _) (fun i ↦ rpow_min_le Fintype.card_pos (hz i))
    (fun i ↦ i.property) (fun i ↦ by linarith [hR i]) hδ hB (e := fun i ↦ e i)
    (fun i ↦ (he i).nonneg)
    (.of_forall fun i ↦ by simpa only [max_eq_left i.property, mul_one] using (he i).inv_le)
    (.of_forall fun i ↦ (he i).le_rpow) (.of_forall fun i ↦ (he i).critical)
    (.of_forall fun i ↦ (he i).self) (y := fun i ↦ y i) (fun i ↦ hy i) hε
  have h2 := localLaw_of_one_le_im (ι := {i // ¬(z i).im ≤ 1}) (P := fun i ↦ P i) (n := fun i ↦ n i)
    (H := fun i ↦ H i) (z := fun i ↦ z i) (fun i ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i)
    (fun i ↦ hR i) (y := fun i ↦ y i) (fun i ↦ hy i) hε hK (by linarith) (e := fun i ↦ e i)
    (fun i ↦ inferInstance)
    (fun i ↦ (not_le.1 i.property).le)
    (fun i ↦ ((hst i).bounds _ rfl (hz0 i) (by linarith [hR i])).1) (fun i ↦ he i)
  intro D hD
  obtain ⟨N₁, h1⟩ := h1 D hD
  obtain ⟨N₂, h2⟩ := h2 D hD
  refine ⟨N₁ ⊔ N₂, fun i hi ↦ ?_⟩
  by_cases hp : (z i).im ≤ 1
  · exact h1 ⟨i, hp⟩ (le_sup_left.trans hi)
  · exact h2 ⟨i, hp⟩ (le_sup_right.trans hi)

include hH hb hγ hz hR hy hε in
/-- **Local law on the whole spectrum, for families.** Consider Wigner-type matrices of dimension
`N` with flat and uniformly primitive variance matrices, uniform relative moment bounds, and
solutions `m` bounded by `Φ` above `Re z`, and spectral parameters with `N ^ (-1 + γ) ≤ Im z` and
`‖z‖ ≤ R`. Let `x = N * Im z` and `e = min {x ^ (-1 / 2), 1 / (ω x)}`. Then, with overwhelming
probability, the entries of `G - diag m` are at most `N ^ ε * (√(v / x) + 1 / x + e)` and averages
of `G - m` are at most `N ^ ε * e`. -/
@[blueprint "thm:local-law-whole-spectrum-family"
  (title := /-- Local law on the whole spectrum, families -/)
  (statement := /-- Let $\gamma,\varepsilon>0$. Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$ above $\operatorname{Re}z$, \cref{def:matrix-solution-bounded-on}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$, $|z|\le R$ and $|y_k|\le1$. Let $x=N\operatorname{Im}z$, let $v,\omega$ be the scales of \cref{def:matrix-average-im,def:matrix-critical-scale}, and let $e=\min\{x^{-1/2},\frac1{\omega x}\}$, \cref{def:cubic-error-size}. Then, with overwhelming probability, \cref{def:overwhelming}, $|G_{ab}(z)-m_a(z)\delta_{ab}|\le N^\varepsilon\big(\sqrt{\frac vx}+\frac1x+e\big)$ for all $a,b$, and $|\frac1N\sum_ky_k(G_{kk}(z)-m_k(z))|\le N^\varepsilon e$. -/)
  (proof := /-- The variance matrices are stable with uniform constants, \cref{thm:matrix-cubic-stable,lem:primitive-wigner-variance-profile}. The scale $e$ is admissible, \cref{lem:error-scale-error-size}. Apply \cref{thm:local-law-of-cubic-stable}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_localLaw [∀ i, Nonempty (n i)] :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ +
            errorSize (Fintype.card (n i) * (z i).im)
            (criticalScale (varianceMatrix (H i) (P i)) (z i)))) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * errorSize (Fintype.card (n i) * (z i).im)
            (criticalScale (varianceMatrix (H i) (P i)) (z i))} := by
  obtain ⟨r, K, hr, hK, h⟩ :=
    exists_forall_isCubicStable_of_solutionBoundedOn.{u} C p L Φ (R + 1)
  choose w t t' hst using fun i ↦ h (hH i).isVarianceProfile (hb i)
  exact overwhelminglyLikely_localLaw_of_isErrorScale (z := z) (fun i ↦ (hH i).isWignerType)
    (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments) hb hγ hz hR hy hε hr hK (by nlinarith)
    (half_pos hγ) hst fun i ↦
      isErrorScale_errorSize (hst i) hK Fintype.card_pos hγ (hz i) (by linarith [hR i])

include hH hb hγ hz hR hy hε in
/-- **Local law where the linear term dominates, for families.** In the situation of
`overwhelminglyLikely_localLaw` suppose also that `N ^ γ' ≤ A x`, where
`A = Im z / v + v (v + |σ|)`. Then the law holds with `e = (v / x + 1 / x ^ 2) / A`. -/
@[blueprint "thm:local-law-linear-family"
  (title := /-- Local law where the linear term dominates, families -/)
  (statement := /-- In the situation of \cref{thm:local-law-whole-spectrum-family} let $\gamma'>0$, let $A$ be the scale of \cref{def:matrix-linear-scale}, and suppose that $Ax\ge N^{\gamma'}$. Then the conclusion holds with $e=\frac1A\big(\frac vx+\frac1{x^2}\big)$, \cref{def:cubic-linear-error-size}. -/)
  (proof := /-- The variance matrices are stable with uniform constants, \cref{thm:matrix-cubic-stable,lem:primitive-wigner-variance-profile}. The scale $e$ is admissible, \cref{lem:error-scale-linear-error-size}. Apply \cref{thm:local-law-of-cubic-stable}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_localLaw_linear [∀ i, Nonempty (n i)] (hγ' : 0 < γ')
    (hA : ∀ i, (Fintype.card (n i) : ℝ) ^ γ' ≤ linearScale (varianceMatrix (H i) (P i)) (z i) *
      (Fintype.card (n i) * (z i).im)) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ +
            linearErrorSize (Fintype.card (n i) * (z i).im)
            (averageIm (varianceMatrix (H i) (P i)) (z i))
            (linearScale (varianceMatrix (H i) (P i)) (z i)))) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * linearErrorSize (Fintype.card (n i) * (z i).im)
            (averageIm (varianceMatrix (H i) (P i)) (z i))
            (linearScale (varianceMatrix (H i) (P i)) (z i))} := by
  obtain ⟨r, K, hr, hK, h⟩ :=
    exists_forall_isCubicStable_of_solutionBoundedOn.{u} C p L Φ (R + 1)
  choose w t t' hst using fun i ↦ h (hH i).isVarianceProfile (hb i)
  exact overwhelminglyLikely_localLaw_of_isErrorScale (z := z) (fun i ↦ (hH i).isWignerType)
    (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments) hb hγ hz hR hy hε hr hK
    (by nlinarith [one_le_pow₀ (n := 3) hK]) hγ' hst fun i ↦
      isErrorScale_linearErrorSize (hst i) hK Fintype.card_pos hγ (hz i) (by linarith [hR i])
        (hA i)

end Family

/-! ### One matrix -/

/-- **Local law on the whole spectrum for one matrix.** Let `H` be a Wigner-type matrix of dimension
`N` with a flat and uniformly primitive variance matrix and relative moment bounds, such that the
solution `m` is bounded by `Φ` above `Re z`. Let `N ^ (-1 + γ) ≤ Im z` and `‖z‖ ≤ R`, `x = N * Im z`
and `e = min {x ^ (-1 / 2), 1 / (ω x)}`. Then with probability at least `1 - N ^ (-D)` all entries
of `G - diag m` are at most `N ^ ε * (√(v / x) + 1 / x + e)`, and the average of `G - m` with
weights `y`, `|y k| ≤ 1`, is at most `N ^ ε * e`. The threshold `N₀` depends only on the
constants. -/
@[blueprint "thm:local-law-whole-spectrum"
  (title := /-- Local law on the whole spectrum -/)
  (statement := /-- For all $C,p,\Phi,R\in\mathbb R$, $L\in\mathbb N$, $\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution $m$ of \cref{def:qve-the-solution} for the variance matrix is bounded by $\Phi$ above $\operatorname{Re}z$, \cref{def:matrix-solution-bounded-on}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$, $|z|\le R$ and $|y_k|\le1$. Let $x=N\operatorname{Im}z$ and $e=\min\{x^{-1/2},\frac1{\omega x}\}$, \cref{def:cubic-error-size}, with the scales $v,\omega$ of \cref{def:matrix-average-im,def:matrix-critical-scale}. Then, with probability at least $1-N^{-D}$, $|G_{ab}(z)-m_a(z)\delta_{ab}|\le N^\varepsilon\big(\sqrt{\frac vx}+\frac1x+e\big)$ for all $a,b$, and $|\frac1N\sum_ky_k(G_{kk}(z)-m_k(z))|\le N^\varepsilon e$. -/)
  (proof := /-- Apply \cref{thm:local-law-whole-spectrum-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw (C p Φ R : ℝ) (L : ℕ) {γ ε D : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, SolutionBoundedOn (varianceMatrix H P) {z.re} Φ →
      (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im → ‖z‖ ≤ R →
      ∀ {y : n → ℂ}, (∀ k, ‖y k‖ ≤ 1) →
      P {ω | (∀ a b, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) a b‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              errorSize (Fintype.card n * z.im) (criticalScale (varianceMatrix H P) z))) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, y k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε *
            errorSize (Fintype.card n * z.im) (criticalScale (varianceMatrix H P) z)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : ℂ × (d.n → ℂ) // Nonempty d.n ∧
      SolutionBoundedOn (varianceMatrix d.H d.P) {x.1.re} Φ ∧
      (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ x.1.im ∧ ‖x.1‖ ≤ R ∧ ∀ k, ‖x.2 k‖ ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hne, hbound, hheight, hradius, hweight⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_localLaw (ι := I) (Ω := fun i ↦ i.1.Ω) (P := fun i ↦ i.1.P)
    (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H) (z := fun i ↦ i.2.val.1)
    (y := fun i ↦ i.2.val.2) (fun i ↦ i.1.prop) hbound hγ hheight hradius hweight hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hN {z} hb hz hR {y} hy ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (z, y), Fintype.card_pos_iff.1 (le_sup_right.trans hN), hb, hz, hR, hy⟩
      (le_sup_left.trans hN)⟩

/-- **Local law for one matrix where the linear term dominates.** In the situation of
`exists_forall_localLaw` suppose also that `N ^ γ' ≤ A x`, where `A = Im z / v + v (v + |σ|)`. Then
the law holds with `e = (v / x + 1 / x ^ 2) / A`. -/
@[blueprint "thm:local-law-linear"
  (title := /-- Local law where the linear term dominates -/)
  (statement := /-- For all $C,p,\Phi,R\in\mathbb R$, $L\in\mathbb N$, $\gamma,\gamma',\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$ and let $H,z,y$ be as in \cref{thm:local-law-whole-spectrum}. Let $A$ be the scale of \cref{def:matrix-linear-scale}, and suppose that $Ax\ge N^{\gamma'}$. Then the conclusion of \cref{thm:local-law-whole-spectrum} holds with $e=\frac1A\big(\frac vx+\frac1{x^2}\big)$, \cref{def:cubic-linear-error-size}. -/)
  (proof := /-- Apply \cref{thm:local-law-linear-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_linear (C p Φ R : ℝ) (L : ℕ) {γ γ' ε D : ℝ} (hγ : 0 < γ)
    (hγ' : 0 < γ') (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, SolutionBoundedOn (varianceMatrix H P) {z.re} Φ →
      (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im → ‖z‖ ≤ R →
      (Fintype.card n : ℝ) ^ γ' ≤ linearScale (varianceMatrix H P) z * (Fintype.card n * z.im) →
      ∀ {y : n → ℂ}, (∀ k, ‖y k‖ ≤ 1) →
      P {ω | (∀ a b, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) a b‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              linearErrorSize (Fintype.card n * z.im)
            (averageIm (varianceMatrix H P) z) (linearScale (varianceMatrix H P) z))) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, y k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * linearErrorSize (Fintype.card n * z.im)
            (averageIm (varianceMatrix H P) z) (linearScale (varianceMatrix H P) z)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : ℂ × (d.n → ℂ) // Nonempty d.n ∧
      SolutionBoundedOn (varianceMatrix d.H d.P) {x.1.re} Φ ∧
      (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ x.1.im ∧ ‖x.1‖ ≤ R ∧ (∀ k, ‖x.2 k‖ ≤ 1) ∧
      (Fintype.card d.n : ℝ) ^ γ' ≤
        linearScale (varianceMatrix d.H d.P) x.1 * (Fintype.card d.n * x.1.im)}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hne, hbound, hheight, hradius, hweight, hlinear⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_localLaw_linear (ι := I) (Ω := fun i ↦ i.1.Ω)
    (P := fun i ↦ i.1.P) (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H) (z := fun i ↦ i.2.val.1)
    (y := fun i ↦ i.2.val.2) (fun i ↦ i.1.prop) hbound hγ hheight hradius hweight
    hε hγ' hlinear D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hN {z} hb hz hR hA {y} hy ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (z, y), Fintype.card_pos_iff.1 (le_sup_right.trans hN), hb, hz, hR, hy, hA⟩
      (le_sup_left.trans hN)⟩

end RandomMatrix

end
