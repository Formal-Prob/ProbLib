/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Universality.ResolventPair

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Universality.DeformedLaw
import ProbLib.RandomMatrix.Universality.DeformedMoment

/-!
# Bounds for products of two resolvents of a deformed Gaussian matrix

Let `G` be the Green function of `H = diagonal V + X` at `z`, with a Gaussian Hermitian matrix `X`, and
let `F` be `G` or its adjoint. We bound the terms in the expansion of `𝔼 ⟨G α F α⟩`. In the products
of two averages one factor is replaced by its expectation. The error is a covariance, and the Poincaré
inequality bounds the fluctuations of the other factor by the expected energy. The averaged law for `H`
and the bounds for expectations enter as hypotheses, which are proved in
`ProbLib.RandomMatrix.Universality.WeakQUE`.

## Main statements

* `RandomMatrix.norm_integral_pair_self_le`: the bound for `𝔼 ⟨G α F α⟩`, up to one product.
* `RandomMatrix.norm_integral_prod_le`, `RandomMatrix.norm_integral_prod_conj_le`: the product, for
  `F = G` and for `F = Gᴴ`.

## Tags

random matrix, Green function, multi-resolvent, Poincaré inequality
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ComplexStarModule

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {z w m m' : ℂ} {α β : n → ℂ}
  {V : n → ℝ} {t κ c : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
/-- The deterministic approximation at the conjugate parameters. -/
@[blueprint "lem:deformed-diagonal-conj"
  (title := /-- Conjugate parameters -/)
  (statement := /-- $M_a(\bar m)$ at $\bar z$ is the conjugate of $M_a(m)$ at $z$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- Conjugate the fraction. -/)
  (latexEnv := "lemma")]
private theorem deformedDiag_conj (a : n) :
    deformedDiag V t (conj z) (conj m) a = conj (deformedDiag V t z m a) := by
  simp [deformedDiag, map_inv₀]

/-- The averaged law, for `G` and its adjoint, and for weights of any size. -/
@[blueprint "lem:deformed-law-pair"
  (title := /-- The averaged law for the adjoint and for general weights -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $M$ be from \cref{def:deformed-diagonal} and suppose $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. If $|\beta_a|\le\delta$, then $\mathbb E|\frac1N\sum_a\beta_a(M^\prime_a-F_{aa})|^2\le(\delta\kappa Q)^2$ for $(M^\prime,F)=(M,G)$ and for $(M^\prime,F)=(\bar M,G^*)$. -/)
  (proof := /-- Scale the weights and take conjugates, with \cref{lem:deformed-diagonal-conj,lem:green-adjoint}. -/)
  (latexEnv := "lemma")]
private theorem integral_sq_average_sub_le
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ)
    (hlaw : ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
      ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
          (κ * (Fintype.card n * z.im)⁻¹) ^ 2)
    (hw : w = z ∧ m' = m ∨ w = conj z ∧ m' = conj m) {δ : ℝ} (hδ : 0 < δ) (hβ : ∀ a, ‖β a‖ ≤ δ) :
    ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a)‖ ^ 2 ∂P ≤
        (δ * (κ * (Fintype.card n * z.im)⁻¹)) ^ 2 := by
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have key {β : n → ℂ} (hβ : ∀ a, ‖β a‖ ≤ δ) :
      ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
          (δ * (κ * (Fintype.card n * z.im)⁻¹)) ^ 2 := by
    have e (ω : Ω) : (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a) =
        δ * ((Fintype.card n : ℂ)⁻¹ * ∑ a, ((δ : ℂ)⁻¹ * β a) * (deformedDiag V t z m a -
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      field_simp
    simp only [e, norm_mul (δ : ℂ), mul_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((hlaw _ fun a ↦ ?_).trans_eq (mul_pow _ _ _)) (sq_nonneg _)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ,
      mul_one]
    exact hβ a
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key hβ
  · refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
      (key (β := fun a ↦ conj (β a)) fun a ↦ (RCLike.norm_conj _).trans_le (hβ a))
    have hH : (diagonal (fun a ↦ (V a : ℂ)) + X ω).IsHermitian :=
      (isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)
    beta_reduce
    rw [← RCLike.norm_conj, ← hH.conjTranspose_greenFunction]
    simp [deformedDiag_conj]

/-- The averages of the last lemma are square integrable. -/
@[blueprint "lem:deformed-average-memlp"
  (title := /-- Square integrability of the averages -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $F$ be the Green function at $w$, $\operatorname{Im}w\ne0$. For fixed $f,\beta\in\mathbb C^N$ the average $\frac1N\sum_a\beta_a(f_a-F_{aa})$ is square integrable. -/)
  (proof := /-- \cref{lem:bounded-deriv-memlp,lem:deformed-average-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
private theorem memLp_average_sub (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ)
    (hw : w.im ≠ 0) (f β : n → ℂ) :
    MemLp (fun ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (f a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a)) 2 P :=
  hX.memLp_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_average_sub V hw f β) 2

/-- For real weights orthogonal to `|M|²`, the average of `G α Gᴴ` is an error term. -/
@[blueprint "lem:orthogonal-weight-trace"
  (title := /-- Weights orthogonal to the second moment -/)
  (statement := /-- Let $H$ be Hermitian, $\eta=\operatorname{Im}z>0$, let $\alpha$ be real with $\sum_a|M_a(m)|^2\alpha_a=0$, $M$ from \cref{def:deformed-diagonal}. Then $|\frac1N\operatorname{tr}(G\alpha G^*)|\le\frac1\eta|\frac1N\sum_a\alpha_a(M_a-G_{aa})|$. -/)
  (proof := /-- By \cref{lem:ward-column}, $\operatorname{tr}(G\alpha G^*)=\frac1\eta\sum_a\alpha_a\operatorname{Im}G_{aa}$, and $\sum_a\alpha_a\operatorname{Im}M_a=0$ by \cref{lem:deformed-diagonal-im}. -/)
  (latexEnv := "lemma")]
private theorem norm_average_trace_conj_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (hz : 0 < z.im)
    (hα' : ∀ a, conj (α a) = α a)
    (hα0 : ∑ a, ((‖deformedDiag V t z m a‖ ^ 2 : ℝ) : ℂ) * α a = 0) :
    ‖(Fintype.card n : ℂ)⁻¹ * trace (greenFunction H z * diagonal α * greenFunction H (conj z))‖ ≤
      ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, α a * (deformedDiag V t z m a - greenFunction H z a a)‖ /
        z.im := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : n → ℝ, α = fun a ↦ (ρ a : ℂ) :=
    ⟨fun a ↦ (α a).re, funext fun a ↦ (Complex.conj_eq_iff_re.1 (hα' a)).symm⟩
  beta_reduce at hα0
  have h₀ : ∑ a, ρ a * (deformedDiag V t z m a).im = 0 := by
    have : ∑ a, ‖deformedDiag V t z m a‖ ^ 2 * ρ a = 0 := by exact_mod_cast hα0
    simp only [im_deformedDiag]
    calc _ = (z.im + t * m.im) * ∑ a, ‖deformedDiag V t z m a‖ ^ 2 * ρ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have h₁ : trace (greenFunction H z * diagonal (fun a ↦ (ρ a : ℂ)) * greenFunction H (conj z)) =
      ((∑ a, ρ a * ((greenFunction H z a a).im / z.im) : ℝ) : ℂ) := by
    rw [← hH.conjTranspose_greenFunction]
    simp only [trace, diag_apply, Matrix.mul_apply (M := greenFunction H z * diagonal _),
      mul_diagonal, conjTranspose_apply]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hH.sum_norm_sq_greenFunction_col hz.ne', Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RCLike.star_def, mul_right_comm, Complex.mul_conj', mul_comm]
    push_cast; rfl
  have h₂ : ((Fintype.card n : ℂ)⁻¹ * ∑ a, (ρ a : ℂ) *
      (deformedDiag V t z m a - greenFunction H z a a)).im =
      -((Fintype.card n : ℝ)⁻¹ * ∑ a, ρ a * (greenFunction H z a a).im) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [Complex.im_ofReal_mul, Complex.sub_im, mul_sub, Finset.sum_sub_distrib, h₀]
    ring
  rw [h₁, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, le_div_iff₀ hz, ← abs_of_pos hz, ← abs_mul]
  refine le_of_eq_of_le ?_ (Complex.abs_im_le_norm _)
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, h₂, abs_neg, abs_of_pos hz, mul_assoc,
    Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun a _ ↦ by field_simp

/-- The transposed term of the expansion, at a point. Only the size of the parameters `τ` is used. -/
@[blueprint "lem:weak-que-transposed"
  (title := /-- The transposed term -/)
  (statement := /-- Let $H$ be Hermitian with Green function $G$, $\eta=\operatorname{Im}z>0$, $c,t>0$, $|\tau_{ab}|\le t/N$, $|\beta_a|\le\frac1{ct}$, and let $F$ be the Green function at $w\in\{z,\bar z\}$. Then $|\frac1N\sum_{ab}\beta_a\tau_{ab}(G\alpha F)_{ba}(F_{ba}+G_{ba})|\le\frac{\mathcal E}4+\frac4{c^2N^2\eta^3}\operatorname{Im}g$, with $\mathcal E$ from \cref{def:resolvent-energy} and $g$ from \cref{def:green-trace}. -/)
  (proof := /-- \cref{lem:hs-cauchy-schwarz,lem:resolvent-pair-hs,lem:ward-sum}, and $2xy\le x^2+y^2$. -/)
  (latexEnv := "lemma")]
private theorem norm_transposed_term_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ht : 0 < t) (hz : 0 < z.im) (hc : 0 < c) (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n)
    (hw : w = z ∨ w = conj z) (hβ : ∀ a, ‖β a‖ ≤ 1 / (c * t)) :
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, β a * τ a b *
      ((greenFunction H z * diagonal α * greenFunction H w) b a *
        (greenFunction H w b a + greenFunction H z b a))‖ ≤
      resolventEnergy α z H / 4 +
        4 / (c ^ 2 * (Fintype.card n ^ 2 * z.im ^ 3)) * (greenTrace H z).im := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set K := greenFunction H z * diagonal α * greenFunction H w with hK
  have hS : ∑ a, ∑ b, ‖K a b‖ ^ 2 = Fintype.card n * resolventEnergy α z H / z.im ^ 2 :=
    sum_norm_sq_resolventPair hH hz hw α
  have hG := hH.sum_sum_norm_sq_greenFunction hz.ne'
  rw [im_trace_greenFunction] at hG
  have hF : ∑ a, ∑ b, ‖greenFunction H w a b‖ ^ 2 =
      Fintype.card n * (greenTrace H z).im / z.im := by
    rcases hw with rfl | rfl
    · exact hG
    · rw [← hG, Finset.sum_comm, ← hH.conjTranspose_greenFunction]
      simp only [conjTranspose_apply, norm_star]
  set u := √(∑ a, ∑ b, ‖K a b‖ ^ 2) with hu
  set v := √(Fintype.card n * (greenTrace H z).im / z.im) with hv
  have h₁ : ∑ a, ∑ b, ‖K b a‖ * ‖greenFunction H w b a‖ ≤ u * v := by
    rw [Finset.sum_comm, hv, ← hF]; exact sum_sum_norm_mul_norm_le _ _
  have h₂ : ∑ a, ∑ b, ‖K b a‖ * ‖greenFunction H z b a‖ ≤ u * v := by
    rw [Finset.sum_comm, hv, ← hG]; exact sum_sum_norm_mul_norm_le _ _
  have hu2 : u ^ 2 = Fintype.card n * resolventEnergy α z H / z.im ^ 2 := by
    rw [hu, Real.sq_sqrt (by positivity), hS]
  have hv2 : v ^ 2 = Fintype.card n * (greenTrace H z).im / z.im :=
    Real.sq_sqrt (hG ▸ by positivity)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ a, ∑ b, 1 / (c * t) * (t / Fintype.card n) *
        (‖K b a‖ * ‖greenFunction H w b a‖ + ‖K b a‖ * ‖greenFunction H z b a‖) := by
        gcongr
        refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, ← mul_add]
        gcongr
        exacts [hβ a, hτ a b, norm_add_le _ _]
    _ ≤ (Fintype.card n : ℝ)⁻¹ * (1 / (c * t) * (t / Fintype.card n) * (u * v + u * v)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        gcongr
    _ = (Fintype.card n : ℝ)⁻¹ * (2 * (z.im * u / 2) * (2 * v / (c * Fintype.card n * z.im))) := by
        field_simp; ring
    _ ≤ (Fintype.card n : ℝ)⁻¹ *
          ((z.im * u / 2) ^ 2 + (2 * v / (c * Fintype.card n * z.im)) ^ 2) := by
        gcongr; exact two_mul_le_add_sq _ _
    _ = _ := by
        rw [div_pow, mul_pow, div_pow, mul_pow, hu2, hv2]
        field_simp
        ring

section Pair

variable [Nonempty n] (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ)
  (ht : 0 < t) (hz : 0 < z.im) (hc : 0 < c) (hκ : 0 ≤ κ) (hmc : c ≤ m.im)
  (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
  (hlaw : ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
    ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
        (κ * (Fintype.card n * z.im)⁻¹) ^ 2)
  (hw : w = z ∧ m' = m ∨ w = conj z ∧ m' = conj m)
  (hα : ∀ a, ‖α a‖ ≤ 1)

omit [Nonempty n] [DecidableEq n] in
include ht hz h in
/-- The second moment of the deterministic approximation is at most `1 / t`. -/
@[blueprint "lem:weak-que-second-moment"
  (title := /-- Second moment of the approximation -/)
  (statement := /-- Let $t>0$, $\operatorname{Im}z>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}. Then $\frac1N\sum_a|M_a|^2\le\frac1t$. -/)
  (proof := /-- \cref{lem:deformed-solution-sq}. -/)
  (latexEnv := "lemma")]
private theorem average_norm_sq_deformedDiag_le (hm : 0 < m.im) :
    (Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2 ≤ 1 / t := by
  rw [le_div_iff₀' ht]
  exact mul_average_norm_sq_le_one hz ht.le hm h

omit [DecidableEq n] in
include ht hz hc hmc h hw in
/-- Averages of a product of two deterministic approximations. -/
@[blueprint "lem:weak-que-deterministic"
  (title := /-- Averages of two approximations -/)
  (statement := /-- In the situation of \cref{lem:weak-que-second-moment} let $|\beta_a|\le|M_a|$ and $M^\prime\in\{M,\bar M\}$. Then $|\frac1N\sum_a\beta_aM^\prime_a|\le\frac1t$. -/)
  (proof := /-- \cref{lem:weak-que-second-moment,lem:deformed-diagonal-conj}. -/)
  (latexEnv := "lemma")]
private theorem norm_average_mul_deformedDiag_le (hβ : ∀ a, ‖β a‖ ≤ ‖deformedDiag V t z m a‖) :
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t w m' a‖ ≤ 1 / t := by
  refine le_trans ?_ (average_norm_sq_deformedDiag_le ht hz h (hc.trans_le hmc))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine norm_sum_le_of_le _ fun a _ ↦ ?_
  have hM : ‖deformedDiag V t w m' a‖ = ‖deformedDiag V t z m a‖ := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [deformedDiag_conj, RCLike.norm_conj]
  rw [norm_mul, hM, sq]
  gcongr
  exact hβ a

include hX ht hz hc hκ hmc h hlaw hw in
/-- The leading term of the expansion. -/
@[blueprint "lem:weak-que-leading"
  (title := /-- The leading term -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. If $Q\le1$ and $|\beta_a|\le|M_a|$, then $|\mathbb E\frac1N\sum_a\beta_aF_{aa}|\le(1+\frac\kappa c)\frac1t$. -/)
  (proof := /-- \cref{lem:weak-que-deterministic,lem:deformed-law-pair,lem:deformed-diagonal-time,lem:expectation-second-moment,lem:bounded-deriv-memlp}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_leading_le (hQ : (Fintype.card n * z.im)⁻¹ ≤ 1)
    (hβ : ∀ a, ‖β a‖ ≤ ‖deformedDiag V t z m a‖) :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, β a *
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a ∂P‖ ≤ (1 + κ / c) / t := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hw0 : w.im ≠ 0 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hz.ne']
  have hx := memLp_average_sub (V := V) hX hw0 (deformedDiag V t w m') β
  have e (ω : Ω) : (Fintype.card n : ℂ)⁻¹ * ∑ a, β a *
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a =
      (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t w m' a -
      (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  simp only [e]
  rw [integral_sub (integrable_const _) (hx.integrable one_le_two), integral_const, probReal_univ,
    one_smul]
  have hγ : 0 < 1 / (c * t) := by positivity
  have h₁ := norm_integral_le_of_integral_sq_le
    (hX.memLp_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_average_sub V hw0
      (deformedDiag V t w m') β) 2) (by positivity) (integral_sq_average_sub_le hX hlaw hw hγ
      fun a ↦ (hβ a).trans (norm_deformedDiag_le_one_div V a hz ht hc hmc))
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_average_mul_deformedDiag_le ht hz hc hmc h hw hβ) h₁).trans ?_)
  calc _ ≤ 1 / t + 1 / (c * t) * (κ * 1) := by gcongr
    _ = _ := by field_simp

include hX ht hz hc hmc h hw hα in
/-- The expected resolvent pair, tested against `α M`, in terms of the energy. -/
@[blueprint "lem:weak-que-expected-pair"
  (title := /-- The expected tested pair -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. Let $S=(\mathbb E\mathcal E/t)^{1/2}$ with $\mathcal E$ from \cref{def:resolvent-energy}. If $|\alpha_a|\le1$, then $|\mathbb E\frac1N\operatorname{tr}(G\alpha F\alpha M)|\le S/\eta$. -/)
  (proof := /-- The Cauchy--Schwarz inequality \cref{lem:hs-trace}, with \cref{lem:resolvent-pair-hs,lem:weak-que-second-moment}, and \cref{lem:expectation-second-moment,lem:bounded-deriv-memlp}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_pair_le :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w *
          diagonal fun a ↦ α a * deformedDiag V t z m a) ∂P‖ ≤
      √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t) / z.im := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hw0 : w.im ≠ 0 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hz.ne']
  have hy0 : 0 ≤ ∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P :=
    integral_nonneg fun ω ↦ resolventEnergy_nonneg _ _ _
  refine norm_integral_le_of_integral_sq_le
    (hX.memLp_of_hasBoundedEntryDeriv
      (hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) α _ hz.ne' hw0) 2)
    (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by positivity), div_div, div_eq_inv_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
    ((integrable_resolventEnergy (isHermitian_diagonal_ofReal V) hX hz α).const_mul _)
    (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  have hH : (diagonal (fun a ↦ (V a : ℂ)) + X ω).IsHermitian :=
    (isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)
  have hY := resolventEnergy_nonneg α z (diagonal (fun a ↦ (V a : ℂ)) + X ω)
  have h₁ := norm_trace_mul_le (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
    greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w)
    (diagonal fun a ↦ α a * deformedDiag V t z m a)
  rw [sum_norm_sq_resolventPair hH hz (by tauto)] at h₁
  have h₂ : ∑ a, ∑ b, ‖(diagonal (fun a ↦ α a * deformedDiag V t z m a) : Matrix n n ℂ) a b‖ ^ 2 ≤
      Fintype.card n * (1 / t) := by
    have h₃ := average_norm_sq_deformedDiag_le ht hz h (hc.trans_le hmc)
    rw [inv_mul_le_iff₀ hN] at h₃
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) h₃
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [diagonal_apply_ne' _ hb]) (by simp),
      diagonal_apply_eq, norm_mul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (hα a)
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ ^ 2 * (√(Fintype.card n *
        resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) / z.im ^ 2) *
          √(Fintype.card n * (1 / t))) ^ 2 := by
        gcongr; exact h₁.trans (by gcongr)
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp

include hX ht hz in
/-- The fluctuations of a tested resolvent pair, in the scaling of the theorem. -/
@[blueprint "lem:weak-que-variance"
  (title := /-- Fluctuations of a tested pair -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. Let $S=(\mathbb E\mathcal E/t)^{1/2}$ with $\mathcal E$ from \cref{def:resolvent-energy}. If $t>0$, $|t_{ab}|\le t/N$ and $|d_a|\le\delta$, then $T=\frac1N\operatorname{tr}(G\alpha Fd)$ satisfies $\mathbb E|T-\mathbb ET|^2\le\big(\frac{4\delta tQ}\eta S\big)^2$ with $Q=\frac1{N\eta}$. -/)
  (proof := /-- This is \cref{lem:resolvent-pair-variance}. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_pair_sub_sq_le_sq (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n)
    (hw : w = z ∨ w = conj z) {δ : ℝ} (hδ : 0 ≤ δ) {d : n → ℂ} (hd : ∀ a, ‖d a‖ ≤ δ) :
    let T := fun ω ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w * diagonal d)
    ∫ ω, ‖T ω - ∫ ω', T ω' ∂P‖ ^ 2 ∂P ≤ (4 * δ * t * (Fintype.card n * z.im)⁻¹ / z.im *
      √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t)) ^ 2 := by
  intro T
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hy0 : 0 ≤ ∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P :=
    integral_nonneg fun ω ↦ resolventEnergy_nonneg _ _ _
  refine (integral_norm_pair_sub_sq_le (isHermitian_diagonal_ofReal V) hX hτ ht.le hz hw hδ
    hd).trans_eq ?_
  rw [mul_pow _ (√_), Real.sq_sqrt (by positivity)]
  field_simp
  ring

include hX ht hz hc hκ hmc h hlaw hw hα in
/-- The term with the fluctuation of the trace. -/
@[blueprint "lem:weak-que-trace-term"
  (title := /-- Bound for the term with the trace -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. Let $S=(\mathbb E\mathcal E/t)^{1/2}$ with $\mathcal E$ from \cref{def:resolvent-energy}. Let $|t_{ab}|\le t/N$, $|\alpha_a|\le1$, $tQ^2\le\eta$ and $t|\mathbb E(g-m)|\le K\eta$, with $g$ from \cref{def:green-trace}. Then $t|\mathbb E(g-m)\frac1N\operatorname{tr}(G\alpha F\alpha M)|\le(K+\frac{4\kappa}c)S$. -/)
  (proof := /-- \cref{lem:integral-mul-fluctuation} with \cref{lem:weak-que-expected-pair,lem:weak-que-variance}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_trace_term_le (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) {K : ℝ}
    (hQ : t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im)
    (hK : t * ‖∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) ∂P‖ ≤ K * z.im) :
    ‖∫ ω, t * ((greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) * ((Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w *
          diagonal fun a ↦ α a * deformedDiag V t z m a))) ∂P‖ ≤
      (K + 4 * κ / c) *
        √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hw0 : w.im ≠ 0 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hz.ne']
  have h₁ := norm_integral_pair_le hX ht hz hc hmc h hw hα
  have h₂ := integral_norm_pair_sub_sq_le_sq (V := V) (α := α) (δ := 1 / (c * t)) hX ht hz hτ
    (hw.imp And.left And.left) (by positivity)
    (d := fun a ↦ α a * deformedDiag V t z m a) fun a ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hα a)).trans
        (norm_deformedDiag_le_one_div V a hz ht hc hmc)
  have e (ω : Ω) : greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m =
      -((Fintype.card n : ℂ)⁻¹ * ∑ a, (1 : n → ℂ) a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)) := by
    simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib, mul_sub, h, neg_sub]
    rfl
  have h₃ : MemLp (fun ω ↦ greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) 2 P := by
    simp only [e]; exact (memLp_average_sub hX hz.ne' _ _).neg
  have h₄ : ∫ ω, ‖greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m‖ ^ 2 ∂P ≤
      (κ * (Fintype.card n * z.im)⁻¹) ^ 2 := by
    simp only [e, norm_neg]; exact hlaw 1 (by simp)
  have h₅ := norm_integral_mul_le_add (by positivity) (by positivity) h₃
    (hX.memLp_of_hasBoundedEntryDeriv
      (hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) α _ hz.ne' hw0) 2) h₄ h₂
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  set S := √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t)
  set Q := (Fintype.card n * z.im)⁻¹
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  calc _ ≤ t * (‖∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) ∂P‖ * (S / z.im) +
        κ * Q * (4 * (1 / (c * t)) * t * Q / z.im * S)) := by
        refine mul_le_mul_of_nonneg_left (h₅.trans ?_) ht.le
        gcongr
    _ = (t * ‖∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) ∂P‖) * (S / z.im) +
        4 * κ / c * (t * Q ^ 2) * (S / z.im) := by field_simp
    _ ≤ K * z.im * (S / z.im) + 4 * κ / c * z.im * (S / z.im) := by gcongr
    _ = _ := by field_simp

include hX ht hz hc hκ hmc h hlaw hα in
/-- The product of two averages for `F = G`. -/
-- leanbrowse: supporting = product of two averages
@[blueprint "lem:weak-que-product"
  (title := /-- The product of two averages -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $S=(\mathbb E\mathcal E/t)^{1/2}$ with $\mathcal E$ from \cref{def:resolvent-energy}. Let $|t_{ab}|\le t/N$, $|\alpha_a|\le1$, $tQ^2\le\eta$, $Q\le1$ and $|\mathbb E\frac1N\operatorname{tr}(G\alpha G)|\le\frac Kt$. Then $t|\mathbb E\frac1N\operatorname{tr}(G\alpha G)\frac1N\sum_a\alpha_aM_aG_{aa}|\le K(1+\frac\kappa c)\frac1t+\frac{4\kappa}cS$. -/)
  (proof := /-- Split $G_{aa}=M_a-(M_a-G_{aa})$. Use \cref{lem:weak-que-deterministic} for the first part and \cref{lem:integral-mul-fluctuation,lem:weak-que-variance,lem:deformed-law-pair} for the second. -/)
  (latexEnv := "lemma")]
theorem norm_integral_prod_le (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) {K : ℝ}
    (hQ : t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im) (hQ1 : (Fintype.card n * z.im)⁻¹ ≤ 1)
    (hK : ‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z) ∂P‖ ≤ K / t) :
    ‖∫ ω, t * (((Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z)) * ((Fintype.card n : ℂ)⁻¹ *
          ∑ a, α a * deformedDiag V t z m a *
            greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)) ∂P‖ ≤
      K * (1 + κ / c) / t + 4 * κ / c *
        √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hβ (a : n) : ‖α a * deformedDiag V t z m a‖ ≤ ‖deformedDiag V t z m a‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα a)
  have hγ : 0 < 1 / (c * t) := by positivity
  have hw : z = z ∧ m = m ∨ z = conj z ∧ m = conj m := .inl ⟨rfl, rfl⟩
  have h₂ := integral_norm_pair_sub_sq_le_sq (V := V) (α := α) (δ := 1) hX ht hz hτ (.inl rfl)
    zero_le_one (d := 1) (by simp)
  rw [show (diagonal 1 : Matrix n n ℂ) = 1 from diagonal_one] at h₂
  have hp := hX.memLp_of_hasBoundedEntryDeriv
    (hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) α 1 hz.ne' hz.ne') 2
  rw [show (diagonal 1 : Matrix n n ℂ) = 1 from diagonal_one] at hp
  simp only [mul_one] at h₂ hp
  have hx := memLp_average_sub (V := V) hX hz.ne' (deformedDiag V t z m)
    (fun a ↦ α a * deformedDiag V t z m a)
  have hx₂ := integral_sq_average_sub_le hX hlaw hw hγ
    fun a ↦ (hβ a).trans (norm_deformedDiag_le_one_div V a hz ht hc hmc)
  have hx₁ := norm_integral_le_of_integral_sq_le
    (hX.memLp_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_average_sub V hz.ne'
      (deformedDiag V t z m) (fun a ↦ α a * deformedDiag V t z m a)) 2) (by positivity) hx₂
  have h₅ := norm_integral_mul_le_add (by positivity) (by positivity) hx hp hx₂ h₂
  have h₆ := norm_average_mul_deformedDiag_le ht hz hc hmc h hw hβ
  set p := fun ω ↦ (Fintype.card n : ℂ)⁻¹ *
    trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z) with hpdef
  set x := fun ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, α a * deformedDiag V t z m a *
    (deformedDiag V t z m a - greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a) with hxdef
  set q₀ := (Fintype.card n : ℂ)⁻¹ * ∑ a, α a * deformedDiag V t z m a * deformedDiag V t z m a
  have e (ω : Ω) : p ω * ((Fintype.card n : ℂ)⁻¹ * ∑ a, α a * deformedDiag V t z m a *
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a) = q₀ * p ω - x ω * p ω := by
    simp only [x, q₀, mul_sub, Finset.sum_sub_distrib]; ring
  have hi : Integrable (fun ω ↦ x ω * p ω) P := hx.integrable_mul hp
  change ‖∫ ω, t * (p ω * _) ∂P‖ ≤ _
  simp only [e]
  rw [integral_const_mul, integral_sub ((hp.integrable one_le_two).const_mul _) hi,
    integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  set S := √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t)
  set Q := (Fintype.card n * z.im)⁻¹
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K / t := (norm_nonneg _).trans hK
  calc _ ≤ t * (1 / t * (K / t) + (1 / (c * t) * (κ * 1) * (K / t) +
        1 / (c * t) * (κ * Q) * (4 * t * Q / z.im * S))) := by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_
          (h₅.trans (add_le_add ?_ le_rfl)))) ht.le
        · rw [norm_mul]; gcongr
        · refine mul_le_mul (hx₁.trans ?_) hK (norm_nonneg _) (by positivity)
          gcongr
    _ = K * (1 + κ / c) / t + 4 * κ / c * (t * Q ^ 2) * (S / z.im) := by field_simp; ring
    _ ≤ K * (1 + κ / c) / t + 4 * κ / c * z.im * (S / z.im) := by gcongr
    _ = _ := by field_simp

include hX ht hz hc hκ hmc hlaw hα in
/-- The product of two averages for `F = Gᴴ`. This is the only place where the weights must be
orthogonal to `|M|²`. -/
-- leanbrowse: supporting = product of two averages, adjoint case
@[blueprint "lem:weak-que-product-adjoint"
  (title := /-- The product of two averages, adjoint case -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $\alpha$ be real, $|\alpha_a|\le1$, $\sum_a|M_a|^2\alpha_a=0$ and $tQ^2\le\eta$. Then $t|\mathbb E\frac1N\operatorname{tr}(G\alpha G^*)\frac1N\sum_a\alpha_aM_a\overline{G_{aa}}|\le\frac{\kappa^2}{ct}$. -/)
  (proof := /-- Both factors are errors, by \cref{lem:orthogonal-weight-trace} and because $\sum_a\alpha_aM_a\overline{M_a}=0$. Apply \cref{lem:cauchy-schwarz-moments,lem:deformed-law-pair}. -/)
  (latexEnv := "lemma")]
theorem norm_integral_prod_conj_le (hα' : ∀ a, conj (α a) = α a)
    (hα0 : ∑ a, ((‖deformedDiag V t z m a‖ ^ 2 : ℝ) : ℂ) * α a = 0)
    (hQ : t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im) :
    ‖∫ ω, t * (((Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z))) * ((Fintype.card n : ℂ)⁻¹ *
          ∑ a, α a * deformedDiag V t z m a *
            greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z) a a)) ∂P‖ ≤
      κ ^ 2 / c / t := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hzc : (conj z).im ≠ 0 := by simp [hz.ne']
  have hγ : 0 < 1 / (c * t) := by positivity
  have hw : conj z = z ∧ conj m = m ∨ conj z = conj z ∧ conj m = conj m := .inr ⟨rfl, rfl⟩
  have hx₂ := integral_sq_average_sub_le (β := fun a ↦ α a * deformedDiag V t z m a) hX hlaw hw hγ
    fun a ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hα a)).trans
        (norm_deformedDiag_le_one_div V a hz ht hc hmc)
  have hp₂ : ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z))‖ ^ 2 ∂P ≤
      (κ * (Fintype.card n * z.im)⁻¹ / z.im) ^ 2 := by
    rw [div_pow]
    refine le_trans ?_ (div_le_div_of_nonneg_right (hlaw α hα) (sq_nonneg z.im))
    rw [← integral_div]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity) (Integrable.div_const
      ((memLp_average_sub hX hz.ne' (deformedDiag V t z m) α).integrable_norm_pow two_ne_zero) _)
      (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    rw [← div_pow]
    gcongr
    exact norm_average_trace_conj_le ((isHermitian_diagonal_ofReal V).add
      (hX.isHermitian ω)) hz hα' hα0
  have e (ω : Ω) : (Fintype.card n : ℂ)⁻¹ * ∑ a, α a * deformedDiag V t z m a *
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z) a a = -((Fintype.card n : ℂ)⁻¹ *
        ∑ a, α a * deformedDiag V t z m a * (deformedDiag V t (conj z) (conj m) a -
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z) a a)) := by
    have : ∑ a, α a * deformedDiag V t z m a * deformedDiag V t (conj z) (conj m) a = 0 := by
      rw [← hα0]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [deformedDiag_conj, mul_assoc, Complex.mul_conj', Complex.ofReal_pow, mul_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, this]; ring
  have hp := hX.memLp_of_hasBoundedEntryDeriv
    (hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) α 1 hz.ne' hzc) 2
  rw [show (diagonal 1 : Matrix n n ℂ) = 1 from diagonal_one] at hp
  simp only [mul_one] at hp
  have h₅ := norm_integral_mul_le_of_integral_sq_le (by positivity) (by positivity) hp
    (memLp_average_sub hX hzc _ _) hp₂ hx₂
  simp only [e, mul_neg]
  rw [integral_neg, norm_neg, integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  set Q := (Fintype.card n * z.im)⁻¹
  calc _ ≤ t * (κ * Q / z.im * (1 / (c * t) * (κ * Q))) := by gcongr
    _ = κ ^ 2 / c * (t * Q ^ 2) / (z.im * t) := by field_simp
    _ ≤ κ ^ 2 / c * z.im / (z.im * t) := by gcongr
    _ = _ := by field_simp

include hX hz hκ h hlaw in
/-- The expected imaginary part of the trace is bounded. -/
@[blueprint "lem:weak-que-density"
  (title := /-- The expected density -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. If $Q\le1$ and $\operatorname{Im}m\le C_1$, then $\mathbb E\operatorname{Im}g\le C_1+\kappa$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- \cref{lem:expectation-second-moment,lem:bounded-deriv-memlp}. -/)
  (latexEnv := "lemma")]
private theorem integral_im_greenTrace_le {C₁ : ℝ} (hC₁ : m.im ≤ C₁)
    (hQ1 : (Fintype.card n * z.im)⁻¹ ≤ 1) :
    ∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im ∂P ≤ C₁ + κ := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hg : HasBoundedEntryDeriv fun A ↦ greenTrace (diagonal (fun a ↦ (V a : ℂ)) + A) z - m :=
    (hasBoundedEntryDeriv_greenTrace hD hz.ne').sub (.const m)
  have ig : Integrable (fun ω ↦ (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im) P :=
    (hX.integrable_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_greenTrace hD hz.ne')).1.im
  have e₁ : ∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im ∂P =
      m.im + (∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) ∂P).im := by
    have := integral_im (hX.integrable_of_hasBoundedEntryDeriv hg).1
    simp only [RCLike.im_to_complex, Complex.sub_im] at this
    rw [← this, integral_sub ig (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  have e₂ := norm_integral_le_of_integral_sq_le (hX.memLp_of_hasBoundedEntryDeriv hg 2)
    (a := κ * (Fintype.card n * z.im)⁻¹) (by positivity)
    ((integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [← norm_neg]
      simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib, mul_sub, h, neg_sub]
      rfl)).trans_le (hlaw 1 (by simp)))
  rw [e₁]
  refine add_le_add hC₁ (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (e₂.trans ?_))
  exact mul_le_of_le_one_right hκ hQ1

include hX ht hz hc hκ hmc h hlaw hw hα in
/-- The expected resolvent pair, with the product of two averages left as a hypothesis. -/
-- leanbrowse: supporting = bound for a resolvent pair
@[blueprint "lem:weak-que-pair"
  (title := /-- Bound for a resolvent pair -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$ with a constant $\kappa\ge0$, $Q=\frac1{N\eta}$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. Let $S=(\mathbb E\mathcal E/t)^{1/2}$ with $\mathcal E$ from \cref{def:resolvent-energy}. Let $|t_{ab}|\le t/N$, $|\alpha_a|\le1$, $tQ^2\le\eta$, $Q\le1$, $\operatorname{Im}m\le C_1$, $t|\mathbb E(g-m)|\le K\eta$, and suppose $t|\mathbb E\frac1N\operatorname{tr}(G\alpha F)\frac1N\sum_a\alpha_aM_aF_{aa}|\le\frac{a_0}t+b_0S$. Then $|\mathbb E\frac1N\operatorname{tr}(G\alpha F\alpha)|\le\big(1+\frac\kappa c+a_0+\frac4{c^2}(C_1+\kappa)\big)\frac1t+(K+\frac{4\kappa}c+b_0)S+\frac14\mathbb E\mathcal E$. -/)
  (proof := /-- Bound the terms of \cref{lem:resolvent-pair-expansion} by \cref{lem:weak-que-leading,lem:weak-que-trace-term,lem:weak-que-transposed,lem:weak-que-density}. Note $tQ^2\le\eta$ means $t\le N^2\eta^3$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_pair_self_le (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n)
    {C₁ K a₀ b₀ : ℝ} (hC₁ : m.im ≤ C₁) (hQ : t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im)
    (hQ1 : (Fintype.card n * z.im)⁻¹ ≤ 1)
    (hK : t * ‖∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) ∂P‖ ≤ K * z.im)
    (hprod : ‖∫ ω, t * (((Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w)) * ((Fintype.card n : ℂ)⁻¹ *
          ∑ a, α a * deformedDiag V t z m a *
            greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a)) ∂P‖ ≤
      a₀ / t + b₀ * √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t)) :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w * diagonal α) ∂P‖ ≤
      (1 + κ / c + a₀ + 4 / c ^ 2 * (C₁ + κ)) / t + (K + 4 * κ / c + b₀) *
        √((∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / t) +
        (∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / 4 := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hm : 0 < m.im := hc.trans_le hmc
  have hw0 : w.im ≠ 0 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hz.ne']
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hG (i j : n) := hD.hasBoundedEntryDeriv_greenFunction hz.ne' i j
  have hF (i j : n) := hD.hasBoundedEntryDeriv_greenFunction hw0 i j
  have hαM (a : n) : ‖deformedDiag V t z m a * α a‖ ≤ ‖deformedDiag V t z m a‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hα a)
  have hT := hasBoundedEntryDeriv_pair (w := w) (isHermitian_diagonal_ofReal V) α
    (fun a ↦ α a * deformedDiag V t z m a)
    hz.ne' hw0
  have hK₁ (i j : n) := HasBoundedEntryDeriv.matrix_mul (.matrix_mul (L := fun _ ↦ diagonal α) hG
    fun i j ↦ .const _) hF i j
  have hg : HasBoundedEntryDeriv fun A ↦ greenTrace (diagonal (fun a ↦ (V a : ℂ)) + A) z - m :=
    (hasBoundedEntryDeriv_greenTrace hD hz.ne').sub (.const m)
  have i₁ := (hX.integrable_of_hasBoundedEntryDeriv (.const_mul (.sum Finset.univ fun a _ ↦
    (hF a a).const_mul (deformedDiag V t z m a * α a ^ 2)) (Fintype.card n : ℂ)⁻¹)).1
  have i₂ := (hX.integrable_of_hasBoundedEntryDeriv ((hg.mul hT).const_mul (t : ℂ))).1
  have i₃ := (hX.integrable_of_hasBoundedEntryDeriv
    ((((HasBoundedEntryDeriv.trace hK₁).const_mul (Fintype.card n : ℂ)⁻¹).mul
      (.const_mul (.sum Finset.univ fun a _ ↦ (hF a a).const_mul (α a * deformedDiag V t z m a))
        (Fintype.card n : ℂ)⁻¹)).const_mul (t : ℂ))).1
  have i₄ := (hX.integrable_of_hasBoundedEntryDeriv (.const_mul (.sum Finset.univ fun a _ ↦
    .sum Finset.univ fun b _ ↦ ((hK₁ b a).mul ((hF b a).add (hG b a))).const_mul
      (deformedDiag V t z m a * α a * τ a b)) (Fintype.card n : ℂ)⁻¹)).1
  have iY := integrable_resolventEnergy (isHermitian_diagonal_ofReal V) hX hz α
  have ig : Integrable (fun ω ↦ (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im) P :=
    (hX.integrable_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_greenTrace hD hz.ne')).1.im
  have hgm := integral_im_greenTrace_le hX hz hκ h hlaw hC₁ hQ1
  have h₁ := norm_integral_leading_le (β := fun a ↦ deformedDiag V t z m a * α a ^ 2)
    hX ht hz hc hκ hmc h hlaw hw hQ1 fun a ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hα a))
  have h₂ := norm_integral_trace_term_le hX ht hz hc hκ hmc h hlaw hw hα hτ hQ hK
  have hS : t ≤ Fintype.card n ^ 2 * z.im ^ 3 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hQ
    linarith
  have hg0 : 0 ≤ ∫ ω, (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im ∂P :=
    integral_nonneg fun ω ↦ (im_greenTrace_pos (hD.add (hX.isHermitian ω)) hz).le
  have h₄ : ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a * α a * τ a b *
      ((greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w) b a *
          (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w b a +
            greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z b a)) ∂P‖ ≤
      (∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P) / 4 +
        4 / c ^ 2 * (C₁ + κ) / t := by
    refine (norm_integral_le_of_norm_le ((iY.div_const 4).add (ig.const_mul _))
      (ae_of_all _ fun ω ↦ norm_transposed_term_le (hD.add (hX.isHermitian ω)) ht hz hc hτ
        (hw.imp And.left And.left) fun a ↦
          (hαM a).trans (norm_deformedDiag_le_one_div V a hz ht hc hmc))).trans ?_
    refine ((integral_add (iY.div_const 4) (ig.const_mul _)).trans
      (congrArg₂ _ (integral_div _ _) (integral_const_mul _ _))).trans_le ?_
    refine add_le_add le_rfl ?_
    exact (show _ ≤ 4 / (c ^ 2 * t) * (C₁ + κ) by gcongr).trans_eq (by field_simp)
  rw [integral_pair_eq α α hX hz.ne' ht.le
    (fun a ↦ sub_sub_mul_ne_zero (m := m) (by positivity) (V a)) hw0]
  simp only [mul_assoc (deformedDiag V t z m _) _ (α _), ← sq]
  refine (congrArg norm ((integral_add ((i₁.add i₂).add i₃) i₄).trans (congrArg (· + _)
    ((integral_add (i₁.add i₂) i₃).trans (congrArg (· + _) (integral_add i₁ i₂)))))).trans_le ?_
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) hprod) h₄).trans_eq ?_
  ring

end Pair

end RandomMatrix

end
