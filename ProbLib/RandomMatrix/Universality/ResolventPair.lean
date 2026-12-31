/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.EntryDeriv
public import ProbLib.RandomMatrix.Spectral.ResolventEnergy
public import ProbLib.RandomMatrix.Universality.DeformedEquation

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.Probability.Gaussian.HermitianPoincare
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.RandomMatrix.Universality.DeformedExpectation

/-!
# Products of two resolvents of a deformed Gaussian matrix

Let `G` be the Green function of `H = D + X` at `z`, with a Gaussian Hermitian matrix `X`, and let `F`
be `G` or its adjoint. For diagonal matrices `α`, `d` the Poincaré inequality bounds the fluctuations
of `⟨G α F d⟩` by the expected energy of `α`, see `RandomMatrix.resolventEnergy`. For `D = diagonal V`,
one integration by parts at any two nonreal parameters expands the expectation of `⟨G α F d⟩`.

## Main statements

* `RandomMatrix.integral_norm_pair_sub_sq_le`: the variance of `⟨G α F d⟩`.
* `RandomMatrix.integral_pair_eq`: the expansion of `𝔼 ⟨G α F d⟩` by one integration by parts.

## Tags

random matrix, Green function, multi-resolvent, Poincaré inequality
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ComplexStarModule NNReal

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A D : Matrix n n ℂ} {z w m : ℂ} {α d : n → ℂ}
  {V : n → ℝ} {t : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ}

/-! ### Fluctuations of a tested resolvent pair -/

/-- Resolvent pairs are admissible for integration by parts. -/
-- leanbrowse: supporting = admissible functions
@[blueprint "lem:resolvent-pair-bounded-derivatives"
  (title := /-- Resolvent pairs are admissible -/)
  (statement := /-- Let $\operatorname{Im}z,\operatorname{Im}w\ne0$, and let $D$ be Hermitian and $G,F$ the Green functions of $D+A$ at $z,w$. Then $A\mapsto\frac1N\operatorname{tr}(G\alpha Fd)$ has bounded entry derivatives, \cref{def:bounded-entry-derivatives}, for all diagonal $\alpha,d$. -/)
  (proof := /-- \cref{lem:green-bounded-derivatives,lem:bounded-deriv-matrix-mul,lem:bounded-deriv-trace}. -/)
  (latexEnv := "lemma")]
theorem hasBoundedEntryDeriv_pair (hD : D.IsHermitian) (α d : n → ℂ) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) :
    HasBoundedEntryDeriv fun A ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + A) z * diagonal α *
        greenFunction (D + A) w * diagonal d) := by
  have hG {z : ℂ} (hz : z.im ≠ 0) (i j : n) : HasBoundedEntryDeriv fun A ↦
      greenFunction (D + A) z i j :=
    hD.hasBoundedEntryDeriv_greenFunction hz i j
  refine .const_mul (.trace fun i j ↦ ?_) _
  exact .matrix_mul (L := fun _ ↦ diagonal d) (.matrix_mul (.matrix_mul (L := fun _ ↦ diagonal α)
    (hG hz) fun i j ↦ .const _) (hG hw)) (fun i j ↦ .const _) i j

/-- The entry derivatives of a tested resolvent pair. -/
@[blueprint "lem:resolvent-pair-derivative"
  (title := /-- Entry derivatives of a resolvent pair -/)
  (statement := /-- In the situation of \cref{lem:resolvent-pair-bounded-derivatives}, at Hermitian $A$, $\partial_{kl}\frac1N\operatorname{tr}(G\alpha Fd)=-\frac1N\big((G\alpha FdG)_{lk}+(FdG\alpha F)_{lk}\big)$, with $\partial_{kl}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The product rule and \cref{lem:green-entry-derivative}. -/)
  (latexEnv := "lemma")]
private theorem entryDeriv_pair (hD : D.IsHermitian) (hA : A.IsHermitian) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (k l : n) :
    let G := greenFunction (D + A) z
    let F := greenFunction (D + A) w
    entryDeriv (fun A ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + A) z * diagonal α *
        greenFunction (D + A) w * diagonal d)) A k l =
      -((Fintype.card n : ℂ)⁻¹ * ((G * diagonal α * F * (diagonal d * G)) l k +
        (F * diagonal d * (G * diagonal α * F)) l k)) := by
  intro G F
  have hu {z : ℂ} (hz : z.im ≠ 0) := (hD.add hA).isUnit_sub_smul_one hz
  have hG {z : ℂ} (hz : z.im ≠ 0) (i j : n) := hD.hasBoundedEntryDeriv_greenFunction hz i j
  have e : (fun A ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + A) z * diagonal α *
        greenFunction (D + A) w * diagonal d)) = fun A ↦
      (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ c, (α c * d a) *
        (greenFunction (D + A) z a c *
          greenFunction (D + A) w c a) := by
    ext A
    simp only [trace, diag_apply, mul_diagonal, Matrix.mul_apply
      (M := greenFunction (D + A) z * diagonal α), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hp (a c : n) := (hG hz a c).mul (hG hw c a)
  have hp₁ (a : n) := HasBoundedEntryDeriv.sum Finset.univ fun c _ ↦ (hp a c).const_mul (α c * d a)
  rw [e, entryDeriv_const_mul ((HasBoundedEntryDeriv.sum Finset.univ fun a _ ↦
    hp₁ a).differentiableAt A hA), entryDeriv_sum _ fun a _ ↦ (hp₁ a).differentiableAt A hA,
    ← mul_neg]
  congr 1
  have h₁ : (G * diagonal α * F * (diagonal d * G)) l k =
      ∑ a, ∑ c, G l c * α c * F c a * (d a * G a k) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Matrix.mul_apply (M := G * diagonal α), mul_diagonal, diagonal_mul, Finset.sum_mul]
  have h₂ : (F * diagonal d * (G * diagonal α * F)) l k =
      ∑ a, ∑ c, F l a * d a * (G a c * α c * F c k) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Matrix.mul_apply (M := G * diagonal α), mul_diagonal, Finset.mul_sum]
  rw [h₁, h₂, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [entryDeriv_sum _ fun c _ ↦ ((hp a c).const_mul _).differentiableAt A hA,
    ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [entryDeriv_const_mul ((hp a c).differentiableAt A hA),
    entryDeriv_mul ((hG hz a c).differentiableAt A hA) ((hG hw c a).differentiableAt A hA),
    entryDeriv_greenFunction (hu hz), entryDeriv_greenFunction (hu hw)]
  simp only [G, F]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The entry derivatives of a tested resolvent pair in Hilbert–Schmidt norm. -/
@[blueprint "lem:resolvent-pair-derivative-hs"
  (title := /-- Size of the derivatives of a resolvent pair -/)
  (statement := /-- In the situation of \cref{lem:resolvent-pair-derivative} let $w\in\{z,\bar z\}$, $\eta=\operatorname{Im}z>0$ and $|d_a|\le\delta$. Then the square sum of the entry derivatives is at most $\frac{4\delta^2}{N\eta^4}\mathcal E$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- $\|dG\|,\|Fd\|\le\delta/\eta$ by \cref{prop:green-norm}. Use \cref{lem:hs-mul-left,lem:hs-mul-right,lem:resolvent-pair-hs}. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_sq_entryDeriv_pair_le [Nonempty n] (hD : D.IsHermitian)
    (hA : A.IsHermitian) (hz : 0 < z.im) (hw : w = z ∨ w = conj z) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : ∀ a, ‖d a‖ ≤ δ) :
    ∑ k, ∑ l, ‖entryDeriv (fun A ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + A) z * diagonal α *
        greenFunction (D + A) w * diagonal d)) A k l‖ ^ 2 ≤
      4 * δ ^ 2 / (Fintype.card n * z.im ^ 4) *
        resolventEnergy α z (D + A) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hH : (D + A).IsHermitian :=
    hD.add hA
  have hw' : |w.im| = z.im := by rcases hw with rfl | rfl <;> simp [abs_of_pos hz]
  have hw0 : w.im ≠ 0 := abs_pos.1 (hw' ▸ hz)
  have hder (k l : n) := entryDeriv_pair (α := α) (d := d) hD hA hz.ne' hw0 k l
  simp only [hder, norm_neg]
  have hS := sum_norm_sq_resolventPair hH hz hw α
  set G := greenFunction (D + A) z
  set F := greenFunction (D + A) w
  set S := Fintype.card n * resolventEnergy α z (D + A) / z.im ^ 2
  have hS0 : 0 ≤ S := hS ▸ by positivity
  have hdn : ‖diagonal d‖ ≤ δ := by
    rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hδ).2 hd
  have hGn : ‖G‖ ≤ z.im⁻¹ := (hH.norm_greenFunction_le hz.ne').trans_eq (by rw [abs_of_pos hz])
  have hFn : ‖F‖ ≤ z.im⁻¹ := (hH.norm_greenFunction_le hw0).trans_eq (by rw [hw'])
  have hop₁ : ‖diagonal d * G‖ ≤ δ * z.im⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul hdn hGn (norm_nonneg _) hδ)
  have hop₂ : ‖F * diagonal d‖ ≤ δ * z.im⁻¹ :=
    (norm_mul_le _ _).trans ((mul_le_mul hFn hdn (norm_nonneg _) (by positivity)).trans_eq
      (mul_comm _ _))
  have h₁ : ∑ a, ∑ b, ‖(G * diagonal α * F * (diagonal d * G)) a b‖ ^ 2 ≤ (δ * z.im⁻¹) ^ 2 * S := by
    refine (sum_sum_norm_sq_mul_le_right _ _).trans ?_
    rw [hS]; gcongr
  have h₂ : ∑ a, ∑ b, ‖(F * diagonal d * (G * diagonal α * F)) a b‖ ^ 2 ≤ (δ * z.im⁻¹) ^ 2 * S := by
    refine (sum_sum_norm_sq_mul_le_left _ _).trans ?_
    rw [hS]; gcongr
  calc _ ≤ ∑ k, ∑ l, (Fintype.card n : ℝ)⁻¹ ^ 2 * (2 *
          ‖(G * diagonal α * F * (diagonal d * G)) l k‖ ^ 2 +
          2 * ‖(F * diagonal d * (G * diagonal α * F)) l k‖ ^ 2) := by
        gcongr with k _ l _
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
        gcongr
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
        linarith [sq_nonneg (‖(G * diagonal α * F * (diagonal d * G)) l k‖ -
          ‖(F * diagonal d * (G * diagonal α * F)) l k‖)]
    _ = (Fintype.card n : ℝ)⁻¹ ^ 2 *
          (2 * ∑ a, ∑ b, ‖(G * diagonal α * F * (diagonal d * G)) a b‖ ^ 2 +
          2 * ∑ a, ∑ b, ‖(F * diagonal d * (G * diagonal α * F)) a b‖ ^ 2) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (Fintype.card n : ℝ)⁻¹ ^ 2 * (2 * ((δ * z.im⁻¹) ^ 2 * S) + 2 * ((δ * z.im⁻¹) ^ 2 * S)) := by
        gcongr
    _ = _ := by simp only [S]; field_simp; ring

/-- The entry derivatives of a tested resolvent pair are continuous on Hermitian matrices. -/
@[blueprint "lem:resolvent-pair-derivative-continuous"
  (title := /-- Continuity of the derivatives -/)
  (statement := /-- The entry derivatives in \cref{lem:resolvent-pair-derivative} are continuous on Hermitian matrices. -/)
  (proof := /-- By \cref{lem:resolvent-pair-derivative} they are polynomials in the entries of $G$ and $F$, which are continuous by \cref{lem:green-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
private theorem continuousOn_entryDeriv_pair (hD : D.IsHermitian) (α d : n → ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (k l : n) :
    ContinuousOn (fun A ↦ entryDeriv (fun A ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + A) z * diagonal α *
        greenFunction (D + A) w * diagonal d)) A k l)
      {A | A.IsHermitian} := by
  have hG {z : ℂ} (hz : z.im ≠ 0) : Continuous fun A : {A : Matrix n n ℂ | A.IsHermitian} ↦
      greenFunction (D + (A : Matrix n n ℂ)) z :=
    continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.1 fun A hA ↦
      ((hD.hasBoundedEntryDeriv_greenFunction hz i j).differentiableAt A hA).continuousAt
        |>.continuousWithinAt
  refine ContinuousOn.congr (f := fun A ↦ -((Fintype.card n : ℂ)⁻¹ *
    ((greenFunction (D + A) z * diagonal α *
      greenFunction (D + A) w * (diagonal d *
        greenFunction (D + A) z)) l k +
      (greenFunction (D + A) w * diagonal d *
        (greenFunction (D + A) z * diagonal α *
          greenFunction (D + A) w)) l k))) ?_
    fun A hA ↦ entryDeriv_pair hD hA hz hw k l
  rw [continuousOn_iff_continuous_domRestrict]
  have h₁ := (((hG hz).matrix_mul
    (continuous_const (y := diagonal α))).matrix_mul (hG hw)).matrix_mul
    ((continuous_const (y := diagonal d)).matrix_mul (hG hz))
  have h₂ := ((hG hw).matrix_mul (continuous_const (y := diagonal d))).matrix_mul
    (((hG hz).matrix_mul (continuous_const (y := diagonal α))).matrix_mul (hG hw))
  exact (((h₁.matrix_elem l k).add (h₂.matrix_elem l k)).const_mul _).neg

/-- The energy is integrable. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:resolvent-energy-integrable"
  (title := /-- Integrability of the energy -/)
  (statement := /-- For a Gaussian Hermitian matrix $X$, \cref{def:gaussian-hermitian}, and a Hermitian matrix $D$, the energy $\mathcal E$ from \cref{def:resolvent-energy} of $D+X$ is integrable if $\operatorname{Im}z>0$. -/)
  (proof := /-- \cref{lem:bounded-deriv-integrable,lem:bounded-deriv-matrix-mul,lem:green-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
theorem integrable_resolventEnergy {σ : Matrix n n ℝ} (hD : D.IsHermitian)
    (hX : IsGaussianHermitian X P σ τ) (hz : 0 < z.im) (α : n → ℂ) :
    Integrable (fun ω ↦ resolventEnergy α z (D + X ω)) P := by
  have hG (i j : n) : HasBoundedEntryDeriv fun A ↦
      greenFunction (D + A) z i j :=
    hD.hasBoundedEntryDeriv_greenFunction
      hz.ne' i j
  refine .const_mul (.const_mul (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _
    fun b _ ↦ ?_) _) _
  simpa only [norm_pow] using (hX.integrable_of_hasBoundedEntryDeriv
    ((HasBoundedEntryDeriv.matrix_mul (.matrix_mul (L := fun _ ↦ diagonal α) hG
      fun i j ↦ .const _) hG a b).pow 2)).1.norm

/-- **Fluctuations of a tested resolvent pair.** The variance of `⟨G α F d⟩`, with `F ∈ {G, Gᴴ}`, is
controlled by the expected energy of `α`. -/
-- leanbrowse: supporting = fluctuations of a pair
@[blueprint "lem:resolvent-pair-variance"
  (title := /-- Variance of a resolvent pair -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $D$ be Hermitian, and let $G$ be the Green function of $H=D+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $F$ be the Green function at $w\in\{z,\bar z\}$. Suppose $|t_{ab}|\le t/N$ and $|d_a|\le\delta$, and put $T=\frac1N\operatorname{tr}(G\alpha Fd)$. Then $\mathbb E|T-\mathbb ET|^2\le\frac{16t\delta^2}{N^2\eta^4}\mathbb E\mathcal E$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- \cref{thm:hermitian-poincare} with $\sigma=2t/N$, and \cref{lem:resolvent-pair-bounded-derivatives,lem:resolvent-pair-derivative-continuous,lem:resolvent-pair-derivative-hs,lem:resolvent-energy-integrable}. -/)
  (latexEnv := "lemma")]
theorem integral_norm_pair_sub_sq_le [Nonempty n] (hD : D.IsHermitian)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (ht : 0 ≤ t) (hz : 0 < z.im)
    (hw : w = z ∨ w = conj z) {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ a, ‖d a‖ ≤ δ) :
    let T := fun ω ↦ (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction (D + X ω) z * diagonal α *
        greenFunction (D + X ω) w * diagonal d)
    ∫ ω, ‖T ω - ∫ ω', T ω' ∂P‖ ^ 2 ∂P ≤ 16 * t * δ ^ 2 / (Fintype.card n ^ 2 * z.im ^ 4) *
      ∫ ω, resolventEnergy α z (D + X ω) ∂P := by
  intro T
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hw0 : w.im ≠ 0 := by rcases hw with rfl | rfl <;> simp [hz.ne']
  have hT := hasBoundedEntryDeriv_pair hD α d hz.ne' hw0
  have h := hX.integral_norm_sub_integral_sq_le (σ := (2 * (t / Fintype.card n)).toNNReal)
    (fun i j ↦ by
      rw [Real.coe_toNNReal _ (by positivity), abs_of_nonneg (by positivity)]
      linarith [hτ i j]) hT (continuousOn_entryDeriv_pair hD α d hz.ne' hw0)
  refine h.trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ 2 * (2 * (t / Fintype.card n)) * ∫ ω, 4 * δ ^ 2 / (Fintype.card n * z.im ^ 4) *
        resolventEnergy α z (D + X ω) ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (hX.integrable_sum_norm_entryDeriv_sq hT)
          ((integrable_resolventEnergy hD hX hz α).const_mul _) fun ω ↦ ?_) (by positivity)
        exact sum_norm_sq_entryDeriv_pair_le hD (hX.isHermitian ω) hz hw hδ hd
    _ = _ := by rw [integral_const_mul]; field_simp; ring

/-! ### Integration by parts for a resolvent pair -/

/-- The terms of the expansion with the transposed entries. -/
@[blueprint "lem:resolvent-pair-transposed"
  (title := /-- Transposed terms -/)
  (statement := /-- For square matrices $G,F,\tau$ and vectors $M,\alpha,d$, $\sum_{ab}M_a\tau_{ab}\big(-\sum_cG_{bc}\alpha_c d_aF_{ca}F_{ba}-G_{ba}(G\alpha Fd)_{ba}\big)=-\sum_{ab}M_a d_a\tau_{ab}(G\alpha F)_{ba}(F_{ba}+G_{ba})$. -/)
  (proof := /-- Compare the terms. -/)
  (latexEnv := "lemma")]
private theorem sum_transposed_eq (G F : Matrix n n ℂ) (M α d : n → ℂ) (τ : Matrix n n ℂ) :
    ∑ a, ∑ b, M a * (τ a b * (∑ c, G b c * -(α c * d a * (F c a * F b a)) -
      G b a * (G * (diagonal α * F * diagonal d)) b a)) = -∑ a, ∑ b, M a * d a * τ a b *
        ((G * diagonal α * F) b a * (F b a + G b a)) := by
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h₁ : (G * (diagonal α * F * diagonal d)) b a = (G * diagonal α * F) b a * d a := by
    rw [← mul_diagonal]; simp only [Matrix.mul_assoc]
  have h₂ : ∑ c, G b c * -(α c * d a * (F c a * F b a)) =
      -(d a * F b a * (G * diagonal α * F) b a) := by
    rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_diagonal]; ring
  rw [h₁, h₂]
  ring

/-- **Expansion of the resolvent pair** `⟨G α F d⟩`, with `F` the Green function at `w`. Here `M` is the
deterministic approximation, which need not be exact. -/
-- leanbrowse: supporting = integration by parts for a pair
@[blueprint "lem:resolvent-pair-expansion"
  (title := /-- Expansion of a resolvent pair -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\operatorname{Im}z\ne0$. Let $F$ be the Green function at $w$, $\operatorname{Im}w\ne0$, $t\ge0$, $V_a-z-tm\ne0$, $M$ from \cref{def:deformed-diagonal} and $g$ from \cref{def:green-trace}. Then $$\mathbb E\tfrac1N\operatorname{tr}(G\alpha Fd)=\mathbb E\Big[\tfrac1N\sum_aM_a\alpha_a d_aF_{aa}+t(g-m)\tfrac1N\operatorname{tr}(G\alpha Fd M)+t\,\tfrac1N\operatorname{tr}(G\alpha F)\,\tfrac1N\sum_a d_aM_aF_{aa}+\tfrac1N\sum_{ab}M_a d_at_{ab}(G\alpha F)_{ba}(F_{ba}+G_{ba})\Big].$$ -/)
  (proof := /-- \cref{lem:deformed-ibp} with $K=\alpha Fd$, \cref{lem:green-entry-derivative,lem:green-bounded-derivatives,lem:resolvent-pair-transposed}. -/)
  (latexEnv := "lemma")]
theorem integral_pair_eq [Nonempty n] (α d : n → ℂ)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hz : z.im ≠ 0) (ht : 0 ≤ t)
    (hm : ∀ a, (V a : ℂ) - z - t * m ≠ 0) (hw : w.im ≠ 0) :
    let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + X ω
    let G := fun ω ↦ greenFunction (H ω) z
    let F := fun ω ↦ greenFunction (H ω) w
    let M := deformedDiag V t z m
    ∫ ω, (Fintype.card n : ℂ)⁻¹ * trace (G ω * diagonal α * F ω * diagonal d) ∂P =
      ∫ ω, ((Fintype.card n : ℂ)⁻¹ * ∑ a, M a * α a * d a * F ω a a +
        t * ((greenTrace (H ω) z - m) * ((Fintype.card n : ℂ)⁻¹ *
          trace (G ω * diagonal α * F ω * diagonal fun a ↦ d a * M a))) +
        t * (((Fintype.card n : ℂ)⁻¹ * trace (G ω * diagonal α * F ω)) *
          ((Fintype.card n : ℂ)⁻¹ * ∑ a, d a * M a * F ω a a)) +
        (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, M a * d a * τ a b *
          ((G ω * diagonal α * F ω) b a * (F ω b a + G ω b a))) ∂P := by
  intro H G F M
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hF (i j : n) := hD.hasBoundedEntryDeriv_greenFunction hw i j
  let K := fun A ↦ diagonal α * greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) w * diagonal d
  have hKe (i j : n) : (fun A ↦ K A i j) = fun A ↦
      (α i * d j) * greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) w i j := by
    ext A; simp only [K, mul_diagonal, diagonal_mul]; ring
  have hK (i j : n) : HasBoundedEntryDeriv fun A ↦ K A i j := by
    rw [hKe]; exact (hF i j).const_mul _
  have hdK (ω : Ω) (c a k l : n) : entryDeriv (fun A ↦ K A c a) (X ω) k l =
      -(α c * d a * (F ω c k * F ω l a)) := by
    have hA := hX.isHermitian ω
    rw [hKe, entryDeriv_const_mul ((hF c a).differentiableAt _ hA),
      entryDeriv_greenFunction ((hD.add hA).isUnit_sub_smul_one hw), mul_neg]
  have key := integral_trace_greenFunction_mul (V := V) hX hz ht hm hK
  simp only [hdK] at key
  rw [integral_const_mul]
  have e (ω : Ω) : trace (G ω * diagonal α * F ω * diagonal d) = trace (G ω * K (X ω)) := by
    simp only [K, F, H, Matrix.mul_assoc]
  simp only [e]
  rw [key, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  have hK' : K (X ω) = diagonal α * F ω * diagonal d := rfl
  have hGF (b a : n) : (G ω * diagonal α * F ω) b a = ∑ c, G ω b c * α c * F ω c a := by
    rw [Matrix.mul_apply]; simp only [mul_diagonal]
  have e₁ : trace (diagonal M * K (X ω)) = ∑ a, M a * α a * d a * F ω a a := by
    simp only [hK', trace, diag_apply, mul_diagonal, diagonal_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have e₂ : trace (G ω * K (X ω) * diagonal M) =
      trace (G ω * diagonal α * F ω * diagonal fun a ↦ d a * M a) := by
    rw [hK', ← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have e₃ : ∑ a, ∑ b, M a * ((t / Fintype.card n : ℝ) *
      ∑ c, G ω b c * -(α c * d a * (F ω c b * F ω a a))) = -(t * (Fintype.card n : ℂ)⁻¹ *
        (trace (G ω * diagonal α * F ω) * ∑ a, d a * M a * F ω a a)) := by
    simp only [trace, diag_apply, hGF]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    push_cast; ring
  have e₄ := sum_transposed_eq (G ω) (F ω) M α d τ
  rw [← hK'] at e₄
  have e₅ : ∑ a, ∑ b, M a * ((t / Fintype.card n : ℝ) *
      ∑ c, G ω b c * -(α c * d a * (F ω c b * F ω a a)) +
      τ a b * (∑ c, G ω b c * -(α c * d a * (F ω c a * F ω b a)) -
        G ω b a * (G ω * K (X ω)) b a)) = -(t * (Fintype.card n : ℂ)⁻¹ *
        (trace (G ω * diagonal α * F ω) * ∑ a, d a * M a * F ω a a)) -
      ∑ a, ∑ b, M a * d a * τ a b * ((G ω * diagonal α * F ω) b a * (F ω b a + G ω b a)) := by
    rw [sub_eq_add_neg, ← e₃, ← e₄]
    simp only [mul_add, Finset.sum_add_distrib]
  refine (congrArg ((Fintype.card n : ℂ)⁻¹ * ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) e₁
    (congrArg (t * (greenTrace (H ω) z - m) * ·) e₂)) e₅)).trans ?_
  ring

end RandomMatrix

end
