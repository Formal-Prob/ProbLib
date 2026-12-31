/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.IsotropicBootstrap
import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent
import ProbLib.RandomMatrix.LocalLaw.LargeParameter
import ProbLib.RandomMatrix.LocalLaw.OutsideLaw

/-!
# The isotropic local law for large spectral parameters

At a distance from the interval `[-2 √C, 2 √C]`, which contains the spectrum up to a small error,
the form `⟨w, (G - diag m) v⟩` is of size `1 / (√N ‖z‖)`. There is no upper limit for `‖z‖`.

## Main statements

* `RandomMatrix.stochDominated_isotropic_of_le_norm`: the isotropic law for `‖z‖ ≥ 2 √C + 2`.

## Implementation notes

For `‖z‖ ≤ √N` one integration by parts is enough, since the norm of the Green function is at most a
constant times `1 / ‖z‖`. For `‖z‖ ≥ √N` both `G` and `diag m` are compared with `-1 / z`.

## Tags

random matrix, isotropic local law, Green function
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

universe u

section Deterministic

variable {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ} {r : ℝ}

/-- The imaginary part of a form of the Green function is at most `Im z * ‖G‖ ^ 2`. -/
@[blueprint "lem:unit-form-im-opnorm"
  (title := /-- Imaginary part of a form of the Green function -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z>0$ and $\|x\|\le1$. Then $\operatorname{Im}\langle x,Gx\rangle\le\operatorname{Im}z\,\|G\|^2$ for the Green function of \cref{def:green-function}. -/)
  (proof := /-- The left-hand side is $\operatorname{Im}z\,\|Gx\|^2$, \cref{prop:ward-form}. -/)
  (latexEnv := "lemma")]
private theorem im_form_le (hA : A.IsHermitian) (hz : 0 < z.im) (x : UnitClosedBall n) :
    (star x.val ⬝ᵥ greenFunction A z *ᵥ x.val).im ≤ z.im * ‖greenFunction A z‖ ^ 2 := by
  rw [hA.im_dotProduct_greenFunction_mulVec (hA.isUnit_sub_smul_one hz.ne')]
  have h := l2_opNorm_mulVec (greenFunction A z) (WithLp.toLp 2 x.val)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  have h1 := h.trans (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 x.property))
  have h2 := (Real.sqrt_le_left (norm_nonneg _)).1 h1
  gcongr

/-- For very large parameters both `G` and `diag m` are close to `-1 / z`. -/
@[blueprint "lem:iso-expansion-at-infinity"
  (title := /-- The Green function and the solution at infinity -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z>0$, $\|A\|\le r$ and $|z|\ge r+1$. Let $s$ be flat with constant $C\ge0$, \cref{def:flat}, with non-negative entries, and let $m_a(z+\sum_cs_{ac}m_c)=-1$ and $|m_a|\le1$ for all $a$. Then $|\langle x,(G(z)-\operatorname{diag}m)y\rangle|\le\frac{(r+1)^2+C(1+C)}{|z|^2}$ for $\|x\|,\|y\|\le1$, where $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-mul-left} $G+\frac1z=\frac1zAG$, and its norm is at most $\frac{(r+1)^2}{|z|^2}$ by \cref{lem:green-norm-large-parameter}. Similarly $m_a+\frac1z=-\frac1zm_a\sum_cs_{ac}m_c$, where the sum is at most $C$, \cref{lem:flat-row-sum}. Hence $|m_a|\le\frac{1+C}{|z|}$ and $|m_a+\frac1z|\le\frac{C(1+C)}{|z|^2}$. Apply \cref{lem:unit-form-opnorm}. -/)
  (latexEnv := "lemma")]
private theorem norm_form_sub_le (hA : A.IsHermitian) (hz : 0 < z.im) (hr : 0 ≤ r) (h : ‖A‖ ≤ r)
    (hrz : r + 1 ≤ ‖z‖) {s : Matrix n n ℝ} {C : ℝ} (hs : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C)
    {m : n → ℂ} (hm : ∀ a, m a * (z + ∑ c, (s a c : ℂ) * m c) = -1) (hm1 : ∀ a, ‖m a‖ ≤ 1)
    (hC0 : 0 ≤ C) (x y : UnitClosedBall n) :
    ‖star x.val ⬝ᵥ (greenFunction A z - diagonal m) *ᵥ y.val‖ ≤
      ((r + 1) ^ 2 + C * (1 + C)) / ‖z‖ ^ 2 := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
  have h1 : greenFunction A z + diagonal (fun _ ↦ z⁻¹) = z⁻¹ • (A * greenFunction A z) := by
    rw [mul_greenFunction (hA.isUnit_sub_smul_one hz.ne'), smul_add, smul_smul,
      inv_mul_cancel₀ hz1, one_smul, add_comm]
    congr 1
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have h2 : ‖greenFunction A z + diagonal (fun _ ↦ z⁻¹)‖ ≤ (r + 1) ^ 2 / ‖z‖ ^ 2 := by
    rw [h1, norm_smul, norm_inv]
    calc _ ≤ ‖z‖⁻¹ * ((r + 1) * ((r + 1) / ‖z‖)) := by
          gcongr
          refine (norm_mul_le _ _).trans (mul_le_mul (by linarith)
            (hA.norm_greenFunction_le_div hz.ne' hr h hrz) (norm_nonneg _) (by linarith))
      _ = _ := by field_simp
  have h3 (a : n) : ‖∑ c, (s a c : ℂ) * m c‖ ≤ C := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ ↦ ?_).trans (hC.sum_le a))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs a c)]
    exact mul_le_of_le_one_right (hs a c) (hm1 c)
  have h4 (a : n) : m a + z⁻¹ = -(z⁻¹ * (m a * ∑ c, (s a c : ℂ) * m c)) := by
    field_simp
    linear_combination hm a
  have h5 (a : n) : ‖m a‖ ≤ (1 + C) / ‖z‖ := by
    have : m a = -(z⁻¹ * (1 + m a * ∑ c, (s a c : ℂ) * m c)) := by
      linear_combination h4 a
    rw [this, norm_neg, norm_mul, norm_inv, inv_mul_eq_div]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm1 a)).trans (h3 a)
  have h6 : ‖diagonal (fun a ↦ m a + z⁻¹)‖ ≤ C * (1 + C) / ‖z‖ ^ 2 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
    rw [h4 a, norm_neg, norm_mul, norm_inv, norm_mul]
    calc _ ≤ ‖z‖⁻¹ * ((1 + C) / ‖z‖ * C) := by gcongr; exacts [h5 a, h3 a]
      _ = _ := by field_simp
  have h7 : greenFunction A z - diagonal m =
      greenFunction A z + diagonal (fun _ ↦ z⁻¹) - diagonal (fun a ↦ m a + z⁻¹) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  refine (norm_dotProduct_mulVec_le_l2_opNorm _ x.property y.property).trans ?_
  rw [h7, add_div]
  exact (norm_sub_le _ _).trans (add_le_add h2 h6)

end Deterministic

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C : ℝ} {μ : ℕ → ℝ} {w v : ∀ i, n i → ℂ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ)⁻¹ ≤ (z i).im) (hR : ∀ i, 2 * √C + 2 ≤ ‖z i‖)
  (hw : ∀ i, ∑ a, ‖w i a‖ ^ 2 ≤ 1) (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 ≤ 1)

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
include hz in
/-- Positive heights. -/
@[blueprint "lem:im-pos-of-inv-dimension"
  (title := /-- Positive heights -/)
  (statement := /-- If $N\ge1$ and $\operatorname{Im}z\ge\frac1N$, then $\operatorname{Im}z>0$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem im_pos_of_inv_card_le [∀ i, Nonempty (n i)] (i : ι) : 0 < (z i).im :=
  (inv_pos.2 (by exact_mod_cast Fintype.card_pos (α := n i))).trans_le (hz i)

include hW hC hμ hz hR hw hv in
/-- The law for `‖z‖ ≤ √N`, by one integration by parts. -/
@[blueprint "lem:iso-large-moderate"
  (title := /-- Large parameters up to the root of the dimension -/)
  (statement := /-- Consider a family of random matrices $H$ as in \cref{def:wigner-type} of dimension $N\ge1$ with variances at most $\frac CN$ and uniform relative moment bounds, \cref{def:relative-moment-bounds}. Let $\operatorname{Im}z\ge\frac1N$ and $2\sqrt C+2\le|z|\le\sqrt N$, and let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix. Then $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\prec\frac1{\sqrt N|z|}$ for deterministic $w,v$ of norm at most one, \cref{def:stoch-dominated}. -/)
  (proof := /-- Let $\kappa=2\sqrt C+2$. By \cref{thm:norm-constant,lem:green-norm-large-parameter} $\|G\|\le\frac\kappa{|z|}$ with overwhelming probability. So all forms of $G$ are at most $X=\frac\kappa{|z|}$, \cref{lem:unit-form-opnorm}, and the imaginary parts of the diagonal ones at most $Y=\operatorname{Im}z\,X^2$, \cref{lem:unit-form-im-opnorm,lem:stoch-dominated-of-likely}. The diagonal entries of $G-\operatorname{diag}m$ are $\prec\frac1{\sqrt N|z|}$ by \cref{thm:local-law-large-parameter}, and $|m_a|\le1$ by \cref{lem:matrix-stability-away}. Apply \cref{prop:iso-step} with $\varphi=\frac X{\sqrt N}$; its condition $\varphi\ge N^{-2}$ holds since $|z|\le\sqrt N$. The equation for $m$ is \cref{lem:qve-solution-matrix}. Constants are absorbed, \cref{lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "lemma")]
private theorem stochDominated_isotropic_of_le_sqrt [∀ i, Nonempty (n i)]
    (hzN : ∀ i, ‖z i‖ ≤ √(Fintype.card (n i))) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) *ᵥ v i‖)
      fun i _ ↦ (√(Fintype.card (n i)) * ‖z i‖)⁻¹ := by
  have hz0 := im_pos_of_inv_card_le hz
  obtain ⟨_, _, _, _, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  have hm1 (i : ι) := (hst (varianceMatrix_nonneg _ _) (hC i) (hW i).varianceMatrix_comm (hz0 i)
    (by linarith [hR i])).norm_solution_le
  set κ := 2 * √C + 1 + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith [Real.sqrt_nonneg C]
  have hzκ (i : ι) : κ ≤ ‖z i‖ := by linarith [hR i]
  have hzp (i : ι) : 0 < ‖z i‖ := by linarith [hzκ i]
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  have hnorm := overwhelminglyLikely_norm_le_two_mul_sqrt_add hW hC hμ one_pos
  have hG : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ‖greenFunction (H i ω) (z i)‖ ≤ κ / ‖z i‖} := hnorm.mono fun i ω hω ↦
    ((hW i).isHermitian ω).norm_greenFunction_le_div (hz0 i).ne' (by positivity) hω (hzκ i)
  have hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1) q.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1)) * ‖z q.1‖)⁻¹ := fun ε hε ↦
    ((overwhelminglyLikely_localLaw_of_le_norm hW hC hμ (w := fun _ _ ↦ 0) (by simp) hz0 hR
      hε).comp Sigma.fst).mono fun q ω hω ↦ by simpa using hω.1 q.2 q.2
  have h := stochDominated_isotropic_step (z := z) (X := fun i ↦ κ / ‖z i‖)
    (Y := fun i ↦ (z i).im * (κ / ‖z i‖) ^ 2) (Ψ := fun i ↦ (√(Fintype.card (n i)) * ‖z i‖)⁻¹)
    (φ := fun i ↦ κ / ‖z i‖ / √(Fintype.card (n i))) hW hC hμ
    (fun i a ↦ by simpa using (QVE.solution_toKernel_spec (varianceMatrix_nonneg (H i) (P i)) 0
      (hz0 i) a).1) hm1 hw hv
    (fun i ↦ by positivity) (fun i ↦ by positivity) (fun i ↦ by positivity) (.of_forall hz)
    (.of_forall fun i ↦ ((div_le_one (hzp i)).2 (hzκ i)).trans
      (Real.one_le_rpow (hN i) (by norm_num)))
    (.of_forall fun i ↦ ?_)
    (.of_forall fun i ↦ by rw [div_pow _ (√_), Real.sq_sqrt (by positivity)])
    (.of_forall fun i ↦ by
      rw [div_pow _ (√_), Real.sq_sqrt (by positivity)]
      have := hN i
      exact (by field_simp : _ = _).le)
    (.of_overwhelminglyLikely ((hG.comp Sigma.fst).mono fun q ω hω ↦
      (norm_dotProduct_mulVec_le_l2_opNorm _ q.snd.fst.property q.snd.snd.property).trans hω)
        fun q ω ↦ by positivity)
    (.of_overwhelminglyLikely ((hG.comp Sigma.fst).mono fun q ω hω ↦
      (im_form_le ((hW q.1).isHermitian ω) (hz0 q.1) q.2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (hz0 q.1).le))
      fun q ω ↦ mul_nonneg (hz0 q.1).le (sq_nonneg _)) hΨ
  · refine (h.mono_const (c := 8 * κ) (by positivity) (fun i ω ↦ by positivity)
      fun i ω ↦ ?_).mono (fun i ω ↦ by rw [sub_mulVec, dotProduct_sub]) fun i ω ↦ le_rfl
    have h1 : κ / ‖z i‖ ≤ 1 := (div_le_one (hzp i)).2 (hzκ i)
    calc _ ≤ (1 + 1) ^ 2 * (κ / ‖z i‖ / √(Fintype.card (n i)) +
          1 * (√(Fintype.card (n i)) * ‖z i‖)⁻¹) := by gcongr
      _ = 4 * (κ + 1) * (√(Fintype.card (n i)) * ‖z i‖)⁻¹ := by
          have := hzp i
          have := hN i
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h1 := hN i
    have h2 := hzp i
    have h3 : √(Fintype.card (n i)) * ‖z i‖ ≤ (Fintype.card (n i) : ℝ) ^ 2 := by
      calc _ ≤ √(Fintype.card (n i)) * √(Fintype.card (n i)) := by gcongr; exact hzN i
        _ = Fintype.card (n i) := Real.mul_self_sqrt (by positivity)
        _ ≤ _ := by nlinarith
    calc ((Fintype.card (n i) : ℝ) ^ 2)⁻¹ ≤ (√(Fintype.card (n i)) * ‖z i‖)⁻¹ :=
          inv_anti₀ (by positivity) h3
      _ = 1 / ‖z i‖ / √(Fintype.card (n i)) := by field_simp
      _ ≤ _ := by gcongr

include hW hC hμ hz hR hw hv in
/-- The law for `‖z‖ ≥ √N`, from the expansion of the Green function at infinity. -/
@[blueprint "lem:iso-large-extreme"
  (title := /-- Parameters above the root of the dimension -/)
  (statement := /-- The statement of \cref{lem:iso-large-moderate} also holds for $|z|\ge2\sqrt C+2$ with $|z|\ge\sqrt N$ in place of $|z|\le\sqrt N$. -/)
  (proof := /-- By \cref{thm:norm-constant,lem:iso-expansion-at-infinity,lem:qve-solution-matrix,lem:matrix-stability-away} and since $C\ge0$, \cref{lem:flat-row-sum}, the form is at most a constant times $|z|^{-2}\le\frac1{\sqrt N|z|}$ with overwhelming probability. Apply \cref{lem:stoch-dominated-of-likely,lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "lemma")]
private theorem stochDominated_isotropic_of_sqrt_le [∀ i, Nonempty (n i)]
    (hzN : ∀ i, √(Fintype.card (n i)) ≤ ‖z i‖) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) *ᵥ v i‖)
      fun i _ ↦ (√(Fintype.card (n i)) * ‖z i‖)⁻¹ := by
  have hz0 := im_pos_of_inv_card_le hz
  obtain ⟨_, _, _, _, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  set D := (2 * √C + 1 + 1) ^ 2 + |C| * (1 + |C|)
  have hD : 0 ≤ D := by positivity
  refine (StochDominated.of_overwhelminglyLikely
    (Y := fun i _ ↦ D * (√(Fintype.card (n i)) * ‖z i‖)⁻¹)
    ((overwhelminglyLikely_norm_le_two_mul_sqrt_add hW hC hμ one_pos).mono fun i ω hω ↦ ?_)
      fun i ω ↦ by positivity).mono_const hD (fun i ω ↦ by positivity) fun i ω ↦ le_rfl
  have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  have hs := varianceMatrix_nonneg (H i) (P i)
  have hC0 : 0 ≤ C := (sum_nonneg fun c _ ↦ hs _ c).trans ((hC i).sum_le (Classical.arbitrary _))
  have hm1 := (hst hs (hC i) (hW i).varianceMatrix_comm (hz0 i)
    (by linarith [hR i])).norm_solution_le
  refine (norm_form_sub_le ((hW i).isHermitian ω) (hz0 i) (by positivity) hω
    (by linarith [hR i]) hs (hC i)
    (fun a ↦ by simpa using (QVE.solution_toKernel_spec (varianceMatrix_nonneg (H i) (P i)) 0
      (hz0 i) a).1) hm1 hC0
    ⟨w i, hw i⟩ ⟨v i, hv i⟩).trans ?_
  simp only [D, abs_of_nonneg hC0]
  rw [div_eq_mul_inv]
  have := hzN i
  have h1 : 0 < √(Fintype.card (n i) : ℝ) := Real.sqrt_pos.2 hN
  have h2 : 0 < ‖z i‖ := by linarith [hR i, Real.sqrt_nonneg C]
  rw [sq ‖z i‖]
  gcongr

include hW hC hμ hz hR hw hv in
/-- **The isotropic local law for large spectral parameters.** Consider Wigner-type matrices of
dimension `N` with variances at most `C / N` and uniform relative moment bounds, spectral parameters
with `Im z ≥ 1 / N` and `‖z‖ ≥ 2 √C + 2`, and deterministic vectors `w`, `v` of norm at most one.
Then `|⟨w, (G - diag m) v⟩|` is stochastically dominated by `1 / (√N ‖z‖)`. There is no upper limit
for `‖z‖`. -/
@[blueprint "thm:isotropic-large-parameter"
  (title := /-- The isotropic local law for large spectral parameters -/)
  (statement := /-- Consider a family of random matrices $H$ as in \cref{def:wigner-type} of dimension $N\ge1$ with variances at most $\frac CN$, \cref{def:flat}, and uniform relative moment bounds, \cref{def:relative-moment-bounds}. Let $\operatorname{Im}z\ge\frac1N$ and $|z|\ge2\sqrt C+2$, and let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix. Then $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\prec\frac1{\sqrt N|z|}$ for deterministic vectors $w,v$ of norm at most one, \cref{def:stoch-dominated}. There is no upper limit for $|z|$. -/)
  (proof := /-- Split the family, \cref{lem:stoch-dominated-split}, and apply \cref{lem:iso-large-moderate,lem:iso-large-extreme}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_isotropic_of_le_norm [∀ i, Nonempty (n i)] :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) *ᵥ v i‖)
      fun i _ ↦ (√(Fintype.card (n i)) * ‖z i‖)⁻¹ := by
  refine .of_subtype (fun i ↦ ‖z i‖ ≤ √(Fintype.card (n i))) ?_ ?_
  · exact stochDominated_isotropic_of_le_sqrt
      (ι := {i // ‖z i‖ ≤ √(Fintype.card (n i))}) (fun i ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i)
      (fun i ↦ hz i) (fun i ↦ hR i) (fun i ↦ hw i) (fun i ↦ hv i) fun i ↦ i.property
  · exact stochDominated_isotropic_of_sqrt_le
      (ι := {i // ¬‖z i‖ ≤ √(Fintype.card (n i))}) (fun i ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i)
      (fun i ↦ hz i) (fun i ↦ hR i) (fun i ↦ hw i) (fun i ↦ hv i) fun i ↦ (not_le.1 i.property).le

end Family

end RandomMatrix

end
