/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ProbLib.QVE.Boundedness.Indecomposable
public import ProbLib.QVE.Measure

import Architect
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Analysis.Stieltjes.Holder
import ProbLib.Operator.ContractiveGap
import ProbLib.Operator.Perron
import ProbLib.QVE.Basic
import ProbLib.QVE.Boundedness.Strip
import ProbLib.QVE.Bounds
import ProbLib.QVE.ScaledKernel
import ProbLib.QVE.Stability

/-!
# Hölder regularity of the mean

An L² bound above a set of energies controls the reciprocal of the solution on bounded disks.
When the mean imaginary part exceeds `q`, primitivity bounds the solution by a multiple of
`1 / q` and separates its phase from the real axis by a multiple of `q`. The inverse for a
pair of solutions costs six powers of `1 / q`, and passing to pointwise differences costs
four more. The mean is a Stieltjes transform. At distances below both heights, twice either
mean imaginary part bounds the full increment. This handles the case where one mean
imaginary part is small and gives exponent `1 / 11` by vertical translation.

## Main statements

* `QVE.exists_forall_holderOnWith_resolventTransform_densityOfStates` gives the estimate
  for the complex mean above the given set and on the region (7.1).
* `QVE.exists_forall_densityOfStates_eq_withDensity_add_dirac` gives an even density away
  from zero for zero shift.
* `QVE.exists_forall_densityOfStates_eq_withDensity_of_block` gives an even density on the
  whole line under block full indecomposability.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 7.1 (i), and Corollary 7.4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal Topology ComplexConjugate

universe u

namespace QVE

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {a : X → ℝ} {M P : ℝ≥0} {ρ : ℝ≥0∞} {L : ℕ} {c s q : ℝ}

/-! ### Stability for a pair of solutions -/

/-- Bound the inverse for the geometric mean scaling, keeping the row bound quadratic. -/
@[blueprint "lem:qve-mean-inverse"
  (title := /-- Inverse for the geometric mean scaling -/)
  (statement := /-- For a profile $S$ as in \cref{def:qve-profile,def:kernel-uniformly-primitive} with parameters $M,\rho,L$, let $|m_i|\le P$ for two solutions of \cref{def:qve-solution} in the upper half-plane with the same shift. Suppose $0<c\le r=\sqrt{|m_1||m_2|}\le P$ and let $d$ be measurable with $|d|=1$. If $|1-d|\ge s>0$, then $D-T_{S^{(r)}}$ is invertible with inverse norm at most $10L(P^2M)^2/((c^{2L}\rho)^3(s^2/4))$. -/)
  (proof := /-- By \cref{lem:scaled-kernel-profile,lem:scaled-kernel-primitive,lem:pair-contraction,lem:qve-solution-bounded-solution,lem:qve-bounded-superharmonic} the scaled profile gives a primitive contraction. Use \cref{thm:perron-kernel,lem:unimodular-average,lem:contractive-kernel-inverse}. -/)
  (latexEnv := "lemma")]
private theorem pair_inverse (hS : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) {z w : ℂ} {m g : X → ℂ}
    (hm : IsSolution (profileKernel π S) a z m) (hg : IsSolution (profileKernel π S) a w g)
    (hz : 0 < z.im) (hw : 0 < w.im) (hmP : ∀ x, ‖m x‖ ≤ P) (hgP : ∀ x, ‖g x‖ ≤ P)
    {r : X → ℝ} (hr : Measurable r) (hc : 0 < c) (hcr : ∀ x, c ≤ r x)
    (hrP : ∀ x, r x ≤ P) (hrg : ∀ x, r x ^ 2 = ‖m x‖ * ‖g x‖)
    {d : X → ℂ} (hd : Measurable d) (hd₁ : ∀ x, ‖d x‖ = 1)
    (hs : 0 < s) (hds : ∀ x, s ≤ ‖1 - d x‖) :
    IsUnit (mulOperator π d - integralOperator ℂ π (scaledKernel S r)) ∧
      ‖Ring.inverse (mulOperator π d - integralOperator ℂ π (scaledKernel S r))‖ ≤
        10 / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ 2) * (s ^ 2 / 4)) := by
  have := hS.isFiniteKernel
  have hr₀ (x) := hc.trans_le (hcr x)
  have hF := hS.scaledKernel hr (fun x ↦ (hr₀ x).le) hrP
  have hprim := hS.isUniformlyPrimitive_scaledKernel hp hr hc hcr hrP
  have hT := norm_integralOperator_pair_le_one hS hm.measurable hg.measurable
    ⟨P, fun x ↦ ⟨hmP x, hgP x⟩⟩ hm.im_pos hg.im_pos (le_refl 0)
    (hm.isBoundedSolution hz hmP).norm_sq_mul_integral_im_le
    (fun x ↦ by simpa using (hg.isBoundedSolution hw hgP).norm_sq_mul_integral_im_le x)
    hr hr₀ hrP (by simpa using hrg)
  obtain ⟨f, hfm, hf₀, hf₁, hkf, -⟩ := hF.exists_perron_eigenfunction hF.nonneg hF.symm hprim
  have hsep := le_norm_one_sub_mul_integral hd hd₁ hs hds hfm hf₁ (norm_nonneg _) hT
  simpa only [NNReal.coe_mul, NNReal.coe_pow] using
    hF.norm_inverse_le_of_contraction hF.nonneg hF.symm hprim hfm hf₀ hf₁ hkf hT hd hd₁
      (by positivity) hsep

/-- Compare two solutions with a common lower and upper bound and separated phases. -/
@[blueprint "lem:qve-mean-pair"
  (title := /-- Pointwise difference with explicit scale dependence -/)
  (statement := /-- In the setting of \cref{lem:qve-mean-inverse}, assume $c\le |m_i|\le P$ and $\operatorname{Im}m_1/|m_1|+\operatorname{Im}m_2/|m_2|\ge s$. Then $|m_2-m_1|\le(1+P^2MK)P^2|z_2-z_1|$ with $K$ the inverse bound there. -/)
  (proof := /-- Use \cref{lem:phase-norm,lem:phase-separation,lem:qve-mean-inverse} with $d=r^2/(m_1m_2)$. By \cref{lem:qve-difference,lem:scaled-kernel-rotated}, the equation for $(m_2-m_1)/r$ has right side $r(z_2-z_1)$. Apply \cref{lem:scaled-kernel-profile,thm:resolvent-sup-bound}. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_of_phase (hS : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) {z w : ℂ} {m g : X → ℂ}
    (hm : IsSolution (profileKernel π S) a z m) (hg : IsSolution (profileKernel π S) a w g)
    (hz : 0 < z.im) (hw : 0 < w.im) (hc : 0 < c) (hs : 0 < s)
    (hcm : ∀ x, c ≤ ‖m x‖) (hcg : ∀ x, c ≤ ‖g x‖)
    (hmP : ∀ x, ‖m x‖ ≤ P) (hgP : ∀ x, ‖g x‖ ≤ P)
    (hsep : ∀ x, s ≤ (m x).im / ‖m x‖ + (g x).im / ‖g x‖) (x : X) :
    ‖g x - m x‖ ≤ (1 + (P : ℝ) ^ 2 * M *
      (10 / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ 2) * (s ^ 2 / 4)))) *
      (P * ‖w - z‖) * P := by
  have := hS.isFiniteKernel
  let r := fun x ↦ √(‖m x‖ * ‖g x‖)
  have hr : Measurable r := (hm.measurable.norm.mul hg.measurable.norm).sqrt
  have hcr (x) : c ≤ r x := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul (hcm x) (hcg x) hc.le (norm_nonneg _))
  have hrP (x) : r x ≤ P := Real.sqrt_le_iff.2 ⟨P.coe_nonneg, by
    rw [sq]; exact mul_le_mul (hmP x) (hgP x) (norm_nonneg _) P.coe_nonneg⟩
  have hr₀ (x) := hc.trans_le (hcr x)
  have hrg (x) : r x ^ 2 = ‖m x‖ * ‖g x‖ := Real.sq_sqrt (by positivity)
  let d : X → ℂ := fun x ↦ (‖m x‖ * ‖g x‖ : ℝ) / (m x * g x)
  have hd : Measurable d := (Complex.measurable_ofReal.comp
    (hm.measurable.norm.mul hg.measurable.norm)).div (hm.measurable.mul hg.measurable)
  have nm := hm.isPerturbedSolution.ne_zero
  have ng := hg.isPerturbedSolution.ne_zero
  have hd₁ (x) : ‖d x‖ = 1 := norm_phase (nm x) (ng x)
  obtain ⟨hu, hK⟩ := pair_inverse hS hp hm hg hz hw hmP hgP hr hc hcr hrP hrg hd hd₁ hs
    fun x ↦ (hsep x).trans (im_div_norm_add_le (nm x) (ng x))
  let y := fun x ↦ (g x - m x) / (r x : ℂ)
  have hy : MemLp y 2 π := by
    refine .of_bound ((hg.measurable.sub hm.measurable).div
      (Complex.measurable_ofReal.comp hr)).aestronglyMeasurable ((P + P : ℝ) / c)
      (.of_forall fun x ↦ ?_)
    rw [norm_div, norm_real, Real.norm_of_nonneg (hr₀ x).le]
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add (hgP x) (hmP x)))
      hc (hcr x)
  have he (x) : d x * y x - integralTransform π (scaledKernel S r) y x = r x * (w - z) := by
    have h := hS.mul_div_sub_integralTransform_eq (fun x ↦ (hr₀ x).ne')
      (fun x ↦ g x - m x) (nm x) (ng x) (δ := 0) (by simpa using hrg x)
    simpa only [hm.isPerturbedSolution.sub_div_sub_eq hg.isPerturbedSolution,
      Pi.zero_apply, sub_zero, add_zero, one_mul, ofReal_zero, zero_mul] using h
  have hF := hS.scaledKernel hr (fun x ↦ (hr₀ x).le) hrP
  have hb := hF.norm_le_of_sub_integralTransform_eq hd ⟨1, fun x ↦ (hd₁ x).le⟩ one_pos
    (fun x ↦ (hd₁ x).ge) hu hK (W := P * ‖w - z‖) (fun x ↦ by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hr₀ x).le]; gcongr; exact hrP x) hy he x
  rw [norm_div, norm_real, Real.norm_of_nonneg (hr₀ x).le, div_le_iff₀ (hr₀ x), div_one] at hb
  push_cast at hb
  exact hb.trans (by gcongr; exact hrP x)

/-! ### Dependence on the mean imaginary part -/

/-- Above level `q`, the modulus costs one inverse power of `q` and the phase gains one power. -/
@[blueprint "lem:qve-mean-phase"
  (title := /-- Modulus and phase above a mean level -/)
  (statement := /-- Suppose $m$ is a bounded solution of \cref{def:qve-bounded-solution} for a primitive profile with $|m|\ge c>0$ and $\int\operatorname{Im}m\ge q>0$. For $b=c^{2(L-1)}\rho$ one has $|m|\le b^{-1}/q$ and $\operatorname{Im}m/|m|\ge cbq$. -/)
  (proof := /-- Use \cref{lem:qve-norm-mul-average-le,lem:qve-im-harnack,lem:qve-bounded-im} and $\operatorname{Im}z\ge0$. -/)
  (latexEnv := "lemma")]
private theorem bounds_of_le_mean (hS : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) {z : ℂ} {m : X → ℂ} {Φ : ℝ}
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hc : 0 < c)
    (hcm : ∀ x, c ≤ ‖m x‖) (hq : 0 < q) (hr : q ≤ ∫ y, (m y).im ∂π) (x : X) :
    let b := (c ^ 2) ^ (L - 1) * ρ.toReal
    ‖m x‖ ≤ b⁻¹ / q ∧ c * b * q ≤ (m x).im / ‖m x‖ := by
  have := hS.isFiniteKernel
  have hρ := hp.toReal_pos
  intro b
  have hb : 0 < b := by positivity
  have hlow : b * q ≤ (c ^ 2) ^ (L - 1) * (ρ.toReal * ∫ y, (m y).im ∂π) := by
    unfold b
    rw [mul_assoc]
    gcongr
  constructor
  · rw [div_eq_mul_inv, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans
      (hm.norm_mul_integral_im_le_one hp hc.le hcm x)
  · have hκ := hlow.trans (hm.pow_mul_integral_im_le hp hc.le hcm x).1
    rw [le_div_iff₀ (hc.trans_le (hcm x)), hm.im_eq]
    calc c * b * q * ‖m x‖ = c * ‖m x‖ * (b * q) := by ring
      _ ≤ ‖m x‖ ^ 2 * (z.im + ∫ y, (m y).im ∂profileKernel π S x) := by
        rw [sq]
        exact mul_le_mul (by gcongr; exact hcm x)
          (hκ.trans (le_add_of_nonneg_left hm.im_param_nonneg)) (by positivity) (by positivity)

/-- At distance at most the eleventh power of the level, the difference is linear in the level. -/
@[blueprint "lem:qve-mean-level-constant"
  (title := /-- Balancing the powers in the difference bound -/)
  (statement := /-- Write $F(P,s,e)=(1+P^2M\cdot10/((A/(L(P^2M)^2))(s^2/4)))P^2e$. For $D,M,A\ge0$, $0<q\le1$, $L\in\mathbb N$ and $e\le q^{11}$ we have $F(D/q,Hq,e)\le qF(D,H,1)$, with division by zero read as zero. -/)
  (proof := /-- After multiplication the two terms contain $q^9$ and $q$, respectively. -/)
  (latexEnv := "lemma")]
private theorem pair_bound_at_level {D H A e : ℝ} (hD : 0 ≤ D) (hq : 0 < q) (hq₁ : q ≤ 1)
    (he : e ≤ q ^ 11) (M : ℝ≥0) (L : ℕ) (hA : 0 ≤ A) :
    (1 + (D / q) ^ 2 * M * (10 / (A / (L * ((D / q) ^ 2 * M) ^ 2) * ((H * q) ^ 2 / 4)))) *
        (D / q * e) * (D / q) ≤
      (1 + D ^ 2 * M * (10 / (A / (L * (D ^ 2 * M) ^ 2) * (H ^ 2 / 4)))) * D ^ 2 * q := by
  calc
    _ ≤ (1 + (D / q) ^ 2 * M *
        (10 / (A / (L * ((D / q) ^ 2 * M) ^ 2) * ((H * q) ^ 2 / 4)))) *
        (D / q * q ^ 11) * (D / q) := by gcongr
    _ = (q ^ 8 + D ^ 2 * M * (10 / (A / (L * (D ^ 2 * M) ^ 2) * (H ^ 2 / 4)))) *
        D ^ 2 * q := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow, inv_pow]
      field_simp
    _ ≤ _ := by gcongr; exact pow_le_one₀ hq.le hq₁

/-- A two-point estimate on a bounded disk using only a common square mean bound. -/
@[blueprint "lem:qve-mean-disk"
  (title := /-- Stability above a level in a bounded disk -/)
  (statement := /-- For $R,\Lambda>0$, $B\ge0$ and fixed $M,\rho,L$ there is $K\ge0$ such that two solutions for the same primitive profile and common shift $|a|\le B$ in $|z|\le R$, each with $L^2$ norm at most $\Lambda$ and mean imaginary part at least $0<q\le1$, differ pointwise by at most $Kq$ when the parameters are at distance at most $q^{11}$. -/)
  (proof := /-- By \cref{lem:qve-solution-bounded-solution,lem:qve-inverse-norm} the modulus is at least $c=(R+B+M\Lambda)^{-1}$. Insert \cref{lem:qve-mean-phase} into \cref{lem:qve-mean-pair} and use \cref{lem:qve-mean-level-constant}. -/)
  (latexEnv := "lemma")]
private theorem exists_disk_bound (M : ℝ≥0) (ρ : ℝ≥0∞) (L : ℕ) {B R Λ : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hΛ : 0 < Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z w : ℂ} {m g : X → ℂ} {q : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ B) →
      IsSolution (profileKernel π S) a z m → IsSolution (profileKernel π S) a w g →
      0 < z.im → 0 < w.im → ‖z‖ ≤ R → ‖w‖ ≤ R →
      (eLpNorm m 2 π).toReal ≤ Λ → (eLpNorm g 2 π).toReal ≤ Λ →
      0 < q → q ≤ 1 → ‖w - z‖ ≤ q ^ 11 →
      q ≤ ∫ x, (m x).im ∂π → q ≤ ∫ x, (g x).im ∂π → ∀ x, ‖g x - m x‖ ≤ K * q := by
  let c := (R + B + M * Λ)⁻¹
  let b := (c ^ 2) ^ (L - 1) * ρ.toReal
  let D := b⁻¹
  let A := ((c ^ 2) ^ L * ρ.toReal) ^ 3
  have hc : 0 < c := by positivity
  refine ⟨(1 + D ^ 2 * M * (10 / (A / (L * (D ^ 2 * M) ^ 2) * ((c * b) ^ 2 / 4)))) *
    D ^ 2, by positivity, ?_⟩
  intro X _ π _ S a z w m g q hS hp ha hm hg hz hw hzR hwR hmΛ hgΛ hq hq₁ he hr ht x
  have := hS.isFiniteKernel
  have hρ := hp.toReal_pos
  have lower {u : ℂ} {v : X → ℂ} {Φ : ℝ} (hv : IsBoundedSolution (profileKernel π S) a Φ u v)
      (hu : ‖u‖ ≤ R) (hvΛ : (eLpNorm v 2 π).toReal ≤ Λ) (x : X) : c ≤ ‖v x‖ := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < R + B + M * Λ)).2
    refine (hv.norm_mul_bounds hS ha hvΛ x).1.trans ?_
    gcongr
  obtain ⟨_, hm'⟩ := hm.bounded
  obtain ⟨_, hg'⟩ := hg.bounded
  have hcm := lower (hm.isBoundedSolution hz hm') hzR hmΛ
  have hcg := lower (hg.isBoundedSolution hw hg') hwR hgΛ
  have bm := bounds_of_le_mean hS hp (hm.isBoundedSolution hz hm') hc hcm hq hr
  have bg := bounds_of_le_mean hS hp (hg.isBoundedSolution hw hg') hc hcg hq ht
  let P : ℝ≥0 := ⟨D / q, by positivity⟩
  exact (norm_sub_le_of_phase (P := P) hS hp hm hg hz hw hc (s := c * b * q)
    (by positivity) hcm hcg (fun x ↦ (bm x).1) (fun x ↦ (bg x).1)
    (fun x ↦ (bm x).2.trans (le_add_of_nonneg_right
      (div_nonneg (hg.im_pos x).le (norm_nonneg _)))) x).trans
    (pair_bound_at_level (D := D) (H := c * b) (A := A) (by positivity) hq hq₁ he M L
      (by positivity))

/-- The estimate holds without a disk restriction since both solutions are small at large parameters. -/
@[blueprint "lem:qve-mean-level"
  (title := /-- Stability above a level without a disk restriction -/)
  (statement := /-- For each $\Lambda>0$, $B\ge0$ and $M,\rho,L$ the conclusion of \cref{lem:qve-mean-disk} holds without the bounds on the spectral parameters. -/)
  (proof := /-- Take $R=2+B+M\Lambda$ in \cref{lem:qve-mean-disk}. If either parameter lies outside the disk, both have modulus at least $1+B+M\Lambda$. By \cref{lem:qve-inverse-norm,lem:qve-solution-bounded-solution} both solutions are bounded by one. Apply \cref{thm:qve-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem exists_level_bound (M : ℝ≥0) (ρ : ℝ≥0∞) (L : ℕ) {B Λ : ℝ}
    (hB : 0 ≤ B) (hΛ : 0 < Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z w : ℂ} {m g : X → ℂ} {q : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ B) →
      IsSolution (profileKernel π S) a z m → IsSolution (profileKernel π S) a w g →
      0 < z.im → 0 < w.im → (eLpNorm m 2 π).toReal ≤ Λ → (eLpNorm g 2 π).toReal ≤ Λ →
      0 < q → q ≤ 1 → ‖w - z‖ ≤ q ^ 11 →
      q ≤ ∫ x, (m x).im ∂π → q ≤ ∫ x, (g x).im ∂π → ∀ x, ‖g x - m x‖ ≤ K * q := by
  obtain ⟨K, hK, hnear⟩ := exists_disk_bound.{u} M ρ L (R := 2 + B + M * Λ) hB (by positivity) hΛ
  obtain ⟨C, hC, hfar⟩ := exists_forall_norm_sub_le_of_isBoundedSolution.{u} M B 1 ρ L
  refine ⟨max K C, hK.trans (le_max_left _ _), ?_⟩
  intro X _ π _ S a z w m g q hS hp ha hm hg hz hw hmΛ hgΛ hq hq₁ he hr ht x
  by_cases h : ‖z‖ ≤ 2 + B + M * Λ ∧ ‖w‖ ≤ 2 + B + M * Λ
  · exact (hnear hS hp ha hm hg hz hw h.1 h.2 hmΛ hgΛ hq hq₁ he hr ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
  have hd := abs_le.mp ((abs_norm_sub_norm_le w z).trans (he.trans (pow_le_one₀ hq.le hq₁)))
  have small {v : X → ℂ} {u : ℂ} (hv : IsSolution (profileKernel π S) a u v) (hu : 0 < u.im)
      (hvΛ : (eLpNorm v 2 π).toReal ≤ Λ) (hu' : 1 + B + M * Λ ≤ ‖u‖) :
      IsBoundedSolution (profileKernel π S) a 1 u v := by
    obtain ⟨_, hb⟩ := hv.bounded
    refine hv.isBoundedSolution hu fun y ↦ le_trans ?_
      ((hv.isBoundedSolution hu hb).norm_mul_bounds hS ha hvΛ y).2
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  have hz' : 1 + B + M * Λ ≤ ‖z‖ := by by_contra!; apply h; constructor <;> linarith
  have hw' : 1 + B + M * Λ ≤ ‖w‖ := by by_contra!; apply h; constructor <;> linarith
  have hb := hfar hS hp ha (small hm hz hmΛ hz') (small hg hw hgΛ hw')
    (hq.trans_le hr) (hq.trans_le ht) x
  refine hb.trans ?_
  calc _ ≤ C / q ^ 2 * q ^ 3 := by
          have hs := hr.trans (le_add_of_nonneg_right (hq.le.trans ht))
          have hpow : ‖w - z‖ ≤ q ^ 3 := he.trans
            (pow_le_pow_of_le_one hq.le hq₁ (by decide))
          gcongr
    _ = C * q := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le

/-! ### The transform of the density of states -/

/-- An L² bound on an upward closed region gives Hölder continuity of the complex mean. -/
@[blueprint "lem:qve-mean-holder-upward"
  (title := /-- The complex mean on an upward closed region -/)
  (statement := /-- Fix $M,A,\rho,L$ and $B>0$. For profiles as in \cref{def:qve-profile,def:kernel-uniformly-primitive} and measurable $|a|\le A$, suppose the solution of \cref{def:qve-the-solution} satisfies $\|m(z)\|_2\le B$ on an upward closed $D\subseteq\mathbb H$. The transform of \cref{def:density-of-states} is uniformly $1/11$-Hölder there. -/)
  (proof := /-- By \cref{thm:density-of-states-transform,lem:qve-mean-transform} the transform is the complex mean and its imaginary part is at most $B$ by $L^2\subseteq L^1$. Average \cref{lem:qve-mean-level} for the solutions of \cref{thm:qve-solution-spec} and use \cref{lem:stieltjes-holder-superlevel}. -/)
  (latexEnv := "lemma")]
private theorem exists_mean_holder_of_upward_closed (M : ℝ≥0) (A : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {D : Set ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      (∀ z ∈ D, ∀ t : ℝ, 0 ≤ t → z + t * I ∈ D) →
      (∀ z ∈ D, 0 < z.im ∧ eLpNorm (solution (profileKernel π S) a z) 2 π ≤ ENNReal.ofReal B) →
      HolderOnWith C (1 / 11) (resolventTransform (densityOfStates (profileKernel π S) a π)) D := by
  obtain ⟨K, -, h⟩ := exists_level_bound.{u} M ρ L (abs_nonneg A) hB
  obtain ⟨C, hC⟩ := exists_forall_holderOnWith_resolventTransform_of_superlevel
    (n := 11) (by decide) B K
  refine ⟨C, ?_⟩
  intro X _ π _ S a D hS hp ham ha hup hb
  have := hS.isFiniteKernel
  refine hC (fun z hz ↦ (hb z hz).1) hup ?_ ?_
  · intro z hz
    refine (im_le_norm _).trans ?_
    rw [resolventTransform_densityOfStates ham π (hb z hz).1]
    apply (ENNReal.ofReal_le_ofReal_iff hB.le).1
    rw [ofReal_norm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans
      ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (hb z hz).2))
  · intro z hz w hw q hq hq₁ hd hr ht
    obtain ⟨hz₀, hmB⟩ := hb z hz
    obtain ⟨hw₀, hgB⟩ := hb w hw
    have hm := isSolution_solution (profileKernel π S) ham hz₀
    have hg := isSolution_solution (profileKernel π S) ham hw₀
    rw [im_resolventTransform_densityOfStates ham π hz₀] at hr
    rw [im_resolventTransform_densityOfStates ham π hw₀] at ht
    have hsub := h hS hp (fun x ↦ (ha x).trans (le_abs_self A)) hg hm hw₀ hz₀
      (ENNReal.toReal_le_of_le_ofReal hB.le hgB) (ENNReal.toReal_le_of_le_ofReal hB.le hmB)
      hq hq₁ hd ht hr
    rw [resolventTransform_densityOfStates ham π hz₀, resolventTransform_densityOfStates ham π hw₀,
      ← integral_sub (hm.isPerturbedSolution.integrable π) (hg.isPerturbedSolution.integrable π)]
    simpa using norm_integral_le_of_norm_le_const (μ := π) (.of_forall hsub)

/-- **Proposition 7.1 (i).** An L² bound above any set of energies gives the complex mean
Hölder exponent `1 / 11` on the union of the vertical strip and (7.1). The paper gives `1 / 13`.
For the strip alone take `ε = 1`. -/
@[blueprint "prop:qve-mean-holder"
  (title := /-- Hölder continuity of the complex mean -/)
  (statement := /-- Fix $M,A,\Lambda,\rho,L$ and $\varepsilon>0$. For profiles as in \cref{def:qve-profile,def:kernel-uniformly-primitive} and measurable $|a|\le A$, assume the solution of \cref{def:qve-the-solution} satisfies $\|m(z)\|_2\le\max(0,\Lambda)$ above $J\subseteq\mathbb R$. With $\Sigma=A+2\sqrt M$, the transform of \cref{def:density-of-states}, equal to $\langle m(z)\rangle$, is uniformly $1/11$-Hölder on the union of the strip above $J$ and the points of $\mathbb H$ at distance at least $\varepsilon$ from $[-2\Sigma,2\Sigma]\setminus J$. -/)
  (proof := /-- Outside the strip, either the height is at least $\varepsilon$ or $|\operatorname{Re}z|>2\Sigma$. Bound the solution there by \cref{cor:qve-solution-norm,prop:qve-solution-norm-outside,lem:profile-kernel-mass}. Here $M>0$ by \cref{lem:profile-primitive,lem:primitive-norm-pos,lem:l2-rows-operator-norm}. Apply \cref{lem:qve-mean-holder-upward} on the union of these three upward closed regions. -/)
  (latexEnv := "proposition")]
theorem exists_forall_holderOnWith_resolventTransform_densityOfStates (M : ℝ≥0) (A Λ : ℝ)
    (ρ : ℝ≥0∞) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      (∀ z : ℂ, 0 < z.im → z.re ∈ J →
        eLpNorm (solution (profileKernel π S) a z) 2 π ≤ ENNReal.ofReal Λ) →
      HolderOnWith C (1 / 11) (resolventTransform (densityOfStates (profileKernel π S) a π))
        {z | 0 < z.im ∧ (z.re ∈ J ∨
          ∀ t : ℝ, |t| ≤ 2 * (A + 2 * √M) → t ∉ J → ε ≤ dist z (t : ℂ))} := by
  let B := max Λ (max ε⁻¹ (2 / √M))
  have hB : 0 < B := (inv_pos.mpr hε).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨C, h⟩ := exists_mean_holder_of_upward_closed.{u} M A ρ L hB
  refine ⟨C, ?_⟩
  intro X _ π _ S a J hS hp ham ha hΛ
  have := hS.isFiniteKernel
  let R := 2 * (A + 2 * √M)
  let D := {z : ℂ | 0 < z.im ∧ (z.re ∈ J ∨ ε ≤ z.im ∨ R < |z.re|)}
  have hup (z : ℂ) (hz : z ∈ D) (t : ℝ) (ht : 0 ≤ t) : z + t * I ∈ D := by
    simp only [D, mem_ofPred_eq, add_im, im_ofReal_mul, I_im, mul_one, add_re, re_ofReal_mul,
      I_re, mul_zero, add_zero]
    exact ⟨add_pos_of_pos_of_nonneg hz.1 ht, hz.2.imp_right
      (Or.imp_left fun hη ↦ hη.trans (le_add_of_nonneg_right ht))⟩
  have bound (z : ℂ) (hz : z ∈ D) :
      eLpNorm (solution (profileKernel π S) a z) 2 π ≤ ENNReal.ofReal B := by
    rcases hz.2 with hj | hout
    · exact (hΛ z hz.1 hj).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have pointwise (x : X) : ‖solution (profileKernel π S) a z x‖ ≤ B := by
      rcases hout with hη | hr
      · exact ((norm_solution_le hz.1 x).trans (inv_anti₀ hε hη)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hM : 0 < (M : ℝ) := (hS.norm_integralOperator_pos (𝕜 := ℝ)
        (hS.isUniformlyPrimitive hp)).trans_le hS.norm_integralOperator_le
      have hA := (abs_nonneg _).trans (ha x)
      have hR : 2 * (A + 2 * √M) < ‖z‖ := hr.trans_le (abs_re_le_norm z)
      have hsqrt := Real.sqrt_pos.mpr hM
      have hmass (y : X) := ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le y)
      refine (norm_solution_le_of_lt_norm ham ha hmass hz.1 (by linarith) x).trans ?_
      exact (div_le_div_of_nonneg_left zero_le_two hsqrt (by linarith)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hm := isSolution_solution (profileKernel π S) ham hz.1
    simpa using eLpNorm_le_of_ae_bound (μ := π) (p := 2) hm.measurable.aestronglyMeasurable
      (.of_forall pointwise)
  refine (h hS hp ham ha hup fun z hz ↦ ⟨hz.1, bound z hz⟩).mono ?_
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_cases hj : z.re ∈ J
  · exact .inl hj
  rcases le_or_gt |z.re| R with hr | hr
  · have hd := hz.2.resolve_left hj z.re hr hj
    rw [dist_of_re_eq (z := z) (w := (z.re : ℂ)) rfl, ofReal_im, Real.dist_eq,
      sub_zero, abs_of_pos hz.1] at hd
    exact .inr (.inl hd)
  exact .inr (.inr hr)

/-! ### Boundary values for zero shift -/

/-- Reflect the boundary values so one estimate covers both rays. -/
@[blueprint "lem:qve-mean-boundary"
  (title := /-- Boundary values by reflection -/)
  (statement := /-- For $M,\Lambda,\rho,L$ there is $C$ such that for zero shift and a primitive profile with these parameters, if $\|m(z)\|_2\le\max(0,\Lambda)$ above an open set $J$, the imaginary part of the mean transform has nonnegative, even vertical limits on $|t|\in J$, uniformly $1/11$-Hölder with constant $C$. -/)
  (proof := /-- Use \cref{prop:qve-mean-holder,lem:qve-mean-transform,thm:stieltjes-holder} on $J$. The imaginary part is invariant under reflection by \cref{cor:qve-symmetry}, and $t\mapsto|t|$ contracts distances. -/)
  (latexEnv := "lemma")]
private theorem exists_mean_boundary (M : ℝ≥0) (Λ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {J : Set ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → IsOpen J →
      (∀ z : ℂ, 0 < z.im → z.re ∈ J →
        eLpNorm (solution (profileKernel π S) 0 z) 2 π ≤ ENNReal.ofReal Λ) →
      ∃ g : ℝ → ℝ, HolderOnWith C (1 / 11) g {t | |t| ∈ J} ∧ (∀ t, g (-t) = g t) ∧
        ∀ t : ℝ, |t| ∈ J → 0 ≤ g t ∧ Tendsto (fun η : ℝ ↦
          (resolventTransform (densityOfStates (profileKernel π S) 0 π) (t + η * I)).im)
          (𝓝[>] 0) (𝓝 (g t)) := by
  obtain ⟨C, h⟩ := exists_forall_holderOnWith_resolventTransform_densityOfStates.{u}
    M 0 Λ ρ L one_pos
  refine ⟨C, ?_⟩
  intro X _ π _ S J hS hp hopen hΛ
  have := hS.isFiniteKernel
  let ν := densityOfStates (profileKernel π S) 0 π
  have hm := h hS hp measurable_zero (by simp) hΛ
  have ht : HolderOnWith C (1 / 11) (fun z ↦ (resolventTransform ν z).im)
      {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo 0 1} := by
    intro z hz w hw
    refine le_trans ?_ (hm z ⟨hz.2.1, .inl hz.1⟩ w ⟨hw.2.1, .inl hw.1⟩)
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← sub_im]
    exact ENNReal.ofReal_le_ofReal (abs_im_le_norm _)
  obtain ⟨f, hf, hf₀, hlim, -⟩ :=
    exists_holderOnWith_restrict_eq_withDensity hopen one_pos (by positivity) ht
  refine ⟨fun t ↦ f |t|, fun x hx y hy ↦ hf.edist_le_of_le hx hy ?_,
    fun t ↦ congrArg f (abs_neg t), fun t ht ↦ ⟨hf₀ _ ht, (hlim _ ht).congr' ?_⟩⟩
  · rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub x y)
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rcases le_total 0 t with ht₀ | ht₀
    · rw [abs_of_nonneg ht₀]
    rw [abs_of_nonpos ht₀,
      im_resolventTransform_densityOfStates measurable_zero π (by simpa using hη),
      im_resolventTransform_densityOfStates measurable_zero π (by simpa using hη)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [show (↑(-t) + η * I : ℂ) = -conj ((t : ℂ) + η * I) by simp [add_comm],
      solution_zero_neg_conj, neg_im, conj_im, neg_neg]

/-- **Corollary 7.4, first part.** The even density is Hölder away from zero with exponent
`1 / 11`. The paper gives `1 / 13`. The only possible singular mass is the atom at zero. -/
@[blueprint "cor:qve-mean-density"
  (title := /-- Mean density away from zero -/)
  (statement := /-- For $M,\rho,L$ there are constants $C(\varepsilon)$ such that for every profile as in \cref{def:qve-profile,def:kernel-uniformly-primitive} with these parameters and zero shift, the measure of \cref{def:density-of-states} satisfies $\nu=f\,dt+\nu(\{0\})\delta_0$. Here $f\ge0$ is even and $1/11$-Hölder with constant $C(\varepsilon)$ on $|t|\ge\varepsilon$ for each $\varepsilon>0$. -/)
  (proof := /-- Apply \cref{lem:qve-mean-boundary} on $(\varepsilon/2,\infty)$ using \cref{cor:qve-l2-centered,lem:profile-kernel-reversible}. The vertical limits agree on overlaps. Divide by $\pi$, apply \cref{thm:stieltjes-density} off zero and split off the singleton. -/)
  (latexEnv := "corollary")]
theorem exists_forall_densityOfStates_eq_withDensity_add_dirac (M : ℝ≥0) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ → ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ}, IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      ∃ f : ℝ → ℝ, (∀ τ, 0 ≤ f τ) ∧ (∀ τ, f (-τ) = f τ) ∧
        (∀ ε : ℝ, 0 < ε → HolderOnWith (C ε) (1 / 11) f {τ | ε ≤ |τ|}) ∧
        densityOfStates (profileKernel π S) 0 π =
          volume.withDensity (fun τ ↦ ENNReal.ofReal (f τ)) +
            densityOfStates (profileKernel π S) 0 π {0} • Measure.dirac 0 := by
  choose C hC using fun ε : ℝ ↦ exists_mean_boundary.{u} M (2 / (ε / 2)) ρ L
  refine ⟨fun ε ↦ C ε * ‖Real.pi⁻¹‖₊, ?_⟩
  intro X _ π _ S hS hp
  have := hS.isFiniteKernel
  let ν := densityOfStates (profileKernel π S) 0 π
  let v := fun (t η : ℝ) ↦ (resolventTransform ν (t + η * I)).im
  let g := fun t : ℝ ↦ if t = 0 then 0 else limUnder (𝓝[>] 0) (v t)
  have local_limit (ε : ℝ) (hε : 0 < ε) :
      HolderOnWith (C ε) (1 / 11) g {t | ε ≤ |t|} ∧
      ∀ t, ε ≤ |t| → 0 ≤ g t ∧ g (-t) = g t ∧ Tendsto (v t) (𝓝[>] 0) (𝓝 (g t)) := by
    obtain ⟨f, hf, hsym, hlim⟩ := hC ε hS hp isOpen_Ioi
      fun z _ hz ↦ (eLpNorm_solution_zero_le hS.isReversible z).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left zero_le_two (half_pos hε)
          ((le_of_lt hz).trans ((le_abs_self _).trans (abs_re_le_norm z)))))
    have he (t : ℝ) (ht : ε ≤ |t|) : g t = f t := by
      have ht₀ := abs_pos.mp (hε.trans_le ht)
      rw [show g t = limUnder (𝓝[>] 0) (v t) by simp [g, ht₀]]
      exact (hlim t ((half_lt_self hε).trans_le ht)).2.limUnder_eq
    constructor
    · intro x hx y hy
      rw [he x hx, he y hy]
      exact hf x ((half_lt_self hε).trans_le hx) y ((half_lt_self hε).trans_le hy)
    · intro t ht
      rw [he t ht, he (-t) (by simpa using ht)]
      have hl := hlim t ((half_lt_self hε).trans_le ht)
      exact ⟨hl.1, hsym t, hl.2⟩
  have limit (t : ℝ) (ht : t ≠ 0) := (local_limit |t| (abs_pos.2 ht)).2 t le_rfl
  have hc : ContinuousOn g {(0 : ℝ)}ᶜ := by
    intro t ht
    have ht₀ : 0 < |t| := abs_pos.2 ht
    have hnhood : {x : ℝ | |t| / 2 ≤ |x|} ∈ 𝓝 t :=
      (continuous_abs.continuousAt.eventually (le_mem_nhds (half_lt_self ht₀)))
    exact (((local_limit _ (half_pos ht₀)).1.continuousOn (by positivity)).continuousAt
      hnhood).continuousWithinAt
  refine ⟨fun t ↦ Real.pi⁻¹ * g t, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · by_cases ht : t = 0
    · simp [ht, g]
    exact mul_nonneg (by positivity) (limit t ht).1
  · by_cases ht : t = 0
    · simp [ht]
    exact congrArg (Real.pi⁻¹ * ·) (limit t ht).2.1
  · intro a ha x hx y hy
    refine (edist_smul_le (Real.pi⁻¹) (g x) (g y)).trans ?_
    rw [ENNReal.coe_mul, ENNReal.smul_def, smul_eq_mul, mul_comm (C a : ℝ≥0∞), mul_assoc]
    gcongr
    exact (local_limit a ha).1 x hx y hy
  · have h := Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform
      isOpen_compl_singleton hc (fun t ht ↦ (limit t ht).2.2)
    rw [restrict_compl_singleton (μ := volume)] at h
    dsimp only
    rw [← h, ← Measure.restrict_singleton, Measure.restrict_compl_add_restrict
      (measurableSet_singleton 0)]

/-- **Corollary 7.4, second part.** Block full indecomposability rules out an atom at zero
and gives a uniform `1 / 11`-Hölder density on the whole line, without a row regularity assumption. -/
@[blueprint "cor:qve-mean-density-block"
  (title := /-- Global mean density under block full indecomposability -/)
  (statement := /-- For $M\ge0$, $\varphi>0$ and $K\in\mathbb N$ there is $C$ such that for every profile as in \cref{def:qve-profile,def:qve-block-indecomposable} with these parameters and zero shift, the measure $\nu$ of \cref{def:density-of-states} has no atom at zero and equals $f\,dt$ with $f\ge0$ even and $1/11$-Hölder with constant $C$ on $\mathbb R$. -/)
  (proof := /-- Combine \cref{cor:qve-strip,cor:qve-l2-centered,lem:profile-kernel-reversible,lem:profile-kernel-mass} for a global square mean bound. Use \cref{prop:qve-block-indecomposable-primitive,lem:qve-mean-boundary} on the whole line, then \cref{thm:stieltjes-density}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_densityOfStates_eq_withDensity_of_block (M : ℝ≥0) {φ : ℝ≥0}
    (hφ : 0 < φ) (K : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ}, IsProfile π S M → IsBlockFullyIndecomposable (profileKernel π S) π φ K →
      ∃ f : ℝ → ℝ, (∀ τ, 0 ≤ f τ) ∧ (∀ τ, f (-τ) = f τ) ∧ HolderWith C (1 / 11) f ∧
        densityOfStates (profileKernel π S) 0 π =
          volume.withDensity (fun τ ↦ ENNReal.ofReal (f τ)) := by
  obtain ⟨δ, hδ, Φ, _, hstrip⟩ := exists_forall_norm_solution_le_of_abs_re_le hφ K M
  obtain ⟨C, hC⟩ := exists_mean_boundary.{u} M (max Φ (2 / δ))
    (φ ^ (K + 1) * (K : ℝ≥0)⁻¹ ^ K : ℝ≥0) (K + 1)
  refine ⟨C * ‖Real.pi⁻¹‖₊, ?_⟩
  intro X _ π _ S hS hb
  have := hS.isFiniteKernel
  have := nonempty_of_isProbabilityMeasure π
  have hp := hb.isUniformlyPrimitive hφ (k := K) (by lia)
  have bound (z : ℂ) (hz : 0 < z.im) :
      eLpNorm (solution (profileKernel π S) 0 z) 2 π ≤ ENNReal.ofReal (max Φ (2 / δ)) := by
    rcases le_or_gt |z.re| δ with h | h
    · have hm := isSolution_solution (profileKernel π S) (a := 0) measurable_zero hz
      have hs := hstrip π _ hS.isReversible hS.profileKernel_univ_le hb z h
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      simpa using eLpNorm_le_of_ae_bound (μ := π) (p := 2) hm.measurable.aestronglyMeasurable
        (.of_forall hs)
    · exact (eLpNorm_solution_zero_le hS.isReversible z).trans (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_left zero_le_two hδ (h.le.trans (abs_re_le_norm z))).trans
          (le_max_right _ _)))
  obtain ⟨g, hg, he, hlim⟩ := hC hS hp isOpen_univ (fun z hz _ ↦ bound z hz)
  have hg' : HolderWith C (1 / 11) g := fun x y ↦ hg x (mem_univ _) y (mem_univ _)
  refine ⟨fun t ↦ Real.pi⁻¹ * g t,
    fun t ↦ mul_nonneg (by positivity) (hlim t (mem_univ _)).1,
    fun t ↦ congrArg (Real.pi⁻¹ * ·) (he t), hg'.smul _, ?_⟩
  have h := Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform
    isOpen_univ (hg'.continuous (by positivity)).continuousOn (fun t _ ↦ (hlim t (mem_univ _)).2)
  rwa [Measure.restrict_univ, Measure.restrict_univ] at h

end QVE

end
