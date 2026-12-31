/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.LocalLaw.Counting
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.Regularity.Extension
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.GapSize
import ProbLib.RandomMatrix.LocalLaw.LargeParameter
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# The number of eigenvalues below a point of the real line

Let `H` be a Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix
and bounded solution of the quadratic vector equation, and let `ρ` be its density of states. For
every real number `E` the number of eigenvalues in `(-∞, E]` is `N * ρ (-∞, E]` up to an error of
size `N ^ ε * min {1 / w, N ^ (1 / 5)}` with overwhelming probability. Here
`w = min {1, Δ} ^ (1 / 3) + v(E)`, where `v(E)` is `π` times the density at `E`, and `Δ` is the
length of a gap of the support close to `E`. As in `RandomMatrix.exists_forall_localLaw_of_gap` the
gap is given as an interval `(a, b)` that does not meet the support, and `a = b = E` is allowed.

If `w = 0`, which happens for example at a cusp, then `1 / w` stands for `∞`. The error is therefore
written as `(max w (N ^ (-1 / 5)))⁻¹`.

## Main statements

* `RandomMatrix.exists_forall_abs_eigenvalueCount_sub_le_of_gap`: the counting function.

## Implementation notes

The critical scale `ω` of the cubic equation satisfies `w + y ^ (1 / 3) ≤ K ω (E + i y)` for all
`y > 0`. The bound for `y` follows from the definition of `ω` only, and the bound for `v(E)` from
the Hölder continuity of the solution. Therefore the error `min {(N y) ^ (-1 / 2), 1 / (ω N y)}` of
the local law is at most a constant times `min {1 / w, N ^ (1 / 5)} / (N y)`, and
`RandomMatrix.stochDominated_abs_eigenvalueCount_sub_of_average` applies. The size of the density
near edges and minima, which is used in the reference, is not needed.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.10

## Tags

random matrix, eigenvalue counting function, density of states, spectral gap
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open CubicEquation (errorSize)

namespace RandomMatrix

universe u v

/-- The error of the local law on a vertical line. Here `w` is a lower bound at the real point. -/
private theorem errorSize_le_inv_max {N y ω w K : ℝ} (hN : 1 ≤ N) (hy : 0 < y) (hK : 1 ≤ K)
    (hw : w ≤ K * ω) (hω : y ^ (3⁻¹ : ℝ) ≤ ω) :
    errorSize (N * y) ω ≤ K * (max w (N ^ (-5⁻¹ : ℝ)))⁻¹ * (N * y)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hω0 : 0 < ω := (by positivity : 0 < y ^ (3⁻¹ : ℝ)).trans_le hω
  have hx : 0 < N * y := by positivity
  have ht : 0 < N ^ (-5⁻¹ : ℝ) := by positivity
  rcases le_total w (N ^ (-5⁻¹ : ℝ)) with h | h
  · rw [max_eq_right h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hK) (by positivity))
    rcases le_total (N ^ (-5⁻¹ : ℝ)) ω with h1 | h1
    · refine (min_le_right _ _).trans ?_
      rw [mul_inv ω]
      gcongr
    · refine (min_le_left _ _).trans ?_
      -- `y ^ (1 / 3) ≤ N ^ (-1 / 5)`, hence `N y ≤ N ^ (2 / 5)`
      have h2 : y ≤ N ^ (-(3 / 5) : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) (hω.trans h1) (by norm_num : (0 : ℝ) ≤ 3)
        rw [← Real.rpow_mul hy.le, ← Real.rpow_mul hN0.le] at this
        norm_num at this ⊢
        exact this
      have h3 : N * y ≤ (N ^ (-5⁻¹ : ℝ))⁻¹ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left h2 hN0.le).trans_eq ?_
        rw [← Real.rpow_neg hN0.le, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        nth_rewrite 1 [← Real.rpow_one N]
        rw [← Real.rpow_add hN0]
        norm_num
      have h4 : √(N * y) ≤ (N ^ (-5⁻¹ : ℝ))⁻¹ := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
      have h5 : (√(N * y))⁻¹ = √(N * y) * (N * y)⁻¹ := by
        have := Real.sq_sqrt hx.le
        have h6 := Real.sqrt_pos.2 hx
        nth_rewrite 3 [← this]
        field_simp
      rw [h5]
      gcongr
  · have hw0 := ht.trans_le h
    rw [max_eq_left h]
    refine (min_le_right _ _).trans ?_
    rw [mul_inv ω]
    gcongr
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hω0 hw0, one_mul]
    exact hw

/-- The critical scale on the vertical line above a real point. -/
private theorem exists_forall_le_criticalScale (C p Φ : ℝ) (L : ℕ) : ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      ∀ {a b E : ℝ}, a ≤ b → (∀ t ∈ Set.Ioo a b,
        t ∉ (densityOfStates s).support) →
        a - δ ≤ E → E ≤ b + δ →
        0 ≤ averageIm s E ∧ averageIm s E ≤ Φ ∧ ∀ {y : ℝ}, 0 < y →
          y ^ (3⁻¹ : ℝ) ≤ criticalScale s (E + y * Complex.I) ∧
          min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm s E ≤
            K * criticalScale s (E + y * Complex.I) := by
  obtain ⟨δ, D, hδ, hD, hgap⟩ := exists_forall_gap_add_averageIm_le.{u} C p Φ L
  obtain ⟨R, hR⟩ := QVE.exists_forall_holderOnWith_extendedSolution.{u} C.toNNReal 0 Φ
    (ENNReal.ofReal p) L
  refine ⟨δ, D + R, hδ, by linarith [R.coe_nonneg],
    fun {n _ _ _ _ _ s} hs {a b E} hab hg h1 h2 ↦ ?_⟩
  have hB := QVE.isBoundedSolution_extendedSolution hs.hasBoundedSolution_profile trivial
    (z := (E : ℂ)) (by simp)
  have hH := QVE.holderOnWith_integral_im_extendedSolution hs.hasBoundedSolution_profile
    (hR hs.hasBoundedSolution_profile)
  refine ⟨integral_nonneg hB.im_nonneg, ?_, fun {y} hy ↦ ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := uniformOn (Set.univ : Set n))
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        ((Complex.abs_im_le_norm _).trans (hB.norm_le x)))
    rw [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h
  have hz : 0 < ((E : ℂ) + y * Complex.I).im := by simpa using hy
  have hv := averageIm_pos s hz
  have hω : criticalScale s (E + y * Complex.I) = √(y / averageIm s (E + y * Complex.I)) +
      averageIm s (E + y * Complex.I) + |QVE.shapeSigma (uniformOn Set.univ)
        (fun i j ↦ Fintype.card n * s i j) 0 (E + y * Complex.I)| := by
    have : ((E : ℂ) + y * Complex.I).im = y := by simp
    nth_rewrite 2 [← this]
    rfl
  have h3 : y ^ (3⁻¹ : ℝ) ≤ criticalScale s (E + y * Complex.I) := by
    have hq : (y ^ (3⁻¹ : ℝ)) ^ 3 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have hq0 : 0 < y ^ (3⁻¹ : ℝ) := by positivity
    set q := y ^ (3⁻¹ : ℝ)
    set v := averageIm s (E + y * Complex.I)
    rw [hω]
    rcases le_total q v with h | h
    · linarith [Real.sqrt_nonneg (y / v), abs_nonneg (QVE.shapeSigma (uniformOn Set.univ)
        (fun i j ↦ Fintype.card n * s i j) 0 (E + y * Complex.I))]
    · have : q ≤ √(y / v) := by
        refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hv).2 ?_)
        calc q ^ 2 * v ≤ q ^ 2 * q := by gcongr
          _ = y := by rw [← hq]; ring
      linarith [abs_nonneg (QVE.shapeSigma (uniformOn Set.univ)
        (fun i j ↦ Fintype.card n * s i j) 0 (E + y * Complex.I))]
  refine ⟨h3, ?_⟩
  have h4 := hgap hs hab hg hz (by simpa using h1) (by simpa using h2)
  have h5 : averageIm s E ≤ averageIm s (E + y * Complex.I) + R * y ^ (3⁻¹ : ℝ) := by
    have h6 := hH.dist_le (x := (E : ℂ)) (y := E + y * Complex.I) (by simp) ⟨trivial, hz.le⟩
    rw [dist_self_add_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hy.le, Real.dist_eq] at h6
    have h7 := (le_abs_self _).trans h6
    push_cast at h7
    exact sub_le_iff_le_add'.1 h7
  have h8 := mul_le_mul_of_nonneg_left h3 R.coe_nonneg
  have h9 : (R : ℝ) * y ^ (3⁻¹ : ℝ) ≤ R * criticalScale s (E + y * Complex.I) := h8
  linarith

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {E M : ι → ℝ}
  {C p γ : ℝ} {L : ℕ} {μ : ℕ → ℝ}

/-- An averaged law in a fixed disk extends to all heights on the same vertical lines. -/
-- leanbrowse: supporting = integration of the averaged local law
@[blueprint "lem:vertical-law-extension"
  (title := /-- Completing the vertical line -/)
  (statement := /-- For a family as in \cref{def:primitive-wigner-type} in positive dimension, suppose the average diagonal error is $\prec M/(Ny)$ for $M\ge1$, $y\ge N^{-1+\gamma}$ and $|E+iy|\le2\sqrt C+2$. Then the same bound holds without the disk restriction. -/)
  (proof := /-- Split the indices by the disk and use \cref{thm:local-law-large-parameter} outside it. -/)
  (latexEnv := "lemma")]
theorem stochDominated_average_vertical [∀ i, Nonempty (n i)]
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ)
    (hM : ∀ i, 1 ≤ M i)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ i, N₀ ≤ Fintype.card (n i) →
      ∀ z : ℂ, z.re = E i → (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ z.im →
      ‖z‖ ≤ 2 * √C + 2 →
      P i {ω | ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, (greenFunction (H i ω) z k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 z k)‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε * (M i * (Fintype.card (n i) * z.im)⁻¹)}ᶜ ≤
          ENNReal.ofReal ((Fintype.card (n i) : ℝ) ^ (-D))) :
    StochDominated (fun q : Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(Fintype.card (n q.1) : ℂ)⁻¹ * ∑ k,
        (greenFunction (H q.1 ω) ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k k -
          QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
            ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k)‖)
      fun q _ ↦ M q.1 *
        (Fintype.card (n q.1) * (q.2 : ℝ))⁻¹ := by
  let J := Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y}
  let z (q : J) : ℂ := (E q.1 : ℂ) + (q.2 : ℝ) * Complex.I
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  have hy (q : J) : (0 : ℝ) < q.2 :=
    (Real.rpow_pos_of_pos (by linarith [hN q.1]) _).trans_le q.2.property
  have hzi (q : J) : (z q).im = q.2 := by simp [z]
  refine .of_subtype (fun q : J ↦ ‖z q‖ ≤ 2 * √C + 2) (fun ε hε ↦ ?_) fun ε hε ↦ ?_
  · intro D hD
    obtain ⟨N₀, h⟩ := hlaw ε hε D hD
    refine ⟨N₀, fun q hq ↦ ?_⟩
    have htest := h q.val.1 hq (z q.val) (by simp [z]) (q.val.2.property.trans_eq (hzi q.val).symm)
      q.property
    rw [hzi] at htest
    exact htest
  · have h := overwhelminglyLikely_localLaw_of_le_norm (ι := {q : J // ¬‖z q‖ ≤ 2 * √C + 2})
      (P := fun q ↦ P q.val.1) (n := fun q ↦ n q.val.1) (H := fun q ↦ H q.val.1)
      (z := fun q ↦ z q.val)
      (w := fun _ _ ↦ 1) (fun q ↦ (hH q.val.1).isWignerType) (fun q ↦ (hH q.val.1).isFlat)
      (fun q ↦ (hH q.val.1).moments) (by simp) (fun q ↦ (hy q.val).trans_eq (hzi q.val).symm)
      (fun q ↦ (not_le.1 q.property).le) hε
    refine h.mono fun q ω hω ↦ ?_
    have h2 := hω.2
    simp only [one_mul] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hN0 : (0 : ℝ) < Fintype.card (n q.val.1) := by linarith [hN q.val.1]
    have h3 : (q.val.2 : ℝ) ≤ ‖z q.val‖ := (hzi q.val).symm.trans_le (Complex.im_le_norm _)
    refine le_trans ?_ (le_mul_of_one_le_left (inv_nonneg.2 (by positivity [hy q.val]))
      (hM q.val.1))
    have := hy q.val
    gcongr

end Family

/-- Outside an interval that contains the spectrum the counting function is exact. -/
private theorem eigenvalueCount_eq_of_lt_abs {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {B E : ℝ}
    (h : ∀ i, |hA.eigenvalues i| ≤ B) (hρ : ρ (Set.Icc (-B) B)ᶜ = 0) (hE : B < |E|) :
    (hA.eigenvalueCount (Set.Iic E) : ℝ) = Fintype.card n * ρ.real (Set.Iic E) := by
  have hz {s : Set ℝ} (hs : s ⊆ (Set.Icc (-B) B)ᶜ) : hA.eigenvalueCount s = 0 ∧ ρ s = 0 := by
    refine ⟨?_, measure_mono_null hs hρ⟩
    rw [IsHermitian.eigenvalueCount, Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.eq_empty_of_forall_notMem fun i hi ↦ hs hi (abs_le.1 (h i))
  rcases lt_abs.1 hE with h1 | h1
  · obtain ⟨h2, h3⟩ := hz (s := (Set.Iic E)ᶜ) fun x hx hB ↦ hx (hB.2.trans h1.le)
    have h4 := hA.eigenvalueCount_add_eigenvalueCount_compl (Set.Iic E)
    rw [h2, add_zero] at h4
    rw [h4, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 h3]
    simp
  · obtain ⟨h2, h3⟩ := hz (s := Set.Iic E) fun x hx hB ↦ by
      linarith [hB.1, show x ≤ E from hx]
    simp [h2, measureReal_def, h3]

/-- The truncated reciprocal scale can be enlarged uniformly to be at least one. -/
@[blueprint "lem:counting-scale-lower"
  (title := /-- A lower bound for the counting scale -/)
  (statement := /-- If $N,K\ge1$, $a\le b$ and $v\le\Phi$, then $\max\{\min\{1,b-a\}^{1/3}+v,N^{-1/5}\}\le K+|\Phi|+1$. Thus the reciprocal times $K+|\Phi|+1$ is at least one. -/)
  (proof := /-- Both the truncated cube root and the negative power of $N$ are at most one. -/)
  (latexEnv := "lemma")]
private theorem one_le_mul_counting_scale {N K a b v Φ : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hab : a ≤ b) (hv : v ≤ Φ) :
    1 ≤ (K + |Φ| + 1) * (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + v) (N ^ (-5⁻¹ : ℝ)))⁻¹ := by
  have hx := Real.rpow_pos_of_pos (by linarith : 0 < N) (-5⁻¹ : ℝ)
  rw [← div_eq_mul_inv, one_le_div (lt_max_of_lt_right hx)]
  have hroot := Real.rpow_le_one (le_min zero_le_one (sub_nonneg.2 hab)) (min_le_left _ _)
    (by norm_num : 0 ≤ (3⁻¹ : ℝ))
  exact max_le (by linarith [le_abs_self Φ])
    ((Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)).trans (by linarith [abs_nonneg Φ]))

-- leanbrowse: supporting = one energy; the uniform version is `thm:counting-gap-uniform`
/-- **The number of eigenvalues below a point.** Let `H` be a Wigner-type matrix of dimension
`N ≥ N₀` with a flat and uniformly primitive variance matrix and relative moment bounds, such that
the solution of the quadratic vector equation is bounded by `Φ` on the upper half-plane, and let `ρ`
be the density of states. Let `(a, b)` be an interval that does not meet the support of `ρ`, and let
`E` be a point of `[a - δ, b + δ]`. Then, with probability at least `1 - N ^ (-D)`, the number of
eigenvalues in `(-∞, E]` differs from `N * ρ (-∞, E]` by at most `N ^ ε * min {1 / w, N ^ (1 / 5)}`,
where `w = min {1, b - a} ^ (1 / 3) + v(E)`, and `v(E)` is the average of `Im m` at the real point
`E`. For `w = 0` the minimum is `N ^ (1 / 5)`. Every real `E` is allowed, since `a = b = E` is
allowed. The header of `ProbLib.RandomMatrix.LocalLaw.FullLaw` lists the choices of `(a, b)` for the
printed statement. -/
@[blueprint "thm:counting-gap"
  (title := /-- The number of eigenvalues below a point -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$, and for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$, with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states, \cref{def:matrix-density-of-states}, let $a\le b$ be such that $(a,b)$ does not meet the support of $\rho$, and let $a-\delta\le E\le b+\delta$. Let $w=\min\{1,b-a\}^{1/3}+v(E)$ with $v$ from \cref{def:matrix-average-im}. Then, with probability at least $1-N^{-D}$, $\bigl|\#\{l:\lambda_l\le E\}-N\rho((-\infty,E])\bigr|\le N^\varepsilon\min\{\frac1w,N^{1/5}\}$, where $\frac10=\infty$. -/)
  (proof := /-- For $|E|>2\sqrt C+1$ all eigenvalues and the support of $\rho$ are on one side of $E$ with overwhelming probability, \cref{thm:norm-constant,lem:matrix-density-of-states-support}. Let $|E|\le2\sqrt C+1$ and $z=E+iy$ with $y\ge N^{-1+\gamma}$. By the definition of the critical scale $\omega$, \cref{def:matrix-critical-scale}, $\omega(z)\ge\sqrt{y/v(z)}+v(z)\ge y^{1/3}$. By \cref{thm:qve-extended-holder,lem:qve-average-holder} $v(E)\le v(z)+Cy^{1/3}$, so $w\le K\omega(z)$ by \cref{prop:gap-critical-scale}. If $\omega\ge N^{-1/5}$, then $\frac1{\omega Ny}\le\frac{N^{1/5}}{Ny}$. Otherwise $y\le\omega^3\le N^{-3/5}$ and $(Ny)^{-1/2}\le\frac{N^{1/5}}{Ny}$. Hence \cref{thm:local-law-whole-spectrum} gives the bound $\frac{K'}{Ny}\min\{\frac1w,N^{1/5}\}$ for the averaged error if $|z|\le2\sqrt C+2$, and for larger $|z|$ this follows from \cref{lem:vertical-law-extension}. Now apply \cref{thm:counting-of-average} using \cref{lem:counting-scale-lower}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_eigenvalueCount_sub_le_of_gap (C p Φ : ℝ) (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ),
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {a b E : ℝ}, a ≤ b → (∀ t ∈ Set.Ioo a b, t ∉
        (densityOfStates (varianceMatrix H P)).support) →
      a - δ ≤ E → E ≤ b + δ →
      P {ω | |((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic E) : ℝ) -
          Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic E)| ≤
            (Fintype.card n : ℝ) ^ ε *
          (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) E)
            ((Fintype.card n : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, K, hδ, hK, hscale⟩ := exists_forall_le_criticalScale.{u} C p Φ L
  refine ⟨δ, hδ, fun {ε D} hε hD μ ↦ ?_⟩
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : ℝ × ℝ × ℝ // Nonempty d.n ∧
      SolutionBoundedBy (varianceMatrix d.H d.P) Φ ∧
      x.1 ≤ x.2.1 ∧
      (∀ t ∈ Set.Ioo x.1 x.2.1, t ∉ (densityOfStates (varianceMatrix d.H d.P)).support) ∧
      x.1 - δ ≤ x.2.2 ∧ x.2.2 ≤ x.2.1 + δ}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hne, hbound, horder, hgap, hleft, hright⟩ := data
  have hW (i : I) := i.1.prop.isWignerType
  let E (i : I) : ℝ := let (_, _, energy) := i.2.val; energy
  let w (i : I) : ℝ :=
    let (a, b, _) := i.2.val
    min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix i.1.H i.1.P) (E i)
  let Y (i : I) : ℝ := (max (w i) ((Fintype.card i.1.n : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹
  have hN (i : I) : (1 : ℝ) ≤ Fintype.card i.1.n := by exact_mod_cast Fintype.card_pos
  have hY (i : I) : 0 < Y i :=
    inv_pos.2 (lt_max_of_lt_right (Real.rpow_pos_of_pos (by linarith [hN i]) _))
  set K' := K + |Φ| + 1 with hK'
  -- The vertical counting theorem needs an error multiplier of at least one.
  have hs (i : I) :=
    hscale (i.1.prop.isVarianceProfileWithBoundedSolution (hbound i)) (horder i) (hgap i)
      (hleft i) (hright i)
  have hK1 (i : I) : 1 ≤ K' * Y i :=
    one_le_mul_counting_scale (hN i) hK (horder i) (hs i).2.1
  have counting : StochDominated (fun i : I ↦ i.1.P) (fun i ↦ Fintype.card i.1.n)
      (fun i ω ↦ |(((hW i).isHermitian ω).eigenvalueCount (Set.Iic (E i)) : ℝ) -
        Fintype.card i.1.n * (densityOfStates (varianceMatrix i.1.H i.1.P)).real (Set.Iic (E i))|)
          fun i _ ↦ Y i := by
    refine .of_subtype (fun i ↦ |E i| ≤ 2 * √C + 1) ?_ ?_
    · -- Integrate the averaged local law on the vertical line through E.
      refine StochDominated.mono_const (c := K') ?_ (by positivity) (fun i _ ↦ (hY i).le)
        fun i _ ↦ le_rfl
      refine stochDominated_abs_eigenvalueCount_sub_of_average (ι := {i : I // |E i| ≤ 2 * √C + 1})
        (P := fun i ↦ i.val.1.P) (n := fun i ↦ i.val.1.n) (H := fun i ↦ i.val.1.H)
        (E := fun i ↦ E i) (K := fun i ↦ K' * Y i) (Φ := Φ) (B := 2 * √C + 1)
        (fun i ↦ hW i) (fun i ↦ i.val.1.prop.isFlat) (fun i ↦ i.val.1.prop.moments) (fun i ↦ hne i)
        (fun i ↦ hK1 i) (fun γ hγ ↦ ?_) (fun i y hy a ↦ ?_) fun i ↦ i.property
      · refine stochDominated_average_vertical (ι := {i : I // |E i| ≤ 2 * √C + 1})
          (P := fun i ↦ i.val.1.P) (n := fun i ↦ i.val.1.n) (H := fun i ↦ i.val.1.H)
          (E := fun i ↦ E i) (M := fun i ↦ K' * Y i) (fun i ↦ i.val.1.prop) (fun i ↦ hK1 i) ?_
        intro ε hε D hD
        obtain ⟨N₀, test⟩ := exists_forall_localLaw.{u,v} C p Φ (2 * √C + 2) L hγ hε hD μ
        refine ⟨N₀, fun i hi z hz hy hR ↦ ?_⟩
        refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
          (test i.val.1.prop hi (fun w _ ↦ hbound i w) hy hR (y := fun _ ↦ 1) (by simp))
        intro ω hω
        have he := hω.2
        simp only [one_mul] at he
        refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpos : 0 < z.im := (Real.rpow_pos_of_pos (by linarith [hN i]) _).trans_le hy
        obtain ⟨h1, h2⟩ := (hs i).2.2 hpos
        change z.re = i.val.2.val.2.2 at hz
        have heq : (↑i.val.2.val.2.2 : ℂ) + z.im * Complex.I = z := by
          rw [← hz, Complex.re_add_im]
        rw [heq] at h1 h2
        refine errorSize_le_inv_max (hN i) hpos (by linarith [abs_nonneg Φ] : 1 ≤ K')
          (h2.trans (mul_le_mul_of_nonneg_right ?_ ((Real.rpow_nonneg hpos.le _).trans h1))) h1
        linarith [abs_nonneg Φ]
      · exact hbound i _ (by simpa using hy.1) a
    · intro ε hε
      refine (overwhelminglyLikely_norm_le_two_mul_sqrt_add
        (ι := {i : I // ¬|E i| ≤ 2 * √C + 1}) (P := fun i ↦ i.val.1.P) (n := fun i ↦ i.val.1.n)
        (H := fun i ↦ i.val.1.H) (fun i ↦ hW i) (fun i ↦ i.val.1.prop.isFlat)
        (fun i ↦ i.val.1.prop.moments) one_pos).mono fun i ω hω ↦ ?_
      -- Outside the norm bound both counting functions are exact.
      have h0 := densityOfStates_compl_Icc_of_sum_le (varianceMatrix_nonneg _ _)
        i.val.1.prop.isFlat.sum_le
      rw [Set.mem_ofPred_eq]
      beta_reduce
      rw [eigenvalueCount_eq_of_lt_abs ((hW i).isHermitian ω)
        (fun k ↦ (abs_le_l2_opNorm_of_mem_spectrum
          (((hW i).isHermitian ω).eigenvalues_mem_spectrum_real k)).trans hω)
        (measure_mono_null (Set.compl_subset_compl.2 (Set.Icc_subset_Icc ?_ ?_)) h0)
        (not_le.1 i.property), sub_self, abs_zero]
      · exact mul_nonneg (by positivity) (hY i).le
      · linarith
      · linarith
  obtain ⟨N₀, h⟩ := counting ε hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hb hN {a b E} hab hg h1 h2 ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (a, b, E), Fintype.card_pos_iff.1 (le_sup_right.trans hN), hb, hab, hg,
      h1, h2⟩ (le_sup_left.trans hN)⟩

end RandomMatrix

end

end
