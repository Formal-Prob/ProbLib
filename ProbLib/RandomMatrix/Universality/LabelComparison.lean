/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.MatrixBorelSpace
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Universality.EigenvalueRegularization

import Architect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.Gaussian.HermitianMatrix
import ProbLib.Probability.MomentInequality
import ProbLib.QVE.LinearStability
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
import ProbLib.RandomMatrix.LocalLaw.Rigidity
import ProbLib.RandomMatrix.LocalLaw.Uniform
import ProbLib.RandomMatrix.Model.Comparison
import ProbLib.RandomMatrix.Model.GaussianInterpolation

/-!
# Removal of the Gaussian component, for eigenvalues with given labels

Let `H` be a matrix of Wigner type of dimension `N`, and let `Z` be an independent Gaussian
Hermitian matrix with the same covariance. Put `H_r = e ^ (-r / 2) H + √(1 - e ^ (-r)) Z`. We show
that the joint law of finitely many bulk eigenvalues with given labels, on the scale `1 / N`, is the
same for `H_r` and `H` up to a power of `N`, for all `r ≤ N ^ (-1 / 2 - b)`. No repulsion of the
eigenvalues is used, and no condition on the covariance beyond those of the local law. So the
theorem holds for complex Hermitian and for real symmetric matrices.

The proof replaces the eigenvalues by smooth functions of the matrix and compares their expectations
along the interpolation. All matrices `H_r` have the variance matrix of `H` and uniform moment
bounds, so the local law and the rigidity of the eigenvalues hold for each of them.

## Main statements

* `RandomMatrix.exists_forall_measure_compl_isRegularMatrixNear_le`: a matrix of Wigner type is
  regular near a bulk eigenvalue.
* `RandomMatrix.exists_forall_abs_integral_sortedEigenvalues_interpolation_sub_le`: the comparison.

## References

* [L. Erdős, H.-T. Yau, J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*]
  [erdos_yau_yin2012]

## Tags

random matrix, universality, Green function comparison, Ornstein-Uhlenbeck, eigenvalue label
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open QVE (exists_forall_isLinearlyStable_of_isBulkPoint)
open scoped ENNReal

namespace RandomMatrix

universe u v

/-! ### Regularity with overwhelming probability -/

/-- The entries are at most `N ^ (-1 / 2 + θ)` with overwhelming probability. -/
-- leanbrowse: supporting = comparison estimates
@[blueprint "lem:wigner-entries-small"
  (title := /-- Entry control -/)
  (statement := /-- For primitive Wigner-type matrices and $\theta,D>0$, all entries are at most $N^\theta/\sqrt N$ except with probability $N^{-D}$ for large $N$. -/)
  (proof := /-- Apply \cref{lem:entries-overwhelming} to the family of all such matrices. -/)
  (latexEnv := "lemma")]
theorem exists_forall_measure_entries_le (C p : ℝ) (L : ℕ) {θ D : ℝ} (hθ : 0 < θ)
    (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      P {ω | ∀ a b, ‖H ω a b‖ ≤ (Fintype.card n : ℝ) ^ θ / √(Fintype.card n)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_forall_norm_entry_le
    (ι := PrimitiveWignerIndex.{u, v} C p L μ) (fun d ↦ d.prop.isWignerType)
    (fun d ↦ d.prop.isFlat) (fun d ↦ d.prop.moments) hθ D hD
  exact ⟨N₀, fun hH hN ↦ h ⟨_, _, _, _, hH⟩ hN⟩

/-- An event that contains the intersection of three likely events. -/
-- leanbrowse: supporting = comparison estimates
@[blueprint "lem:three-exceptions"
  (title := /-- Three exceptional sets -/)
  (statement := /-- If an event contains the intersection of three events with exceptions of measure at most $e$, its exception has measure at most $e+(e+e)$. -/)
  (proof := /-- Use subadditivity. -/)
  (latexEnv := "lemma")]
theorem measure_compl_le_of_forall {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {A E₁ E₂ E₃ : Set Ω} {e : ℝ≥0∞} (h₁ : P E₁ᶜ ≤ e) (h₂ : P E₂ᶜ ≤ e) (h₃ : P E₃ᶜ ≤ e)
    (h : ∀ ω, ω ∈ E₁ → ω ∈ E₂ → ω ∈ E₃ → ω ∈ A) : P Aᶜ ≤ e + (e + e) := by
  have hsub : Aᶜ ⊆ E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ) := fun ω hω ↦ by
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
    exact hω (h ω hc.1 hc.2.1 hc.2.2)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add h₁ ((measure_union_le _ _).trans (add_le_add h₂ h₃))))

/-- The points near a quantile in the bulk are in the bulk. -/
private theorem isBulkPoint_of_abs_sub_le {n : Type*} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {L : ℕ} {ρ c δ g E : ℝ} (hc : 0 < c)
    (hL : L = 1 ∨ δ ≤ |g|) (hdens : ENNReal.ofReal ρ • volume.restrict (Set.Icc (g - c) (g + c)) ≤
      densityOfStates s)
    (hE : E ∈ Set.Icc (g - min c (δ / 2)) (g + min c (δ / 2))) :
    QVE.IsBulkPoint s (ρ / 2) (δ / 2) L E := by
  have m₁ := min_le_left c (δ / 2)
  have m₂ := min_le_right c (δ / 2)
  refine .of_smul_volume_le (by linarith) hdens ⟨by linarith [hE.1], by linarith [hE.2]⟩
    (hL.imp_right fun h ↦ ?_)
  have h₅ : |g - E| ≤ δ / 2 := abs_le.2 ⟨by linarith [hE.2], by linarith [hE.1]⟩
  linarith [abs_sub_abs_le_abs_sub g E]

/-- The entries of a matrix that is close to a bounded diagonal matrix. -/
-- leanbrowse: supporting = comparison estimates
@[blueprint "lem:diagonal-plus-one"
  (title := /-- Entries near a diagonal -/)
  (statement := /-- If the diagonal is bounded by $\Phi$ and the error in an entry is at most one, that entry has norm at most $\Phi+1$. -/)
  (proof := /-- Use the triangle inequality. -/)
  (latexEnv := "lemma")]
theorem norm_apply_le_of_sub_diagonal {n : Type*} [DecidableEq n] {G : Matrix n n ℂ}
    {v : n → ℂ} {Φ : ℝ} (hv : ∀ a, ‖v a‖ ≤ Φ) {a b : n} (h : ‖(G - diagonal v) a b‖ ≤ 1) :
    ‖G a b‖ ≤ Φ + 1 := by
  have h₈ : ‖(diagonal v : Matrix n n ℂ) a b‖ ≤ Φ := by
    rw [diagonal_apply]
    split_ifs
    · exact hv a
    · rw [norm_zero]; exact (norm_nonneg _).trans (hv a)
  rw [Matrix.sub_apply] at h
  linarith [norm_sub_norm_le (G a b) ((diagonal v : Matrix n n ℂ) a b)]

/-- The error of the local law is at most one above the scale `N ^ (-1 + θ)`. -/
private theorem rpow_mul_inv_sqrt_le_one {N θ y : ℝ} (hN : 0 < N) (hy : N ^ (-1 + θ) ≤ y) :
    N ^ (θ / 2) * (√(N * y))⁻¹ ≤ 1 := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Real.rpow_mul_natCast hN.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  exact Real.rpow_le_mul_of_rpow_neg_one_add_le hN hy

/-- Three exceptional events of probability `N ^ (-(D + 1))`. -/
-- leanbrowse: supporting = comparison estimates
@[blueprint "lem:three-exception-powers"
  (title := /-- Absorbing three probabilities -/)
  (statement := /-- If $N\ge3$ then $3N^{-D-1}\le N^{-D}$. -/)
  (proof := /-- Factor out $N^{-D}$. -/)
  (latexEnv := "lemma")]
theorem three_ofReal_rpow_le {N D : ℝ} (hN : 3 ≤ N) :
    ENNReal.ofReal (N ^ (-(D + 1))) + (ENNReal.ofReal (N ^ (-(D + 1))) +
      ENNReal.ofReal (N ^ (-(D + 1)))) ≤ ENNReal.ofReal (N ^ (-D)) := by
  have hN0 : 0 < N := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub hN0, Real.rpow_one]
  calc _ = N ^ (-D) * (3 / N) := by ring
    _ ≤ N ^ (-D) * 1 := by gcongr; exact (div_le_one hN0).2 hN
    _ = _ := mul_one _

/-- **A matrix of Wigner type is regular near a bulk eigenvalue.** Let `g` be a quantile of the
density of states for the label `k`, up to an error `R / N`, and let the density be at least `ρ` on
`[g - c, g + c]`. With probability at least `1 - N ^ (-D)` the matrix is regular near `g` with
constant `N ^ θ`. The threshold for `N` depends only on the constants. -/
@[blueprint "prop:regular-near-overwhelming"
  (title := /-- Regularity near bulk eigenvalues -/)
  (statement := /-- For all $C,p,R\in\mathbb R$, $L\in\mathbb N$, $\rho_*,c,\delta,D>0$, $0<\theta\le\frac1{40}$ and all $\mu$ there is $N_0$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$ and dimension $N\ge N_0$, and let $\rho$ be the density of states of its variance matrix. Let $0\le k<N$ and $g\in\mathbb R$ with $\rho\ge\rho_*$ on $[g-c,g+c]$, $|N\rho((-\infty,g])-(N-k)|\le R$, and, if $L\ne1$, $|g|\ge\delta$. With probability at least $1-N^{-D}$ the matrix $H$ is regular near $g$ for the label $k$ with constant $N^\theta$, \cref{def:regular-matrix-near}. -/)
  (proof := /-- The entries are bounded by \cref{lem:entries-overwhelming}, and the eigenvalue is near $g$ by \cref{cor:rigidity-bulk-matrix}. The points at distance at most $4N^{2\theta-1}$ from $g$ are in the bulk by \cref{lem:qve-bulk-point-of-density}. There the solution of the quadratic vector equation is bounded, \cref{prop:bulk-stability-matrix}, and by \cref{thm:local-law-bulk-uniform} the entries of the Green function differ from it by at most $1$ at heights in $[N^{\theta-1},1]$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_measure_compl_isRegularMatrixNear_le (C p : ℝ) (L : ℕ) (R : ℝ) {ρ c δ θ D : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 40) (hD : 0 < D)
    (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {k : Fin (Fintype.card n)} {g : ℝ}, (L = 1 ∨ δ ≤ |g|) →
      ENNReal.ofReal ρ • volume.restrict (Set.Icc (g - c) (g + c)) ≤
        densityOfStates (varianceMatrix H P) →
      |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic g) -
        (Fintype.card n - k)| ≤ R →
      P {ω | IsRegularMatrixNear (H ω) k g ((Fintype.card n : ℝ) ^ θ)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨N₁, h₁⟩ := exists_forall_measure_entries_le.{u, v} C p L hθ hD1 μ
  obtain ⟨N₂, h₂⟩ := exists_forall_abs_sortedEigenvalues_sub_le.{u, v} C p L R hρ hc hδ hθ hD1 μ
  obtain ⟨N₃, h₃⟩ := exists_forall_localLaw_uniform.{u, v} C p L 1 (half_pos hρ) (half_pos hδ) hθ
    (half_pos hθ) hD1 μ
  obtain ⟨Φ, _, _, _, _, _, hΦ⟩ :=
    exists_forall_isLinearlyStable_of_isBulkPoint.{u} C p L (half_pos hρ) (half_pos hδ)
  have hev := ((eventually_ge_atTop (3 : ℝ)).and
    ((Real.eventually_mul_rpow_le hθ (Φ + 1)).and
      (Real.eventually_mul_rpow_le (a := 2 * θ - 1) (b := 0) (by linarith)
        (4 / min c (δ / 2)))))
  obtain ⟨N₄, h₄⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun {n Ω _ _ _ _ _ P H} hH hN {k g} hL hdens hquant ↦ ?_⟩
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := by simpa only [max_le_iff] using hN
  obtain ⟨h3N, hNΦ, hNc⟩ := h₄ _ hN₄
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  rw [Real.rpow_zero, mul_one] at hNΦ
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one (by positivity)] at hNc
  have e₁ : N ^ θ / N = N ^ (-1 + θ) := by
    rw [add_comm, ← sub_eq_add_neg, Real.rpow_sub hN0, Real.rpow_one]
  have e₂ : 4 * (N ^ θ) ^ 2 / N = 4 * N ^ (2 * θ - 1) := by
    rw [Real.rpow_sub hN0, Real.rpow_one, ← Real.rpow_mul_natCast hN0.le, mul_comm θ,
      Nat.cast_ofNat]
    ring
  have hb (E : ℝ) (hE : E ∈ Set.Icc (g - min c (δ / 2)) (g + min c (δ / 2))) :=
    isBulkPoint_of_abs_sub_le hc hL hdens hE
  have p₁ := h₁ hH hN₁
  have p₂ := h₂ hH hN₂ (S := {k}) (g := fun _ ↦ g) fun j hj ↦ by
    rw [Set.mem_singleton_iff.1 hj]; exact ⟨hL, hdens, hquant⟩
  have p₃ := h₃ hH hN₃ hb (w := fun _ ↦ 0) (fun _ ↦ by simp)
  refine (measure_compl_le_of_forall p₁ p₂ p₃ (A := {ω | IsRegularMatrixNear (H ω) k g (N ^ θ)})
    fun ω w₁ w₂ w₃ ↦ ?_).trans (three_ofReal_rpow_le h3N)
  refine ⟨hH.isWignerType.isHermitian ω, w₁, fun E hE y hy hy1 a b ↦ ?_, by rw [e₁]; exact w₂ k rfl⟩
  have hE' : E ∈ Set.Icc (g - min c (δ / 2)) (g + min c (δ / 2)) := by
    rw [e₂] at hE
    have := abs_le.1 (hE.trans hNc)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [e₁] at hy
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hre : ((E : ℂ) + y * Complex.I).re = E := by simp
  have him : ((E : ℂ) + y * Complex.I).im = y := by simp
  have h₅ := (w₃ (E + y * Complex.I) (by rwa [hre]) (by rwa [him]) (by rwa [him])).1 a b
  have h₆ := (hΦ (z := E + y * Complex.I) (varianceMatrix_nonneg H P)
    hH.isUniformlyPrimitive hH.isFlat hH.isWignerType.varianceMatrix_comm (by rwa [him])
    (by rwa [him]) (by rw [hre]; exact hb E hE')).2.norm_solution_le
  rw [him] at h₅
  exact (norm_apply_le_of_sub_diagonal h₆
    (h₅.trans (rpow_mul_inv_sqrt_le_one hN0 hy))).trans hNΦ

/-! ### The comparison -/

section Comparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The moments of one entry in the bound for the derivative along the interpolation. The third
derivative is at most `a`, and at most `a + d` on an unlikely event `B`. -/
@[blueprint "lem:entry-moments-bad-event"
  (title := /-- Moments of one entry -/)
  (statement := /-- Let $\mathbb E|x|^k\le\nu_kS^k$ for all $k$, $0\le v\le S^2$, $a,d\ge0$, and let $B$ be an event. Then $\mathbb E(|x|^3+2v|x|)(a+d\mathbf 1_B)\le a(\nu_3+2\nu_1)S^3+(2\nu_6+8\nu_2)S^6+d^2\,\mathbb P(B)$. -/)
  (proof := /-- With $y=|x|^3+2v|x|$ one has $yd\mathbf 1_B\le y^2+d^2\mathbf 1_B$ and $y^2\le2|x|^6+8v^2|x|^2$. -/)
  (latexEnv := "lemma")]
private theorem entry_integral_le [IsProbabilityMeasure P] {x : Ω → ℂ} {ν : ℕ → ℝ} {S v a d : ℝ}
    {B : Set Ω} (hB : MeasurableSet B) (hv0 : 0 ≤ v) (hv : v ≤ S ^ 2) (ha : 0 ≤ a)
    (hx : ∀ k : ℕ, Integrable (fun ω ↦ ‖x ω‖ ^ k) P ∧ ∫ ω, ‖x ω‖ ^ k ∂P ≤ ν k * S ^ k) :
    Integrable (fun ω ↦ (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) * (a + B.indicator (fun _ ↦ d) ω)) P ∧
      ∫ ω, (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) * (a + B.indicator (fun _ ↦ d) ω) ∂P ≤
        a * ((ν 3 + 2 * ν 1) * S ^ 3) + (2 * ν 6 + 8 * ν 2) * S ^ 6 + d ^ 2 * P.real B := by
  have hx1 : Integrable (fun ω ↦ ‖x ω‖) P ∧ ∫ ω, ‖x ω‖ ∂P ≤ ν 1 * S := by simpa using hx 1
  have hY : Integrable (fun ω ↦ ‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) P :=
    (hx 3).1.add (hx1.1.const_mul _)
  have hI : Integrable (fun ω ↦
      (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖) * (a + B.indicator (fun _ ↦ d) ω)) P := by
    refine ((hY.mul_const a).add ((hY.mul_const d).indicator hB)).congr (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B <;> simp [hω, mul_add]
  have hd : Integrable (B.indicator fun _ ↦ d ^ 2) P := (integrable_const _).indicator hB
  have i₁ : Integrable (fun ω ↦ a * (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖)) P := hY.const_mul a
  have i₂ : Integrable (fun ω ↦ 2 * ‖x ω‖ ^ 6) P := (hx 6).1.const_mul 2
  have i₃ : Integrable (fun ω ↦ 8 * v ^ 2 * ‖x ω‖ ^ 2) P := (hx 2).1.const_mul _
  refine ⟨hI, (integral_mono hI (((i₁.add i₂).add i₃).add hd) fun ω ↦ ?_).trans ?_⟩
  · have h0 : 0 ≤ ‖x ω‖ := norm_nonneg _
    simp only [Pi.add_apply]
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
      nlinarith [sq_nonneg (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖ - d), sq_nonneg (‖x ω‖ ^ 3 - 2 * v * ‖x ω‖),
        sq_nonneg (‖x ω‖ ^ 3 + 2 * v * ‖x ω‖), sq_nonneg d]
    · simp only [Set.indicator_of_notMem hω, add_zero]
      have : 0 ≤ 2 * ‖x ω‖ ^ 6 + 8 * v ^ 2 * ‖x ω‖ ^ 2 := by positivity
      linarith
  · rw [integral_add' ((i₁.add i₂).add i₃) hd, integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hx 3).1 (hx1.1.const_mul _), integral_const_mul,
      integral_indicator_const _ hB, smul_eq_mul]
    have b₁ : 2 * v * ∫ ω, ‖x ω‖ ∂P ≤ 2 * S ^ 2 * (ν 1 * S) :=
      mul_le_mul (by linarith) hx1.2 (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have b₂ : 8 * v ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P ≤ 8 * (S ^ 2) ^ 2 * (ν 2 * S ^ 2) :=
      mul_le_mul (by gcongr) (hx 2).2 (integral_nonneg fun _ ↦ by positivity) (by positivity)
    have b₃ := mul_le_mul_of_nonneg_left (add_le_add (hx 3).2 b₁) ha
    have b₄ := (hx 6).2
    nlinarith

open scoped Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A function with an integrable bound is integrable. -/
private theorem memLp_one_of_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {g : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : Integrable g P) (h : ∀ ω, ‖f ω‖ ≤ g ω) : MemLp f 1 P :=
  memLp_one_iff_integrable.2 (hg.mono' hf (.of_forall h))

omit [DecidableEq n] in
/-- A matrix of Wigner type is integrable. -/
private theorem memLp_one_of_isWignerType {H : Ω → Matrix n n ℂ} (h : IsWignerType H P) :
    MemLp H 1 P := by
  have := h.isProbabilityMeasure
  have hi (a b : n) : Integrable (fun ω ↦ ‖H ω a b‖) P :=
    ((h.memLp_two a b).integrable one_le_two).norm
  refine memLp_one_of_le (E := Matrix n n ℂ)
    (Measurable.of_eval_matrix _ h.measurable).aestronglyMeasurable
    (integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hi a b)
    fun ω ↦ ?_
  refine (Matrix.norm_le_iff (by positivity)).2 fun a b ↦ ?_
  exact (Finset.single_le_sum (f := fun b ↦ ‖H ω a b‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, ‖H ω a b‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a))

/-- **Comparison of a function whose third derivatives are small at typical matrices.** The function
`φ` is smooth in the sense that its composition with the projection `T` onto the Hermitian matrices
is so. Its third derivative in every entry is at most `K d`, and at most `K a` at the matrices in
`G`. -/
@[blueprint "lem:interpolation-comparison-typical"
  (title := /-- Comparison with a bound at typical matrices -/)
  (statement := /-- In the situation of \cref{thm:interpolation-comparison} let $\varphi$ be real and smooth at the Hermitian matrices, with bounded derivatives of order at most $3$. Let $G$ be a set of matrices and $K,a,d\ge0$. Suppose that $\|D^3_u\varphi(A+\Delta_{ij}(u))\|\le Kd$ for all Hermitian $A$ and all $i,j,u$, and that the bound is $Ka$ if $A\in G$ and $|u|\le|a_{ij}|$. Let $\mathbb E|(H_r)_{ij}|^k\le\nu_kS^k$, $\mathbb E|h_{ij}|^2\le S^2$ and $\mathbb P(H_r\notin G)\le\beta$ for $0<r<t$. Then $|\mathbb E\varphi(H_t)-\mathbb E\varphi(H)|\le\frac{tK}2N^2\big(a(\nu_3+2\nu_1)S^3+(2\nu_6+8\nu_2)S^6+d^2\beta\big)$. -/)
  (proof := /-- Apply \cref{thm:interpolation-comparison} with $M_{ij}=K(a+d\mathbf 1(H_r\notin G))$ and bound the expectations by \cref{lem:entry-moments-bad-event}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_interpolation_sub_le_of_typical {H Z : Ω → Matrix n n ℂ}
    {s : Matrix n n ℝ} {t : Matrix n n ℂ} (h : IsWignerType H P) (hZ : IsGaussianHermitian Z P s t)
    (hind : IndepFun H Z P) (hv : ∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P)
    {T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ} (hT : ∀ A : Matrix n n ℂ, A.IsHermitian → T A = A)
    {φ : Matrix n n ℂ → ℝ} (hφ : ContDiff ℝ 3 fun A ↦ φ (T A)) {K' : ℝ}
    (hK' : ∀ i ≤ 3, ∀ A, ‖iteratedFDeriv ℝ i (fun A ↦ φ (T A)) A‖ ≤ K') {K a d S β : ℝ}
    {ν : ℕ → ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) {G : Set (Matrix n n ℂ)}
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ i j u,
      ‖iteratedFDeriv ℝ 3 (fun u ↦ φ (A + hermitianSingle i j u)) u‖ ≤ K * d)
    (h₂ : ∀ A : Matrix n n ℂ, A.IsHermitian → A ∈ G → ∀ i j u, ‖u‖ ≤ ‖A i j‖ →
      ‖iteratedFDeriv ℝ 3 (fun u ↦ φ (A + hermitianSingle i j u)) u‖ ≤ K * a)
    (hvS : ∀ i j, varianceMatrix H P i j ≤ S ^ 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hm : ∀ r ∈ Set.Ioo 0 r₀, ∀ (k : ℕ) (i j : n),
      Integrable (fun ω ↦ ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) i j‖ ^ k) P ∧
      ∫ ω, ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) i j‖ ^ k ∂P ≤ ν k * S ^ k)
    (hG : ∀ r ∈ Set.Ioo 0 r₀,
      P.real {ω | Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω ∉ G} ≤ β) :
    |∫ ω, φ (Real.exp (-r₀ / 2) • H ω + √(1 - Real.exp (-r₀)) • Z ω) ∂P - ∫ ω, φ (H ω) ∂P| ≤
      K * (2⁻¹ * (Fintype.card n * (Fintype.card n * (a * ((ν 3 + 2 * ν 1) * S ^ 3) +
        (2 * ν 6 + 8 * ν 2) * S ^ 6 + d ^ 2 * β)))) * r₀ := by
  have := h.isProbabilityMeasure
  have hherm (r : ℝ) (ω : Ω) :
      (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω).IsHermitian :=
    ((h.isHermitian ω).smul (.all _)).add ((hZ.isHermitian ω).smul (.all _))
  have hline {A : Matrix n n ℂ} (hA : A.IsHermitian) (i j : n) (u : ℂ) :
      ‖iteratedFDeriv ℝ 3 (fun u ↦ (φ (T (A + hermitianSingle i j u)) : ℂ)) u‖ =
        ‖iteratedFDeriv ℝ 3 (fun u ↦ φ (A + hermitianSingle i j u)) u‖ := by
    have e : (fun u ↦ φ (A + hermitianSingle i j u)) =
        fun u ↦ φ (T (A + hermitianSingle i j u)) :=
      funext fun u ↦ by rw [hT _ (hA.add (isHermitian_hermitianSingle i j u))]
    rw [e]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (n := 3) (hφ.comp
      (contDiff_const.add (hermitianSingle i j).contDiff)).contDiffAt le_rfl
  have hmain := h.norm_integral_interpolation_sub_le hZ hind hv hp (f := fun A ↦ (φ (T A) : ℂ))
    (fun A _ ↦ (Complex.ofRealCLM.contDiff.comp hφ).contDiffAt) (K := K') (k := 0)
    (fun i hi A _ ↦ by
      rw [pow_zero, mul_one]
      exact (Complex.ofRealLI.norm_iteratedFDeriv_comp_left (n := 3) hφ.contDiffAt
        (by exact_mod_cast hi.trans (by norm_num))).trans_le (hK' i (hi.trans (by norm_num)) A))
    (by simpa using memLp_one_of_isWignerType h) hr₀
    (κ := K * (2⁻¹ * (Fintype.card n * (Fintype.card n * (a * ((ν 3 + 2 * ν 1) * S ^ 3) +
        (2 * ν 6 + 8 * ν 2) * S ^ 6 + d ^ 2 * β))))) fun r hr ↦ ?_
  · simp only [hT _ (hherm _ _), hT _ (h.isHermitian _), integral_complex_ofReal] at hmain
    rwa [← Complex.ofReal_sub, Complex.norm_real] at hmain
  set B := toMeasurable P {ω | Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω ∉ G} with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBr : P.real B ≤ β := by
    rw [measureReal_def, hB, measure_toMeasurable, ← measureReal_def]; exact hG r hr
  have hent (i j : n) := entry_integral_le (d := d) hBm (varianceMatrix_nonneg H P i j)
    (hvS i j) ha fun k ↦ hm r hr k i j
  refine ⟨fun _ _ ω ↦ K * (a + B.indicator (fun _ ↦ d) ω), fun i j ↦ .of_forall fun ω u hu ↦ ?_,
    fun i j ↦ ?_, ?_⟩
  · rw [hline (hherm r ω)]
    change _ ≤ K * (a + B.indicator (fun _ ↦ d) ω)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      exact (h₁ _ (hherm r ω) i j u).trans (by gcongr; linarith)
    · rw [Set.indicator_of_notMem hω, add_zero]
      refine h₂ _ (hherm r ω) ?_ i j u hu
      by_contra hc
      exact hω (subset_toMeasurable P _ hc)
  · simp only [mul_left_comm _ K]
    exact (hent i j).1.const_mul K
  · simp only [mul_left_comm _ K, integral_const_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)) hK
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hent i j).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hBr (sq_nonneg d)) _)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The error from using approximate eigenvalues inside a bounded smooth test. -/
-- leanbrowse: supporting = replacement at both endpoints
@[blueprint "lem:eigenvalue-approximation-expectation"
  (title := /-- Replacing eigenvalues inside an expectation -/)
  (statement := /-- Suppose a random Hermitian matrix belongs to $G$ except with probability $\beta$. Suppose $S\ge0$, $q>0$ and the scaled errors $S|L_j-\lambda_{k_j}|$ are at most $q^{-4}$ on $G$. For a test bounded with its first three derivatives by $K$, continuous after substitution of the approximate eigenvalues on Hermitian matrices, the expectations of the tests at $S(\lambda_{k_j}-g_j)$ and $S(L_j-g_j)$ differ by at most $Kq^{-4}+2K\beta$. -/)
  (proof := /-- Apply \cref{lem:expectation-from-likely-property} with the Lipschitz bound on $G$ and boundedness on its complement. -/)
  (latexEnv := "lemma")]
theorem abs_integral_sortedEigenvalues_sub_approx_le [IsProbabilityMeasure P] {X : Ω → Matrix n n ℂ}
    (hX : ∀ ω, (X ω).IsHermitian) (hXm : ∀ i j, Measurable fun ω ↦ X ω i j) {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} {K q β S : ℝ} (hF : ContDiff ℝ 3 F)
    (hK : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) (hq : 0 < q) (hs : 0 ≤ S)
    {k : Fin m → Fin (Fintype.card n)} {g : Fin m → ℝ}
    {L : Matrix n n ℂ → Fin m → ℝ} {G : Set (Matrix n n ℂ)}
    (hc : ∀ T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ, (∀ A, (T A).IsHermitian) →
      Continuous fun A ↦ F fun j ↦ S * (L (T A) j - g j))
    (he : ∀ A ∈ G, ∀ j, S * |L A j - A.sortedEigenvalues (k j)| ≤ (q ^ 4)⁻¹)
    (hβ : P.real {ω | X ω ∉ G} ≤ β) :
    |∫ ω, F (fun j ↦ S * ((X ω).sortedEigenvalues (k j) - g j)) ∂P -
      ∫ ω, F (fun j ↦ S * (L (X ω) j - g j)) ∂P| ≤
        K * (q ^ 4)⁻¹ + 2 * K * β := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  have hFK (x : Fin m → ℝ) : ‖F x‖ ≤ K := by simpa using hK 0 (by norm_num) x
  have hM : Measurable X := .of_eval_matrix _ hXm
  obtain ⟨T, hT, hTA, -⟩ := exists_continuousLinearMap_hermitianPart (n := n)
  have hφ := hc T hT
  have hφm : Measurable fun ω ↦
      F fun j ↦ S * (L (X ω) j - g j) := by
    have e : (fun ω ↦ F fun j ↦ S * (L (X ω) j - g j)) =
        (fun A ↦ F fun j ↦ S * (L (T A) j - g j)) ∘ X :=
      funext fun ω ↦ by rw [Function.comp_apply, hTA _ (hX ω)]
    rw [e]
    exact hφ.measurable.comp hM
  have hψm : Measurable fun ω ↦
      F fun j ↦ S * ((X ω).sortedEigenvalues (k j) - g j) :=
    hF.continuous.measurable.comp (measurable_pi_iff.2 fun j ↦ (((measurable_pi_apply (k j)).comp
      (measurable_sortedEigenvalues.comp hM)).sub_const _).const_mul _)
  rw [← integral_sub (.of_bound hψm.aestronglyMeasurable K (.of_forall fun ω ↦ hFK _))
    (.of_bound hφm.aestronglyMeasurable K (.of_forall fun ω ↦ hFK _))]
  refine abs_integral_le_of_measure_compl_le (p := fun ω ↦ X ω ∈ G)
    ((ofReal_measureReal (μ := P)).ge.trans (ENNReal.ofReal_le_ofReal hβ))
    (measureReal_nonneg.trans hβ) (by positivity) (fun ω hreg ↦ ?_) fun ω ↦ ?_
  · have hL (x y : Fin m → ℝ) : ‖F y - F x‖ ≤ K * ‖y - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x _ ↦ hF.differentiable (by norm_num) x)
        (fun x _ ↦ by simpa using hK 1 (by norm_num) x) (Set.mem_univ x) (Set.mem_univ y)
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have h₁ := he _ hreg j
    rw [Pi.sub_apply, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs, abs_sub_comm]
    exact h₁
  · have h₁ := norm_sub_le_of_le
      (hFK fun j ↦ S * ((X ω).sortedEigenvalues (k j) - g j))
      (hFK fun j ↦ S * (L (X ω) j - g j))
    rw [Real.norm_eq_abs] at h₁
    linarith

/-- The powers of the dimension in the comparison. -/
private theorem comparison_error_le {N Q b A c₁ c₂ c₃ S r : ℝ} {m : ℕ} (hN : 1 ≤ N)
    (_hQ : 0 ≤ Q) (hQs : 1 ≤ Q * √N) (hA : 0 ≤ A) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hr0 : 0 ≤ r)
    (hS : S = c₃ / √N) (hc₃ : 0 ≤ c₃) (e₄ : Q * √N * r ≤ N ^ (-(b / 2))) :
    2⁻¹ * (N * (N * (A * Q * (c₁ * S ^ 3) + c₂ * S ^ 6 +
      (A * N ^ 5) ^ 2 * (m * N ^ (-12 : ℝ))))) * r ≤
        (A * c₁ * c₃ ^ 3 + c₂ * c₃ ^ 6 + A ^ 2 * m) * N ^ (-(b / 2)) := by
  have hN0 : 0 < N := by linarith
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hs2 : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hs1 : 1 ≤ √N := Real.one_le_sqrt.2 hN
  have e₁ : N * N * S ^ 3 = c₃ ^ 3 * √N := by
    rw [hS, div_pow, ← mul_div_assoc, div_eq_iff (by positivity)]
    calc N * N * c₃ ^ 3 = (√N ^ 2) * (√N ^ 2) * c₃ ^ 3 := by rw [hs2]
      _ = _ := by ring
  have e₂ : N * N * S ^ 6 ≤ c₃ ^ 6 := by
    have : N * N * S ^ 6 = c₃ ^ 6 / N := by
      rw [hS, div_pow, show √N ^ 6 = (√N ^ 2) ^ 3 by ring, hs2]
      field_simp
    rw [this]
    exact div_le_self (by positivity) hN
  have e₃ : N * N * ((A * N ^ 5) ^ 2 * (m * N ^ (-12 : ℝ))) = A ^ 2 * m := by
    rw [Real.rpow_neg hN0.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hE : 0 ≤ A * c₁ * c₃ ^ 3 + c₂ * c₃ ^ 6 + A ^ 2 * m := by positivity
  have hmain : N * (N * (A * Q * (c₁ * S ^ 3) + c₂ * S ^ 6 +
      (A * N ^ 5) ^ 2 * (m * N ^ (-12 : ℝ)))) ≤
        (A * c₁ * c₃ ^ 3 + c₂ * c₃ ^ 6 + A ^ 2 * m) * (Q * √N) := by
    calc _ = A * c₁ * Q * (N * N * S ^ 3) + c₂ * (N * N * S ^ 6) +
          N * N * ((A * N ^ 5) ^ 2 * (m * N ^ (-12 : ℝ))) := by ring
      _ ≤ A * c₁ * Q * (c₃ ^ 3 * √N) + c₂ * c₃ ^ 6 + A ^ 2 * m := by
          rw [e₁, e₃]; gcongr
      _ ≤ A * c₁ * Q * (c₃ ^ 3 * √N) + c₂ * c₃ ^ 6 * (Q * √N) + A ^ 2 * m * (Q * √N) := by
          have s₁ : c₂ * c₃ ^ 6 ≤ c₂ * c₃ ^ 6 * (Q * √N) :=
            le_mul_of_one_le_right (by positivity) hQs
          have s₂ : A ^ 2 * m ≤ A ^ 2 * m * (Q * √N) :=
            le_mul_of_one_le_right (by positivity) hQs
          linarith
      _ = _ := by ring
  have hP := mul_nonneg (mul_nonneg hE (zero_le_one.trans hQs)) hr0
  calc _ ≤ 2⁻¹ * ((A * c₁ * c₃ ^ 3 + c₂ * c₃ ^ 6 + A ^ 2 * m) * (Q * √N)) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain (by norm_num)) hr0
    _ ≤ (A * c₁ * c₃ ^ 3 + c₂ * c₃ ^ 6 + A ^ 2 * m) * (Q * √N * r) := by
        rw [← mul_assoc _ _ r]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left e₄ hE

/-- Interpolate a smooth observable with entry derivative bound proportional to $Q$. -/
-- leanbrowse: supporting = smooth interpolation
@[blueprint "lem:smooth-observable-interpolation"
  (title := /-- Comparison of smooth observables -/)
  (statement := /-- In \cref{lem:interpolation-comparison-typical} take $a=AQ$, $d=AN^5$, $S=\sqrt{C/N}$, $\beta=mN^{-12}$, $N\ge1$, $A\ge1$, $1\le Q\sqrt N$ and $Q\sqrt N r\le N^{-b/2}$. The change is at most $K(A(\nu_3+2\nu_1)C^{3/2}+(2\nu_6+8\nu_2)C^3+A^2m)N^{-b/2}$. -/)
  (proof := /-- Apply \cref{lem:interpolation-comparison-typical} and bound $N^2 S^6$ and $N^2 d^2\beta$ independently of $N$. -/)
  (latexEnv := "lemma")]
theorem abs_integral_interpolation_sub_le_of_iteratedFDeriv_le {H Z : Ω → Matrix n n ℂ}
    {s : Matrix n n ℝ} {t : Matrix n n ℂ} (h : IsWignerType H P) (hZ : IsGaussianHermitian Z P s t)
    (hind : IndepFun H Z P) (hv : ∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P)
    {C Q b A K r : ℝ} {ν : ℕ → ℝ} {m : ℕ} (hC : IsFlat (varianceMatrix H P) C)
    (hν : ∀ k, 0 ≤ ν k) (hN : (1 : ℝ) ≤ Fintype.card n) (hQ : 0 ≤ Q)
    (hQs : 1 ≤ Q * √(Fintype.card n)) (hA : 1 ≤ A) (hK0 : 0 ≤ K)
    {φ : Matrix n n ℂ → ℝ} {G : Set (Matrix n n ℂ)}
    (hc : ∀ T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ, (∀ A, (T A).IsHermitian) →
      ContDiff ℝ 3 (fun A ↦ φ (T A)) ∧
        ∃ K' : ℝ, ∀ i ≤ 3, ∀ A, ‖iteratedFDeriv ℝ i (fun A ↦ φ (T A)) A‖ ≤ K')
    (hder : ∀ {B : Matrix n n ℂ}, B.IsHermitian → ∀ (i j : n) (u : ℂ),
      ‖iteratedFDeriv ℝ 3 (fun u ↦ φ (B + hermitianSingle i j u)) u‖ ≤
        K * (A * Fintype.card n ^ 5) ∧
      (B ∈ G → ‖u‖ ≤ ‖B i j‖ →
        ‖iteratedFDeriv ℝ 3 (fun u ↦ φ (B + hermitianSingle i j u)) u‖ ≤ K * (A * Q)))
    (hm : ∀ {u : ℝ}, 0 ≤ u → ∀ (l : ℕ) (i j : n),
      Integrable (fun ω ↦ ‖(Real.exp (-u / 2) • H ω + √(1 - Real.exp (-u)) • Z ω) i j‖ ^ l) P ∧
      ∫ ω, ‖(Real.exp (-u / 2) • H ω + √(1 - Real.exp (-u)) • Z ω) i j‖ ^ l ∂P ≤
        ν l * √(C / Fintype.card n) ^ l)
    (hβ : ∀ {u : ℝ}, 0 ≤ u → P.real {ω | Real.exp (-u / 2) • H ω + √(1 - Real.exp (-u)) • Z ω ∉
      G} ≤ m * (Fintype.card n : ℝ) ^ (-12 : ℝ))
    (hr : 0 ≤ r) (hrb : Q * √(Fintype.card n) * r ≤ (Fintype.card n : ℝ) ^ (-(b / 2))) :
    |∫ ω, φ (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) ∂P - ∫ ω, φ (H ω) ∂P| ≤
      K * ((A * (ν 3 + 2 * ν 1) * √C ^ 3 + (2 * ν 6 + 8 * ν 2) * √C ^ 6 + A ^ 2 * m) *
        (Fintype.card n : ℝ) ^ (-(b / 2))) := by
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have hν1 := hν 1; have hν2 := hν 2; have hν3 := hν 3; have hν6 := hν 6
  obtain ⟨T, hT, hTA, -⟩ := exists_continuousLinearMap_hermitianPart (n := n)
  obtain ⟨hφ, K', hK'⟩ := hc T hT
  have hvS (i j : n) : varianceMatrix H P i j ≤ √(C / Fintype.card n) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (hC.nonneg i) hN0.le)]; exact hC i j
  have a₃ := abs_integral_interpolation_sub_le_of_typical h hZ hind hv hp hTA
    (φ := φ) hφ hK'
    (K := K) (a := A * Q) (d := A * Fintype.card n ^ 5) (ν := ν)
    (β := m * (Fintype.card n : ℝ) ^ (-12 : ℝ)) hK0 (by positivity)
    (fun B hB i j u ↦ (hder hB i j u).1)
    (fun B hB hreg i j u hu ↦ (hder hB i j u).2 hreg hu)
    hvS hr (fun u hu l i j ↦ hm hu.1.le l i j) fun u hu ↦ hβ hu.1.le
  refine a₃.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (comparison_error_le hN hQ hQs (by linarith) (by positivity)
    (by positivity) hr (Real.sqrt_div' _ hN0.le) (Real.sqrt_nonneg _) hrb) hK0

end Comparison

open scoped Matrix.Norms.Elementwise

/-- **The interpolation with the Gaussian counterpart stays in the class of primitive Wigner-type
matrices**, with the same variance matrix and with moment bounds that depend only on those of
`H`. -/
@[blueprint "lem:interpolation-primitive-wigner"
  (title := /-- The interpolation satisfies the assumptions uniformly -/)
  (statement := /-- For every $\mu$ there is $\mu'$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, and let $Z$ be an independent centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $\mathbb E|Z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb EZ_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. For every $r\ge0$ the matrix $e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$ has the variance matrix of $H$ and satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu'$. -/)
  (proof := /-- \cref{thm:wigner-gaussian-interpolation}. The conditions on the variance matrix are the same. -/)
  (latexEnv := "lemma")]
theorem exists_isPrimitiveWignerType_interpolation (μ : ℕ → ℝ) :
    ∃ μ' : ℕ → ℝ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
      {P : Measure Ω} {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {C p : ℝ}
      {L : ℕ}, IsPrimitiveWignerType H P C p L μ → IsGaussianHermitian Z P s t → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      ∀ {r : ℝ}, 0 ≤ r →
        varianceMatrix (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) P =
          varianceMatrix H P ∧
        IsPrimitiveWignerType (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω)
          P C p L μ' := by
  obtain ⟨μ', hμ'⟩ := exists_isWignerType_interpolation.{u, v} μ
  refine ⟨μ', fun {n Ω _ _ _ P H Z s t C p L} hH hZ hind hv hp r hr ↦ ?_⟩
  obtain ⟨h₁, h₂, -, h₄⟩ := hμ' hH.isWignerType hH.moments hZ hind hv hp hr
  have e := Matrix.ext h₂
  exact ⟨e, h₁, by rw [e]; exact hH.isFlat, by rw [e]; exact hH.isUniformlyPrimitive, h₄⟩

/-- Regularity near finitely many points. -/
private theorem measureReal_not_forall_isRegularMatrixNear_le {n Ω : Type*} [Fintype n]
    [DecidableEq n] {_ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Matrix n n ℂ} {m : ℕ} {k : Fin m → Fin (Fintype.card n)} {g : Fin m → ℝ} {q x : ℝ}
    (hx : 0 ≤ x) (h : ∀ j, P {ω | IsRegularMatrixNear (X ω) (k j) (g j) q}ᶜ ≤ ENNReal.ofReal x) :
    P.real {ω | X ω ∉ {A | ∀ j, IsRegularMatrixNear A (k j) (g j) q}} ≤ m * x := by
  have hsub : {ω | X ω ∉ {A | ∀ j, IsRegularMatrixNear A (k j) (g j) q}} ⊆
      ⋃ j, {ω | IsRegularMatrixNear (X ω) (k j) (g j) q}ᶜ := fun ω hω ↦ by
    obtain ⟨j, hj⟩ := not_forall.1 hω
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun j _ ↦ ENNReal.toReal_le_of_le_ofReal hx (h j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The conditions on the dimension in the comparison. -/
-- leanbrowse: supporting = comparison estimates
@[blueprint "lem:regularization-scales"
  (title := /-- Absorbing comparison errors -/)
  (statement := /-- For $0<\theta\le1/40$, $120\theta\le b$, eventually $N^\theta\ge\max(100,10\log N)$, $N^{40\theta}\le N$ and $EN^{-b/2}+2N^{-4\theta}+4MN^{-12}\le N^{-\theta}$. -/)
  (proof := /-- Compare the exponents. -/)
  (latexEnv := "lemma")]
theorem eventually_regularization_scales {θ b : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 40)
    (hθb : 120 * θ ≤ b) (E M : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 10 * Real.log x ≤ x ^ θ ∧ 100 ≤ x ^ θ ∧ (x ^ θ) ^ 40 ≤ x ∧
      E * x ^ (-(b / 2)) + 2 * ((x ^ θ) ^ 4)⁻¹ + 4 * (M * x ^ (-12 : ℝ)) ≤ x ^ (-θ) := by
  filter_upwards [(isLittleO_log_rpow_atTop hθ).bound (by norm_num : (0 : ℝ) < 1 / 10),
    eventually_ge_atTop 1, Real.eventually_mul_rpow_le hθ 100,
    Real.eventually_mul_rpow_le (a := -(b / 2)) (b := -θ) (by linarith) (2 * E),
    Real.eventually_mul_rpow_le (a := -(4 * θ)) (b := -θ) (by linarith) 8,
    Real.eventually_mul_rpow_le (a := -12) (b := -θ) (by linarith) (16 * M)]
    with x hx hx1 h₁ h₂ h₃ h₄
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (by positivity)] at hx
  rw [Real.rpow_zero, mul_one] at h₁
  refine ⟨hx1, by linarith, h₁, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hx0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans_eq
      (Real.rpow_one _)
  · have e : ((x ^ θ) ^ 4)⁻¹ = x ^ (-(4 * θ)) := by
      rw [← Real.rpow_mul_natCast hx0.le, Real.rpow_neg hx0.le, mul_comm θ, Nat.cast_ofNat]
    rw [e]
    linarith

/-- **Removal of the Gaussian component for eigenvalues with given labels.** Let `H` be a
Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix and relative
moment bounds. Let `Z` be an independent Gaussian Hermitian matrix with the same variances and
pseudo-variances, and let `H_r = e ^ (-r / 2) H + √(1 - e ^ (-r)) Z`. Let `k_1, …, k_m` be labels of
bulk eigenvalues with quantiles `g_1, …, g_m`. For every function `F` with derivatives up to order
`3` of size at most `K`, the expectations of `F (N (λ_{k_j} - g_j))_j` for `H_r` and `H` differ by
at most `K N ^ (-ν)`, if `r ≤ N ^ (-1 / 2 - b)`. The exponent `ν` and the threshold for `N` depend
only on the constants. No repulsion of the eigenvalues is assumed. The theorem covers complex
Hermitian and real symmetric matrices, since `Z` has the pseudo-variances of `H`.

The result is purely asymptotic. The proof needs `100 ≤ N ^ θ` with an exponent `θ ≤ 1 / 40`, so the
threshold `N₀` is at least `10 ^ 80`, and nothing is said about matrices of a practical size. -/
@[blueprint "thm:label-comparison"
  (title := /-- Removal of the Gaussian component, fixed labels -/)
  (statement := /-- For all $C,p,R\in\mathbb R$, $L,m\in\mathbb N$, $\rho_*,c,\delta,b>0$ and all $\mu$ there are $\nu>0$ and $N_0$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$ and dimension $N\ge N_0$, and let $\rho$ be the density of states of its variance matrix. Let $Z$ be a centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, independent of $H$, with $\mathbb E|Z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb EZ_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. Put $H_r=e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$. Let $0\le k_j<N$ and $g_j\in\mathbb R$ for $1\le j\le m$, with $\rho\ge\rho_*$ on $[g_j-c,g_j+c]$, $|N\rho((-\infty,g_j])-(N-k_j)|\le R$, and, if $L\ne1$, $|g_j|\ge\delta$. Let $F\colon\mathbb R^m\to\mathbb R$ be three times continuously differentiable with $\|D^iF\|_\infty\le K$ for $i\le3$. For $0\le r\le N^{-1/2-b}$, $\big|\mathbb EF\big((N(\lambda_{k_j}(H_r)-g_j))_j\big)-\mathbb EF\big((N(\lambda_{k_j}(H)-g_j))_j\big)\big|\le KN^{-\nu}$. -/)
  (proof := /-- Let $\theta=\min(\frac1{40},\frac b{120})$ and $q=N^\theta$. By \cref{lem:interpolation-primitive-wigner} all $H_r$ satisfy \cref{def:primitive-wigner-type} with the same variance matrix and the same constants. So by \cref{prop:regular-near-overwhelming} each $H_r$ is regular near all $g_j$ with probability at least $1-mN^{-12}$. By \cref{lem:eigenvalue-approximation-expectation} one may replace the eigenvalues of $H_r$ and $H$ by their smooth versions. These are compared by \cref{lem:smooth-observable-interpolation}, whose assumption on the derivatives is \cref{prop:bulk-regularized-eigenvalue-derivative}. The errors are at most constants times $KN^{-b/2}$, $Kq^{-4}$ and $KN^{-12}$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_integral_sortedEigenvalues_interpolation_sub_le (C p : ℝ) (L : ℕ) (R : ℝ)
    (m : ℕ) {ρ c δ b : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ) (hb : 0 < b) (μ : ℕ → ℝ) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
      {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → IsGaussianHermitian Z P s t → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      N₀ ≤ Fintype.card n → ∀ {k : Fin m → Fin (Fintype.card n)} {g : Fin m → ℝ},
      (∀ j, (L = 1 ∨ δ ≤ |g j|) ∧
        ENNReal.ofReal ρ • volume.restrict (Set.Icc (g j - c) (g j + c)) ≤
          densityOfStates (varianceMatrix H P) ∧
        |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic (g j)) -
          (Fintype.card n - k j)| ≤ R) →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 F →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) →
      ∀ {r : ℝ}, 0 ≤ r → r ≤ (Fintype.card n : ℝ) ^ (-1 / 2 - b) →
      |∫ ω, F (fun j ↦ Fintype.card n *
          ((Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω).sortedEigenvalues (k j) -
            g j)) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * ((H ω).sortedEigenvalues (k j) - g j)) ∂P| ≤
          K * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨μ', hμ'⟩ := exists_isPrimitiveWignerType_interpolation.{u, v} μ
  obtain ⟨A, hA, hder⟩ :=
    exists_forall_norm_iteratedFDeriv_bulkRegularizedEigenvalue_le.{u}
  set θ : ℝ := min (1 / 40) (b / 120)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 40 := min_le_left _ _
  have hθb : 120 * θ ≤ b := by linarith [min_le_right (1 / 40 : ℝ) (b / 120)]
  obtain ⟨N₁, h₁⟩ := exists_forall_measure_compl_isRegularMatrixNear_le.{u, v} C p L R hρ hc hδ hθ
    hθ1 (D := 12) (by norm_num) μ'
  set E : ℝ := A * (|μ' 3| + 2 * |μ' 1|) * √C ^ 3 + (2 * |μ' 6| + 8 * |μ' 2|) * √C ^ 6 + A ^ 2 * m
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_regularization_scales hθ hθ1 hθb E m))
  refine ⟨θ, hθ, max N₁ N₂, ?_⟩
  intro n Ω _ _ _ _ _ P H Z s t hH hZ hind hv hp hN k g hg F K hF hK r hr hrb
  obtain ⟨h1N, hNlog, hNq, hq40, hNE⟩ := h₂ _ ((le_max_right _ _).trans hN)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  have := hH.isWignerType.isProbabilityMeasure
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have e (x : Fin m → ℝ) : F x = F 0 := congrArg F (Subsingleton.elim _ _)
    simp only [e, sub_self, abs_zero]
    positivity
  -- all matrices of the interpolation are regular near all points
  have hX {u : ℝ} (hu : 0 ≤ u) := hμ' hH hZ hind hv hp hu
  have hβ {u : ℝ} (hu : 0 ≤ u) := measureReal_not_forall_isRegularMatrixNear_le (k := k) (g := g)
    (by positivity) fun j ↦ h₁ (hX hu).2 ((le_max_left _ _).trans hN) (k := k j) (g := g j)
      (hg j).1 (by rw [(hX hu).1]; exact (hg j).2.1) (by rw [(hX hu).1]; exact (hg j).2.2)
  have hH0 (ω : Ω) : Real.exp (-0 / 2) • H ω + √(1 - Real.exp (-0)) • Z ω = H ω := by simp
  let q := (Fintype.card n : ℝ) ^ θ
  have hq := Real.one_le_rpow h1N hθ.le
  let L' := fun (B : Matrix n n ℂ) (j : Fin m) ↦ bulkRegularizedEigenvalue B (k j) (g j) q
  have hsm (T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (hT : ∀ B, (T B).IsHermitian) :=
    exists_forall_norm_iteratedFDeriv_comp_bulkRegularizedEigenvalue_le (V := Matrix n n ℂ)
      (T := T.toLinearMap) hT hq (by exact_mod_cast h1N) hF hK (fun l ↦ (k l : ℕ)) g
  have herr (B : Matrix n n ℂ) (hreg : ∀ j, IsRegularMatrixNear B (k j) (g j) q) (j : Fin m) :=
    (hreg j).mul_abs_bulkRegularizedEigenvalue_sub_le hNq hq40 hNlog
  have hrep := fun {X : Ω → Matrix n n ℂ} (h : IsWignerType X P) ↦
    abs_integral_sortedEigenvalues_sub_approx_le (P := P) (L := L') (k := k) (g := g)
      (G := {B | ∀ j, IsRegularMatrixNear B (k j) (g j) q}) (β := m *
        (Fintype.card n : ℝ) ^ (-12 : ℝ)) h.isHermitian h.measurable hF hK
      (zero_lt_one.trans_le hq) hN0.le (fun T hT ↦ (hsm T hT).1.continuous) herr
  have a₁ := hrep (hX hr).2.isWignerType (hβ hr)
  have a₂ := hrep hH.isWignerType (by simpa only [hH0] using hβ le_rfl)
  have hQ : 1 ≤ q ^ 60 * √(Fintype.card n) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (Real.one_le_sqrt.2 h1N)
  have hrQ : q ^ 60 * √(Fintype.card n) * r ≤ (Fintype.card n : ℝ) ^ (-(b / 2)) := by
    let N : ℝ := Fintype.card n
    calc q ^ 60 * √N * r ≤ N ^ (60 * θ) * N ^ (1 / 2 : ℝ) * N ^ (-1 / 2 - b) := by
          unfold q
          rw [← Real.rpow_mul_natCast hN0.le, mul_comm θ, ← Real.sqrt_eq_rpow, Nat.cast_ofNat]
          gcongr
      _ = N ^ (60 * θ + 1 / 2 + (-1 / 2 - b)) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
  have a₃ := abs_integral_interpolation_sub_le_of_iteratedFDeriv_le hH.isWignerType hZ hind hv hp
    (ν := fun l ↦ |μ' l|) hH.isFlat (fun _ ↦ abs_nonneg _) h1N (by positivity) hQ hA hK0
    (φ := fun B ↦ F fun j ↦ Fintype.card n * (L' B j - g j))
    (G := {B | ∀ j, IsRegularMatrixNear B (k j) (g j) q}) hsm (fun hB i j u ↦ by
      have h := hder hNq hq40 hF hK hB k g i j u
      exact ⟨h.1, fun hreg hu ↦ h.2 hreg
        (hu.trans ((hreg (Classical.arbitrary _)).norm_apply_le i j))⟩) (fun {u} hu l i j ↦ by
      refine ⟨((hX hu).2.moments l i j).1, ((hX hu).2.moments l i j).2.trans ?_⟩
      rw [(hX hu).1]
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      gcongr
      exact hH.isFlat i j) hβ hr hrQ
  have htri := (abs_sub_le _ _ _).trans (add_le_add a₁ ((abs_sub_le _ _ _).trans
    (add_le_add a₃ ((abs_sub_comm _ _).trans_le a₂))))
  refine htri.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hNE hK0))
  ring

end RandomMatrix

end
