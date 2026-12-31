/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.MatrixStability
public import ProbLib.RandomMatrix.LocalLaw.Continuity

import Architect
import ProbLib.Analysis.Average
import ProbLib.Analysis.PowerScales
import ProbLib.RandomMatrix.LocalLaw.LargeHeight
import ProbLib.RandomMatrix.Model.Independence

/-!
# The continuity argument on the whole spectrum: setting and rough bound

We prove a rough bound for the Green function on the vertical grid from height one to `z`.
The solution bound and cubic stability are needed only above `Re z`.
The bad component starts small, changes little between adjacent points and cannot cross
the band excluded by the cubic equation.

## Main definitions

* `RandomMatrix.ContinuitySetting`: the assumptions of the argument, with all constants.

## Main statements

* `RandomMatrix.ContinuitySetting.continuity`: a bound of the bad component that improves itself holds on
  the whole grid.
* `RandomMatrix.ContinuitySetting.rough`: the rough bound.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Section 4.

## Tags

random matrix, local law, continuity argument, cubic equation, Wigner-type matrix
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (gridPoint gridPoint_re gridPoint_im gridPoint_im_mem
  norm_gridPoint_succ_sub_le norm_gridPoint_le
  norm_greenFunction_sub_solution_sub_le diagonalError)
open scoped Topology

namespace RandomMatrix

universe u

/-! ### The setting -/

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C Φ R r K K₂ l γ : ℝ} {μ : ℕ → ℝ} {w t t' : ∀ i, ℂ → n i → ℂ}

/-- The assumptions of the continuity argument with all constants. It is public only because the argument
extends over several files, and is not meant for other use. -/
@[blueprint "def:continuity-setting"
  (title := /-- Setting of the continuity argument -/)
  (statement := /-- Consider a family of random matrices $H$ of Wigner type, \cref{def:wigner-type}, of dimension $N\ge1$ with variances at most $C/N$ and relative moment bounds, \cref{def:relative-moment-bounds}, whose variance matrices are stable above $\operatorname{Re}z$ with constants $R,r,K$, \cref{def:matrix-cubic-stable}, and spectral parameters with $N^{-1+\gamma}\le\operatorname{Im}z\le1$ and $|z|+1\le R$, $0<\gamma\le1\le K$. The solution $m$ of \cref{def:qve-the-solution} is bounded by $\Phi$ on this line. The number $0<\lambda\le r$ is so small that $32K_2\lambda\le1$ and that at every point of this line of modulus at most $R$ a matrix $G$ with $|G_{ab}-m_a\delta_{ab}|\le\lambda$ is nearly diagonal with constants $K_2,\lambda$, \cref{def:near-diagonal}. -/)]
-- leanbrowse: supporting = the assumptions of one proof, collected
structure ContinuitySetting (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i))
    (z : ι → ℂ) (C Φ R r K K₂ l γ : ℝ) (μ : ℕ → ℝ) (w t t' : ∀ i, ℂ → n i → ℂ) : Prop where
  /-- The matrices are not empty. -/
  nonempty : ∀ i, Nonempty (n i)
  /-- The matrices are of Wigner type. -/
  wigner : ∀ i, IsWignerType (H i) (P i)
  /-- The variances are at most `C / N`. -/
  flat : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C
  /-- The moments of the entries are bounded relative to the variances. -/
  moments : ∀ i, HasRelativeMomentBounds (H i) (P i) μ
  /-- The cubic stability of the equation, with the weights `w`, `t` and `t'`. -/
  stable : ∀ i, IsCubicStable (varianceMatrix (H i) (P i)) {(z i).re} R r K (w i) (t i) (t' i)
  /-- The solution is bounded by `Φ` on the line through the target. -/
  bounded : ∀ i (x : ℂ), x.re = (z i).re → 0 < x.im →
    QVE.IsBoundedSolution (varianceMatrix (H i) (P i)).toKernel 0 Φ x
    (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 x)
  /-- A matrix at distance at most `l` from the diagonal matrix of the solution is nearly diagonal. -/
  near : ∀ i (x : ℂ), x.re = (z i).re → 0 < x.im → ‖x‖ ≤ R → ∀ G : Matrix (n i) (n i) ℂ,
    (∀ a b, ‖(G - diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 x)) a b‖ ≤ l) →
      G.IsNearDiagonal K₂ l
  /-- The constant of stability is at least one. -/
  one_le_K : 1 ≤ K
  /-- The constant for nearly diagonal matrices is at least one. -/
  one_le_K₂ : 1 ≤ K₂
  /-- The distance `l` between `G` and `diag m` in the argument is positive. -/
  l_pos : 0 < l
  /-- The distance `l` is in the range in which the equation is stable. -/
  l_le : l ≤ r
  /-- The distance `l` is small compared with the constant for nearly diagonal matrices. -/
  mul_l_le : 32 * K₂ * l ≤ 1
  /-- The exponent of the smallest height is positive. -/
  γ_pos : 0 < γ
  /-- The exponent of the smallest height is at most one. -/
  γ_le : γ ≤ 1
  /-- The height is at least `N ^ (-1 + γ)`. -/
  le_im : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im
  /-- The height is at most one. -/
  im_le : ∀ i, (z i).im ≤ 1
  /-- The vertical segment from `z` to height one is in the disc of radius `R`. -/
  norm_le : ∀ i, ‖z i‖ + 1 ≤ R

namespace ContinuitySetting

/-- The grid with `N ^ 12` steps. -/
@[blueprint "def:continuity-point"
  (title := /-- The fine grid -/)
  (statement := /-- Let $z_j$, $0\le j\le N^{12}$, be the points of the grid of \cref{def:vertical-grid} with $N^{12}$ steps, $z_0=\operatorname{Re}z+i$ and $z_{N^{12}}=z$. -/)]
-- leanbrowse: supporting = the grid of one proof
abbrev point (m : Type*) [Fintype m] (z : ℂ) (j : ℕ) : ℂ := gridPoint z (Fintype.card m ^ 12) j

/-- Closeness of `G` to `diag m` at one point, with constant `l`. -/
@[blueprint "def:continuity-close"
  (title := /-- Closeness at a point of the grid -/)
  (statement := /-- $G(z_j)$ is close to $\operatorname{diag}m(z_j)$ if $|G_{ab}(z_j)-m_a(z_j)\delta_{ab}|\le\lambda$ for all $a,b$, with $z_j$ from \cref{def:continuity-point}. -/)]
-- leanbrowse: supporting = abbreviation for one proof
def CloseAt (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i)) (z : ι → ℂ)
    (l : ℝ) (i : ι) (ω : Ω i) (j : ℕ) : Prop :=
  ∀ a b, ‖(greenFunction (H i ω) (point (n i) (z i) j) - diagonal
    (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (point (n i) (z i) j))) a b‖ ≤ l

/-- The bad component along the grid. -/
@[blueprint "def:continuity-bad"
  (title := /-- The bad component on the grid -/)
  (statement := /-- $\theta_j$ is the bad component of \cref{def:matrix-bad-size} at the point $z_j$ of \cref{def:continuity-point}. -/)]
-- leanbrowse: supporting = abbreviation for one proof
def badAt (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i)) (z : ι → ℂ)
    (i : ι) (ω : Ω i) (j : ℕ) : ℝ :=
  badSize (varianceMatrix (H i) (P i)) (H i ω) (point (n i) (z i) j)

/-- The errors in the equation along the grid. -/
@[blueprint "def:continuity-error"
  (title := /-- The errors on the grid -/)
  (statement := /-- $d_k(z_j)$ is the error of \cref{def:diagonal-error} at the point $z_j$ of \cref{def:continuity-point}. -/)]
-- leanbrowse: supporting = abbreviation for one proof
def errorAt (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i)) (z : ι → ℂ)
    (i : ι) (ω : Ω i) (j : ℕ) (k : n i) : ℂ :=
  diagonalError (varianceMatrix (H i) (P i)) 0 (H i ω) (point (n i) (z i) j) k

/-- The scale `v` along the grid. -/
@[blueprint "def:continuity-average-im"
  (title := /-- The average imaginary part on the grid -/)
  (statement := /-- $v_j$ is the number of \cref{def:matrix-average-im} at the point $z_j$ of \cref{def:continuity-point}. -/)]
-- leanbrowse: supporting = abbreviation for one proof
def averageImAt (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i)) (z : ι → ℂ)
    (i : ι) (j : ℕ) : ℝ :=
  averageIm (varianceMatrix (H i) (P i)) (point (n i) (z i) j)

/-- The cubic polynomial along the grid. -/
@[blueprint "def:continuity-polynomial"
  (title := /-- The cubic polynomial on the grid -/)
  (statement := /-- $p_j(T)=T^3+B_jT^2+A_jT$ with the scales $B_j$, $A_j$ of \cref{def:matrix-quadratic-scale,def:matrix-linear-scale} at the point $z_j$ of \cref{def:continuity-point}. -/)]
-- leanbrowse: supporting = abbreviation for one proof
def polynomialAt (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (P : ∀ i, Measure (Ω i)) (z : ι → ℂ)
    (i : ι) (j : ℕ) (T : ℝ) : ℝ :=
  T ^ 3 + quadraticScale (varianceMatrix (H i) (P i)) (point (n i) (z i) j) * T ^ 2 +
    linearScale (varianceMatrix (H i) (P i)) (point (n i) (z i) j) * T

/-- The dimension is positive. -/
@[blueprint "lem:continuity-card-pos"
  (title := /-- The dimension is positive -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, $N\ge1$. -/)
  (proof := /-- Part of the definition. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = restates an assumption
theorem card_pos (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) : 0 < Fintype.card (n i) :=
  Fintype.card_pos_iff.2 (S.nonempty i)

/-- The height is positive. -/
@[blueprint "lem:continuity-im-pos"
  (title := /-- The height is positive -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, $\operatorname{Im}z>0$. -/)
  (proof := /-- $\operatorname{Im}z\ge N^{-1+\gamma}>0$, \cref{lem:continuity-card-pos}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary
theorem im_pos (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) : 0 < (z i).im := (inv_sqrt_mul_le (S.card_pos i) (S.le_im i)).1

/-- The points of the grid are in the domain of the law. -/
@[blueprint "lem:continuity-grid"
  (title := /-- Position of the grid -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, the points of \cref{def:continuity-point} satisfy $\operatorname{Re}z_j=\operatorname{Re}z$, $\operatorname{Im}z_j>0$, $N^{-1+\gamma}\le\operatorname{Im}z_j\le1$ and $|z_j|\le R$. -/)
  (proof := /-- $\operatorname{Im}z\le\operatorname{Im}z_j\le1$ and $|z_j|\le|z|+1$ by \cref{lem:continuity-im-pos,lem:vertical-grid-im-mem,lem:vertical-grid-norm}, and \cref{lem:vertical-grid-re} gives the real part. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary position of the grid
theorem grid (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) {j : ℕ} (hj : j ≤ Fintype.card (n i) ^ 12) :
    0 < (point (n i) (z i) j).im ∧ (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (point (n i) (z i) j).im ∧
      (point (n i) (z i) j).im ≤ 1 ∧ (point (n i) (z i) j).re = (z i).re ∧
      ‖point (n i) (z i) j‖ ≤ R := by
  obtain ⟨h1, h2⟩ := gridPoint_im_mem (S.im_le i) hj
  exact ⟨(S.im_pos i).trans_le h1, (S.le_im i).trans h1, h2, gridPoint_re _ _ _,
    (norm_gridPoint_le (S.im_pos i) (S.im_le i) hj).trans (S.norm_le i)⟩

/-- The product of the dimension and the height is at least `N ^ γ` on the grid. -/
@[blueprint "lem:continuity-rpow-le"
  (title := /-- Lower bound for the height -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, $N^\gamma\le N\operatorname{Im}z_j$ for the points of \cref{def:continuity-point}. -/)
  (proof := /-- \cref{lem:continuity-grid,lem:power-le-local-parameter}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary
theorem rpow_le (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) {j : ℕ} (hj : j ≤ Fintype.card (n i) ^ 12) :
    (Fintype.card (n i) : ℝ) ^ γ ≤ Fintype.card (n i) * (point (n i) (z i) j).im := by
  have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast S.card_pos i
  exact Real.rpow_le_mul_of_rpow_neg_one_add_le hN (S.grid i hj).2.1

/-- Bounds for the average imaginary part on the grid. -/
@[blueprint "lem:continuity-scales"
  (title := /-- Bounds for the average imaginary part -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, $\operatorname{Im}z_j\le Kv_j$ and $0<v_j\le K$ for the numbers of \cref{def:continuity-average-im}. -/)
  (proof := /-- \cref{def:matrix-cubic-stable} at the points of \cref{lem:continuity-grid}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = restates an assumption on the grid
theorem scales (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) {j : ℕ} (hj : j ≤ Fintype.card (n i) ^ 12) :
    (point (n i) (z i) j).im ≤ K * averageImAt H P z i j ∧ 0 < averageImAt H P z i j ∧
      averageImAt H P z i j ≤ K := by
  obtain ⟨h1, -, -, hre, h2⟩ := S.grid i hj
  obtain ⟨a, b, c, -⟩ := (S.stable i).bounds _ hre h1 h2
  exact ⟨a, b, c⟩

/-- The grid polynomial dominates the cube. -/
@[blueprint "lem:grid-poly-lower"
  (title := /-- The grid polynomial dominates the cube -/)
  (statement := /-- Under \cref{def:continuity-setting}, $p_j(T)\ge T^3$ for $T\ge0$, with $p_j$ from \cref{def:continuity-polynomial}. -/)
  (proof := /-- Use \cref{lem:continuity-grid,def:matrix-cubic-stable,lem:matrix-scales-pos} for the signs of the coefficients. -/)
  (latexEnv := "lemma")]
private theorem pow_three_le_poly (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    (i : ι) {j : ℕ} (hj : j ≤ Fintype.card (n i) ^ 12) {T : ℝ}
    (hT : 0 ≤ T) : T ^ 3 ≤ polynomialAt H P z i j T := by
  obtain ⟨h1, -, -, hre, h2⟩ := S.grid i hj
  obtain ⟨a, b, -⟩ := scales_pos h1 ((S.stable i).bounds _ hre h1 h2).2.1
  unfold polynomialAt
  have : 0 ≤ quadraticScale (varianceMatrix (H i) (P i)) (point (n i) (z i) j) * T ^ 2 := by
    positivity
  have : 0 ≤ linearScale (varianceMatrix (H i) (P i)) (point (n i) (z i) j) * T := by positivity
  linarith

/-- The bad component at height `1` is of size `1 / N`. -/
@[blueprint "lem:grid-projection-start"
  (title := /-- Initial projection at height one -/)
  (statement := /-- Under \cref{def:continuity-setting}, $\theta_0\le N^\varepsilon/N$ with overwhelming probability for every $\varepsilon>0$, with $\theta$ from \cref{def:continuity-bad}. -/)
  (proof := /-- Use the weights of \cref{def:matrix-cubic-stable} in \cref{thm:averaged-local-law-large-height} with \cref{lem:sub-diagonal-zero,lem:vertical-grid-im,lem:continuity-grid}. -/)
  (latexEnv := "lemma")]
private theorem start (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | badAt H P z i ω 0 ≤ (Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) : ℝ)⁻¹} := by
  have h0 (i : ι) : (point (n i) (z i) 0).im = 1 := by simp [point, gridPoint_im]
  have h := stochDominated_norm_average_sub_solution_of_le_im S.wigner S.flat S.moments
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) one_pos
    (z := fun i ↦ point (n i) (z i) 0) (R := R) (fun i ↦ (h0 i).ge)
    (fun i ↦ by
      rw [h0, mul_one]
      exact (Complex.abs_re_le_norm _).trans (S.grid i (Nat.zero_le _)).2.2.2.2)
    (w := fun i ↦ w i (point (n i) (z i) 0)) (B := K)
    fun i k ↦
      let ⟨hpos, _, _, hre, hnorm⟩ := S.grid i (Nat.zero_le _)
      ((S.stable i).norm_weight_le _ hre hpos hnorm k).1
  refine (h ε hε).mono fun i ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, h0, mul_one] at hω
  obtain ⟨hpos, -, -, hre, hnorm⟩ := S.grid i (Nat.zero_le _)
  rw [Set.mem_ofPred_eq, badAt, (S.stable i).badSize_eq _ hre hpos hnorm]
  exact hω

/-- From one point of the grid to the next, all quantities change by at most `N ^ (-2)`. -/
@[blueprint "lem:grid-projection-step"
  (title := /-- One step on the grid -/)
  (statement := /-- Under \cref{def:continuity-setting}, for all large $N$ and every sample, $\theta_{j+1}\le\theta_j+N^{-2}$ and closeness with constant $b$ implies closeness with $b+N^{-2}$ at the next point, \cref{def:continuity-bad,def:continuity-close}. -/)
  (proof := /-- Use \cref{lem:continuity-grid,lem:continuity-im-pos,lem:vertical-grid-step} in \cref{def:matrix-cubic-stable,lem:green-sub-solution-lipschitz}. Absorb constants by \cref{lem:size-eventually-ge}. -/)
  (latexEnv := "lemma")]
private theorem step (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t') :
    ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, ∀ ω, ∀ j, j < Fintype.card (n i) ^ 12 →
      badAt H P z i ω (j + 1) ≤ badAt H P z i ω j + ((Fintype.card (n i) : ℝ) ^ 2)⁻¹ ∧
      ∀ l', CloseAt H P z l' i ω j →
        CloseAt H P z (l' + ((Fintype.card (n i) : ℝ) ^ 2)⁻¹) i ω (j + 1) := by
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) (4 * K)] with i hN ω j hj
  have hK := S.one_le_K
  set N : ℝ := (Fintype.card (n i) : ℝ) with hNdef
  have hN4 : 4 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hA := (S.wigner i).isHermitian ω
  obtain ⟨a1, a2, -, ha, a4⟩ := S.grid i (Nat.succ_le_of_lt hj)
  obtain ⟨b1, b2, -, hb, b4⟩ := S.grid i hj.le
  have hlow : N⁻¹ ≤ N ^ (-1 + γ) :=
    Real.inv_le_of_rpow_neg_one_add_le (by linarith) S.γ_pos.le le_rfl
  have hd : ‖point (n i) (z i) (j + 1) - point (n i) (z i) j‖ ≤ (N ^ 12)⁻¹ := by
    have := norm_gridPoint_succ_sub_le (S.im_pos i) (S.im_le i) (Fintype.card (n i) ^ 12) j
    rwa [Nat.cast_pow] at this
  have hd3 : ‖point (n i) (z i) (j + 1) - point (n i) (z i) j‖ ^ (3⁻¹ : ℝ) ≤ (N ^ 4)⁻¹ := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hd (by norm_num)).trans_eq ?_
    rw [show (N ^ 12)⁻¹ = ((N ^ 4)⁻¹) ^ 3 by rw [inv_pow, ← pow_mul]]
    have := Real.pow_rpow_inv_natCast (x := (N ^ 4)⁻¹) (by positivity) (n := 3) (by norm_num)
    exact_mod_cast this
  have hN8 : N ^ 2 ≤ N ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  constructor
  · refine ((S.stable i).badSize_le_add _ (point (n i) (z i) j) N⁻¹ ha hb (by positivity)
      (hlow.trans a2) (hlow.trans b2) a4 b4 _ hA).trans (add_le_add_right ?_ _)
    calc _ ≤ K * (2 / N⁻¹ * (N ^ 4)⁻¹ + 2 / N⁻¹ ^ 2 * (N ^ 12)⁻¹) := by gcongr
      _ = 2 * K * (N ^ 3)⁻¹ * (1 + (N ^ 7)⁻¹) := by field_simp
      _ ≤ 2 * K * (N ^ 3)⁻¹ * 2 := by
        gcongr
        have : (N ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        linarith
      _ ≤ N * (N ^ 3)⁻¹ := by
        have : 0 ≤ (N ^ 3)⁻¹ := by positivity
        nlinarith
      _ = _ := by field_simp
  · intro l' hcl a b
    have h1 := norm_greenFunction_sub_solution_sub_le (varianceMatrix (H i) (P i)) 0 hA a1 b1 a b
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hcl a b) (h1.trans ?_))
    calc _ ≤ 2 * ((N ^ 12)⁻¹ / (N⁻¹ * N⁻¹)) := by
          gcongr
          exacts [hlow.trans a2, hlow.trans b2]
      _ = 2 * (N ^ 10)⁻¹ := by field_simp
      _ ≤ N * (N ^ 10)⁻¹ := by gcongr; linarith
      _ = (N ^ 9)⁻¹ := by field_simp
      _ ≤ (N ^ 2)⁻¹ := by gcongr

/-- The continuity argument, with the assumptions at height `1` and on the grid checked. -/
@[blueprint "prop:continuity-step"
  (title := /-- The continuity argument on the grid -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, let $\varepsilon_0>0$ and let $N^{-1+7\varepsilon_0}\le Q\le1$ for large $N$. Suppose that with overwhelming probability, \cref{def:overwhelming}, for every $j$ the bound $\theta_k\le N^{-\varepsilon_0}Q$ for all $k<j$ implies that $G(z_j)$ is close to $\operatorname{diag}m(z_j)$, \cref{def:continuity-close}, that the errors of \cref{def:continuity-error} are at most a number $D_j\le1$, and that $K\big(D_j^2+|\frac1N\sum_kt_kd_k|+|\frac1N\sum_kt_k^{\prime}d_k|\big)N^{15\varepsilon_0}<p_j(Q)$, \cref{def:continuity-polynomial}, with the weights $t,t^{\prime}$ of \cref{def:matrix-cubic-stable}. Then with overwhelming probability $\theta_j\le N^{-\varepsilon_0}Q$ for all $j$, \cref{def:continuity-bad}. -/)
  (proof := /-- Use \cref{lem:grid-projection-start,lem:grid-projection-step} for the initial and successive bounds. Apply (6) of \cref{def:matrix-cubic-stable} with $u=N^{\varepsilon_0}$ by \cref{lem:continuity-im-pos,lem:continuity-card-pos,lem:size-const-le,lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "proposition")]
-- leanbrowse: supporting = step of the proof of the local law
theorem continuity (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Q : ι → ℝ}
    (hQ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ) ^ (-1 + 7 * ε₀) ≤ Q i ∧ Q i ≤ 1) {D : ∀ i, Ω i → ℕ → ℝ}
    (h : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        (∀ k < j, badAt H P z i ω k ≤ Q i / (Fintype.card (n i) : ℝ) ^ ε₀) →
        CloseAt H P z l i ω j ∧ D i ω j ≤ 1 ∧ (∀ k, ‖errorAt H P z i ω j k‖ ≤ D i ω j) ∧
        K * (D i ω j ^ 2 + ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, t i (point (n i) (z i) j) k *
              errorAt H P z i ω j k‖ +
            ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, t' i (point (n i) (z i) j) k *
              errorAt H P z i ω j k‖) *
          ((Fintype.card (n i) : ℝ) ^ ε₀) ^ 15 < polynomialAt H P z i j (Q i)}) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        badAt H P z i ω j ≤ Q i / (Fintype.card (n i) : ℝ) ^ ε₀} := by
  refine ((S.start hε₀).inter h).mono_eventually ?_
  filter_upwards [S.step, hQ, eventually_const_le_rpow (fun i ↦ Fintype.card (n i)) (2 * K ^ 3) hε₀]
    with i hstep ⟨hQ0, hQ1⟩ hu ω ⟨h0, hω⟩
  have hN0 : 0 < Fintype.card (n i) := S.card_pos i
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast hN0
  set N : ℝ := (Fintype.card (n i) : ℝ)
  have hNp : 0 < N := by linarith
  have h5 : N ^ (-1 + 2 * ε₀) ≤ Q i / (N ^ ε₀) ^ 5 := by
    rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hNp.le,
      ← Real.rpow_add hNp]
    refine le_trans (le_of_eq ?_) hQ0
    congr 1; push_cast; ring
  refine (S.stable i).continuity (z i) (Fintype.card (n i) ^ 12) rfl (S.im_pos i) (S.im_le i)
    (S.norm_le i) (H i ω) (Q i) (N ^ ε₀) (D i ω) ((S.wigner i).isHermitian ω)
    (le_trans (by positivity) hQ0) hQ1 hu ?_ (fun j hj ↦ ?_) fun j hj hprev ↦ ?_
  · refine le_trans (le_trans h0 ?_) h5
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · refine (hstep ω j hj).1.trans (add_le_add_right (le_trans ?_ h5) _)
    rw [← Real.rpow_natCast, ← Real.rpow_neg hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  · obtain ⟨a, b, c, d⟩ := hω j hj hprev
    refine ⟨fun k ↦ ?_, b, c, d⟩
    simpa using (a k k).trans S.l_le

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- The number of points of the grid is polynomial. -/
@[blueprint "lem:continuity-card-grid"
  (title := /-- Number of points of the grid -/)
  (statement := /-- The grid of \cref{def:continuity-point} has at most $N^{13}$ points for $N\ge2$. -/)
  (proof := /-- $N^{12}+1\le N^{13}$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary
theorem eventually_card_grid_le :
    ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (Fin (Fintype.card (n i) ^ 12 + 1)) : ℝ) ≤
        (Fintype.card (n i) : ℝ) ^ (13 : ℝ) := by
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 2] with i hi
  rw [Fintype.card_fin, show (13 : ℝ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
  push_cast
  have h4 : (1 : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ 12 := one_le_pow₀ (by linarith)
  calc (Fintype.card (n i) : ℝ) ^ 12 + 1 ≤ (Fintype.card (n i) : ℝ) ^ 12 * 2 := by linarith
    _ ≤ (Fintype.card (n i) : ℝ) ^ 12 * Fintype.card (n i) := by gcongr
    _ = _ := by ring

/-- Small errors, off-diagonal entries and bad component improve the constant of closeness at a point of the
grid. -/
@[blueprint "lem:grid-half"
  (title := /-- Improved closeness at one point -/)
  (statement := /-- Under \cref{def:continuity-setting}, suppose \cref{def:continuity-close} holds with $\lambda$ and the errors, off-diagonal entries and bad component have modulus at most $x\le1$ with $(4K+2)x\le\lambda$. Then closeness holds with $\lambda/2$. -/)
  (proof := /-- Apply \cref{def:matrix-cubic-stable} on \cref{lem:continuity-grid} and combine the entry bounds by \cref{lem:norm-sub-diagonal-entry}. -/)
  (latexEnv := "lemma")]
private theorem closeAt_half (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {i : ι} {ω : Ω i} {j : ℕ} (hj : j ≤ Fintype.card (n i) ^ 12) (hcl : CloseAt H P z l i ω j)
    {x : ℝ} (hx : (4 * K + 2) * x ≤ l) (hx1 : x ≤ 1) (hb : badAt H P z i ω j ≤ x)
    (hd : ∀ k, ‖errorAt H P z i ω j k‖ ≤ x)
    (hoff : ∀ a b, a ≠ b → ‖greenFunction (H i ω) (point (n i) (z i) j) a b‖ ≤ x) :
    CloseAt H P z (l / 2) i ω j := by
  obtain ⟨g1, -, -, hre, g2⟩ := S.grid i hj
  have hK := S.one_le_K
  have hx0 : 0 ≤ x := (norm_nonneg _).trans (hd (S.nonempty i).some)
  refine norm_sub_diagonal_apply_le (fun k ↦ ?_) fun a b hab ↦ (hoff a b hab).trans (by nlinarith)
  refine ((S.stable i).norm_sub_le _ hre g1 g2 (H i ω) _ ((S.wigner i).isHermitian ω) hx1 hd
    (fun k ↦ by simpa using (hcl k k).trans S.l_le) k).trans ?_
  have : K * (badAt H P z i ω j + x) ≤ K * (x + x) := by gcongr
  exact this.trans (by linarith)

/-- Closeness on the grid, as long as the bad component is small at the previous points. -/
@[blueprint "lem:grid-chain"
  (title := /-- Closeness conditional on earlier projections -/)
  (statement := /-- Under \cref{def:continuity-setting}, for $\varepsilon_0>0$ with overwhelming probability at each grid point $j$, if $\theta_k\le N^{-\gamma/16-\varepsilon_0}$ for $k<j$ then \cref{def:continuity-close} holds and the errors there are at most $N^{-\gamma/4}$. -/)
  (proof := /-- Start by \cref{prop:close-at-height-one,lem:sub-diagonal-zero,lem:vertical-grid-im}. Use \cref{prop:errors-on-grid-of-close,lem:continuity-card-grid,lem:continuity-grid,lem:grid-error-power}. Iterate \cref{lem:grid-half,lem:grid-projection-step} using \cref{lem:continuity-card-pos,lem:size-absorb-const,lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "lemma")]
private theorem chain (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        (∀ k < j, badAt H P z i ω k ≤
          (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) / (Fintype.card (n i) : ℝ) ^ ε₀) →
        CloseAt H P z l i ω j ∧
          ∀ k, ‖errorAt H P z i ω j k‖ ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 4))} := by
  have hγ := S.γ_pos
  have hK := S.one_le_K
  have hl := S.l_pos
  have h1 := overwhelminglyLikely_forall_errors_le_of_close S.wigner S.flat S.moments
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) hγ
    (κ := fun i ↦ Fin (Fintype.card (n i) ^ 12 + 1)) (Z := fun i j ↦ point (n i) (z i) j) (c := 13)
    eventually_card_grid_le (fun i j ↦ (S.grid i (Nat.lt_succ_iff.1 j.isLt)).2.1)
    (fun i j ↦ (S.grid i (Nat.lt_succ_iff.1 j.isLt)).1)
    (fun i j ↦ (S.grid i (Nat.lt_succ_iff.1 j.isLt)).2.2.1)
    (fun i j ↦
      let ⟨hpos, _, _, hre, _⟩ := S.grid i (Nat.lt_succ_iff.1 j.isLt)
      S.bounded i _ hre hpos)
    S.one_le_K₂ hl.le S.mul_l_le
    (fun i j ω hω ↦
      let ⟨hpos, _, _, hre, hnorm⟩ := S.grid i (Nat.lt_succ_iff.1 j.isLt)
      S.near i _ hre hpos hnorm _ hω) (show 0 < γ / 4 by positivity)
  have h0 := overwhelminglyLikely_norm_sub_solution_le_of_im_eq_one
    (z := fun i ↦ point (n i) (z i) 0) (R := R) S.wigner S.flat S.moments
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) hl
    (fun i ↦ by simp [point, gridPoint_im])
    fun i ↦ (Complex.abs_re_le_norm _).trans (S.grid i (Nat.zero_le _)).2.2.2.2
  refine (h1.inter h0).mono_eventually ?_
  filter_upwards [S.step,
    eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) ((4 * K + 2) / l)
    (show -(γ / 16) < 0 by linarith), eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i))
    (2 / l) (show (-2 : ℝ) < 0 by norm_num)] with i hstep hx h2 ω ⟨hω, hω0⟩
  have hN0 : 0 < Fintype.card (n i) := S.card_pos i
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast hN0
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one₀ hl] at hx h2
  have hy : (Fintype.card (n i) : ℝ) ^ (-(γ / 4)) ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hx1 : (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hx0 : 0 < (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) := by positivity
  have h2' : ((Fintype.card (n i) : ℝ) ^ 2)⁻¹ ≤ l / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    push_cast
    linarith
  have herr (j : ℕ) (hj : j ≤ Fintype.card (n i) ^ 12) (hcl : CloseAt H P z l i ω j) :
      (∀ k, ‖errorAt H P z i ω j k‖ ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 4))) ∧
      ∀ a b, a ≠ b → ‖greenFunction (H i ω) (point (n i) (z i) j) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ (-(γ / 4)) := by
    obtain ⟨h3, h4⟩ := hω ⟨j, Nat.lt_succ_of_le hj⟩ hcl
    have h5 := rpow_mul_inv_sqrt_le (S.card_pos i) (S.grid i hj).2.1
    exact ⟨fun k ↦ (h3 k).trans h5, fun a b hab ↦ (h4 a b hab).trans h5⟩
  have key (j : ℕ) : j ≤ Fintype.card (n i) ^ 12 → (∀ k < j, badAt H P z i ω k ≤
      (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) / (Fintype.card (n i) : ℝ) ^ ε₀) →
      CloseAt H P z l i ω j := by
    induction j with
    | zero => exact fun _ _ ↦ hω0
    | succ j ih =>
      intro hj hprev
      have hcl := ih (by lia) fun k hk ↦ hprev k (by lia)
      obtain ⟨h3, h4⟩ := herr j (by lia) hcl
      have hb : badAt H P z i ω j ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 16)) :=
        (hprev j (by lia)).trans (div_le_self hx0.le (Real.one_le_rpow hN hε₀.le))
      have h5 := S.closeAt_half (by lia) hcl hx hx1 hb (fun k ↦ (h3 k).trans hy)
        fun a b hab ↦ (h4 a b hab).trans hy
      exact fun a b ↦ ((hstep ω j (by lia)).2 (l / 2) h5 a b).trans (by linarith)
  exact fun j hj hprev ↦ ⟨key j hj hprev, (herr j hj (key j hj hprev)).1⟩

/-- **The rough bound.** On the whole grid `G` is close to `diag m`, and the bad component is small. -/
@[blueprint "prop:continuity-rough"
  (title := /-- The rough bound on the grid -/)
  (statement := /-- In the setting of \cref{def:continuity-setting}, with overwhelming probability, \cref{def:overwhelming}, for every point $z_j$ of \cref{def:continuity-point}, $G(z_j)$ is close to $\operatorname{diag}m(z_j)$, \cref{def:continuity-close}, and $\theta_j\le N^{-\gamma/16}$, \cref{def:continuity-bad}. -/)
  (proof := /-- Apply \cref{lem:grid-chain,prop:continuity-step} with $\varepsilon_0=\gamma/400$. Use \cref{lem:continuity-grid,def:matrix-cubic-stable,lem:average-norm-le} for the two error projections and \cref{lem:grid-poly-lower,lem:continuity-card-pos,lem:size-absorb-const,lem:overwhelming-mono-eventually} for the strict inequality. -/)
  (latexEnv := "proposition")]
-- leanbrowse: supporting = first step of the proof of the local law
theorem rough (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t') :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
    {ω | ∀ j ≤ Fintype.card (n i) ^ 12, CloseAt H P z l i ω j ∧
      badAt H P z i ω j ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 16))} := by
  have hγ := S.γ_pos
  have hγ1 := S.γ_le
  have hK := S.one_le_K
  have hε₀ : 0 < γ / 400 := by positivity
  have hch := S.chain hε₀
  have h1 (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast S.card_pos i
  have h := S.continuity hε₀ (Q := fun i ↦ (Fintype.card (n i) : ℝ) ^ (-(γ / 16)))
    (D := fun i _ _ ↦ (Fintype.card (n i) : ℝ) ^ (-(γ / 4)))
    (.of_forall fun i ↦ ⟨Real.rpow_le_rpow_of_exponent_le (h1 i) (by linarith),
      Real.rpow_le_one_of_one_le_of_nonpos (h1 i) (by linarith)⟩) (hch.mono_eventually ?_)
  · refine (hch.inter h).mono fun i ω ⟨hω, hω'⟩ j hj ↦ ⟨(hω j hj fun k hk ↦ hω' k (by lia)).1,
      (hω' j hj).trans (div_le_self (by positivity) (Real.one_le_rpow (h1 i) hε₀.le))⟩
  · filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (K * (1 + 2 * K) + 1)
      (show -(γ / 4) + 15 * (γ / 400) < 3 * -(γ / 16) by linarith)] with i hi ω hω j hj hprev
    obtain ⟨hcl, hd⟩ := hω j hj hprev
    have hNe := S.nonempty i
    have hN := h1 i
    have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
    obtain ⟨g1, -, -, hre, g2⟩ := S.grid i hj
    have hy1 : (Fintype.card (n i) : ℝ) ^ (-(γ / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
    refine ⟨hcl, hy1, hd, lt_of_lt_of_le ?_ (S.pow_three_le_poly i hj (by positivity))⟩
    have weights := (S.stable i).norm_weight_le _ hre g1 g2
    have a1 := norm_inv_card_mul_sum_mul_le (fun k ↦ (weights k).2.1) hd
    have a2 := norm_inv_card_mul_sum_mul_le (fun k ↦ (weights k).2.2) hd
    rw [Real.rpow_add hN0] at hi
    set y := (Fintype.card (n i) : ℝ) ^ (-(γ / 4))
    have hy0 : 0 < y := by positivity
    have e1 : ((Fintype.card (n i) : ℝ) ^ (γ / 400)) ^ 15 =
        (Fintype.card (n i) : ℝ) ^ (15 * (γ / 400)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    have e2 : ((Fintype.card (n i) : ℝ) ^ (-(γ / 16))) ^ 3 =
        (Fintype.card (n i) : ℝ) ^ (3 * -(γ / 16)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    rw [e1, e2]
    refine lt_of_lt_of_le ?_ hi
    have hu : 0 < (Fintype.card (n i) : ℝ) ^ (15 * (γ / 400)) := by positivity
    have a3 : y ^ 2 ≤ y := by nlinarith
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hu
    calc _ ≤ K * (y + K * y + K * y) := by gcongr
      _ = K * (1 + 2 * K) * y := by ring
      _ < _ := by linarith

end ContinuitySetting

end Family

end RandomMatrix

end

end
