/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.LinearStability

import Architect
import ProbLib.Analysis.Average
import ProbLib.QVE.Finite

/-!
# A criterion for linear stability

Let `s` be a flat symmetric matrix and `m` the solution of the quadratic vector equation for `s` and a shift.
The linearisation of the equation at `m` is the operator `u ↦ u - m ^ 2 * S u`. If `m` is bounded and this
operator has a bounded inverse for the supremum norm, then the equation is linearly stable. No uniform
primitivity and no lower bound for the density are needed, so the criterion applies to other models, once the
inverse is bounded. As an example we treat the case that `s` or `m` is small.

## Main statements

* `QVE.exists_forall_isLinearlyStable_of_norm_le_mul`: the criterion.
* `QVE.exists_forall_isLinearlyStable_of_mul_sq_le`: the case `|C| * Φ ^ 2 ≤ 1 / 2`.

## Tags

quadratic vector equation, stability, linearisation, Green function
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace QVE

universe u

section OneMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {a : n → ℝ} {z : ℂ} {C F K l D : ℝ} {A : Matrix n n ℂ} {m : n → ℂ}

/-- The linearised equation for `diag G - m`, with the error and a quadratic remainder on the right. -/
private theorem sub_sub_sq_mul_sum_eq (hs : ∀ i j, 0 ≤ s i j) (hz : 0 < z.im)
    (hm : m = solution s.toKernel a z) (hA : A.IsHermitian) (k : n) :
    (greenFunction A z k k - m k) - m k ^ 2 * ∑ j, (s k j : ℂ) * (greenFunction A z j j - m j) =
      m k ^ 2 * diagonalError s a A z k + m k * (greenFunction A z k k - m k) *
        (diagonalError s a A z k + ∑ j, (s k j : ℂ) * (greenFunction A z j j - m j)) := by
  have hg0 : greenFunction A z k k ≠ 0 :=
    (isPerturbedSolution_greenFunction (a := a) hs hA hz).ne_zero k
  have h1 := (solution_toKernel_spec hs a hz k).1
  rw [← hm] at h1
  have hm0 : m k ≠ 0 := left_ne_zero_of_mul (h1.trans_ne (neg_ne_zero.2 one_ne_zero))
  have h2 : diagonalError s a A z k + ∑ j, (s k j : ℂ) * (greenFunction A z j j - m j) =
      (m k)⁻¹ - (greenFunction A z k k)⁻¹ := by
    have h3 : z + a k + ∑ j, (s k j : ℂ) * m j = -(m k)⁻¹ := by
      field_simp
      linear_combination h1
    simp only [diagonalError, mul_sub, sum_sub_distrib]
    linear_combination -h3
  have h4 : greenFunction A z k k - m k = m k * greenFunction A z k k *
      (diagonalError s a A z k + ∑ j, (s k j : ℂ) * (greenFunction A z j j - m j)) := by
    rw [h2]
    field_simp
  linear_combination h4

/-- The distance is at most a constant times the error, if the distance is at most `l` and `l` is small. -/
private theorem norm_greenFunction_sub_le (hs : ∀ i j, 0 ≤ s i j) (hC : IsFlat s C) (hz : 0 < z.im)
    (hm : m = solution s.toKernel a z) (hF : ∀ k, ‖m k‖ ≤ F) (hl : 0 ≤ l)
    (hKl : K * F * |C| * l ≤ 1 / 2)
    (hinv : ∀ (u : n → ℂ) (B : ℝ),
      (∀ k, ‖u k - m k ^ 2 * ∑ j, (s k j : ℂ) * u j‖ ≤ B) → ∀ k, ‖u k‖ ≤ K * B)
    (hA : A.IsHermitian) (hd : ∀ k, ‖diagonalError s a A z k‖ ≤ D)
    (hcl : ∀ k, ‖greenFunction A z k k - m k‖ ≤ l) (k : n) :
    ‖greenFunction A z k k - m k‖ ≤ 2 * K * (F ^ 2 + F * l) * D := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF k)
  have : Nonempty n := ⟨k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k ↦ ‖greenFunction A z k k - m k‖
  set U := ‖greenFunction A z k₀ k₀ - m k₀‖
  have hU : 0 ≤ U := norm_nonneg _
  have h1 : U ≤ K * (F ^ 2 * D + F * l * (D + |C| * U)) :=
    hinv (fun k ↦ greenFunction A z k k - m k) _ (fun k ↦ by
      rw [sub_sub_sq_mul_sum_eq hs hz hm hA k]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_mul, norm_pow]
        gcongr
        exacts [hF k, hd k]
      · rw [norm_mul, norm_mul]
        gcongr
        exacts [hF k, hcl k, norm_add_le_of_le (hd k) (hC.norm_sum_mul_le hs hk₀ k)]) k₀
  have h2 := mul_le_mul_of_nonneg_right hKl hU
  refine (hk₀ k).trans ?_
  change U ≤ _
  linarith

omit [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] in
/-- Averages with weights `w` are averages of `x - m ^ 2 * S x` with weights `v`: the dual equation. -/
private theorem exists_dual_weights (hs : ∀ i j, 0 ≤ s i j) (hC : IsFlat s C)
    (hsymm : ∀ i j, s i j = s j i) (hF : ∀ k, ‖m k‖ ≤ F)
    (hinv : ∀ (u : n → ℂ) (B : ℝ),
      (∀ k, ‖u k - m k ^ 2 * ∑ j, (s k j : ℂ) * u j‖ ≤ B) → ∀ k, ‖u k‖ ≤ K * B)
    {w : n → ℂ} {B : ℝ} (hw : ∀ k, ‖w k‖ ≤ B) :
    ∃ v : n → ℂ, (∀ k, ‖v k‖ ≤ (1 + |C| * (K * F ^ 2)) * B) ∧
      ∀ x : n → ℂ, ∑ k, w k * x k = ∑ k, v k * (x k - m k ^ 2 * ∑ j, (s k j : ℂ) * x j) := by
  let T : (n → ℂ) →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun u k ↦ u k - m k ^ 2 * ∑ j, (s k j : ℂ) * u j
      map_add' := fun u v ↦ by ext k; simp [mul_add, sum_add_distrib]; ring
      map_smul' := fun r u ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
        congr 1
        exact sum_congr rfl fun j _ ↦ by ring }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    refine fun u hu ↦ funext fun k ↦ ?_
    simpa using hinv u 0 (fun k ↦ (norm_eq_zero.2 (congrFun hu k)).le) k
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hT fun k ↦ m k ^ 2 * w k
  replace hu (k : n) : u k - m k ^ 2 * ∑ j, (s k j : ℂ) * u j = m k ^ 2 * w k := congrFun hu k
  have hub : ∀ k, ‖u k‖ ≤ K * (F ^ 2 * B) := hinv u _ fun k ↦ by
    have : 0 ≤ F := (norm_nonneg _).trans (hF k)
    rw [hu, norm_mul, norm_pow]
    gcongr
    exacts [hF k, hw k]
  refine ⟨fun k ↦ w k + ∑ j, (s k j : ℂ) * u j, fun k ↦ ?_, fun x ↦ ?_⟩
  · exact (norm_add_le_of_le (hw k) (hC.norm_sum_mul_le hs hub k)).trans_eq (by ring)
  · have h1 : ∑ k, (∑ j, (s k j : ℂ) * u j) * x k = ∑ k, u k * ∑ j, (s k j : ℂ) * x j := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by rw [hsymm k j]; ring
    simp only [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [h1, add_sub_assoc, left_eq_add, sub_eq_zero, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by linear_combination (∑ j, (s k j : ℂ) * x j) * hu k

end OneMatrix

/-- **A criterion for linear stability.** Let `s` be symmetric and flat with constant `C`, let the solution
`m` be bounded by `Φ` at `z`, and suppose that the linearised equation has a bounded inverse for the supremum
norm: if `u - m ^ 2 * S u` is bounded by `B`, then `u` is bounded by `K * B`. Then the equation is linearly
stable at `z`. The constants depend only on `C`, `Φ` and `K`. -/
@[blueprint "prop:linear-stable-criterion"
  (title := /-- Linear stability from the inverse of the linearised equation -/)
  (statement := /-- For all $C,\Phi\in\mathbb R$ and $K\ge0$ there are $\lambda>0$ and $K'\ge0$ with the following property. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$, let $a$ be a real vector and $\operatorname{Im}z>0$, and let the solution $m$ of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$ satisfy $|m_k(z)|\le\Phi$ for all $k$. Suppose that $\max_k|u_k|\le K\max_k\bigl|u_k-m_k(z)^2\sum_js_{kj}u_j\bigr|$ for all complex vectors $u$. Then the equation is linearly stable at $z$ with constants $\Phi,\lambda,K'$, \cref{def:matrix-linear-stable}. -/)
  (proof := /-- Let $g$ be the diagonal of a Green function with errors $d$, and $u=g-m$. The equations for $g$, \cref{lem:green-diagonal-perturbed}, and $m$, \cref{lem:qve-solution-matrix}, give $u-m^2Su=m^2d+mu(d+Su)$. The operator $S$ is bounded for the supremum norm, \cref{lem:flat-sup-norm}. If $|u|\le\lambda$ with $\lambda$ small, the hypothesis bounds $|u|$ by a constant times $\max|d|$. For the averages let $u'$ solve $u'-m^2Su'=m^2w$ and put $v=w+Su'$, so that $\sum w_kx_k=\sum v_k(x-m^2Sx)_k$ for all $x$, since $S$ is symmetric. Take $x=u$ and $t=vm^2$; the remainder is quadratic in $d$, \cref{lem:average-norm-le}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isLinearlyStable_of_norm_le_mul (C Φ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ lam K' : ℝ, 0 < lam ∧ 0 ≤ K' ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → IsFlat s C → (∀ i j, s i j = s j i) → 0 < z.im →
      (∀ k, ‖solution s.toKernel a z k‖ ≤ Φ) →
      (∀ (u : n → ℂ) (B : ℝ), (∀ k, ‖u k - solution s.toKernel a z k ^ 2 *
        ∑ j, (s k j : ℂ) * u j‖ ≤ B) → ∀ k, ‖u k‖ ≤ K * B) →
      IsLinearlyStable s a Φ lam K' z := by
  set l : ℝ := 1 / (2 * (K * |Φ| * |C| + 1)) with hl
  have hl0 : 0 < l := by positivity
  set K₁ := 2 * K * (|Φ| ^ 2 + |Φ| * l)
  set V := 1 + |C| * (K * |Φ| ^ 2)
  refine ⟨l, K₁ + V * |Φ| ^ 2 + V * |Φ| * (K₁ + |C| * K₁ ^ 2), hl0, by positivity,
    fun {n _ _ _ _ s a z} hs hC hsymm hz hm hinv ↦ ?_⟩
  have hKl : K * |Φ| * |C| * l ≤ 1 / 2 := by
    rw [hl, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hF (k : n) := (hm k).trans (le_abs_self Φ)
  have c₁ : 0 ≤ K₁ := by positivity
  have c₂ : 0 ≤ V * |Φ| ^ 2 := by positivity
  have c₃ : 0 ≤ V * |Φ| * (K₁ + |C| * K₁ ^ 2) := by positivity
  refine ⟨hm, fun {A D} hA hd hcl k ↦ (norm_greenFunction_sub_le hs hC hz rfl hF hl0.le hKl hinv
    hA hd hcl k).trans ?_, fun {w B} hw ↦ ?_⟩
  · have hD : 0 ≤ D := (norm_nonneg _).trans (hd k)
    gcongr
    linarith
  obtain ⟨v, hv, hdual⟩ := exists_dual_weights hs hC hsymm hF hinv
    fun k ↦ (hw k).trans (le_abs_self B)
  refine ⟨fun k ↦ v k * solution s.toKernel a z k ^ 2, fun k ↦ ?_, fun {A D} hA hd hcl ↦ ?_⟩
  · rw [norm_mul, norm_pow]
    calc _ ≤ V * |B| * |Φ| ^ 2 := by gcongr; exacts [hv k, hF k]
      _ = V * |Φ| ^ 2 * |B| := by ring
      _ ≤ _ := by gcongr; linarith
  rcases isEmpty_or_nonempty n with _ | _
  · simp only [univ_eq_empty, sum_empty, mul_zero, sub_self, norm_zero]
    positivity
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd (Classical.arbitrary n))
  have hU := norm_greenFunction_sub_le hs hC hz rfl hF hl0.le hKl hinv hA hd hcl
  rw [hdual, ← mul_sub, ← sum_sub_distrib]
  have h1 := norm_inv_card_mul_sum_mul_le hv (f := fun k ↦ solution s.toKernel a z k *
      (greenFunction A z k k - solution s.toKernel a z k) * (diagonalError s a A z k +
        ∑ j, (s k j : ℂ) * (greenFunction A z j j - solution s.toKernel a z j)))
    (D := |Φ| * (K₁ * D) * (D + |C| * (K₁ * D))) fun k ↦ by
      rw [norm_mul, norm_mul]
      gcongr
      exacts [hF k, hU k, norm_add_le_of_le (hd k) (hC.norm_sum_mul_le hs hU k)]
  refine (le_of_eq_of_le (congrArg (fun S ↦ ‖(Fintype.card n : ℂ)⁻¹ * S‖)
    (sum_congr rfl fun k _ ↦ ?_)) h1).trans ?_
  · rw [sub_sub_sq_mul_sum_eq hs hz rfl hA k]
    ring
  · calc _ = V * |Φ| * (K₁ + |C| * K₁ ^ 2) * |B| * D ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- **Linear stability for small variances or a small solution.** If `s` is symmetric and flat with constant
`C`, `m` is bounded by `Φ` at `z`, and `|C| * Φ ^ 2 ≤ 1 / 2`, then the equation is linearly stable at `z`.
Since `|m| ≤ 1 / Im z`, the condition holds in particular for `Φ = 1 / Im z` and `Im z ≥ √(2 |C|)`. -/
@[blueprint "cor:linear-stable-small"
  (title := /-- Linear stability for small variances -/)
  (statement := /-- For all $C,\Phi\in\mathbb R$ with $|C|\Phi^2\le\frac12$ there are $\lambda>0$ and $K\ge0$ such that the following holds. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$, let $a$ be a real vector and $\operatorname{Im}z>0$, and let the solution $m$ of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $a$ satisfy $|m_k(z)|\le\Phi$ for all $k$. Then the equation is linearly stable at $z$ with constants $\Phi,\lambda,K$, \cref{def:matrix-linear-stable}. -/)
  (proof := /-- By \cref{lem:flat-sup-norm} the operator $u\mapsto m^2Su$ has norm at most $\frac12$ for the supremum norm, so the hypothesis of \cref{prop:linear-stable-criterion} holds with the constant $2$. -/)
  (latexEnv := "corollary")]
theorem exists_forall_isLinearlyStable_of_mul_sq_le {C Φ : ℝ} (h : |C| * Φ ^ 2 ≤ 1 / 2) :
    ∃ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → IsFlat s C → (∀ i j, s i j = s j i) → 0 < z.im →
      (∀ k, ‖solution s.toKernel a z k‖ ≤ Φ) → IsLinearlyStable s a Φ lam K z := by
  obtain ⟨lam, K, hlam, hK, H⟩ := exists_forall_isLinearlyStable_of_norm_le_mul.{u} C Φ zero_le_two
  refine ⟨lam, K, hlam, hK, fun {n _ _ _ _ s a z} hs hC hsymm hz hm ↦
    H hs hC hsymm hz hm fun u B hB k ↦ ?_⟩
  have : Nonempty n := ⟨k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k ↦ ‖u k‖
  have h1 := norm_le_norm_add_norm_sub' (u k₀) (solution s.toKernel a z k₀ ^ 2 *
    ∑ j, (s k₀ j : ℂ) * u j)
  have h2 : ‖solution s.toKernel a z k₀ ^ 2 * ∑ j, (s k₀ j : ℂ) * u j‖ ≤
      Φ ^ 2 * (|C| * ‖u k₀‖) := by
    rw [norm_mul, norm_pow]
    gcongr
    exacts [hm k₀, hC.norm_sum_mul_le hs hk₀ k₀]
  have h3 := mul_le_mul_of_nonneg_right h (norm_nonneg (u k₀))
  refine (hk₀ k).trans ?_
  change ‖u k₀‖ ≤ _
  linarith [hB k₀]

end QVE

end
