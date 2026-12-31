/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import ProbLib.Probability.Concentration.LinearMoment

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import ProbLib.Analysis.LpNormBound

/-!
# Moments of quadratic forms in independent variables

Let `(X i, Y i)` be independent pairs of centred real or complex random variables. No independence
of `X i` and `Y i` is assumed. The cases `Y = X` and `Y = conj X` give the quadratic forms
`∑ i j, a i j * X i * X j` and `∑ i j, a i j * X i * conj (X j)`. With `‖X i‖ ≤ σ i` and
`‖Y j‖ ≤ τ j` in `L²ᵖ`, respectively `L⁴ᵖ`, the off-diagonal part and the centred quadratic form are
bounded in `L²ᵖ` by a constant that depends on `p` only, times
`√(∑ i j, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)`.

The off-diagonal part is decoupled by averaging over all ways to split the index set into two parts:
an off-diagonal pair `(i, j)` is separated in the right order by a quarter of all splittings. For
each splitting the form is bilinear in two independent families, and the linear bound applies twice.

## Main statements

* `ProbabilityTheory.iIndepFun.integral_quadraticForm`: the mean for centred independent entries in `L²`.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_sum_mul_le`: bilinear forms in two independent families.
* `ProbabilityTheory.iIndepFun.eLpNorm_offDiag_le`: the off-diagonal part of a quadratic form.
* `ProbabilityTheory.iIndepFun.eLpNorm_diag_le`: the centred diagonal part.
* `ProbabilityTheory.iIndepFun.eLpNorm_quadratic_sub_integral_le`: the centred quadratic form.

## References

* [L. Erdős, A. Knowles, H.-T. Yau, J. Yin, *The local semicircle law for a general class of random
  matrices*][erdos_knowles_yau_yin2013]
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix symmDiff

namespace ProbabilityTheory

variable {Ω ι κ 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω} {p : ℕ}
  [Fintype ι] [Fintype κ]

/-- The expectation of a quadratic form in independent centred square-integrable variables. -/
-- leanbrowse: supporting = quadratic forms
@[blueprint "lem:quadratic-form-mean"
  (title := /-- Expectation of a quadratic form -/)
  (statement := /-- Let $X=(X_i)_{i\in I}$ be finitely many independent centred square-integrable real or complex variables and $A$ an $I\times I$ matrix. Then $\mathbb E[X^{\mathsf T}AX]=\sum_iA_{ii}\mathbb EX_i^2$. -/)
  (proof := /-- Products are integrable by Cauchy--Schwarz. Independence and centring make each off-diagonal expectation zero. -/)
  (latexEnv := "lemma")]
theorem iIndepFun.integral_quadraticForm {X : ι → Ω → 𝕜} (hX : iIndepFun X P)
    (hL : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (A : Matrix ι ι 𝕜) :
    ∫ ω, (X · ω) ⬝ᵥ A *ᵥ (X · ω) ∂P = ∑ i, A i i * ∫ ω, X i ω ^ 2 ∂P := by
  classical
  have h1 (i j : ι) : Integrable (fun ω ↦ X i ω * (A i j * X j ω)) P :=
    (hL i).integrable_mul ((hL j).const_mul (A i j))
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h1 i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ h1 i j, sum_eq_single i]
  · rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  · intro j _ hj
    have h2 := (hX.indepFun hj.symm).integral_fun_mul_eq_mul_integral
      (hL i).aestronglyMeasurable (hL j).aestronglyMeasurable
    simp only [mul_left_comm (X i _)]
    rw [integral_const_mul, h2, h0 i, zero_mul, mul_zero]
  · simp

/-- **Moments of bilinear forms** in two independent families of independent centred variables. -/
@[blueprint "thm:bilinear-moment"
  (title := /-- Moments of bilinear forms -/)
  (statement := /-- Let $X=(X_i)$ and $Y=(Y_j)$ be independent of each other, each a finite family of independent centred real or complex random variables, with $\|X_i\|_{2p}\le\sigma_i$ and $\|Y_j\|_{2p}\le\tau_j$ for an integer $p\ge1$. Then $\bigl\|\sum_{i,j}a_{ij}X_iY_j\bigr\|_{2p}\le16^p\Bigl(\sum_{i,j}|a_{ij}|^2\sigma_i^2\tau_j^2\Bigr)^{1/2}$. -/)
  (proof := /-- Apply \cref{thm:linear-moment-random} with the coefficients $A_i=\sum_ja_{ij}Y_j$. By \cref{thm:linear-moment} $\|A_i\|_{2p}\le4^p(\sum_j|a_{ij}|^2\tau_j^2)^{1/2}$. Conclude with \cref{lem:square-function-norm}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_sum_sum_mul_le {X : ι → Ω → 𝕜} {Y : κ → Ω → 𝕜} (hX : iIndepFun X P)
    (hY : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ j, ∫ ω, Y j ω ∂P = 0) (hp : p ≠ 0) {σ : ι → ℝ}
    {τ : κ → ℝ} (hσ : ∀ i, eLpNorm (X i) ↑(2 * p) P ≤ ENNReal.ofReal (σ i))
    (hτ : ∀ j, eLpNorm (Y j) ↑(2 * p) P ≤ ENNReal.ofReal (τ j)) (a : ι → κ → 𝕜) :
    eLpNorm (fun ω ↦ ∑ i, ∑ j, a i j * X i ω * Y j ω) ↑(2 * p) P ≤
      ENNReal.ofReal (16 ^ p * √(∑ i, ∑ j, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)) := by
  let A : ι → Ω → 𝕜 := fun i ω ↦ ∑ j, a i j * Y j ω
  have hA (i : ι) := hY.eLpNorm_sum_mul_le hY0 hτ (a i) univ
  have hXA : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ A i ω) P :=
    hXY.comp (φ := id) (ψ := fun (y : κ → 𝕜) i ↦ ∑ j, a i j * y j) measurable_id
      (.of_eval fun i ↦ by fun_prop)
  have he : (fun ω ↦ ∑ i, ∑ j, a i j * X i ω * Y j ω) = fun ω ↦ ∑ i, A i ω * X i ω := by
    ext ω
    simp only [A, sum_mul, mul_right_comm]
  rw [he]
  refine (hX.eLpNorm_sum_mul_le_of_indepFun hX0 hp hσ (fun i ↦ aemeasurable_of_eLpNorm_le (hA i))
    hXA).trans ?_
  refine (mul_le_mul_right (eLpNorm_sqrt_sum_norm_sq_mul_le hp hA) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h16 : (16 : ℝ) ^ p = 4 ^ p * 4 ^ p := by rw [← mul_pow]; norm_num
  have hS : ∑ i, (4 ^ p * √(∑ j, ‖a i j‖ ^ 2 * τ j ^ 2)) ^ 2 * σ i ^ 2 =
      (4 ^ p) ^ 2 * ∑ i, ∑ j, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ ↦ by positivity), mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← mul_assoc, h16]

/-! ### Decoupling -/

variable [DecidableEq ι]

/-- Pairing each splitting `s` with the splitting in which `i` has changed sides. -/
private lemma two_mul_sum_finset_eq (i : ι) {f g : Finset ι → 𝕜}
    (h : ∀ s, f s + f (s ∆ {i}) = g s) : 2 * ∑ s, f s = ∑ s, g s := by
  let e : Equiv.Perm (Finset ι) :=
    ⟨fun s ↦ s ∆ {i}, fun s ↦ s ∆ {i}, fun s ↦ by simp, fun s ↦ by simp⟩
  calc 2 * ∑ s, f s = ∑ s, f s + ∑ s, f (e s) := by rw [Equiv.sum_comp e f, two_mul]
    _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun s _ ↦ h s

/-- An off-diagonal pair is separated by a quarter of all splittings of the index set. -/
private lemma four_mul_sum_ite_mem_notMem {i j : ι} (hij : i ≠ j) (z : 𝕜) :
    4 * ∑ s : Finset ι, (if i ∈ s ∧ j ∉ s then z else 0) = Fintype.card (Finset ι) * z := by
  have h := two_mul_sum_finset_eq i (f := fun s ↦ if i ∈ s ∧ j ∉ s then z else 0)
    (g := fun s ↦ if j ∉ s then z else 0) fun s ↦ by
      by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [mem_symmDiff, a, b, hij.symm]
  have k := two_mul_sum_finset_eq j (f := fun s ↦ if j ∉ s then z else 0) (g := fun _ ↦ z)
    fun s ↦ by by_cases b : j ∈ s <;> simp [mem_symmDiff, b]
  rw [show (4 : 𝕜) = 2 * 2 by norm_num, mul_assoc, h, k]
  simp

/-- The off-diagonal part of a double sum is, up to normalisation, the average over all splittings
of the index set of the part that joins the two sides. -/
-- leanbrowse: supporting = decoupling
@[blueprint "lem:cut-average"
  (title := /-- Averaging over splittings -/)
  (statement := /-- Let $I$ be a finite set and $f\colon I\times I\to\mathbb K$. Then $\sum_{i\ne j}f(i,j)=4\cdot2^{-|I|}\sum_{s\subset I}\sum_{i\in s,\,j\notin s}f(i,j)$. -/)
  (proof := /-- For $i\ne j$ exactly a quarter of all $s$ satisfy $i\in s$ and $j\notin s$. -/)
  (latexEnv := "lemma")]
lemma four_mul_sum_cut (f : ι → ι → 𝕜) :
    4 * ∑ s : Finset ι, ∑ i : s, ∑ j : ↥sᶜ, f i j =
      Fintype.card (Finset ι) * ∑ i, ∑ j ∈ {i}ᶜ, f i j := by
  have h (s : Finset ι) : ∑ i : s, ∑ j : ↥sᶜ, f i j =
      ∑ i, ∑ j ∈ {i}ᶜ, if i ∈ s ∧ j ∉ s then f i j else 0 := by
    have h1 (i : ι) : ∑ j : ↥sᶜ, f i j = ∑ j ∈ sᶜ, f i j := sum_coe_sort sᶜ (f i)
    simp only [h1, sum_coe_sort s fun i ↦ ∑ j ∈ sᶜ, f i j]
    rw [← sum_subset (subset_univ s) fun i _ hi ↦ by simp [hi]]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [hi, true_and]
    rw [← sum_filter]
    exact sum_congr (by ext j; simp; grind) fun _ _ ↦ rfl
  simp_rw [h]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ four_mul_sum_ite_mem_notMem ?_ _
  simpa [eq_comm] using hj

/-- The part of a sum of non-negative terms that joins the two sides of a splitting is at most the
whole sum. -/
private lemma sum_cut_le {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j) (s : Finset ι) :
    ∑ i : s, ∑ j : ↥sᶜ, f i j ≤ ∑ i, ∑ j ∈ {i}ᶜ, f i j := by
  have h1 (i : ι) : ∑ j : ↥sᶜ, f i j = ∑ j ∈ sᶜ, f i j := sum_coe_sort sᶜ (f i)
  simp only [h1, sum_coe_sort s fun i ↦ ∑ j ∈ sᶜ, f i j]
  refine (sum_le_sum fun i hi ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ ↦ sum_nonneg fun j _ ↦ hf i j)
  refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hf i j
  simp only [mem_compl, mem_singleton] at hj ⊢
  exact fun h ↦ hj (h ▸ hi)

/-- **Moments of off-diagonal quadratic forms.** The pairs `(X i, Y i)` are independent, but `X i`
and `Y i` may depend on each other. Take `Y = X` or `Y = conj X` for quadratic forms in one
family. -/
@[blueprint "thm:offdiag-moment"
  (title := /-- Moments of off-diagonal quadratic forms -/)
  (statement := /-- Let $(X_i,Y_i)$, $i\in I$, be finitely many independent pairs of centred real or complex random variables with $\|X_i\|_{2p}\le\sigma_i$ and $\|Y_i\|_{2p}\le\tau_i$ for an integer $p\ge1$. Then $\bigl\|\sum_{i\ne j}a_{ij}X_iY_j\bigr\|_{2p}\le4\cdot16^p\Bigl(\sum_{i\ne j}|a_{ij}|^2\sigma_i^2\tau_j^2\Bigr)^{1/2}$. In particular this holds for $\sum_{i\ne j}a_{ij}X_iX_j$ and $\sum_{i\ne j}a_{ij}X_i\overline{X_j}$. -/)
  (proof := /-- For $s\subset I$ the variables $(X_i)_{i\in s}$ and $(Y_j)_{j\notin s}$ are independent, so \cref{thm:bilinear-moment} bounds $T_s=\sum_{i\in s,j\notin s}a_{ij}X_iY_j$. By \cref{lem:cut-average} $\sum_{i\ne j}a_{ij}X_iY_j=4\cdot2^{-|I|}\sum_sT_s$. Use the triangle inequality. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_offDiag_le {X Y : ι → Ω → 𝕜}
    (hXY : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0) (hp : p ≠ 0) {σ τ : ι → ℝ}
    (hσ : ∀ i, eLpNorm (X i) ↑(2 * p) P ≤ ENNReal.ofReal (σ i))
    (hτ : ∀ i, eLpNorm (Y i) ↑(2 * p) P ≤ ENNReal.ofReal (τ i)) (a : ι → ι → 𝕜) :
    eLpNorm (fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, a i j * X i ω * Y j ω) ↑(2 * p) P ≤
      ENNReal.ofReal (4 * 16 ^ p * √(∑ i, ∑ j ∈ {i}ᶜ, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)) := by
  set B := 16 ^ p * √(∑ i, ∑ j ∈ {i}ᶜ, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2) with hB
  let T : Finset ι → Ω → 𝕜 := fun s ω ↦ ∑ i : s, ∑ j : ↥sᶜ, a i j * X i ω * Y j ω
  have hXYm (i : ι) : AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P :=
    (aemeasurable_of_eLpNorm_le (hσ i)).prodMk (aemeasurable_of_eLpNorm_le (hτ i))
  have hT (s : Finset ι) : eLpNorm (T s) ↑(2 * p) P ≤ ENNReal.ofReal B := by
    have hXs : iIndepFun (fun i : s ↦ X i) P :=
      (hXY.precomp Subtype.val_injective).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
    have hYs : iIndepFun (fun j : ↥sᶜ ↦ Y j) P :=
      (hXY.precomp Subtype.val_injective).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
    have hs : IndepFun (fun ω (i : s) ↦ X i ω) (fun ω (j : ↥sᶜ) ↦ Y j ω) P :=
      (hXY.indepFun_finset₀ s sᶜ disjoint_compl_right hXYm).comp
        (φ := fun (q : s → 𝕜 × 𝕜) i ↦ (q i).1) (ψ := fun (q : ↥sᶜ → 𝕜 × 𝕜) j ↦ (q j).2)
        (.of_eval fun i ↦ by fun_prop) (.of_eval fun j ↦ by fun_prop)
    refine (hXs.eLpNorm_sum_sum_mul_le hYs hs (fun i ↦ hX0 i) (fun j ↦ hY0 j) hp (fun i ↦ hσ i)
      (fun j ↦ hτ j) fun i j ↦ a i j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hB]
    gcongr
    exact sum_cut_le (f := fun i j ↦ ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)
      (fun i j ↦ by positivity) s
  set n : ℝ := (Fintype.card (Finset ι) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have he : (fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, a i j * X i ω * Y j ω) = (4 / n : ℝ) • ∑ s, T s := by
    ext ω
    have h := four_mul_sum_cut fun i j ↦ a i j * X i ω * Y j ω
    have hn' : (Fintype.card (Finset ι) : 𝕜) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Pi.smul_apply, Finset.sum_apply, T, RCLike.real_smul_eq_coe_mul, hn]
    push_cast
    rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hn']
  rw [he, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
  have hsum : eLpNorm (∑ s, T s) ↑(2 * p) P ≤ ENNReal.ofReal (n * B) := by
    refine (eLpNorm_sum_le (by exact_mod_cast (by lia : 1 ≤ 2 * p))).trans
      ((sum_le_sum fun s _ ↦ hT s).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hn0.le, hn, ENNReal.ofReal_natCast]
  refine (mul_le_mul_right hsum _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc 4, ← hB]
  congr 1
  field_simp

/-! ### The diagonal part -/

omit [DecidableEq ι] in
/-- **Moments of the centred diagonal part** of a quadratic form. The bounds on `X i` and `Y i` are
in `L⁴ᵖ`. -/
@[blueprint "thm:diag-moment"
  (title := /-- Moments of diagonal quadratic forms -/)
  (statement := /-- Let $(X_i,Y_i)$, $i\in I$, be finitely many independent pairs of real or complex random variables with $\|X_i\|_{4p}\le\sigma_i$ and $\|Y_i\|_{4p}\le\tau_i$ for an integer $p\ge1$. Then $\bigl\|\sum_ia_i(X_iY_i-\mathbb E[X_iY_i])\bigr\|_{2p}\le2\cdot4^p\Bigl(\sum_i|a_i|^2\sigma_i^2\tau_i^2\Bigr)^{1/2}$. In particular this holds for $\sum_ia_i(|X_i|^2-\mathbb E|X_i|^2)$. -/)
  (proof := /-- By \cref{lem:lp-mul-bound} $\|X_iY_i\|_{2p}\le\sigma_i\tau_i$, and centring at most doubles the norm, \cref{lem:lp-centring}. Apply \cref{thm:linear-moment}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_diag_le {X Y : ι → Ω → 𝕜}
    (hXY : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hp : p ≠ 0) {σ τ : ι → ℝ}
    (hσ : ∀ i, eLpNorm (X i) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal (σ i))
    (hτ : ∀ i, eLpNorm (Y i) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal (τ i)) (a : ι → 𝕜) :
    eLpNorm (fun ω ↦ ∑ i, a i * (X i ω * Y i ω - ∫ ω', X i ω' * Y i ω' ∂P)) ↑(2 * p) P ≤
      ENNReal.ofReal (2 * 4 ^ p * √(∑ i, ‖a i‖ ^ 2 * σ i ^ 2 * τ i ^ 2)) := by
  have := hXY.isProbabilityMeasure
  have h1p : (1 : ℝ≥0∞) ≤ ↑(2 * p) := by exact_mod_cast (by lia : 1 ≤ 2 * p)
  have hmul (i : ι) : eLpNorm (fun ω ↦ X i ω * Y i ω) ↑(2 * p) P ≤
      ENNReal.ofReal (|σ i| * |τ i|) :=
    eLpNorm_mul_le_ofReal hp (abs_nonneg _)
      ((hσ i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
      ((hτ i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  have hL (i : ι) : MemLp (fun ω ↦ X i ω * Y i ω) ↑(2 * p) P :=
    memLp_of_eLpNorm_le (by simp; lia) (hmul i)
  set c : ι → 𝕜 := fun i ↦ ∫ ω, X i ω * Y i ω ∂P with hc
  let Z : ι → Ω → 𝕜 := fun i ω ↦ X i ω * Y i ω - c i
  have hZ : iIndepFun Z P := hXY.comp (fun i q ↦ q.1 * q.2 - c i) fun i ↦ by fun_prop
  have hZ0 (i : ι) : ∫ ω, Z i ω ∂P = 0 := by
    simp only [Z]
    rw [integral_sub ((hL i).integrable h1p) (integrable_const _)]
    simp [hc]
  have hZσ (i : ι) : eLpNorm (Z i) ↑(2 * p) P ≤ ENNReal.ofReal (2 * (|σ i| * |τ i|)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact (eLpNorm_sub_integral_le h1p (hL i).aestronglyMeasurable).trans (by gcongr; exact hmul i)
  refine (hZ.eLpNorm_sum_mul_le hZ0 hZσ a univ).trans_eq ?_
  have hS : ∑ i, ‖a i‖ ^ 2 * (2 * (|σ i| * |τ i|)) ^ 2 =
      2 ^ 2 * ∑ i, ‖a i‖ ^ 2 * σ i ^ 2 * τ i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring_nf

omit [DecidableEq ι] in
/-- **Moments of centred quadratic forms.** The pairs `(X i, Y i)` are independent, but `X i` and
`Y i` may depend on each other. Take `Y = X` or `Y = conj X` for quadratic forms in one family. The
expectation of the form is the sum of its diagonal terms. -/
@[blueprint "thm:quadratic-moment"
  (title := /-- Moments of centred quadratic forms -/)
  (statement := /-- Let $(X_i,Y_i)$, $i\in I$, be finitely many independent pairs of centred real or complex random variables with $\|X_i\|_{4p}\le\sigma_i$ and $\|Y_i\|_{4p}\le\tau_i$ for an integer $p\ge1$. Then $\bigl\|\sum_{i,j}a_{ij}X_iY_j-\sum_ia_{ii}\mathbb E[X_iY_i]\bigr\|_{2p}\le6\cdot16^p\Bigl(\sum_{i,j}|a_{ij}|^2\sigma_i^2\tau_j^2\Bigr)^{1/2}$. -/)
  (proof := /-- Add \cref{thm:offdiag-moment} and \cref{thm:diag-moment}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_quadratic_sub_integral_le {X Y : ι → Ω → 𝕜}
    (hXY : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0) (hp : p ≠ 0) {σ τ : ι → ℝ}
    (hσ : ∀ i, eLpNorm (X i) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal (σ i))
    (hτ : ∀ i, eLpNorm (Y i) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal (τ i)) (a : ι → ι → 𝕜) :
    eLpNorm (fun ω ↦ ∑ i, ∑ j, a i j * X i ω * Y j ω - ∑ i, a i i * ∫ ω', X i ω' * Y i ω' ∂P)
      ↑(2 * p) P ≤ ENNReal.ofReal (6 * 16 ^ p * √(∑ i, ∑ j, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)) := by
  classical
  have := hXY.isProbabilityMeasure
  have h1p : (1 : ℝ≥0∞) ≤ ↑(2 * p) := by exact_mod_cast (by lia : 1 ≤ 2 * p)
  have hpp : ((2 * p : ℕ) : ℝ≥0∞) ≤ ↑(2 * (2 * p)) := by exact_mod_cast (by lia)
  have hoff := hXY.eLpNorm_offDiag_le hX0 hY0 hp
    (fun i ↦ (eLpNorm_le_eLpNorm_of_exponent_le hpp).trans (hσ i))
    (fun i ↦ (eLpNorm_le_eLpNorm_of_exponent_le hpp).trans (hτ i)) a
  have hdiag := hXY.eLpNorm_diag_le hp hσ hτ fun i ↦ a i i
  have he : (fun ω ↦ ∑ i, ∑ j, a i j * X i ω * Y j ω - ∑ i, a i i * ∫ ω', X i ω' * Y i ω' ∂P) =
      (fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, a i j * X i ω * Y j ω) +
        fun ω ↦ ∑ i, a i i * (X i ω * Y i ω - ∫ ω', X i ω' * Y i ω' ∂P) := by
    ext ω
    have hs (i : ι) : ∑ j, a i j * X i ω * Y j ω =
        a i i * (X i ω * Y i ω) + ∑ j ∈ {i}ᶜ, a i j * X i ω * Y j ω := by
      rw [Fintype.sum_eq_add_sum_compl i, mul_assoc]
    simp only [Pi.add_apply, hs, sum_add_distrib, mul_sub, sum_sub_distrib]
    ring
  rw [he]
  refine (eLpNorm_add_le h1p).trans ((add_le_add hoff hdiag).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set S := ∑ i, ∑ j, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2
  have h1 : ∑ i, ∑ j ∈ {i}ᶜ, ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2 ≤ S :=
    sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ ↦ by positivity
  have h2 : ∑ i, ‖a i i‖ ^ 2 * σ i ^ 2 * τ i ^ 2 ≤ S :=
    sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ ‖a i j‖ ^ 2 * σ i ^ 2 * τ j ^ 2)
      (fun j _ ↦ by positivity) (mem_univ i)
  have h3 : (4 : ℝ) ^ p ≤ 16 ^ p := by gcongr; norm_num
  calc _ ≤ 4 * 16 ^ p * √S + 2 * 16 ^ p * √S := by gcongr
    _ = _ := by ring

end ProbabilityTheory

end
