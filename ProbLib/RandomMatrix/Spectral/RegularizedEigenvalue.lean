/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import ProbLib.RandomMatrix.Spectral.RegularizedCount

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ProbLib.Analysis.SmoothStep

/-!
# A smooth version of a single eigenvalue

Let `λ_k` be the eigenvalue of a Hermitian `N × N` matrix with label `k` in decreasing order. For an
energy `E` one has `E < λ_k` if and only if at most `N - k - 1` eigenvalues are at most `E`. If `λ_k`
lies in the interval `[a, a + m h]`, then `λ_k` is up to `h` equal to `a + h #{l < m | a + l h < λ_k}`. We
replace the counting function in this formula by the regularized counting function, and the
indicator by a smooth step. The result is a smooth function of the matrix.

It is close to `λ_k` if most of the points `a + l h` are not too close to an eigenvalue. The number of
bad points is bounded by the number of eigenvalues near the interval. No repulsion of the
eigenvalues is needed.

The idea to select one eigenvalue by a smooth function of a regularized counting function is that of
Knowles and Yin. The sum over a grid, in place of an integral over energies, is a variant for the
eigenvalue itself.

## Main definitions

* `Matrix.regularizedEigenvalue`: the smooth version of `λ_k`.

## Main statements

* `Matrix.IsHermitian.abs_regularizedEigenvalue_sub_le`: the distance from `λ_k`.
* `Matrix.exists_forall_norm_iteratedFDeriv_comp_regularizedEigenvalue_le`: derivatives of smooth
  functions of finitely many regularized eigenvalues.

## References

* [A. Knowles, J. Yin, *Eigenvector distribution of Wigner matrices*][knowles_yin2013]
* [L. Erdős, H.-T. Yau, J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*]
  [erdos_yau_yin2012]

## Tags

random matrix, eigenvalue, Green function comparison
-/

@[expose] public section

open Complex Finset
open scoped ContDiff Nat

/-- A function with values in a finite product is differentiated component by component. -/
@[blueprint "lem:iterated-derivative-pi"
  (title := /-- Iterated derivatives in a finite product -/)
  (statement := /-- Let $f=(f_j)_{j\in J}$ be $i$ times continuously differentiable with values in $\mathbb R^J$, $J$ finite, with the supremum norm. If $\|D^if_j(x)\|\le D$ for all $j$, where $D\ge0$, then $\|D^if(x)\|\le D$. -/)
  (proof := /-- The components of $D^if(x)$ are the $D^if_j(x)$. -/)
  (latexEnv := "lemma")]
theorem norm_iteratedFDeriv_pi_le {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
    {f : F → J → ℝ} {i : ℕ} {x : F} (hf : ContDiffAt ℝ i f x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j, ‖iteratedFDeriv ℝ i (fun x ↦ f x j) x‖ ≤ D) : ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
  refine ContinuousMultilinearMap.opNorm_le_bound hD fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  have e : iteratedFDeriv ℝ i (fun x ↦ f x j) x v = iteratedFDeriv ℝ i f x v j :=
    congrArg (fun T ↦ T v)
      ((ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left hf le_rfl)
  rw [← e]
  exact ((iteratedFDeriv ℝ i (fun x ↦ f x j) x).le_opNorm v).trans (by gcongr; exact h j)

namespace Matrix

/-- A smooth step from `0` to `1` between `1 / 3` and `2 / 3` has bounded derivatives. -/
@[blueprint "lem:regularized-eigenvalue-step"
  (title := /-- A smooth step -/)
  (statement := /-- There are a smooth function $\theta\colon\mathbb R\to[0,1]$ with $\theta(t)=0$ for $t\le\frac13$ and $\theta(t)=1$ for $t\ge\frac23$, and for every $m$ a constant $C\ge1$ with $\|D^i\theta\|_\infty\le C$ for $i\le m$. Here $\theta(t)=\theta_0(3t-1)$ for a fixed smooth step $\theta_0$ from $0$ to $1$ on $[0,1]$. -/)
  (proof := /-- \cref{lem:smooth-transition-derivative-bound} and the chain rule. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_iteratedFDeriv_step_le (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ i (fun t ↦ Real.smoothTransition (3 * t - 1)) t‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := Real.smoothTransition.exists_forall_abs_iteratedDeriv_le m
  refine ⟨3 ^ m * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC1,
    fun i hi t ↦ ?_⟩
  have e : iteratedDeriv i (fun t ↦ Real.smoothTransition (3 * t - 1)) t =
      3 ^ i * iteratedDeriv i Real.smoothTransition (3 * t - 1) := by
    rw [iteratedDeriv_comp_const_mul (f := fun t ↦ Real.smoothTransition (t - 1))
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)),
      iteratedDeriv_comp_sub_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, norm_mul, norm_pow, Real.norm_ofNat]
  gcongr
  · norm_num
  · exact hC i hi _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Recover an eigenvalue from approximate cumulative counts on a grid. The empty grid returns
its left endpoint. -/
@[blueprint "def:eigenvalue-from-count"
  (title := /-- Eigenvalue from a grid of counts -/)
  (statement := /-- For $N,k,m\in\mathbb N$, $a,h\in\mathbb R$ and counts $u_l$, put $\ell=a+h\sum_{l<m}\theta(N-k-u_l)$ with the step of \cref{lem:regularized-eigenvalue-step}. -/)]
noncomputable def eigenvalueFromCount (N k m : ℕ) (a h : ℝ) (u : ℕ → ℝ) : ℝ :=
  a + h * ∑ l ∈ range m, Real.smoothTransition (3 * (N - k - u l) - 1)

/-- The smooth version `a + h ∑ l < m, θ (N - k - 𝒩(a + l h))` of the eigenvalue with label `k` in
decreasing order, starting from `k = 0`. Here `θ` is a smooth step between `1 / 3` and `2 / 3` and `𝒩` is
the regularized counting function with parameters `η` and `Y`. It has a meaning if the
eigenvalue lies in `[a, a + m h]`. -/
@[blueprint "def:regularized-eigenvalue"
  (title := /-- Regularized eigenvalue -/)
  (statement := /-- Let $\theta$ be the smooth step of \cref{lem:regularized-eigenvalue-step}. For a complex $N\times N$ matrix $A$, $k,m\in\mathbb N$ and real $a,h,\eta,Y$ put $\ell_k(A)=a+h\sum_{l<m}\theta\big(N-k-\mathcal N_{\eta,Y}(A,a+lh)\big)$ with the regularized counting function of \cref{def:regularized-count}. -/)]
noncomputable def regularizedEigenvalue (A : Matrix n n ℂ) (k m : ℕ) (a h η Y : ℝ) : ℝ :=
  eigenvalueFromCount (Fintype.card n) k m a h fun l ↦ regularizedCount A (a + l * h) η Y

/-- Counting the points of a grid below a given number. -/
@[blueprint "lem:grid-count"
  (title := /-- Points of a grid below a number -/)
  (statement := /-- Let $h>0$ and $0\le x\le mh$. Then $\big|h\,\#\{l<m:lh<x\}-x\big|\le h$. -/)
  (proof := /-- The number is $\lceil x/h\rceil$. -/)
  (latexEnv := "lemma")]
private theorem abs_mul_card_grid_sub_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) {m : ℕ}
    (hm : x ≤ m * h) : |h * #{l ∈ range m | ((l : ℕ) : ℝ) * h < x} - x| ≤ h := by
  have e : ({l ∈ range m | ((l : ℕ) : ℝ) * h < x} : Finset ℕ) = range ⌈x / h⌉₊ := by
    ext l
    rw [mem_filter, mem_range, mem_range, Nat.lt_ceil, lt_div_iff₀ hh]
    refine ⟨fun h ↦ h.2, fun hl ↦ ⟨?_, hl⟩⟩
    have := hl.trans_le hm
    exact_mod_cast lt_of_mul_lt_mul_right this hh.le
  rw [e, card_range]
  have h₁ := Nat.le_ceil (x / h)
  have h₂ := Nat.ceil_lt_add_one (a := x / h) (by positivity)
  rw [div_le_iff₀ hh] at h₁
  have h₃ := mul_lt_mul_of_pos_left h₂ hh
  rw [mul_add, mul_div_cancel₀ _ hh.ne'] at h₃
  rw [abs_le]
  constructor <;> linarith

/-- The distance of the regularized eigenvalue from the eigenvalue, in terms of the number of grid
points at which the counting functions differ. -/
@[blueprint "lem:regularized-eigenvalue-bad-points"
  (title := /-- The regularized eigenvalue and the exceptional grid points -/)
  (statement := /-- Let $A$ be Hermitian with ordered eigenvalue $\lambda_k\in[a,a+mh]$, $h>0$, and let $S$ be a set such that for $l<m$, $l\notin S$ the count $u_l$, differs from the number of eigenvalues in $(-\infty,a+lh]$, \cref{def:eigenvalue-count}, by at most $\frac13$. The number $\ell_k(A)$ of \cref{def:eigenvalue-from-count} satisfies $|\ell_k(A)-\lambda_k|\le h(1+\#S)$. -/)
  (proof := /-- By \cref{lem:ordered-eigenvalue-le}, $E<\lambda_k$ if and only if the number of eigenvalues in $(-\infty,E]$ is at most $N-k-1$. So for $l\notin S$ the $l$-th term is $1$ if $a+lh<\lambda_k$ and $0$ otherwise. For $l\in S$ the difference is at most one. Use \cref{lem:grid-count}. -/)
  (latexEnv := "lemma")]
private theorem IsHermitian.abs_regularizedEigenvalue_sub_le_of_forall {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card n)) {m : ℕ} {a h : ℝ} {u : ℕ → ℝ} (hh : 0 < h)
    (hk : hA.eigenvalues₀ k ∈ Set.Icc a (a + m * h)) (S : Finset ℕ)
    (hS : ∀ l < m, l ∉ S →
      |u l - hA.eigenvalueCount (Set.Iic (a + l * h))| ≤ 1 / 3) :
    |eigenvalueFromCount (Fintype.card n) k m a h u - hA.eigenvalues₀ k| ≤ h * (1 + #S) := by
  set lam := hA.eigenvalues₀ k with hlam
  set f : ℕ → ℝ := fun l ↦
    Real.smoothTransition (3 * (Fintype.card n - k - u l) - 1)
  set g : ℕ → ℝ := fun l ↦ if (l : ℝ) * h < lam - a then 1 else 0
  have hfg (l : ℕ) (hl : l ∈ range m) : |f l - g l| ≤ if l ∈ S then 1 else 0 := by
    by_cases hlS : l ∈ S
    · rw [ite_eq_left hlS, abs_le]
      have h₁ : 0 ≤ f l := Real.smoothTransition.nonneg _
      have h₂ : f l ≤ 1 := Real.smoothTransition.le_one _
      simp only [g]
      split_ifs <;> constructor <;> linarith
    · rw [ite_eq_right hlS]
      have h₁ := abs_le.1 (hS l (mem_range.1 hl) hlS)
      have hiff := hA.eigenvalues₀_le_iff (E := a + l * h) (k := k)
      by_cases hlt : (l : ℝ) * h < lam - a
      · have h₂ : (k : ℕ) + hA.eigenvalueCount (Set.Iic (a + l * h)) + 1 ≤ Fintype.card n := by
          by_contra hc
          exact absurd (hiff.2 (by omega)) (not_le.2 (by linarith))
        have h₃ : ((k : ℕ) : ℝ) + hA.eigenvalueCount (Set.Iic (a + l * h)) + 1 ≤
            Fintype.card n := by
          exact_mod_cast h₂
        have h₄ : f l = 1 := Real.smoothTransition.one_of_one_le (by linarith [h₁.2])
        simp [g, hlt, h₄]
      · have h₂ : (Fintype.card n : ℝ) ≤ (k : ℕ) + hA.eigenvalueCount (Set.Iic (a + l * h)) := by
          exact_mod_cast hiff.1 (by linarith [not_lt.1 hlt])
        have h₄ : f l = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [h₁.1])
        simp [g, hlt, h₄]
  have h₁ : |∑ l ∈ range m, f l - ∑ l ∈ range m, g l| ≤ #S := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hfg).trans ?_)
    rw [sum_boole]
    exact_mod_cast card_le_card fun l hl ↦ (mem_filter.1 hl).2
  have h₂ : ∑ l ∈ range m, g l = #{l ∈ range m | ((l : ℕ) : ℝ) * h < lam - a} := sum_boole _ _
  have h₃ := abs_mul_card_grid_sub_le hh (sub_nonneg.2 hk.1) (m := m) (by linarith [hk.2])
  rw [← h₂] at h₃
  calc |eigenvalueFromCount (Fintype.card n) k m a h u - lam|
      = |h * (∑ l ∈ range m, f l - ∑ l ∈ range m, g l) + (h * ∑ l ∈ range m, g l - (lam - a))| := by
        rw [eigenvalueFromCount]; congr 1; ring
    _ ≤ h * #S + h := by
        refine (abs_add_le _ _).trans (add_le_add ?_ h₃)
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left h₁ hh.le
    _ = _ := by ring

/-- The number of points of a grid in a short interval. -/
@[blueprint "lem:grid-short-interval"
  (title := /-- Points of a grid in a short interval -/)
  (statement := /-- For $h>0$ and real $a,x,\kappa$ with $\kappa>0$ the number of $l<m$ with $|a+lh-x|<\kappa$ is at most $\frac{2\kappa}h+1$. -/)
  (proof := /-- The points lie in an interval of length $2\kappa$ and have distance $h$. -/)
  (latexEnv := "lemma")]
private theorem card_grid_near_le {h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) (a x : ℝ) (m : ℕ) :
    (#{l ∈ range m | |a + ((l : ℕ) : ℝ) * h - x| < κ} : ℝ) ≤ 2 * κ / h + 1 := by
  set S : Finset ℕ := {l ∈ range m | |a + ((l : ℕ) : ℝ) * h - x| < κ}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty, Nat.cast_zero]; positivity
  have hmin := (mem_filter.1 (S.min'_mem hS)).2
  have hsub : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun l hl ↦
    Finset.mem_Icc.2 ⟨S.min'_le l hl, S.le_max' l hl⟩
  have hmax := (mem_filter.1 (S.max'_mem hS)).2
  have hle : S.min' hS ≤ S.max' hS := S.min'_le_max' hS
  have h₁ : (#S : ℝ) ≤ S.max' hS - S.min' hS + 1 := by
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    have h₂ : #S + S.min' hS ≤ S.max' hS + 1 := by omega
    have h₃ : (#S : ℝ) + S.min' hS ≤ S.max' hS + 1 := by exact_mod_cast h₂
    linarith
  have h₂ : ((S.max' hS : ℝ) - S.min' hS) * h ≤ 2 * κ := by
    have := abs_lt.1 hmin
    have := abs_lt.1 hmax
    linarith
  refine h₁.trans (by gcongr; rwa [le_div_iff₀ hh])

/-- Grid error for any approximate counts accurate away from the spectrum. -/
-- leanbrowse: supporting = grid estimate
@[blueprint "lem:eigenvalue-from-count-error"
  (title := /-- Error from counts away from the spectrum -/)
  (statement := /-- Let $A$ be Hermitian, $\lambda_k\in[a,a+mh]$, $h,\kappa>0$. Suppose at most $w$ eigenvalues are within $\kappa$ of this interval. If $u_l$ approximates the cumulative count at $a+lh$ to within $1/3$ whenever the distance to the spectrum is at least $\kappa$, then \cref{def:eigenvalue-from-count} has error at most $h+w(2\kappa+h)$. -/)
  (proof := /-- Cover the exceptional points by one interval per nearby eigenvalue and use \cref{lem:grid-short-interval,lem:regularized-eigenvalue-bad-points}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.abs_eigenvalueFromCount_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) {m : ℕ} {a h κ w : ℝ} {u : ℕ → ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hk : hA.eigenvalues₀ k ∈ Set.Icc a (a + m * h))
    (hw : (hA.eigenvalueCount (Set.Icc (a - κ) (a + m * h + κ)) : ℝ) ≤ w)
    (hu : ∀ l < m, (∀ i, κ ≤ |hA.eigenvalues i - (a + l * h)|) →
      |u l - hA.eigenvalueCount (Set.Iic (a + l * h))| ≤ 1 / 3) :
    |eigenvalueFromCount (Fintype.card n) k m a h u - hA.eigenvalues₀ k| ≤ h + w * (2 * κ + h) := by
  classical
  set S : Finset ℕ := {l ∈ range m | ∃ i, |a + ((l : ℕ) : ℝ) * h - hA.eigenvalues i| < κ} with hS
  have hE {l : ℕ} (hl : l < m) : a + l * h ∈ Set.Icc a (a + m * h) := by
    have : (l : ℝ) ≤ m := by exact_mod_cast hl.le
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hh.le], by gcongr⟩
  -- the exceptional grid points
  have hSc : (#S : ℝ) ≤ w * (2 * κ / h + 1) := by
    set T : Finset n := {i | hA.eigenvalues i ∈ Set.Icc (a - κ) (a + m * h + κ)} with hT
    have hsub : S ⊆ T.biUnion fun i ↦
        {l ∈ range m | |a + ((l : ℕ) : ℝ) * h - hA.eigenvalues i| < κ} := fun l hl ↦ by
      obtain ⟨hl, i, hi⟩ := mem_filter.1 hl
      refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨hl, hi⟩⟩
      have := hE (mem_range.1 hl)
      have hi := abs_lt.1 hi
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hTc : (#T : ℝ) ≤ w := by
      rw [hA.eigenvalueCount_eq_card_filter] at hw
      convert hw
    calc (#S : ℝ)
        ≤ ∑ i ∈ T, (#{l ∈ range m | |a + ((l : ℕ) : ℝ) * h - hA.eigenvalues i| < κ} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ i ∈ T, (2 * κ / h + 1) := sum_le_sum fun i _ ↦ card_grid_near_le hh hκ _ _ _
      _ = #T * (2 * κ / h + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hgood (l : ℕ) (hl : l < m) (hlS : l ∉ S) := hu l hl fun i ↦ by
    by_contra hc
    rw [not_le, abs_sub_comm] at hc
    exact hlS (mem_filter.2 ⟨mem_range.2 hl, i, hc⟩)
  refine (hA.abs_regularizedEigenvalue_sub_le_of_forall k hh hk S hgood).trans ?_
  calc h * (1 + #S) ≤ h * (1 + w * (2 * κ / h + 1)) := by gcongr
    _ = _ := by field_simp

/-- **The regularized eigenvalue is close to the eigenvalue.** Let `λ_k` lie in `[a, a + m h]`, let at most
`w` eigenvalues lie within distance `κ` of this interval, and let `W` bound the imaginary part of
the trace of the Green function at the points `a + l h + i 2 ^ j κ` with `j < J`, where `2 ^ J κ` is larger
than all distances of eigenvalues from the interval. If `5 η J W` and `N 2 ^ J κ / Y` are at most `1 / 6`, then the
distance is at most `h + w (2 κ + h)`. -/
@[blueprint "prop:regularized-eigenvalue-error"
  (title := /-- Distance of the regularized eigenvalue from the eigenvalue -/)
  (statement := /-- Let $A$ be a Hermitian $N\times N$ matrix with ordered eigenvalues $\lambda_i$, $h,\kappa>0$, $0<\eta\le Y$ and $\lambda_k\in I=[a,a+mh]$. Suppose that at most $w$ eigenvalues lie in $[a-\kappa,a+mh+\kappa]$, that $|\lambda_i-E|<2^J\kappa$ for all $i$ and $E\in I$, and that $\operatorname{Im}\operatorname{tr}G(a+lh+\mathrm i2^j\kappa)\le W$ for $l<m$, $j<J$. If $5\eta JW\le\frac16$ and $N2^J\kappa\le\frac Y6$, then the number $\ell_k(A)$ of \cref{def:regularized-eigenvalue} satisfies $|\ell_k(A)-\lambda_k|\le h+w(2\kappa+h)$. -/)
  (proof := /-- Let $S$ be the set of $l<m$ such that $a+lh$ is within distance $\kappa$ of an eigenvalue. By \cref{lem:grid-short-interval} it has at most $w(\frac{2\kappa}h+1)$ elements. For $l\notin S$ the counting functions differ by at most $5\eta JW+N2^J\kappa/Y\le\frac13$ by \cref{lem:regularized-count-error,lem:inverse-distance-sum}. Apply \cref{lem:eigenvalue-from-count-error}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.abs_regularizedEigenvalue_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) {m J : ℕ} {a h κ η Y w W : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hη : 0 < η)
    (hY : η ≤ Y) (hk : hA.eigenvalues₀ k ∈ Set.Icc a (a + m * h))
    (hw : (hA.eigenvalueCount (Set.Icc (a - κ) (a + m * h + κ)) : ℝ) ≤ w)
    (hJ : ∀ i, ∀ E ∈ Set.Icc a (a + m * h), |hA.eigenvalues i - E| < 2 ^ J * κ)
    (hW : ∀ l < m, ∀ j < J,
      (greenFunction A ((a + l * h : ℝ) + (2 ^ j * κ : ℝ) * I)).trace.im ≤ W)
    (h₁ : 5 * η * J * W ≤ 1 / 6) (h₂ : Fintype.card n * (2 ^ J * κ) ≤ Y / 6) :
    |regularizedEigenvalue A k m a h η Y - hA.eigenvalues₀ k| ≤ h + w * (2 * κ + h) := by
  classical
  have hY0 : 0 < Y := hη.trans_le hY
  have hE {l : ℕ} (hl : l < m) : a + l * h ∈ Set.Icc a (a + m * h) := by
    have : (l : ℝ) ≤ m := by exact_mod_cast hl.le
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hh.le], by gcongr⟩
  unfold regularizedEigenvalue
  refine hA.abs_eigenvalueFromCount_sub_le k hh hκ hk hw fun l hl hfar ↦ ?_
  · refine (hA.abs_regularizedCount_sub_eigenvalueCount_le hη hY fun i hi ↦ ?_).trans ?_
    · have := hfar i
      rw [hi, sub_self, abs_zero] at this
      linarith
    have e₁ := hA.sum_inv_abs_eigenvalues_sub_le hκ hfar fun i ↦ hJ i _ (hE hl)
    have e₂ : ∑ j ∈ range J, (greenFunction A ((a + l * h : ℝ) + (2 ^ j * κ : ℝ) * I)).trace.im ≤
        J * W := by
      refine (sum_le_sum fun j hj ↦ hW l hl j (mem_range.1 hj)).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    have e₃ : ∑ i, |hA.eigenvalues i - (a + l * h)| / Y ≤ 1 / 6 := by
      calc _ ≤ ∑ _i : n, 2 ^ J * κ / Y := sum_le_sum fun i _ ↦ by
            gcongr; exact (hJ i _ (hE hl)).le
        _ = Fintype.card n * (2 ^ J * κ) / Y := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc']
        _ ≤ _ := by rw [div_le_iff₀ hY0]; linarith
    have e₄ : ∑ i, η / |hA.eigenvalues i - (a + l * h)| ≤ 1 / 6 := by
      simp only [div_eq_mul_inv, ← mul_sum]
      calc _ ≤ η * (5 * (J * W)) := by gcongr; exact e₁.trans (by gcongr)
        _ = 5 * η * J * W := by ring
        _ ≤ _ := by linarith
    rw [sum_add_distrib]
    linarith

section Derivatives

/-- Derivatives of the smooth step of a function. -/
@[blueprint "lem:regularized-eigenvalue-step-composition"
  (title := /-- Derivatives of the smooth step of a function -/)
  (statement := /-- Let $\theta$ be the smooth step of \cref{lem:regularized-eigenvalue-step} and $\|D^i\theta\|_\infty\le C_0$ for $i\le3$. Let $u$ be a real $C^3$ function on a normed space and $b\in\mathbb R$. If $\|D^iu(x)\|\le D^i$ for $1\le i\le3$, then $\|D^i(\theta(b-u))(x)\|\le6C_0D^i$ for $i\le3$. -/)
  (proof := /-- The formula of Faà di Bruno. -/)
  (latexEnv := "lemma")]
private theorem norm_iteratedFDeriv_step_comp_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {C₀ : ℝ} (hC₀ : ∀ i ≤ 3, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ i (fun t ↦ Real.smoothTransition (3 * t - 1)) t‖ ≤ C₀)
    {u : F → ℝ} (hu : ContDiff ℝ 3 u) {x : F} {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i u x‖ ≤ D ^ i) (b : ℝ) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun x ↦ Real.smoothTransition (3 * (b - u x) - 1)) x‖ ≤
      6 * C₀ * D ^ i := by
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 1 le_rfl (by norm_num))
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 (by norm_num) 0)
  have hθ : ContDiff ℝ 3 fun t : ℝ ↦ Real.smoothTransition (3 * t - 1) :=
    (Real.smoothTransition.contDiff (n := 3)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine (norm_iteratedFDeriv_comp_le (N := 3) hθ (contDiff_const.sub hu) (by exact_mod_cast hi) x
    (fun j hj ↦ hC₀ j (hj.trans hi) _) (D := D) fun j h₁ h₂ ↦ ?_).trans ?_
  · rw [fun_iteratedFDeriv_sub_apply contDiffAt_const
      (hu.of_le (by exact_mod_cast h₂.trans hi)).contDiffAt,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_sub, norm_neg]
    exact hD j h₁ (h₂.trans hi)
  · have : (i ! : ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hi : i ! ≤ 3 !)
    gcongr

/-- Derivatives of an affine function of a finite sum. -/
private theorem norm_iteratedFDeriv_affine_sum_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : ℕ → F → ℝ} (hw : ∀ l, ContDiff ℝ 3 (w l)) {x : F} {i m : ℕ} (hi : i ≤ 3)
    (hi0 : i ≠ 0) {B : ℝ} (hB : ∀ l < m, ‖iteratedFDeriv ℝ i (w l) x‖ ≤ B) (a g : ℝ) {h N : ℝ}
    (hh : 0 ≤ h) (hN : 0 ≤ N) :
    ‖iteratedFDeriv ℝ i (fun x ↦ N * (a + h * ∑ l ∈ range m, w l x - g)) x‖ ≤
      N * (m * h) * B := by
  have hw' (l : ℕ) : ContDiffAt ℝ i (w l) x := ((hw l).of_le (by exact_mod_cast hi)).contDiffAt
  have hs : ContDiffAt ℝ i (fun x ↦ ∑ l ∈ range m, w l x) x := ContDiffAt.sum fun l _ ↦ hw' l
  have e : (fun x ↦ N * (a + h * ∑ l ∈ range m, w l x - g)) =
      fun x ↦ N * (a - g) + (N * h) • ∑ l ∈ range m, w l x := by
    funext x; rw [smul_eq_mul]; ring
  rw [e, fun_iteratedFDeriv_add_apply contDiffAt_const (hs.const_smul _),
    iteratedFDeriv_const_of_ne hi0, Pi.zero_apply, zero_add, iteratedFDeriv_const_smul_apply' hs,
    iteratedFDeriv_fun_sum_apply fun l _ ↦ hw' l, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ N * h * ∑ l ∈ range m, B := by
        gcongr
        exact norm_sum_le_of_le _ fun l hl ↦ hB l (mem_range.1 hl)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

open scoped Matrix.Norms.L2Operator

/-- Chain rule for tests of scaled eigenvalues obtained from smooth counts. -/
-- leanbrowse: supporting = chain rule
@[blueprint "lem:eigenvalue-from-count-derivatives"
  (title := /-- Derivatives of eigenvalues from counts -/)
  (statement := /-- Let $S,h\ge0$, $q\ge1$, $Sm_jh\le q$. For smooth counts $u_{jl}$ let $\ell_j$ be \cref{def:eigenvalue-from-count}. If $f$ has derivatives through order three bounded by $K$, then $f((S(\ell_j-g_j))_j)$ is $C^3$. Where $\|D^i u_{jl}\|\le D^i$ for $1\le i\le3$, $D\ge0$, its derivatives through order three are bounded by $K(CqD)^i$ with universal $C$. -/)
  (proof := /-- Use \cref{lem:regularized-eigenvalue-step-composition} at each point and \cref{lem:iterated-derivative-pi} before applying the chain rule to the test. -/)
  (latexEnv := "lemma")]
theorem exists_forall_norm_iteratedFDeriv_comp_eigenvalueFromCount_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
      {N : ℕ} {S h q : ℝ}, 0 ≤ S → 0 ≤ h → 1 ≤ q → ∀ {k m : J → ℕ} {a g : J → ℝ},
      (∀ j, S * (m j * h) ≤ q) → ∀ {u : J → ℕ → F → ℝ}, (∀ j l, ContDiff ℝ 3 (u j l)) →
      ∀ {f : (J → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 f →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K) →
      ContDiff ℝ 3 (fun x ↦ f fun j ↦ S *
        (eigenvalueFromCount N (k j) (m j) (a j) h (fun l ↦ u j l x) - g j)) ∧
      ∀ {x : F} {D : ℝ}, 0 ≤ D →
        (∀ j, ∀ l < m j, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (u j l) x‖ ≤ D ^ i) →
        ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x ↦ f fun j ↦ S *
          (eigenvalueFromCount N (k j) (m j) (a j) h (fun l ↦ u j l x) - g j)) x‖ ≤
            K * (C * (q * D)) ^ i := by
  obtain ⟨C₀, hC₁, hC₀⟩ := exists_forall_norm_iteratedFDeriv_step_le 3
  refine ⟨36 * C₀, by linarith, ?_⟩
  intro F J _ _ _ N S h q hS hh hq k m a g hm u hu f K hf hK
  let w (j : J) (l : ℕ) (x : F) : ℝ :=
    Real.smoothTransition (3 * (N - k j - u j l x) - 1)
  have hw (j : J) (l : ℕ) : ContDiff ℝ 3 (w j l) := (Real.smoothTransition.contDiff (n := 3)).comp
    ((contDiff_const.mul (contDiff_const.sub (hu j l))).sub contDiff_const)
  let v (x : F) (j : J) : ℝ := S * (a j + h * ∑ l ∈ range (m j), w j l x - g j)
  have hv : ContDiff ℝ 3 v := contDiff_pi.2 fun j ↦ contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul (ContDiff.sum fun l _ ↦ hw j l))).sub contDiff_const)
  refine ⟨hf.comp hv, fun {x D} hD hbu i hi ↦ ?_⟩
  have hq₀ : 1 ≤ 6 * C₀ * q := by nlinarith
  have hbv (i : ℕ) (h₁ : 1 ≤ i) (hi : i ≤ 3) :
      ‖iteratedFDeriv ℝ i v x‖ ≤ (6 * C₀ * q * D) ^ i := by
    refine norm_iteratedFDeriv_pi_le (hv.of_le (by exact_mod_cast hi)).contDiffAt (by positivity)
      fun j ↦ ?_
    refine (norm_iteratedFDeriv_affine_sum_le (hw j) hi (by omega) (fun l hl ↦
      norm_iteratedFDeriv_step_comp_le hC₀ (hu j l) (hbu j l hl) _ hi) (a j) (g j) hh
      hS).trans ?_
    calc _ ≤ q * (6 * C₀ * D ^ i) := by gcongr; exact hm j
      _ = (6 * C₀ * q) ^ 1 * D ^ i := by ring
      _ ≤ (6 * C₀ * q) ^ i * D ^ i := by gcongr
      _ = _ := (mul_pow _ _ _).symm
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  refine (norm_iteratedFDeriv_comp_le (N := 3) hf hv (by exact_mod_cast hi) x
    (fun j hj ↦ hK j (hj.trans hi) _) fun j h₁ h₂ ↦ hbv j h₁ (h₂.trans hi)).trans ?_
  have h₆ : (i ! : ℝ) ≤ 6 ^ i := by interval_cases i <;> norm_num [Nat.factorial]
  calc _ ≤ 6 ^ i * K * (6 * C₀ * q * D) ^ i := by gcongr
    _ = K * (6 * (6 * C₀ * q * D)) ^ i := by rw [mul_pow 6]; ring
    _ = _ := by congr 2; ring

/-- **Derivatives of functions of regularized eigenvalues.** In the situation of
`contDiff_and_norm_iteratedFDeriv_regularizedCount_le` consider finitely many labels, and a function
`f` of the numbers `N (ℓ_j - g_j)`, where `ℓ_j` is the regularized eigenvalue with label `k j` on the
interval `[a j, a j + m j * h]`. If the derivatives of `f` up to order `3` are at most `K`, and
`N m_j h ≤ q` with `q ≥ 1`, then the `i`-th derivative of the composition is at most `K (C q c Γ) ^ i` for
`i ≤ 3`. The constant `C` is universal. -/
@[blueprint "thm:regularized-eigenvalue-derivatives"
  (title := /-- Derivatives of functions of regularized eigenvalues -/)
  (statement := /-- There is a universal constant $C\ge1$ with the following property. Let $A,T,p,c$ be as in \cref{thm:regularized-count-derivatives}, $J$ a finite set, and $k_j,m_j\in\mathbb N$, $a_j,g_j\in\mathbb R$ for $j\in J$. Let $h\ge0$, $q\ge1$, $Nm_jh\le q$ and $0<\eta\le Y$. Let $f\colon\mathbb R^J\to\mathbb R$ be three times continuously differentiable with $\|D^if\|_\infty\le K$ for $i\le3$, where $\mathbb R^J$ has the supremum norm. Let $\ell_j$ be the function of \cref{def:regularized-eigenvalue} with the parameters $k_j,m_j,a_j,h,\eta,Y$. Then $\varphi(x)=f\big((N(\ell_j(A+T(x))-g_j))_{j\in J}\big)$ is three times continuously differentiable. If $c\Gamma\ge1$ and $\|p\,G\,p\|\le\Gamma$ for the Green functions $G$ of $A+T(x)$ at all points $a_j+lh+\mathrm i\eta$ and $a_j+lh+\mathrm iY$ with $l<m_j$, then $\|D^i\varphi(x)\|\le K(Cqc\Gamma)^i$ for $i\le3$. -/)
  (proof := /-- Let $\theta$ and its bound $C_0$ be as in \cref{lem:regularized-eigenvalue-step}. By \cref{thm:regularized-count-derivatives} the derivatives of order $1\le i\le3$ of the regularized counting function are at most $(3c\Gamma)^i$. By the formula of Faà di Bruno the derivatives of $\theta(N-k-\mathcal N)$ are at most $6C_0(3c\Gamma)^i$, those of $N\ell_j$ at most $6C_0q(3c\Gamma)^i\le(18C_0qc\Gamma)^i$, and those of $\varphi$ at most $6K(18C_0qc\Gamma)^i$. For vector valued functions use \cref{lem:iterated-derivative-pi}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_iteratedFDeriv_comp_regularizedEigenvalue_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n F J : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [Fintype J] {A : Matrix n n ℂ} {T : F →ₗ[ℝ] Matrix n n ℂ},
      (∀ x, (A + T x).IsHermitian) → ∀ {p : Matrix n n ℂ}, (∀ u, p * T u * p = T u) →
      ∀ {c : ℝ}, 0 ≤ c → (∀ u, ‖T u‖ ≤ c * ‖u‖) →
      (∀ u M, ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖) →
      ∀ {h q η Y : ℝ}, 0 ≤ h → 1 ≤ q → 0 < η → η ≤ Y → ∀ {k m : J → ℕ} {a g : J → ℝ},
      (∀ j, Fintype.card n * (m j * h) ≤ q) → ∀ {f : (J → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 f →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K) →
      ContDiff ℝ 3 (fun x ↦ f fun j ↦ Fintype.card n *
        (regularizedEigenvalue (A + T x) (k j) (m j) (a j) h η Y - g j)) ∧
      ∀ {x : F} {Γ : ℝ}, 1 ≤ c * Γ →
        (∀ j, ∀ l < m j, ‖p * greenFunction (A + T x) ((a j + l * h : ℝ) + η * I) * p‖ ≤ Γ ∧
          ‖p * greenFunction (A + T x) ((a j + l * h : ℝ) + Y * I) * p‖ ≤ Γ) →
        ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x ↦ f fun j ↦ Fintype.card n *
          (regularizedEigenvalue (A + T x) (k j) (m j) (a j) h η Y - g j)) x‖ ≤
            K * (C * (q * (c * Γ))) ^ i := by
  obtain ⟨C, hC, hgrid⟩ := exists_forall_norm_iteratedFDeriv_comp_eigenvalueFromCount_le
  refine ⟨3 * C, by linarith, ?_⟩
  intro n F J _ _ _ _ _ A T hA p hp c hc hT htr h q η Y hh hq hη hY k m a g hm f K hf hK
  have hcount (E : ℝ) := contDiff_and_norm_iteratedFDeriv_regularizedCount_le hA hp hc hT htr E
    hη hY
  let u (j : J) (l : ℕ) (x : F) : ℝ := regularizedCount (A + T x) (a j + l * h) η Y
  have hu (j : J) (l : ℕ) : ContDiff ℝ 3 (u j l) :=
    contDiff_infty.1 (hcount (a j + l * h)).1 3
  obtain ⟨hs, hd⟩ := hgrid (N := Fintype.card n) (k := k) (a := a) (g := g) (Nat.cast_nonneg _)
    hh hq hm hu hf hK
  refine ⟨hs, fun {x Γ} hΓ hG i hi ↦ ?_⟩
  rw [show 3 * C * (q * (c * Γ)) = C * (q * (3 * (c * Γ))) by ring]
  refine hd (by linarith) (fun j l hl i h₁ hi ↦ ?_) i hi
  refine ((hcount (a j + l * h)).2 (hG j l hl).1 (hG j l hl).2 i (by omega)).trans ?_
  rw [mul_pow 3]
  gcongr
  interval_cases i <;> norm_num [Nat.factorial]

end Derivatives

end Matrix

end
