/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance

import Architect
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Gaussian.Comparison
import ProbLib.Probability.MomentInequality

/-!
# The inequalities of Slepian and Gordon

Gordon's inequality compares finite Gaussian arrays through events of the form
`∀ i, ∃ j, level i j ≤ X i j`. The proof applies Kahane's inequality to smooth approximations
of the event indicator. One row gives Slepian's inequality.

## Main results

* `ProbabilityTheory.HasGaussianLaw.measureReal_forall_exists_le`: Gordon's inequality for
  probabilities, with a level for every pair of indices.
* `ProbabilityTheory.HasGaussianLaw.integral_iInf_iSup_le_integral_iInf_iSup`: Gordon's inequality
  for expectations.

## References

* [D. Slepian, *The one-sided barrier problem for Gaussian noise*]
* [Y. Gordon, *Some inequalities for Gaussian processes and applications*]

## Tags

Gaussian vector, comparison, min-max
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {S T : Type*} [Fintype S] [Fintype T]

/-! ### The test function -/

section TestFunction

/-- The function `∏ s, (1 - ∏ t, a (s, t) (x (s, t)))`. If `a i` is the indicator function of
`(-∞, u i)`, it is the indicator function of the event that every row `s` has an entry with
`u (s, t) ≤ x (s, t)`. -/
@[blueprint "def:gordon-product"
  (title := /-- Test function for row maxima -/)
  (statement := /-- For finite $S,T$, let $F(x)=\prod_s(1-\prod_t a_{st}(x_{st}))$, with empty products one. -/)]
private noncomputable def rowProd (a : S × T → ℝ → ℝ) (x : S × T → ℝ) : ℝ :=
  ∏ s, (1 - ∏ t, a (s, t) (x (s, t)))

/-- The derivative of `rowProd a` in the coordinate `i` is `-(a i)' (x i)` times this function, which
does not depend on `x i`. -/
@[blueprint "def:gordon-cofactor"
  (title := /-- Factors independent of a coordinate -/)
  (statement := /-- For $i=(s,t)$ let $C_i$ be the product of $a_{st'}$ for $t'\ne t$ times the product of the other row factors in \cref{def:gordon-product}. -/)]
private noncomputable def cofactor [DecidableEq S] [DecidableEq T] (a : S × T → ℝ → ℝ) (i : S × T)
    (x : S × T → ℝ) : ℝ :=
  (∏ t ∈ Finset.univ.erase i.2, a (i.1, t) (x (i.1, t))) *
    ∏ s ∈ Finset.univ.erase i.1, (1 - ∏ t, a (s, t) (x (s, t)))

variable {a : S × T → ℝ → ℝ}

/-- Finite products of functions of temperate growth. -/
private theorem hasTemperateGrowth_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Finset ι) (f : ι → E → ℝ) (hf : ∀ i, (f i).HasTemperateGrowth) :
    (fun x ↦ ∏ i ∈ r, f i x).HasTemperateGrowth := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | insert i r hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

/-- The test function and the products in it have temperate growth. -/
@[blueprint "lem:gordon-product-growth"
  (title := /-- Growth of the row products -/)
  (statement := /-- If every $a_i$ has temperate growth, then so do all partial products within rows and all products over subsets of the rows in \cref{def:gordon-product}. -/)
  (proof := /-- Compose with coordinate projections and use closure under subtraction and finite products. -/)
  (latexEnv := "lemma")]
private theorem hasTemperateGrowth_rowProd (ha : ∀ i, (a i).HasTemperateGrowth) (s : Finset S) :
    (fun x : S × T → ℝ ↦ ∏ s ∈ s, (1 - ∏ t, a (s, t) (x (s, t)))).HasTemperateGrowth ∧
    ∀ (r : Finset T) (s : S),
      (fun x : S × T → ℝ ↦ ∏ t ∈ r, a (s, t) (x (s, t))).HasTemperateGrowth := by
  have h (r : Finset T) (s : S) :
      (fun x : S × T → ℝ ↦ ∏ t ∈ r, a (s, t) (x (s, t))).HasTemperateGrowth :=
    hasTemperateGrowth_prod r (fun t (x : S × T → ℝ) ↦ a (s, t) (x (s, t))) fun t ↦ (ha (s, t)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S × T ↦ ℝ) (s, t)).hasTemperateGrowth
  have h' (s : S) : (fun x : S × T → ℝ ↦ 1 - ∏ t, a (s, t) (x (s, t))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub (h Finset.univ s)
  exact ⟨hasTemperateGrowth_prod s _ h', h⟩

variable [DecidableEq S] [DecidableEq T]

/-- The first derivatives of the test function. -/
@[blueprint "lem:gordon-derivative"
  (title := /-- First derivative of the row product -/)
  (statement := /-- For $a_i$ of temperate growth, $\partial_i F=-a_i'(x_i)C_i$ in \cref{def:gordon-product,def:gordon-cofactor}. -/)
  (proof := /-- By \cref{lem:gordon-product-growth} the product is differentiable. Vary only $x_i$ and factor out all terms constant in it. -/)
  (latexEnv := "lemma")]
private theorem fderiv_rowProd (ha : ∀ i, (a i).HasTemperateGrowth) (i : S × T) (x : S × T → ℝ) :
    fderiv ℝ (rowProd a) x (Pi.single i 1) = -deriv (a i) (x i) * cofactor a i x := by
  obtain ⟨s, t⟩ := i
  have hf : Differentiable ℝ (rowProd a) :=
    (hasTemperateGrowth_rowProd ha Finset.univ).1.1.differentiable (by simp)
  have h₁ : HasDerivAt (fun y ↦ rowProd a (Function.update x (s, t) y))
      (fderiv ℝ (rowProd a) x (Pi.single (s, t) 1)) (x (s, t)) := by
    have h := (hf (Function.update x (s, t) (x (s, t)))).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_update x (s, t) (x (s, t)))
    rwa [Function.update_eq_self] at h
  have e (y : ℝ) : rowProd a (Function.update x (s, t) y) =
      (1 - a (s, t) y * ∏ t' ∈ Finset.univ.erase t, a (s, t') (x (s, t'))) *
        ∏ s' ∈ Finset.univ.erase s, (1 - ∏ t, a (s', t) (x (s', t))) := by
    rw [rowProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    · congr 2
      refine Finset.prod_congr rfl fun t' ht ↦ ?_
      rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase ht])]
    · refine Finset.prod_congr rfl fun s' hs ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun t' _ ↦ ?_
      rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase hs])]
  have h₂ := ((((ha (s, t)).1.differentiable (by simp)) (x (s, t))).hasDerivAt.mul_const
    (∏ t' ∈ Finset.univ.erase t, a (s, t') (x (s, t')))).const_sub 1 |>.mul_const
      (∏ s' ∈ Finset.univ.erase s, (1 - ∏ t, a (s', t) (x (s', t))))
  simp only [← e] at h₂
  rw [h₁.unique h₂, cofactor]
  ring

/-- The signs of the mixed second derivatives of the test function: nonpositive in the same row,
nonnegative in different rows. -/
@[blueprint "lem:gordon-signs"
  (title := /-- The test function in Gordon's inequality -/)
  (statement := /-- For $i\in S\times T$ let $a_i:\mathbb R\to[0,1]$ be nonincreasing, smooth, with derivatives of polynomial growth. Let $f(x)=\prod_s\bigl(1-\prod_ta_{st}(x_{st})\bigr)$. Then $\partial_{st}\partial_{st'}f\le0$ for $t\ne t'$, and $\partial_{st}\partial_{s't'}f\ge0$ for $s\ne s'$. -/)
  (proof := /-- By \cref{lem:gordon-derivative}, $\partial_{st}f=-a_{st}'(x_{st})\prod_{t''\ne t}a_{st''}\prod_{s''\ne s}(1-\prod_{t''}a_{s''t''})$, where $-a_{st}'\ge0$ and both products lie in $[0,1]$. The first product is nonincreasing in $x_{st'}$ and the second is nondecreasing in $x_{s't'}$. -/)
  (latexEnv := "lemma")]
private theorem fderiv_fderiv_rowProd (ha : ∀ i, (a i).HasTemperateGrowth)
    (hm : ∀ i, Antitone (a i)) (h01 : ∀ i y, 0 ≤ a i y ∧ a i y ≤ 1) (x : S × T → ℝ) {i j : S × T}
    (hij : i ≠ j) :
    (i.1 = j.1 → fderiv ℝ (fderiv ℝ (rowProd a)) x (Pi.single i 1) (Pi.single j 1) ≤ 0) ∧
      (i.1 ≠ j.1 → 0 ≤ fderiv ℝ (fderiv ℝ (rowProd a)) x (Pi.single i 1) (Pi.single j 1)) := by
  have hf := (hasTemperateGrowth_rowProd ha Finset.univ).1.1
  have hf' : Differentiable ℝ (fderiv ℝ (rowProd a)) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hp (r : Finset T) (s : S) (x : S × T → ℝ) : 0 ≤ ∏ t ∈ r, a (s, t) (x (s, t)) ∧
      ∏ t ∈ r, a (s, t) (x (s, t)) ≤ 1 :=
    ⟨Finset.prod_nonneg fun t _ ↦ (h01 _ _).1,
      Finset.prod_le_one₀ (fun t _ ↦ (h01 _ _).1) fun t _ ↦ (h01 _ _).2⟩
  -- The derivative in the direction `i` is a derivative along the `i`-th coordinate.
  set g : ℝ → ℝ := fun y ↦ cofactor a j (Function.update x i y)
  have h₁ : HasDerivAt (fun y ↦ fderiv ℝ (rowProd a) (Function.update x i y) (Pi.single j 1))
      (fderiv ℝ (fderiv ℝ (rowProd a)) x (Pi.single i 1) (Pi.single j 1)) (x i) := by
    have h := ((hf' (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_update x i (x i))).clm_apply (hasDerivAt_const _ (Pi.single j (1 : ℝ)))
    simpa [Function.update_eq_self] using h
  have e (y : ℝ) : fderiv ℝ (rowProd a) (Function.update x i y) (Pi.single j 1) =
      -deriv (a j) (x j) * g y := by
    rw [fderiv_rowProd ha, Function.update_of_ne hij.symm]
  have hg : Differentiable ℝ g := by
    have h := ((hasTemperateGrowth_rowProd ha (Finset.univ.erase j.1)).2
      (Finset.univ.erase j.2) j.1).mul (hasTemperateGrowth_rowProd ha (Finset.univ.erase j.1)).1
    exact (h.1.differentiable (by simp)).comp fun y ↦ (hasDerivAt_update x i y).differentiableAt
  simp only [e] at h₁
  rw [h₁.unique ((hg _).hasDerivAt.const_mul _)]
  have hd : 0 ≤ -deriv (a j) (x j) := neg_nonneg.2 (hm j).deriv_nonpos
  have hu (k : S × T) {y z : ℝ} (hyz : y ≤ z) :
      a k (Function.update x i z k) ≤ a k (Function.update x i y k) := by
    rcases eq_or_ne k i with rfl | hk
    · simpa using hm k hyz
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  constructor <;> intro hs
  · refine mul_nonpos_of_nonneg_of_nonpos hd (Antitone.deriv_nonpos fun y z hyz ↦ ?_)
    have e₂ (y : ℝ) :
        ∏ s ∈ Finset.univ.erase j.1, (1 - ∏ t, a (s, t) (Function.update x i y (s, t)))
        = ∏ s ∈ Finset.univ.erase j.1, (1 - ∏ t, a (s, t) (x (s, t))) := by
      refine Finset.prod_congr rfl fun s hs' ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact Finset.ne_of_mem_erase hs' hs
    simp only [g, cofactor, e₂]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun t _ ↦ (h01 _ _).1)
      fun t _ ↦ hu _ hyz) (Finset.prod_nonneg fun s _ ↦ sub_nonneg.2 (hp _ _ _).2)
  · refine mul_nonneg hd (Monotone.deriv_nonneg fun y z hyz ↦ ?_)
    have e₂ (y : ℝ) : ∏ t ∈ Finset.univ.erase j.2, a (j.1, t) (Function.update x i y (j.1, t)) =
        ∏ t ∈ Finset.univ.erase j.2, a (j.1, t) (x (j.1, t)) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact hs rfl
    simp only [g, cofactor, e₂]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun s _ ↦ sub_nonneg.2 (hp _ _ _).2) fun s _ ↦ ?_) (hp _ _ _).1
    exact sub_le_sub_left (Finset.prod_le_prod₀ (fun t _ ↦ (h01 _ _).1) fun t _ ↦ hu _ hyz) 1

end TestFunction

/-- A function of temperate growth grows at most exponentially, together with its first two
derivatives. -/
@[blueprint "lem:gordon-growth"
  (title := /-- From polynomial to exponential growth -/)
  (statement := /-- For $f$ of temperate growth on finite-dimensional $\mathbb R^I$, $f,Df,D^2f$ are bounded in norm by a common $Ae^{b\|x\|}$. -/)
  (proof := /-- Use a common polynomial bound and $1+r\le e^r$. -/)
  (latexEnv := "lemma")]
private theorem exists_norm_le_exp {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : f.HasTemperateGrowth) : ∃ A b : ℝ, (∀ x, ‖f x‖ ≤ A * Real.exp (b * ‖x‖)) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ A * Real.exp (b * ‖x‖)) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A * Real.exp (b * ‖x‖) := by
  obtain ⟨k, C, hC, h⟩ := hf.norm_iteratedFDeriv_le_uniform 2
  have he (x : ι → ℝ) : C * (1 + ‖x‖) ^ k ≤ C * Real.exp (k * ‖x‖) := by
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp ‖x‖]
  refine ⟨C, k, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using (h 0 (by norm_num) x).trans (he x)
  · simpa using (h 1 (by norm_num) x).trans (he x)
  · have := (h 2 le_rfl x).trans (he x)
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this

/-- The smooth step has temperate growth, since its derivative has compact support. -/
@[blueprint "lem:gordon-transition"
  (title := /-- Growth of the smooth transition -/)
  (statement := /-- The smooth transition $\varphi$ from zero to one on $[0,1]$ has temperate growth. -/)
  (proof := /-- It is bounded and its positive-order derivatives have compact support. -/)
  (latexEnv := "lemma")]
private theorem hasTemperateGrowth_smoothTransition :
    Real.smoothTransition.HasTemperateGrowth := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hs : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx ↦ ?_
    by_contra h
    refine hx ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · refine (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (0 : ℝ) x) ?_).fderiv
      filter_upwards [Iio_mem_nhds h] with y hy
        using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    · refine (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (1 : ℝ) x) ?_).fderiv
      filter_upwards [Ioi_mem_nhds h] with y hy
        using Real.smoothTransition.one_of_one_le (le_of_lt hy)
  have h := (hs.toSchwartzMap (hc.fderiv_right (by simp))).hasTemperateGrowth
  refine Function.HasTemperateGrowth.of_fderiv (k := 0) (C := 1) h
    (hc.differentiable (by simp)) fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
  simpa using Real.smoothTransition.le_one x

/-- A smooth function that is `0` on `[u i, ∞)` and tends to `1` on `(-∞, u i)`. -/
@[blueprint "def:gordon-step"
  (title := /-- Smooth threshold -/)
  (statement := /-- For level $u_i$ and integer $n\ge0$ put $a_i(y)=\varphi(n(u_i-y))$ using the transition in \cref{lem:gordon-transition}. -/)]
private noncomputable def step (u : S × T → ℝ) (n : ℕ) (i : S × T) (y : ℝ) : ℝ :=
  Real.smoothTransition (n * (u i - y))

omit [Fintype S] [Fintype T] in
/-- The smooth cutoff is nonincreasing, takes values in `[0,1]` and has temperate growth. -/
@[blueprint "lem:gordon-step-properties"
  (title := /-- Properties of the cutoff -/)
  (statement := /-- The cutoffs of \cref{def:gordon-step} are nonincreasing, take values in $[0,1]$ and have temperate growth. -/)
  (proof := /-- Compose the increasing transition of \cref{lem:gordon-transition} with a nonincreasing affine function. -/)
  (latexEnv := "lemma")]
private theorem step_calculus (u : S × T → ℝ) (n : ℕ) (i : S × T) :
    (step u n i).HasTemperateGrowth ∧ Antitone (step u n i) ∧
      ∀ y, 0 ≤ step u n i y ∧ step u n i y ≤ 1 :=
  ⟨hasTemperateGrowth_smoothTransition.comp (by fun_prop),
    fun y z h ↦ Real.smoothTransition.monotone (by gcongr),
    fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- The integrals of the test functions tend to the probability of the event. -/
@[blueprint "lem:gordon-limit"
  (title := /-- Approximation of row events -/)
  (statement := /-- For any probability law of a finite array, the event $\forall s\,\exists t:X_{st}\ge u_{st}$ is measurable and its probability is the limit of the integrals of \cref{def:gordon-product} with \cref{def:gordon-step}. -/)
  (proof := /-- The event uses finite intersections and unions. Each cutoff tends to the indicator of $y<u_i$. Apply dominated convergence with bound one by \cref{lem:gordon-step-properties,lem:gordon-product-growth}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_integral_rowProd (u : S × T → ℝ) (μ : Measure (S × T → ℝ))
    [IsProbabilityMeasure μ] {B : Set (S × T → ℝ)}
    (hBu : B = {x | ∀ s, ∃ t, u (s, t) ≤ x (s, t)}) :
    MeasurableSet B ∧
      Tendsto (fun n ↦ ∫ x, rowProd (step u n) x ∂μ) atTop (𝓝 (μ.real B)) := by
  have hB : MeasurableSet B := by
    simp only [hBu, ofPred_forall, ofPred_exists]
    exact .iInter fun s ↦ .iUnion fun t ↦ measurableSet_le measurable_const (measurable_pi_apply _)
  have hlim (x : S × T → ℝ) :
      Tendsto (fun n ↦ rowProd (step u n) x) atTop (𝓝 (B.indicator 1 x)) := by
    have h₁ (i : S × T) :
        Tendsto (fun n ↦ step u n i (x i)) atTop (𝓝 (if u i ≤ x i then 0 else 1)) := by
      split_ifs with h
      · refine tendsto_const_nhds.congr fun n ↦ (Real.smoothTransition.zero_of_nonpos ?_).symm
        exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
      · refine tendsto_const_nhds.congr' ?_
        have h' : 0 < u i - x i := by linarith
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h').eventually_ge_atTop 1]
          with n hn using (Real.smoothTransition.one_of_one_le hn).symm
    have h₂ := tendsto_finsetProd Finset.univ fun s _ ↦
      (tendsto_finsetProd Finset.univ fun t _ ↦ h₁ (s, t)).const_sub 1
    have e : B.indicator 1 x = ∏ s, (1 - ∏ t, if u (s, t) ≤ x (s, t) then (0 : ℝ) else 1) := by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, Pi.one_apply]
        refine (Finset.prod_eq_one fun s _ ↦ ?_).symm
        obtain ⟨t, ht⟩ := (hBu ▸ hx : x ∈ {x | ∀ s, ∃ t, u (s, t) ≤ x (s, t)}) s
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), sub_zero]
      · rw [indicator_of_notMem hx]
        simp only [hBu, mem_ofPred_eq, not_forall, not_exists] at hx
        obtain ⟨s, hs⟩ := hx
        refine (Finset.prod_eq_zero (Finset.mem_univ s) ?_).symm
        rw [Finset.prod_eq_one fun t _ ↦ by simp [hs t], sub_self]
    rw [e]
    exact h₂
  have h1 (n : ℕ) (x : S × T → ℝ) : ‖rowProd (step u n) x‖ ≤ 1 := by
    have h (s : S) : 0 ≤ 1 - ∏ t, step u n (s, t) (x (s, t)) ∧
        1 - ∏ t, step u n (s, t) (x (s, t)) ≤ 1 :=
      ⟨sub_nonneg.2 (Finset.prod_le_one₀ (fun t _ ↦ ((step_calculus u n _).2.2 _).1)
          fun t _ ↦ ((step_calculus u n _).2.2 _).2),
        sub_le_self _ (Finset.prod_nonneg fun t _ ↦ ((step_calculus u n _).2.2 _).1)⟩
    rw [rowProd, Real.norm_of_nonneg (Finset.prod_nonneg fun s _ ↦ (h s).1)]
    exact Finset.prod_le_one₀ (fun s _ ↦ (h s).1) fun s _ ↦ (h s).2
  refine ⟨hB, ?_⟩
  rw [← integral_indicator_one hB]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ae_of_all _ (h1 n)) (ae_of_all _ hlim)
  exact (hasTemperateGrowth_rowProd (fun i ↦ (step_calculus u n i).1)
    Finset.univ).1.1.continuous.aestronglyMeasurable

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

omit [Fintype S] [Fintype T] in
/-- **Gordon's comparison inequality.** Let `X` and `Y` be Gaussian families over `S × T`, possibly on
different probability spaces, with the same means and variances. Suppose that the covariances of `X`
are at least those of `Y` for two entries in the same row `s`, and at most those of `Y` for two
entries in different rows. Then for all levels `u`, the event that every row has an entry at or above its
level is at least as likely for `Y` as for `X`. For nonempty `S` and `T` and constant `u` this is
`u ≤ min s, max t`. If `S` has one element this is **Slepian's inequality**. If `S` is empty both sides are `1`. If `T` is empty and `S` is not, both sides
are `0`. -/
@[blueprint "thm:gordon-tail"
  (title := /-- Gordon's inequality for probabilities -/)
  (statement := /-- Let $S,T$ be finite and let $X=(X_{st})$, $Y=(Y_{st})$ be Gaussian with $\mathbb EX_{st}=\mathbb EY_{st}$ and $\operatorname{Var}X_{st}=\operatorname{Var}Y_{st}$. Suppose $\operatorname{Cov}(Y_{st},Y_{st'})\le\operatorname{Cov}(X_{st},X_{st'})$ for $t\ne t'$ and $\operatorname{Cov}(X_{st},X_{s't'})\le\operatorname{Cov}(Y_{st},Y_{s't'})$ for $s\ne s'$. Then for all real $u_{st}$, $\mathbb P(\forall s\,\exists t:X_{st}\ge u_{st})\le\mathbb P(\forall s\,\exists t:Y_{st}\ge u_{st})$. -/)
  (proof := /-- Use \cref{lem:gordon-step-properties,lem:gordon-product-growth,lem:gordon-growth} to apply \cref{thm:kahane}. The mixed derivatives have the required signs by \cref{lem:gordon-signs}, and the diagonal cancels. Pass to the limit by \cref{lem:gordon-limit}. -/)
  (latexEnv := "theorem")]
theorem HasGaussianLaw.measureReal_forall_exists_le [Finite S] [Finite T]
    {X : Ω → S × T → ℝ} {Y : Ω' → S × T → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hm : ∀ i, ∫ ω, X ω i ∂P = ∫ ω, Y ω i ∂P')
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = Var[fun ω ↦ Y ω i; P'])
    (hrow : ∀ s t t', t ≠ t' → cov[fun ω ↦ Y ω (s, t), fun ω ↦ Y ω (s, t'); P'] ≤
      cov[fun ω ↦ X ω (s, t), fun ω ↦ X ω (s, t'); P])
    (hcross : ∀ s s' t t', s ≠ s' → cov[fun ω ↦ X ω (s, t), fun ω ↦ X ω (s', t'); P] ≤
      cov[fun ω ↦ Y ω (s, t), fun ω ↦ Y ω (s', t'); P']) (u : S × T → ℝ) :
    P.real {ω | ∀ s, ∃ t, u (s, t) ≤ X ω (s, t)} ≤
      P'.real {ω | ∀ s, ∃ t, u (s, t) ≤ Y ω (s, t)} := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hle (n : ℕ) : ∫ ω, rowProd (step u n) (X ω) ∂P ≤ ∫ ω, rowProd (step u n) (Y ω) ∂P' := by
    have ht := (hasTemperateGrowth_rowProd (fun i ↦ (step_calculus u n i).1) Finset.univ).1
    obtain ⟨A, b, h₀, h₁, h₂⟩ := exists_norm_le_exp ht
    refine hX.integral_comp_le_integral_comp hY hm (ht.1.of_le (by simp)) h₀ h₁ h₂ fun x ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [covariance_self (hX.eval i).aemeasurable, covariance_self (hY.eval i).aemeasurable,
        hvar, sub_self, zero_mul]
    obtain ⟨k₁, k₂⟩ := fderiv_fderiv_rowProd (fun i ↦ (step_calculus u n i).1)
      (fun i ↦ (step_calculus u n i).2.1) (fun i ↦ (step_calculus u n i).2.2) x hij
    obtain ⟨s, t⟩ := i
    obtain ⟨s', t'⟩ := j
    by_cases hs : s = s'
    · subst hs
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (hrow s t t' fun h ↦ hij (by rw [h]))) (k₁ rfl)
    · exact mul_nonneg (sub_nonneg.2 (hcross s s' t t' hs)) (k₂ hs)
  have hXm := hX.aemeasurable
  have hYm := hY.aemeasurable
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  obtain ⟨hB, hlX⟩ := tendsto_integral_rowProd u (P.map X) rfl
  obtain ⟨-, hlY⟩ := tendsto_integral_rowProd u (P'.map Y) rfl
  have h := le_of_tendsto_of_tendsto' hlX hlY fun n ↦ by
    have hc : Continuous (rowProd (step u n)) :=
      (hasTemperateGrowth_rowProd (fun i ↦ (step_calculus u n i).1) Finset.univ).1.1.continuous
    rw [integral_map hXm hc.aestronglyMeasurable, integral_map hYm hc.aestronglyMeasurable]
    exact hle n
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hXm hB,
    Measure.map_apply_of_aemeasurable hYm hB] at h
  exact h

-- leanbrowse: supporting = integrability of a Gaussian min-max
/-- The variable `min s, max t` of a Gaussian family is integrable. It is zero if `S` or `T` is
empty. -/
@[blueprint "lem:gaussian-minmax-integrable"
  (title := /-- Integrability of a Gaussian min-max -/)
  (statement := /-- If $X=(X_{st})$ is Gaussian with finite index sets, then $\min_s\max_tX_{st}$ is integrable. -/)
  (proof := /-- For empty index sets the value is zero. Otherwise it is one of the entries, so its absolute value is at most $\|X\|$, which is integrable. -/)
  (latexEnv := "lemma")]
theorem HasGaussianLaw.integrable_iInf_iSup {S T : Type*} [Finite S] [Finite T]
    {X : Ω → S × T → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ⨅ s, ⨆ t, X ω (s, t)) P := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  refine hX.integrable.norm.mono' (AEMeasurable.iInf fun s ↦ AEMeasurable.iSup fun t ↦
    (hX.eval (s, t)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  cases isEmpty_or_nonempty S
  · simp
  obtain ⟨s, hs⟩ := exists_eq_ciInf_of_finite (f := fun s ↦ ⨆ t, X ω (s, t))
  rw [← hs]
  cases isEmpty_or_nonempty T
  · simp
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t ↦ X ω (s, t))
  rw [← ht]
  exact norm_le_pi_norm (X ω) (s, t)

/-- **Gordon's min-max inequality.** Let `X` and `Y` be Gaussian families over `S × T`, possibly on
different probability spaces, with the same means and variances. Suppose that the covariances of `X`
are at least those of `Y` for two entries in the same row `s`, and at most those of `Y` for two
entries in different rows. Then `𝔼 min s, max t, X (s, t) ≤ 𝔼 min s, max t, Y (s, t)`. If `S` or `T`
is empty, both sides are zero. -/
@[blueprint "thm:gordon"
  (title := /-- Gordon's min-max inequality -/)
  (statement := /-- Under the assumptions of \cref{thm:gordon-tail}, $\mathbb E\min_s\max_tX_{st}\le\mathbb E\min_s\max_tY_{st}$. -/)
  (proof := /-- For empty index sets both expectations vanish. Otherwise the event $\min_s\max_tX_{st}\ge\tau$ is the event of \cref{thm:gordon-tail} with $u_{st}=\tau$. Integrate over $\tau$ by \cref{lem:expectation-of-tails}. The integrability is \cref{lem:gaussian-minmax-integrable}. -/)
  (latexEnv := "theorem")]
theorem HasGaussianLaw.integral_iInf_iSup_le_integral_iInf_iSup {S T : Type*} [Finite S] [Finite T]
    {X : Ω → S × T → ℝ} {Y : Ω' → S × T → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hm : ∀ i, ∫ ω, X ω i ∂P = ∫ ω, Y ω i ∂P')
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = Var[fun ω ↦ Y ω i; P'])
    (hrow : ∀ s t t', t ≠ t' → cov[fun ω ↦ Y ω (s, t), fun ω ↦ Y ω (s, t'); P'] ≤
      cov[fun ω ↦ X ω (s, t), fun ω ↦ X ω (s, t'); P])
    (hcross : ∀ s s' t t', s ≠ s' → cov[fun ω ↦ X ω (s, t), fun ω ↦ X ω (s', t'); P] ≤
      cov[fun ω ↦ Y ω (s, t), fun ω ↦ Y ω (s', t'); P']) :
    ∫ ω, ⨅ s, ⨆ t, X ω (s, t) ∂P ≤ ∫ ω, ⨅ s, ⨆ t, Y ω (s, t) ∂P' := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  cases isEmpty_or_nonempty S
  · simp
  cases isEmpty_or_nonempty T
  · simp
  refine integral_le_integral_of_measureReal_le hX.integrable_iInf_iSup hY.integrable_iInf_iSup
    fun τ ↦ ?_
  have e (x : S × T → ℝ) : τ ≤ ⨅ s, ⨆ t, x (s, t) ↔ ∀ s, ∃ t, τ ≤ x (s, t) := by
    rw [le_ciInf_iff (Set.finite_range _).bddBelow]
    refine forall_congr' fun s ↦ ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦
      ht.trans (le_ciSup (f := fun t ↦ x (s, t)) (Set.finite_range _).bddAbove t)⟩
    obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t ↦ x (s, t))
    exact ⟨t, h.trans_eq ht.symm⟩
  simp only [e]
  exact hX.measureReal_forall_exists_le hY hm hvar hrow hcross fun _ ↦ τ

end ProbabilityTheory

end
