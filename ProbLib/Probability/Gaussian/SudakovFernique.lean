/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Gaussian.Comparison
import ProbLib.Probability.Gaussian.IntegrationByParts

/-!
# The Sudakov–Fernique inequality

For finite Gaussian vectors `X` and `Y` with the same mean, if the mean square increments of `X`
are bounded by the corresponding ones of `Y`, then the
expected maximum of `X` is at most that of `Y`. The proof applies Kahane's inequality to the smooth
maximum `β⁻¹ log ∑ i, exp (β x i)` and lets `β` tend to infinity.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_iSup_le_integral_iSup`: the Sudakov–Fernique
  inequality.

## References

* [X. Fernique, *Regularité des trajectoires des fonctions aléatoires gaussiennes*]
* [R. Vershynin, *High-dimensional probability*, Section 7.2]

## Tags

Gaussian vector, comparison, maximum
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {β : ℝ}

/-- The smooth maximum. -/
@[blueprint "def:sf-max"
  (title := /-- Smooth maximum -/)
  (statement := /-- Put $F(x)=\beta^{-1}\log\sum_i e^{\beta x_i}$, with value zero for empty sums or $\beta=0$. -/)]
private noncomputable def softmax (β : ℝ) (x : ι → ℝ) : ℝ := β⁻¹ * log (∑ i, exp (β * x i))

/-- The weights in the derivative of the smooth maximum. -/
@[blueprint "def:sf-weights"
  (title := /-- Gibbs weights -/)
  (statement := /-- With $F$ from \cref{def:sf-max}, put $p_i=e^{\beta(x_i-F(x))}$. -/)]
private noncomputable def gibbs (β : ℝ) (x : ι → ℝ) (i : ι) : ℝ := exp (β * (x i - softmax β x))

/-- The weights are the normalized exponentials. -/
@[blueprint "lem:sf-normalization"
  (title := /-- Normalization of the weights -/)
  (statement := /-- For finite nonempty $I$ and $\beta>0$, $Z=\sum_i e^{\beta x_i}>0$ and the weights of \cref{def:sf-weights} equal $e^{\beta x_i}/Z$ and sum to one. -/)
  (proof := /-- Exponentiate the logarithm in \cref{def:sf-max}. -/)
  (latexEnv := "lemma")]
private theorem sum_gibbs [Nonempty ι] (hβ : 0 < β) (x : ι → ℝ) :
    ∑ i, gibbs β x i = 1 ∧ 0 < ∑ i, exp (β * x i) ∧
      ∀ i, gibbs β x i = exp (β * x i) / ∑ i, exp (β * x i) := by
  have h : 0 < ∑ j, exp (β * x j) := Finset.sum_pos (fun i _ ↦ exp_pos _) Finset.univ_nonempty
  have hg (i : ι) : gibbs β x i = exp (β * x i) / ∑ i, exp (β * x i) := by
    rw [gibbs, softmax, mul_sub, mul_inv_cancel_left₀ hβ.ne', exp_sub, exp_log h]
  exact ⟨by simp only [hg]; rw [← Finset.sum_div, div_self h.ne'], h, hg⟩

/-- The derivative of the smooth maximum. -/
@[blueprint "lem:sf-gradient"
  (title := /-- Gradient of the smooth maximum -/)
  (statement := /-- For finite nonempty $I$ and $\beta>0$, $DF(x)v=\sum_i p_i v_i$ in \cref{def:sf-max,def:sf-weights}. -/)
  (proof := /-- Differentiate the logarithm and use \cref{lem:sf-normalization}. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_softmax [Nonempty ι] (hβ : 0 < β) (x : ι → ℝ) :
    HasFDerivAt (softmax β)
      (∑ i, gibbs β x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  obtain ⟨-, h, hg⟩ := sum_gibbs hβ x
  have he (i : ι) : HasFDerivAt (fun x : ι → ℝ ↦ exp (β * x i))
      (exp (β * x i) • β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x :=
    ((hasFDerivAt_apply i x).const_mul β).exp
  have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ he i
  refine ((hs.log h.ne').const_mul β⁻¹).congr_fderiv ?_
  simp only [hg, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; field_simp

/-- The smooth maximum is close to the maximum. -/
@[blueprint "lem:sf-error"
  (title := /-- Uniform error of the smooth maximum -/)
  (statement := /-- For $0<|I|<\infty$ and $\beta>0$, $\max_i x_i\le F(x)\le\max_i x_i+\beta^{-1}\log |I|$ in \cref{def:sf-max}. -/)
  (proof := /-- Bound the positive sum in \cref{lem:sf-normalization} between its largest term and $|I|$ times that term. -/)
  (latexEnv := "lemma")]
private theorem iSup_le_softmax [Nonempty ι] (hβ : 0 < β) (x : ι → ℝ) :
    ⨆ i, x i ≤ softmax β x ∧ softmax β x ≤ (⨆ i, x i) + β⁻¹ * log (Fintype.card ι) := by
  obtain ⟨-, h, -⟩ := sum_gibbs hβ x
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  constructor
  · refine ciSup_le fun i ↦ ?_
    rw [softmax, ← div_eq_inv_mul, le_div_iff₀ hβ, le_log_iff_exp_le h, mul_comm]
    exact Finset.single_le_sum (f := fun j ↦ exp (β * x j)) (fun _ _ ↦ (exp_pos _).le)
      (Finset.mem_univ i)
  · have h1 : ∑ i, exp (β * x i) ≤ Fintype.card ι * exp (β * ⨆ i, x i) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
      gcongr
      exact le_ciSup (Set.finite_range x).bddAbove i
    calc softmax β x ≤ β⁻¹ * log (Fintype.card ι * exp (β * ⨆ i, x i)) := by
          unfold softmax; gcongr
      _ = _ := by
          rw [log_mul hN.ne' (exp_ne_zero _), log_exp]; field_simp; ring

/-- The absolute value of the supremum is bounded by the sup norm even for an empty family. -/
private theorem abs_iSup_le (x : ι → ℝ) : |⨆ i, x i| ≤ ‖x‖ := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← hi]
    exact norm_le_pi_norm x i

/-- Differentiate the Gibbs weight in one coordinate of the gradient. -/
@[blueprint "lem:sf-weight-derivative"
  (title := /-- Derivative of a Gibbs weight -/)
  (statement := /-- For $\beta>0$ and finite $I$ with $i\in I$, $Dp_i(x)v=\beta p_i(v_i-DF(x)v)$ in \cref{def:sf-weights}. -/)
  (proof := /-- Use the chain rule and \cref{lem:sf-gradient}. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_gibbs (hβ : 0 < β) (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y : ι → ℝ ↦ gibbs β y i)
      (gibbs β x i • β • (ContinuousLinearMap.proj i - fderiv ℝ (softmax β) x)) x := by
  have : Nonempty ι := ⟨i⟩
  have hd := (hasFDerivAt_softmax hβ x).differentiableAt.hasFDerivAt
  exact (((hasFDerivAt_apply i x).sub hd).const_mul β).exp

/-- The Hessian is the sum of the derivatives of the weights times coordinate projections. -/
@[blueprint "lem:sf-hessian"
  (title := /-- Hessian of the smooth maximum -/)
  (statement := /-- For $\beta>0$ and finite nonempty $I$, $D^2F(x)(v,w)=\sum_i\beta p_i(v_i-DF(x)v)w_i$. -/)
  (proof := /-- Differentiate \cref{lem:sf-gradient} using \cref{lem:sf-weight-derivative}. -/)
  (latexEnv := "lemma")]
private theorem fderiv_fderiv_softmax [Nonempty ι] (hβ : 0 < β) (x : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (softmax β)) x =
      ∑ i, (gibbs β x i • β • (ContinuousLinearMap.proj i - fderiv ℝ (softmax β) x)).smulRight
        (ContinuousLinearMap.proj i) := by
  have hd := funext fun y : ι → ℝ ↦ (hasFDerivAt_softmax hβ y).fderiv
  conv_lhs => rw [hd]
  exact (HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_gibbs hβ x i).smul_const (ContinuousLinearMap.proj i)).fderiv

/-- The gradient and Hessian have uniform operator norm bounds for the maximum norm. -/
@[blueprint "lem:sf-operator-bounds"
  (title := /-- Uniform derivative bounds -/)
  (statement := /-- In the setting of \cref{lem:sf-hessian}, $\|DF\|\le1$ and $\|D^2F\|\le2\beta$ for the maximum norm. -/)
  (proof := /-- By \cref{lem:sf-normalization,lem:sf-gradient} the gradient averages coordinates. In \cref{lem:sf-hessian}, $|v_i-DF(x)v|\le2\|v\|$. -/)
  (latexEnv := "lemma")]
private theorem norm_softmax_derivatives [Nonempty ι] (hβ : 0 < β) (x : ι → ℝ) :
    ‖fderiv ℝ (softmax β) x‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ (softmax β)) x‖ ≤ 2 * β := by
  set ℓ : ι → StrongDual ℝ (ι → ℝ) := fun i ↦ ContinuousLinearMap.proj i
  have hp (i : ι) : 0 ≤ gibbs β x i := (exp_pos _).le
  have hp1 : ‖∑ j, gibbs β x j • ℓ j‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [sum_apply, smul_apply, smul_eq_mul, ℓ, ContinuousLinearMap.proj_apply]
    calc _ ≤ ∑ j, gibbs β x j * ‖v‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Real.norm_of_nonneg (hp j)]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hp j))
      _ = _ := by rw [← Finset.sum_mul, (sum_gibbs hβ x).1]
  refine ⟨by rw [(hasFDerivAt_softmax hβ x).fderiv]; exact hp1, ?_⟩
  rw [fderiv_fderiv_softmax hβ, (hasFDerivAt_softmax hβ x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  calc _ ≤ ∑ j, gibbs β x j * (2 * β * ‖v‖ * ‖w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have h2 : ‖(ℓ j - ∑ j, gibbs β x j • ℓ j) v‖ ≤ 2 * ‖v‖ := by
          rw [sub_apply]
          refine ((norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm v j)
            (((∑ j, gibbs β x j • ℓ j).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hp1 (norm_nonneg v))))).trans_eq (by ring)
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hp j),
          Real.norm_of_nonneg hβ.le]
        calc _ ≤ gibbs β x j * (β * (2 * ‖v‖)) * ‖w‖ := by
              have := hp j
              gcongr
              exact norm_le_pi_norm w j
          _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, (sum_gibbs hβ x).1, one_mul]

/-- The smooth maximum is `C²`, it grows at most exponentially together with its first two
derivatives, and its second derivatives are `β * p j * (δ i j - p i)` with the weights `p`. -/
@[blueprint "lem:softmax-calculus"
  (title := /-- Derivatives of the smooth maximum -/)
  (statement := /-- Let $\beta>0$ and $F(x)=\beta^{-1}\log\sum_ie^{\beta x_i}$ on $\mathbb R^I$, $I$ finite and not empty. Then $F$ is $C^2$, the functions $F,F',F''$ grow at most exponentially, and $\partial_i\partial_jF=\beta p_j(\delta_{ij}-p_i)$ with $p_i=e^{\beta(x_i-F(x))}$. -/)
  (proof := /-- The sum inside the logarithm is positive by \cref{lem:sf-normalization}. Use \cref{lem:sf-error,lem:sf-operator-bounds} and $1+r\le e^r$ for growth. Evaluate \cref{lem:sf-hessian,lem:sf-gradient} on coordinate vectors. -/)
  (latexEnv := "lemma")]
private theorem softmax_calculus [Nonempty ι] [DecidableEq ι] (hβ : 0 < β) :
    ContDiff ℝ 2 (softmax (ι := ι) β) ∧
    (∀ x : ι → ℝ, ‖softmax β x‖ ≤
      (1 + β⁻¹ * log (Fintype.card ι) + 2 * β) * exp (1 * ‖x‖)) ∧
    (∀ x : ι → ℝ, ‖fderiv ℝ (softmax β) x‖ ≤
      (1 + β⁻¹ * log (Fintype.card ι) + 2 * β) * exp (1 * ‖x‖)) ∧
    (∀ x : ι → ℝ, ‖fderiv ℝ (fderiv ℝ (softmax β)) x‖ ≤
      (1 + β⁻¹ * log (Fintype.card ι) + 2 * β) * exp (1 * ‖x‖)) ∧
    ∀ (x : ι → ℝ) i j, fderiv ℝ (fderiv ℝ (softmax β)) x (Pi.single i 1) (Pi.single j 1) =
      β * gibbs β x j * ((if i = j then 1 else 0) - gibbs β x i) := by
  have hc : ContDiff ℝ 2 (softmax (ι := ι) β) := by
    unfold softmax
    refine contDiff_const.mul (ContDiff.log (by fun_prop) fun x ↦ (sum_gibbs hβ x).2.1.ne')
  have hl : 0 ≤ β⁻¹ * log (Fintype.card ι) :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Fintype.card_pos))
  have hle {a : ℝ} (x : ι → ℝ) (h : a ≤ ‖x‖ + β⁻¹ * log (Fintype.card ι) ∨ a ≤ 1 ∨ a ≤ 2 * β) :
      a ≤ (1 + β⁻¹ * log (Fintype.card ι) + 2 * β) * exp (1 * ‖x‖) := by
    have h2 := add_one_le_exp ‖x‖
    have h3 : 1 ≤ exp ‖x‖ := one_le_exp (norm_nonneg x)
    rw [one_mul]
    rcases h with h | h | h <;> nlinarith [mul_nonneg hl (sub_nonneg.2 h3)]
  refine ⟨hc, fun x ↦ hle x (.inl ?_), fun x ↦ hle x (.inr (.inl ?_)),
    fun x ↦ hle x (.inr (.inr ?_)), fun x i j ↦ ?_⟩
  · obtain ⟨h2, h3⟩ := iSup_le_softmax hβ x
    have h4 := abs_le.1 (abs_iSup_le x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact (norm_softmax_derivatives hβ x).1
  · exact (norm_softmax_derivatives hβ x).2
  · rw [fderiv_fderiv_softmax hβ, (hasFDerivAt_softmax hβ x).fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply,
      sub_apply, Pi.single_apply]
    rcases eq_or_ne i j with rfl | h
    · simp; ring
    · simp [h, h.symm]; ring

/-- The sum in Kahane's inequality for the smooth maximum is nonnegative if the increments are
ordered. -/
@[blueprint "lem:sf-sign"
  (title := /-- Sign of the Hessian pairing -/)
  (statement := /-- For $\beta>0$ and finite nonempty $I$, if $a_{ii}+a_{jj}-2a_{ij}\ge0$ for every pair, then $\sum_{ij}a_{ij}\beta p_j(\delta_{ij}-p_i)\ge0$ with \cref{def:sf-weights}. -/)
  (proof := /-- By \cref{lem:sf-normalization} this is $\frac\beta2\sum_{ij}p_ip_j(a_{ii}+a_{jj}-2a_{ij})$. -/)
  (latexEnv := "lemma")]
private theorem sum_mul_gibbs [Nonempty ι] [DecidableEq ι] (hβ : 0 < β) {a : ι → ι → ℝ}
    (ha : ∀ i j, 0 ≤ a i i + a j j - 2 * a i j) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i j * (β * gibbs β x j * ((if i = j then 1 else 0) - gibbs β x i)) := by
  have hs := (sum_gibbs hβ x).1
  set p := gibbs β x
  have hp (i : ι) : 0 ≤ p i := (exp_pos _).le
  have e₁ : ∑ i, ∑ j, a i i * (p i * p j) = ∑ i, a i i * p i := by
    simp only [← mul_assoc, ← Finset.mul_sum, hs, mul_one]
  have e₂ : ∑ i, ∑ j, a j j * (p i * p j) = ∑ i, a i i * p i := by
    rw [Finset.sum_comm, ← e₁]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e₃ : ∑ i, ∑ j, a i j * (β * p j * ((if i = j then 1 else 0) - p i)) =
      β * (∑ i, a i i * p i - ∑ i, ∑ j, a i j * (p i * p j)) := by
    have (i j : ι) : a i j * (β * p j * ((if i = j then 1 else 0) - p i)) =
        β * ((if i = j then a i j * p j else 0) - a i j * (p i * p j)) := by split_ifs <;> ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have e₄ : 0 ≤ ∑ i, ∑ j, (a i i + a j j - 2 * a i j) * (p i * p j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha i j) (mul_nonneg (hp i) (hp j))
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, e₁, e₂,
    mul_assoc (2 : ℝ)] at e₄
  simp only [← Finset.mul_sum] at e₄
  rw [e₃]
  exact mul_nonneg hβ.le (by linarith)

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}

omit [Fintype ι] in
/-- The mean square of an increment. -/
@[blueprint "lem:sf-increment"
  (title := /-- Mean square increment -/)
  (statement := /-- For a Gaussian vector of mean $m$ and covariance $\Sigma$, $\mathbb E(X_i-X_j)^2=\Sigma_{ii}+\Sigma_{jj}-2\Sigma_{ij}+(m_i-m_j)^2$. -/)
  (proof := /-- Expand the square and subtract the mean products in the covariances. -/)
  (latexEnv := "lemma")]
private theorem integral_sub_sq [IsProbabilityMeasure P] (hX : HasGaussianLaw X P) (i j : ι) :
    ∫ ω, (X ω i - X ω j) ^ 2 ∂P = cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P] +
      cov[fun ω ↦ X ω j, fun ω ↦ X ω j; P] - 2 * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] +
      (∫ ω, X ω i ∂P - ∫ ω, X ω j ∂P) ^ 2 := by
  have h (i : ι) : MemLp (fun ω ↦ X ω i) 2 P := (hX.eval i).memLp_two
  have hi (i j : ι) : Integrable (fun ω ↦ X ω i * X ω j) P := (h i).integrable_mul (h j)
  have e (ω : Ω) : (X ω i - X ω j) ^ 2 = X ω i * X ω i + X ω j * X ω j - 2 * (X ω i * X ω j) := by
    ring
  simp only [e]
  rw [integral_sub (f := fun ω ↦ X ω i * X ω i + X ω j * X ω j) ((hi i i).add (hi j j))
    ((hi i j).const_mul 2), integral_add (hi i i) (hi j j),
    integral_const_mul, covariance_eq_sub (h i) (h i), covariance_eq_sub (h j) (h j),
    covariance_eq_sub (h i) (h j)]
  simp only [Pi.mul_apply]
  ring

-- leanbrowse: supporting = integrability of the maximum of a Gaussian vector
omit [Fintype ι] in
/-- The maximum of a Gaussian vector is integrable. If `ι` is empty the maximum is zero. -/
@[blueprint "lem:gaussian-max-integrable"
  (title := /-- Integrability of a Gaussian maximum -/)
  (statement := /-- If $X$ is a Gaussian vector with finitely many coordinates, then $\max_iX_i$ is integrable. -/)
  (proof := /-- $|\max_iX_i|\le\|X\|$, and $\|X\|$ is integrable. -/)
  (latexEnv := "lemma")]
theorem HasGaussianLaw.integrable_iSup [Finite ι] (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ⨆ i, X ω i) P := by
  have := Fintype.ofFinite ι
  refine hX.integrable.norm.mono' ?_ (ae_of_all _ fun ω ↦ abs_iSup_le (X ω))
  exact (AEMeasurable.iSup fun i ↦ (hX.eval i).aemeasurable).aestronglyMeasurable

omit [Fintype ι] in
/-- **The Sudakov–Fernique inequality.** Let `X` and `Y` be Gaussian vectors with the same mean,
possibly on different probability spaces. If `𝔼 (X i - X j)² ≤ 𝔼 (Y i - Y j)²` for all `i` and `j`,
then `𝔼 max X ≤ 𝔼 max Y`. No order of the variances is assumed. If `ι` is empty, both sides are
zero. -/
@[blueprint "thm:sudakov-fernique"
  (title := /-- The Sudakov--Fernique inequality -/)
  (statement := /-- Let $X,Y$ be Gaussian vectors in $\mathbb R^I$, $I$ finite, with the same mean. If $\mathbb E(X_i-X_j)^2\le\mathbb E(Y_i-Y_j)^2$ for all $i,j$, then $\mathbb E\max_iX_i\le\mathbb E\max_iY_i$. -/)
  (proof := /-- For empty $I$ both sides vanish. Otherwise let $F$ be the smooth maximum with parameter $\beta$ and $D=\Sigma^Y-\Sigma^X$. By \cref{lem:softmax-calculus,lem:sf-increment,lem:sf-sign}, $\sum_{i,j}D_{ij}\partial_i\partial_jF=\frac\beta2\sum_{i,j}p_ip_j(D_{ii}+D_{jj}-2D_{ij})\ge0$. So \cref{thm:kahane} gives $\mathbb EF(X)\le\mathbb EF(Y)$. By \cref{lem:sf-error} the error of the smooth maximum is at most $\beta^{-1}\log|I|$, the maxima are integrable by \cref{lem:gaussian-max-integrable}, and $\beta$ is arbitrary. -/)
  (latexEnv := "theorem")]
theorem HasGaussianLaw.integral_iSup_le_integral_iSup [Finite ι] (hX : HasGaussianLaw X P)
    (hY : HasGaussianLaw Y P') (hm : ∀ i, ∫ ω, X ω i ∂P = ∫ ω, Y ω i ∂P')
    (h : ∀ i j, ∫ ω, (X ω i - X ω j) ^ 2 ∂P ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P') :
    ∫ ω, ⨆ i, X ω i ∂P ≤ ∫ ω, ⨆ i, Y ω i ∂P' := by
  classical
  have := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  cases isEmpty_or_nonempty ι
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hl : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  set β := (log (Fintype.card ι) + 1) / ε
  have hβ : 0 < β := by positivity
  have hβε : β⁻¹ * log (Fintype.card ι) ≤ ε := by
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  obtain ⟨hc, h₀, h₁, h₂, h₃⟩ := softmax_calculus (ι := ι) hβ
  have hiX := hX.integrable_comp_of_norm_le_exp hc.continuous.aestronglyMeasurable h₀
  have hiY := hY.integrable_comp_of_norm_le_exp hc.continuous.aestronglyMeasurable h₀
  calc ∫ ω, ⨆ i, X ω i ∂P ≤ ∫ ω, softmax β (X ω) ∂P :=
        integral_mono hX.integrable_iSup hiX fun ω ↦ (iSup_le_softmax hβ _).1
    _ ≤ ∫ ω, softmax β (Y ω) ∂P' := by
        refine hX.integral_comp_le_integral_comp hY hm hc h₀ h₁ h₂ fun x ↦ ?_
        simp only [h₃]
        refine sum_mul_gibbs hβ (fun i j ↦ ?_) x
        have k := h i j
        rw [integral_sub_sq hX, integral_sub_sq hY, hm i, hm j] at k
        linarith
    _ ≤ ∫ ω, ((⨆ i, Y ω i) + ε) ∂P' :=
        integral_mono hiY (hY.integrable_iSup.add (integrable_const _)) fun ω ↦
          (iSup_le_softmax hβ _).2.trans (by gcongr)
    _ = _ := by rw [integral_add hY.integrable_iSup (integrable_const _)]; simp

end ProbabilityTheory

end
