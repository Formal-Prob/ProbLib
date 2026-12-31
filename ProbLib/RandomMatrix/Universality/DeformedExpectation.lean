/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.Probability.Gaussian.EntryDeriv
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.DeformedEquation
public import ProbLib.RandomMatrix.Universality.DeformedStability

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Spectral.CauchyEstimate
import ProbLib.RandomMatrix.Universality.DeformedLaw

/-!
# The expected averaged law for a deformed Gaussian matrix

Let `H = diagonal V + √t U` with `V` regular near `E₀` and `U` a GUE or GOE matrix. The averages
`⟨B (M - G)⟩` fluctuate on the scale `1 / (N η)`, but their expectations are of order
`(N η)⁻² + (N t)⁻¹`. The proof is one integration by parts around the deterministic `M`, with the
averaged law for the products of errors. For the GOE there is a further term `⟨G² M B⟩ / N`. It is a
derivative in the spectral parameter, estimated by Cauchy's inequality on a circle of radius `η / 2`.

## Main statements

* `RandomMatrix.exists_norm_integral_average_sub_le`: the expected averaged law.
* `RandomMatrix.integral_trace_greenFunction_mul`: the integration by parts for `𝔼 tr (G K)`.
* `RandomMatrix.norm_integral_average_greenFunction_sq_le`: the bound for `𝔼 ⟨β G²⟩`.

## Tags

random matrix, Green function, deformed semicircle law, integration by parts
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {V : n → ℝ} {t : ℝ} {z m : ℂ}
  {A : Matrix n n ℂ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Matrix n n ℂ}
  {τ : Matrix n n ℂ}

/-- The resolvent identity around the deterministic approximation. -/
-- leanbrowse: supporting = resolvent identity
@[blueprint "lem:deformed-resolvent-identity"
  (title := /-- Resolvent identity around the approximation -/)
  (statement := /-- Let $A$ be Hermitian, $t\ge0$, $\operatorname{Im}z\ne0$, $V_a-z-tm\ne0$, $G$ the Green function of $\operatorname{diag}(V)+A$ and $M$ from \cref{def:deformed-diagonal}. For every matrix $K$, $\operatorname{tr}GK=\operatorname{tr}MK-\operatorname{tr}(GKMA)-tm\operatorname{tr}(GKM)$, with $M$ as a diagonal matrix. -/)
  (proof := /-- $M^{-1}-G^{-1}=-tm-A$ and the denominators are nonzero. -/)
  (latexEnv := "lemma")]
theorem trace_greenFunction_mul_eq (hA : A.IsHermitian) (hz : z.im ≠ 0) (_ht : 0 ≤ t)
    (hm : ∀ a, (V a : ℂ) - z - t * m ≠ 0) (K : Matrix n n ℂ) :
    let G := greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) z
    let M := diagonal (deformedDiag V t z m)
    trace (G * K) = trace (M * K) - ∑ a, ∑ b, A a b * (deformedDiag V t z m a * (G * K) b a) -
      t * m * trace (G * K * M) := by
  intro G M
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp [Matrix.trace, Finset.univ_eq_empty]
  have hH : (diagonal (fun a ↦ (V a : ℂ)) + A).IsHermitian :=
    (isHermitian_diagonal_ofReal V).add hA
  have h₁ : (diagonal (fun a ↦ (V a : ℂ)) + A - z • (1 : Matrix n n ℂ)) * G = 1 :=
    sub_smul_one_mul_greenFunction (hH.isUnit_sub_smul_one hz)
  have hM (a : n) : deformedDiag V t z m a * (V a - z - t * m) = 1 := by
    exact inv_mul_cancel₀ (hm a)
  have h₂ : G = M - M * (A * G) - (t * m) • (M * G) := by
    ext a b
    have h := congrFun (congrFun h₁ a) b
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply,
      diagonal_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at h
    have e : M a b = deformedDiag V t z m a * (1 : Matrix n n ℂ) a b := by
      simp [M, diagonal_apply, Matrix.one_apply]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e, ← h]
    simp only [M, diagonal_mul]
    linear_combination (-G a b) * hM a
  have h₃ : trace (G * K) = trace (M * K) - trace (M * (A * G) * K) -
      t * m * trace (M * G * K) := by
    conv_lhs => rw [h₂]
    simp only [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [h₃, trace_mul_comm (G * K) M, Matrix.mul_assoc M G K]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [trace, diag_apply, M, diagonal_mul, Matrix.mul_apply (M := A), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Integration by parts for the Green function against a matrix of functions.** Let `G` be the
Green function of `diagonal V + X`, let `M = (V - z - t m)⁻¹` with nonzero denominators,
and let `K` be a matrix-valued function of `X`. The derivative of `G` cancels the leading term up to the factor `g - m`. -/
-- leanbrowse: supporting = integration by parts for a trace
@[blueprint "lem:deformed-ibp"
  (title := /-- Integration by parts around the approximation -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\operatorname{Im}z\ne0$. Let $t\ge0$, $V_a-z-tm\ne0$, $M$ from \cref{def:deformed-diagonal} and let $K$ be a matrix function with entries as in \cref{def:bounded-entry-derivatives}. Then $$\mathbb E\operatorname{tr}GK=\mathbb E\Big[\operatorname{tr}MK+t(g-m)\operatorname{tr}(GKM)-\sum_{ab}M_a\Big(\frac tN\sum_cG_{bc}\partial_{ba}K_{ca}+t_{ab}\Big(\sum_cG_{bc}\partial_{ab}K_{ca}-G_{ba}(GK)_{ba}\Big)\Big)\Big],$$ with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- Take expectations in \cref{lem:deformed-resolvent-identity} and apply \cref{thm:gaussian-ibp-matrix}, with \cref{lem:entry-derivative-matrix-mul,lem:green-entry-derivative,lem:bounded-deriv-matrix-mul,lem:bounded-deriv-trace,lem:green-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
theorem integral_trace_greenFunction_mul
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hz : z.im ≠ 0) (ht : 0 ≤ t)
    (hm : ∀ a, (V a : ℂ) - z - t * m ≠ 0) {K : Matrix n n ℂ → Matrix n n ℂ}
    (hK : ∀ i j, HasBoundedEntryDeriv fun A ↦ K A i j) :
    let G := fun ω ↦ greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z
    let M := diagonal (deformedDiag V t z m)
    ∫ ω, trace (G ω * K (X ω)) ∂P =
      ∫ ω, (trace (M * K (X ω)) +
        t * (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z - m) * trace (G ω * K (X ω) * M) -
        ∑ a, ∑ b, deformedDiag V t z m a *
          ((t / Fintype.card n : ℝ) * ∑ c, G ω b c * entryDeriv (fun A ↦ K A c a) (X ω) b a +
            τ a b * (∑ c, G ω b c * entryDeriv (fun A ↦ K A c a) (X ω) a b -
              G ω b a * (G ω * K (X ω)) b a))) ∂P := by
  intro G M
  set D : Matrix n n ℂ := diagonal fun a ↦ (V a : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal V
  have hG (i j : n) : HasBoundedEntryDeriv fun A ↦ greenFunction (D + A) z i j :=
    hD.hasBoundedEntryDeriv_greenFunction hz i j
  have hGK (i j : n) := HasBoundedEntryDeriv.matrix_mul hG hK i j
  have hc (M : Matrix n n ℂ) (i j : n) : HasBoundedEntryDeriv fun _ : Matrix n n ℂ ↦ M i j :=
    .const _
  -- The derivative of the test function.
  have hd (ω : Ω) (a b k l : n) : entryDeriv (fun A ↦ deformedDiag V t z m a *
      (greenFunction (D + A) z * K A) b a) (X ω) k l = deformedDiag V t z m a *
        (∑ c, G ω b c * entryDeriv (fun A ↦ K A c a) (X ω) k l -
          G ω b k * (G ω * K (X ω)) l a) := by
    have hA := hX.isHermitian ω
    rw [entryDeriv_const_mul ((hGK b a).differentiableAt _ hA),
      entryDeriv_matrix_mul (fun i j ↦ (hG i j).differentiableAt _ hA)
        (fun i j ↦ (hK i j).differentiableAt _ hA), Finset.sum_add_distrib, Matrix.mul_apply,
      Finset.mul_sum,
      add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [entryDeriv_greenFunction ((hD.add hA).isUnit_sub_smul_one hz)]
    ring
  obtain ⟨i₁, i₂, h₁⟩ := hX.integral_sum_apply_mul
    (F := fun a b A ↦ deformedDiag V t z m a * (greenFunction (D + A) z * K A) b a)
    fun a b ↦ (hGK b a).const_mul _
  have i₃ : Integrable (fun ω ↦ trace (M * K (X ω))) P :=
    (hX.integrable_of_hasBoundedEntryDeriv
      (.trace (.matrix_mul (K := fun _ ↦ M) (hc M) hK))).1
  have i₄ : Integrable (fun ω ↦ t * m * trace (G ω * K (X ω) * M)) P :=
    (hX.integrable_of_hasBoundedEntryDeriv
      (.trace (.matrix_mul (L := fun _ ↦ M) hGK (hc M)))).1.const_mul _
  calc ∫ ω, trace (G ω * K (X ω)) ∂P
      = ∫ ω, (trace (M * K (X ω)) - t * m * trace (G ω * K (X ω) * M) - ∑ a, ∑ b,
          X ω a b * (deformedDiag V t z m a * (G ω * K (X ω)) b a)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        beta_reduce
        rw [trace_greenFunction_mul_eq (hX.isHermitian ω) hz ht hm]
        ring
    _ = _ := by
        refine (integral_sub (i₃.sub i₄) i₁).trans ?_
        rw [h₁]
        refine (integral_sub (i₃.sub i₄) i₂).symm.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
        beta_reduce
        simp only [hd]
        have e : ∑ a, ∑ b, ((t / Fintype.card n : ℝ) : ℂ) * (deformedDiag V t z m a *
            (G ω b b * (G ω * K (X ω)) a a)) = t * greenTrace (D + X ω) z *
              trace (G ω * K (X ω) * M) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, greenTrace, trace, diag_apply, M,
            mul_diagonal]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          push_cast
          ring
        rw [mul_sub, sub_mul, ← e]
        have alg (x y u v w : ℂ) (h : u = v - w) : x - y - u = x + (w - y) - v := by
          rw [h]; ring
        refine alg _ _ _ _ _ ?_
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

omit [DecidableEq n] in
/-- The deterministic approximations at two spectral parameters. -/
-- leanbrowse: supporting = lipschitz bound in the spectral parameter
@[blueprint "lem:deformed-transform-lipschitz"
  (title := /-- Dependence on the spectral parameter -/)
  (statement := /-- Let $t>0$, and let $m$, $m^\prime$ solve $m=\frac1N\sum_aM_a(m)$ at $z$ and at $w$, all with positive imaginary parts, $M$ from \cref{def:deformed-diagonal}. Suppose $\frac12\big(1-\frac tN\sum_a|M_a|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a)^2\ge s>0$ at $z$. Then $|\frac1N\sum_a\beta_a(M^\prime_a-M_a)|\le\frac{|w-z|}{st}$ for $|\beta_a|\le1$. -/)
  (proof := /-- With $\delta=w-z+t(m^\prime-m)$, \cref{lem:deformed-diagonal-sub} gives $M^\prime_a-M_a=M_aM^\prime_a\delta$ and $(1-\frac tN\sum_aM_aM^\prime_a)\delta=w-z$. Use \cref{lem:deformed-stability-factor,lem:deformed-solution-sq}. -/)
  (latexEnv := "lemma")]
theorem norm_average_deformedDiag_sub_le [Nonempty n] {w m' : ℂ} {s : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hz : 0 < z.im) (hw : 0 < w.im) (hm : 0 < m.im) (hm' : 0 < m'.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
    (h' : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t w m' a = m')
    (hf : s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
      t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2))
    {β : n → ℂ} (hβ : ∀ a, ‖β a‖ ≤ 1) :
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a - deformedDiag V t z m a)‖ ≤
      ‖w - z‖ / (s * t) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set M := deformedDiag V t z m
  set M' := deformedDiag V t w m'
  set δ : ℂ := w - z + t * (m' - m)
  set u : ℂ := (Fintype.card n : ℂ)⁻¹ * ∑ a, M a * M' a
  have hy : 0 < z.im + t * m.im := by positivity
  have hy' : 0 < w.im + t * m'.im := by positivity
  have hdiff (a : n) : M' a - M a = M a * M' a * δ := by
    rw [mul_comm]; exact deformedDiag_sub_deformedDiag hy hy' a
  have hu : m' - m = u * δ := by
    rw [← h, ← h', ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [u, mul_assoc, Finset.sum_mul, ← hdiff]
  have hδ : (1 - t * u) * δ = w - z := by
    have : δ = w - z + t * (u * δ) := by rw [← hu]
    linear_combination this
  have h₁ : t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖M a‖ ^ 2) ≤ 1 :=
    mul_average_norm_sq_le_one hz ht.le hm h
  have h₂ : t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖M' a‖ ^ 2) ≤ 1 :=
    mul_average_norm_sq_le_one hw ht.le hm' h'
  have hsu : s ≤ ‖1 - t * u‖ := by
    have h₃ := le_re_one_sub ht.le (f := M) (h := M')
      (fun a ↦ by rw [im_deformedDiag]; positivity) (fun a ↦ by rw [im_deformedDiag]; positivity)
    have h₄ := Complex.re_le_norm (1 - t * u)
    linarith
  have hδs : ‖δ‖ ≤ ‖w - z‖ / s := by
    rw [le_div_iff₀ hs, ← hδ, norm_mul, mul_comm]
    gcongr
  have h₃ : t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖M a‖ * ‖M' a‖) ≤ 1 := by
    have h₄ : ∑ a, ‖M a‖ * ‖M' a‖ ≤ (∑ a, ‖M a‖ ^ 2 + ∑ a, ‖M' a‖ ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun a _ ↦ by nlinarith [sq_nonneg (‖M a‖ - ‖M' a‖)]
    have := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ t * (Fintype.card n : ℝ)⁻¹)
    linarith
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ a, ‖M a‖ * ‖M' a‖ * ‖δ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        refine norm_sum_le_of_le _ fun a _ ↦ ?_
        rw [hdiff, norm_mul, norm_mul, norm_mul]
        exact mul_le_of_le_one_left (by positivity) (hβ a)
    _ = (t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖M a‖ * ‖M' a‖)) * (‖δ‖ / t) := by
        rw [← Finset.sum_mul]; field_simp
    _ ≤ 1 * (‖w - z‖ / s / t) := by gcongr
    _ = _ := by rw [one_mul, div_div]

/-- The derivative estimate, combined with the deterministic comparison. -/
-- leanbrowse: supporting = expected square of the green function
@[blueprint "lem:expected-green-square"
  (title := /-- Expected diagonal of the squared Green function -/)
  (statement := /-- In the situation of \cref{lem:deformed-transform-lipschitz} let $G$ be the Green function of $\operatorname{diag}(V)+X$ with $X$ as in \cref{def:gaussian-hermitian}, $s_{ab}=t/N$, let $|\beta_a|\le1$, and suppose $|\mathbb E\frac1N\sum_a\beta_a(M^\prime_a-G_{aa}(w))|\le e$ for all $|w-z|=\eta/2$. Then $|\mathbb E\frac1N\sum_a\beta_a(G^2)_{aa}|\le\frac{2e}\eta+\frac1{st}$. -/)
  (proof := /-- Apply \cref{lem:expected-derivative-cauchy} with $c=\sum_a\beta_aM_a$ and \cref{lem:deformed-transform-lipschitz}; the solution at $w$ exists by \cref{thm:deformed-solution-exists}. -/)
  (latexEnv := "lemma")]
theorem norm_integral_average_greenFunction_sq_le [Nonempty n] {s e : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hs : 0 < s) (ht : 0 < t)
    (hz : 0 < z.im) (hm : 0 < m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
    (hf : s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
      t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2))
    {β : n → ℂ} (hβ : ∀ a, ‖β a‖ ≤ 1)
    (he : ∀ w ∈ Metric.sphere z (z.im / 2), ∀ m' : ℂ, 0 < m'.im →
      (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t w m' a = m' →
      ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a) ∂P‖ ≤ e) :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, β a *
      (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z) a a ∂P‖ ≤
      e / (z.im / 2) + 1 / (s * t) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  set D : Matrix n n ℂ := diagonal fun a ↦ (V a : ℂ)
  have hHm : Measurable fun ω ↦ D + X ω :=
    (Measurable.of_eval_matrix _ hX.measurable).const_add D
  have hρ : 0 < z.im / 2 := half_pos hz
  have key := norm_integral_sum_mul_greenFunction_sq_le (P := P) (H := fun ω ↦ D + X ω)
    (fun ω ↦ hD.add (hX.isHermitian ω)) hHm hz (β := β)
    (c := ∑ a, β a * deformedDiag V t z m a)
    (e := Fintype.card n * (e + z.im / 2 / (s * t))) fun w hw ↦ ?_
  · rw [integral_const_mul, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
    field_simp
  have hw' : ‖w - z‖ = z.im / 2 := mem_sphere_iff_norm.1 hw
  have hw0 : 0 < w.im := by
    have := (Complex.abs_im_le_norm (w - z)).trans_eq hw'
    rw [Complex.sub_im] at this
    linarith [neg_abs_le (w.im - z.im)]
  obtain ⟨hm', hm''⟩ := deformedTransform_spec V ht.le hw0
  set m' := deformedTransform V t w
  have h₁ := he w hw m' hm' hm''
  have h₂ := norm_average_deformedDiag_sub_le hs ht hz hw0 hm hm' h hm'' hf hβ
  rw [hw'] at h₂
  have hi : Integrable (fun ω ↦ ∑ a, β a * greenFunction (D + X ω) w a a) P :=
    (hX.integrable_of_hasBoundedEntryDeriv
      (hD.hasBoundedEntryDeriv_sum_mul_greenFunction hw0.ne' β)).1
  have e₁ : ∫ ω, ∑ a, β a * greenFunction (D + X ω) w a a ∂P - ∑ a, β a * deformedDiag V t z m a =
      Fintype.card n * ((Fintype.card n : ℂ)⁻¹ *
        ∑ a, β a * (deformedDiag V t w m' a - deformedDiag V t z m a) -
        ∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a -
          greenFunction (D + X ω) w a a) ∂P) := by
    have e₂ : ∫ ω, ∑ a, β a * (deformedDiag V t w m' a - greenFunction (D + X ω) w a a) ∂P =
        ∑ a, β a * deformedDiag V t w m' a - ∫ ω, ∑ a, β a * greenFunction (D + X ω) w a a ∂P := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
    have hNC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [integral_const_mul, e₂, ← mul_sub, mul_inv_cancel_left₀ hNC]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e₁, norm_mul, Complex.norm_natCast]
  gcongr
  exact (norm_sub_le _ _).trans (by linarith)

/-- The term with the fluctuation of the trace, in terms of averages of `M - G`. -/
@[blueprint "lem:deformed-trace-term"
  (title := /-- Identity for the term with the trace -/)
  (statement := /-- Let $m=\frac1N\sum_aM_a(m)$ with $M$ from \cref{def:deformed-diagonal}, and $x_B=\frac1N\sum_aB_a(M_a-G_{aa})$. Then $\frac tN(g-m)\operatorname{tr}(G\beta M)=tx_1x_{\beta M}-\big(\frac tN\sum_a\beta_aM_a^2\big)x_1$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- $g-m=-x_1$. -/)
  (latexEnv := "lemma")]
private theorem average_trace_term_eq
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) (β : n → ℂ)
    (H : Matrix n n ℂ) :
    let x := fun B : n → ℂ ↦
      (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a - greenFunction H z a a)
    (Fintype.card n : ℂ)⁻¹ * (t * (greenTrace H z - m) *
      trace (greenFunction H z * diagonal β * diagonal (deformedDiag V t z m))) =
      t * (x 1 * x fun a ↦ β a * deformedDiag V t z m a) -
        t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t z m a ^ 2) * x 1 := by
  intro x
  have e₃ : x 1 = m - greenTrace H z := by
    simp only [x, Pi.one_apply, one_mul, Finset.sum_sub_distrib, mul_sub, h]
    rfl
  have e₄ : (Fintype.card n : ℂ)⁻¹ *
      trace (greenFunction H z * diagonal β * diagonal (deformedDiag V t z m)) =
      (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t z m a ^ 2 -
        x fun a ↦ β a * deformedDiag V t z m a := by
    simp only [x, trace, diag_apply, mul_diagonal, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [show ∀ u v w : ℂ, u * (v * w) = v * (u * w) from fun u v w ↦ by ring, e₄, e₃]
  ring

/-- The expansion of the expected error by one integration by parts. -/
@[blueprint "lem:deformed-expected-error"
  (title := /-- Expansion of the expected error -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t\ge0$ and let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}. With $x_B=\frac1N\sum_aB_a(M_a-G_{aa})$, $\mathbb Ex_\beta=\big(\frac tN\sum_a\beta_aM_a^2\big)\mathbb Ex_1-t\,\mathbb E[x_1x_{\beta M}]-\mathbb E\frac1N\sum_{ab}M_at_{ab}\beta_aG_{ba}^2$. -/)
  (proof := /-- \cref{lem:deformed-ibp} with $K=\operatorname{diag}(\beta)$, and \cref{lem:deformed-trace-term}. Integrability is \cref{lem:bounded-deriv-integrable,lem:deformed-average-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
private theorem integral_average_sub_eq [Nonempty n]
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hm : 0 < m.im) (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) (β : n → ℂ) :
    let G := fun ω ↦ greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z
    let x := fun (B : n → ℂ) ω ↦
      (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a - G ω a a)
    ∫ ω, x β ω ∂P = t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t z m a ^ 2) *
        ∫ ω, x 1 ω ∂P - t * ∫ ω, x 1 ω * x (fun a ↦ β a * deformedDiag V t z m a) ω ∂P -
      ∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a *
        (τ a b * (β a * G ω b a ^ 2)) ∂P := by
  intro G x
  let q : ℂ := t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, β a * deformedDiag V t z m a ^ 2)
  let y := x fun a ↦ β a * deformedDiag V t z m a
  let R := fun ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a *
    (τ a b * (β a * G ω b a ^ 2))
  change _ = q * _ - t * ∫ ω, x 1 ω * y ω ∂P - ∫ ω, R ω ∂P
  have := hX.isProbabilityMeasure
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hx (B : n → ℂ) := hasBoundedEntryDeriv_average_sub V hz.ne' (deformedDiag V t z m) B
  have hG (i j : n) : HasBoundedEntryDeriv fun A ↦
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) z i j :=
    (isHermitian_diagonal_ofReal V).hasBoundedEntryDeriv_greenFunction
      hz.ne' i j
  have key := integral_trace_greenFunction_mul (V := V) hX hz.ne' ht
    (fun a ↦ sub_sub_mul_ne_zero (m := m) (by positivity) (V a)) (K := fun _ ↦ diagonal β)
    fun i j ↦ .const _
  simp only [entryDeriv_const, mul_zero, Finset.sum_const_zero, zero_add, zero_sub] at key
  have i₁ : Integrable (fun ω ↦ x 1 ω) P := (hX.integrable_of_hasBoundedEntryDeriv (hx 1)).1
  have i₂ : Integrable (fun ω ↦ x 1 ω * y ω) P :=
    (hX.integrable_of_hasBoundedEntryDeriv ((hx 1).mul (hx _))).1
  have i₃ : Integrable (fun ω ↦ R ω) P :=
    (hX.integrable_of_hasBoundedEntryDeriv (.const_mul (.sum _ fun a _ ↦ .sum _ fun b _ ↦
      .const_mul (.const_mul (.const_mul ((hG b a).pow 2) _) _) _) _)).1
  have i₄ : Integrable (fun ω ↦ trace (G ω * diagonal β)) P :=
    (hX.integrable_of_hasBoundedEntryDeriv
      (.trace (.matrix_mul (L := fun _ ↦ diagonal β) hG fun i j ↦ .const _))).1
  have e₁ (ω : Ω) : x β ω = (Fintype.card n : ℂ)⁻¹ *
      (trace (diagonal (deformedDiag V t z m) * diagonal β) - trace (G ω * diagonal β)) := by
    simp only [x, trace, diag_apply, mul_diagonal, diagonal_apply_eq, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have e₂ (ω : Ω) := average_trace_term_eq (z := z) h β (diagonal (fun a ↦ (V a : ℂ)) + X ω)
  have e₅ : ∫ ω, x β ω ∂P = (Fintype.card n : ℂ)⁻¹ *
      (trace (diagonal (deformedDiag V t z m) * diagonal β) -
        ∫ ω, trace (G ω * diagonal β) ∂P) := by
    simp only [e₁]
    rw [integral_const_mul, integral_sub (integrable_const _) i₄, integral_const, probReal_univ,
      one_smul]
  have i₅ := ((i₁.const_mul q).sub (i₂.const_mul (t : ℂ))).sub i₃
  have e₆ : q * ∫ ω, x 1 ω ∂P - t * ∫ ω, x 1 ω * y ω ∂P - ∫ ω, R ω ∂P =
      ∫ ω, (q * x 1 ω - t * (x 1 ω * y ω) - R ω) ∂P := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact ((integral_sub ((i₁.const_mul _).sub (i₂.const_mul _)) i₃).trans
      (congrArg (· - _) (integral_sub (i₁.const_mul _) (i₂.const_mul _)))).symm
  have e₇ := key.trans (integral_congr_ae (ae_of_all _ fun ω ↦ show _ =
      trace (diagonal (deformedDiag V t z m) * diagonal β) -
        Fintype.card n * (q * x 1 ω - t * (x 1 ω * y ω) - R ω) by
    have e₈ : ∑ a, ∑ b, deformedDiag V t z m a * (τ a b * -(G ω b a * (G ω * diagonal β) b a)) =
        -∑ a, ∑ b, deformedDiag V t z m a * (τ a b * (β a * G ω b a ^ 2)) := by
      simp only [mul_diagonal, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have e₉ := (inv_mul_eq_iff_eq_mul₀ hN).1 (e₂ ω)
    simp only [q, y, R]
    rw [mul_sub (Fintype.card n : ℂ) (_ - _), mul_inv_cancel_left₀ hN]
    linear_combination e₉ - e₈))
  have e₈ := integral_sub (integrable_const (μ := P)
    (trace (diagonal (deformedDiag V t z m) * diagonal β))) (i₅.const_mul (Fintype.card n : ℂ))
  rw [integral_const, probReal_univ, one_smul, integral_const_mul] at e₈
  rw [e₅, e₆, e₇.trans e₈, sub_sub_cancel, inv_mul_cancel_left₀ hN]
  rfl

/-- The product of two errors, one of them tested against `β M`. -/
@[blueprint "lem:deformed-error-product"
  (title := /-- The product of two errors -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$, $Q=\frac1{N\eta}$. With $x_B=\frac1N\sum_aB_a(M_a-G_{aa})$ and $|\beta_a|\le1$, $t|\mathbb E[x_1x_{\beta M}]|\le\frac{\kappa^2}cQ^2$. -/)
  (proof := /-- $|M_a|\le\frac1{ct}$ by \cref{lem:deformed-diagonal-time}. Apply \cref{lem:cauchy-schwarz-moments}. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_integral_average_mul_le [Nonempty n] {κ c : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 < t)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hz : 0 < z.im) (hmc : c ≤ m.im)
    (hlaw : ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
      ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
          (κ * (Fintype.card n * z.im)⁻¹) ^ 2) {β : n → ℂ} (hβ : ∀ a, ‖β a‖ ≤ 1) :
    let x := fun (B : n → ℂ) ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)
    ‖t * ∫ ω, x 1 ω * x (fun a ↦ β a * deformedDiag V t z m a) ω ∂P‖ ≤
      κ ^ 2 / c * (Fintype.card n * z.im)⁻¹ ^ 2 := by
  intro x
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hL2 (B : n → ℂ) : MemLp (x B) 2 P :=
    hX.memLp_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_average_sub V hz.ne' _ B) 2
  have e (ω : Ω) : x (fun a ↦ β a * deformedDiag V t z m a) ω = ((1 / (c * t) : ℝ) : ℂ) *
      x (fun a ↦ ((c * t : ℝ) : ℂ) * (β a * deformedDiag V t z m a)) ω := by
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [x, mul_assoc, ← Finset.mul_sum]
    push_cast
    field_simp
  simp only [e, mul_left_comm (x 1 _)]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_mul_le_of_integral_sq_le (by positivity)
    (by positivity) (hL2 1) (hL2 _) (hlaw 1 (by simp)) (hlaw _ fun a ↦ ?_))
    (by positivity)).trans_eq ?_
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ c * t * (1 * (1 / (c * t))) := by
          gcongr; exacts [hβ a, norm_deformedDiag_le_one_div V a hz ht hc hmc]
      _ = 1 := by field_simp
  · field_simp

/-- The expected error from one integration by parts, if the transposed term is bounded by `R`. -/
-- leanbrowse: supporting = one integration by parts
@[blueprint "lem:deformed-expectation-conditional"
  (title := /-- Expected error, up to the transposed term -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. Let $t>0$, let $m=\frac1N\sum_aM_a(m)$, $\operatorname{Im}m>0$, with $M$ from \cref{def:deformed-diagonal}, let $\operatorname{Im}m\ge c>0$ and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$, $Q=\frac1{N\eta}$. Let $\frac12\big(1-\frac tN\sum_a|M_a|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a)^2\ge s>0$ and suppose $|\mathbb E\frac1N\sum_{ab}M_at_{ab}B_aG_{ba}^2|\le R$ for all $|B_a|\le1$. Then $|\mathbb E\frac1N\sum_aB_a(M_a-G_{aa})|\le(1+\frac1s)(\frac{\kappa^2}cQ^2+R)$ for $|B_a|\le1$. -/)
  (proof := /-- Use \cref{lem:deformed-expected-error,lem:deformed-error-product}, first for $B=1$, where $|1-\frac tN\sum_aM_a^2|\ge s$ by \cref{lem:deformed-stability-factor,lem:deformed-solution-sq}, and then for general $B$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_average_sub_le_of_transpose [Nonempty n] {s κ c R : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hs : 0 < s) (ht : 0 < t)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hz : 0 < z.im) (hmc : c ≤ m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
    (hf : s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
      t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2))
    (hlaw : ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
      ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
          (κ * (Fintype.card n * z.im)⁻¹) ^ 2)
    (hR : ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
      ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a * (τ a b * (B a *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z b a ^ 2)) ∂P‖ ≤ R)
    {B : n → ℂ} (hB : ∀ a, ‖B a‖ ≤ 1) :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a) ∂P‖ ≤
        (1 + 1 / s) * (κ ^ 2 / c * (Fintype.card n * z.im)⁻¹ ^ 2 + R) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hm : 0 < m.im := hc.trans_le hmc
  set Q := (Fintype.card n * z.im)⁻¹
  have hQ : 0 < Q := by positivity
  set x := fun (B : n → ℂ) ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
    greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)
  have hsum := mul_average_norm_sq_le_one hz ht.le hm h
  have hprod {β : n → ℂ} (hβ : ∀ a, ‖β a‖ ≤ 1) :
      ‖t * ∫ ω, x 1 ω * x (fun a ↦ β a * deformedDiag V t z m a) ω ∂P‖ ≤ κ ^ 2 / c * Q ^ 2 :=
    norm_mul_integral_average_mul_le hX ht hc hκ hz hmc hlaw hβ
  have hexp (β : n → ℂ) := integral_average_sub_eq (V := V) hX hz ht.le hm h β
  set T := κ ^ 2 / c * Q ^ 2 + R
  -- First `B = 1`.
  have h1 : ‖∫ ω, x 1 ω ∂P‖ ≤ T / s := by
    have e := hexp 1
    have hstab : s ≤ ‖1 - t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, (1 : n → ℂ) a *
        deformedDiag V t z m a ^ 2)‖ := by
      have hp (a : n) : 0 ≤ (deformedDiag V t z m a).im := by rw [im_deformedDiag]; positivity
      have h₃ := le_re_one_sub ht.le hp hp
      simp only [Pi.one_apply, one_mul, sq (deformedDiag V t z m _)]
      linarith [h₃.trans (Complex.re_le_norm _)]
    rw [le_div_iff₀ hs]
    calc _ ≤ ‖∫ ω, x 1 ω ∂P‖ * ‖1 - t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, (1 : n → ℂ) a *
          deformedDiag V t z m a ^ 2)‖ := by gcongr
      _ = ‖-(t * ∫ ω, x 1 ω * x (fun a ↦ (1 : n → ℂ) a * deformedDiag V t z m a) ω ∂P) -
          ∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a * (τ a b * ((1 : n → ℂ) a *
            greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z b a ^ 2)) ∂P‖ := by
          rw [← norm_mul]
          congr 1; linear_combination e
      _ ≤ _ := (norm_sub_le _ _).trans (by
          rw [norm_neg]; exact add_le_add (hprod (by simp)) (hR 1 (by simp)))
  have ha : ‖(t : ℂ) * ((Fintype.card n : ℂ)⁻¹ * ∑ a, B a * deformedDiag V t z m a ^ 2)‖ ≤ 1 := by
    refine le_trans ?_ hsum
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    gcongr
    refine norm_sum_le_of_le _ fun a _ ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hB a)
  refine (congrArg norm (hexp B)).trans_le ?_
  calc _ ≤ 1 * (T / s) + κ ^ 2 / c * Q ^ 2 + R := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ?_ (hprod hB))) (hR B hB))
        rw [norm_mul]
        gcongr
    _ = _ := by simp only [T]; ring

/-- The scaled ensembles in the form used in this file. -/
-- leanbrowse: supporting = the two ensembles
@[blueprint "lem:gaussian-ensemble-sqrt-smul"
  (title := /-- The scaled ensembles -/)
  (statement := /-- Let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, and $t\ge0$. Then $\sqrt tU$ is a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$ and $|t_{ab}|\le t/N$. Either all $t_{ab}=0$, or all $t_{ab}=t/N$ and the entries are real. -/)
  (proof := /-- Scale the second moments by $t$ using \cref{lem:gaussian-hermitian-smul}. -/)
  (latexEnv := "lemma")]
theorem exists_isGaussianHermitian_sqrt_smul [Nonempty n] {U : Ω → Matrix n n ℂ}
    {β : ℝ} (hU : IsGaussianEnsemble U P β) (ht : 0 ≤ t) :
    ∃ τ : Matrix n n ℂ, IsGaussianHermitian (fun ω ↦ √t • U ω) P (fun _ _ ↦ t / Fintype.card n) τ ∧
      (∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) ∧
      (τ = 0 ∨ τ = (of fun _ _ ↦ ((t / Fintype.card n : ℝ) : ℂ)) ∧
        ∀ ω i j, ((√t • U ω) i j).im = 0) := by
  have h0 : 0 ≤ t / Fintype.card n := by positivity
  rcases hU with ⟨-, h⟩ | ⟨-, h⟩
  · have hscaled := h.toIsGaussianHermitian.smul √t
    have heq : (t • of fun _ _ ↦ (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) : Matrix n n ℂ) =
        of fun _ _ ↦ ((t / Fintype.card n : ℝ) : ℂ) := by
      ext i j
      simp [div_eq_mul_inv]
    rw [Real.sq_sqrt ht, heq] at hscaled
    refine ⟨_, hscaled, fun a b ↦ ?_, .inr ⟨rfl, fun ω i j ↦ ?_⟩⟩
    · rw [of_apply, Complex.norm_real, Real.norm_of_nonneg h0]
    · simp [h.im_eq_zero ω i j]
  · have hscaled := h.toIsGaussianHermitian.smul √t
    rw [Real.sq_sqrt ht, smul_zero] at hscaled
    exact ⟨0, hscaled, by simpa using h0, .inl rfl⟩

/-- All facts about the deformed law that are used below, with common constants, at all heights above
`η₀`. -/
-- leanbrowse: supporting = common constants
@[blueprint "lem:deformed-bounds"
  (title := /-- Common constants for the deformed law -/)
  (statement := /-- For $c_0,c>0$, $C\ge0$ there are $c_1,s,C_1>0$ and for every $r\ge1$ a $\kappa>0$ such that the following holds for $X$ as in \cref{thm:deformed-law} and $V$ regular near $E_0$ down to the scale $\ell$. Let $0\le t\le c_1$, $t^2\le c_1\eta_0$, $t\le N^3\eta_0^4$, $N\le(N\eta_0)^r$ and $0<\eta_0$, $\ell\le\eta_0$. For all $z$ with $\eta_0\le\operatorname{Im}z\le c_1$, $|\operatorname{Re}z-E_0|\le c_1$, a solution $m$ of $m=\frac1N\sum_aM_a(m)$ with $\operatorname{Im}m>0$ satisfies $c\le\operatorname{Im}m\le C_1$, $\frac12\big(1-\frac tN\sum_a|M_a(m)|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a(m))^2\ge s$ with $M$ from \cref{def:deformed-diagonal}, and $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$, $Q=\frac1{N\eta}$. -/)
  (proof := /-- \cref{thm:deformed-stability,thm:deformed-law}, with \cref{thm:deformed-solution-unique}. The conditions at $\eta_0$ imply those at larger heights. -/)
  (latexEnv := "lemma")]
theorem exists_deformed_bounds.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ s > 0, ∃ C₁ > 0, ∀ r : ℕ, r ≠ 0 → ∃ κ > 0, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n]
      {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Matrix n n ℂ}
      {τ : Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t η₀ : ℝ},
      IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ →
      (∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) → IsRegularNear V E₀ c₀ c C ℓ →
      0 ≤ t → t ≤ c₁ → t ^ 2 ≤ c₁ * η₀ → t ≤ Fintype.card n ^ 3 * η₀ ^ 4 →
      Fintype.card n ≤ (Fintype.card n * η₀) ^ r → 0 < η₀ → ℓ ≤ η₀ →
      ∀ z : ℂ, η₀ ≤ z.im → z.im ≤ c₁ → |z.re - E₀| ≤ c₁ →
      ∀ m : ℂ, 0 < m.im → (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m →
      c ≤ m.im ∧ m.im ≤ C₁ ∧
      s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
        t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2) ∧
      ∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) →
        ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a -
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)‖ ^ 2 ∂P ≤
            (κ * (Fintype.card n * z.im)⁻¹) ^ 2 := by
  obtain ⟨d₁, hd₁, _, _, C₁, hC₁, hst⟩ := exists_deformed_stability.{u} hc₀ hc hC
  obtain ⟨d₂, hd₂, hlaw⟩ := exists_integral_norm_average_sub_pow_le.{u, v} hc₀ hc hC
  refine ⟨min d₁ d₂, by positivity, C₁⁻¹, by positivity, C₁, hC₁, fun r hr ↦ ?_⟩
  obtain ⟨κ, hκ, hlaw⟩ := hlaw r 1 hr one_ne_zero
  refine ⟨κ, hκ, ?_⟩
  intro n _ _ _ Ω _ P X τ V E₀ ℓ t η₀ hX hτ hV ht ht₁ ht₂ htη hNr hη₀ hℓ z hz hz₁ hE m hm hm'
  have hz0 : 0 < z.im := hη₀.trans_le hz
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := min_le_left d₁ d₂
  have h₂ := min_le_right d₁ d₂
  obtain ⟨a₁, a₂, a₃, -⟩ := (hst V E₀ ℓ t z hV ht (ht₁.trans h₁) (ht₂.trans (by gcongr)) hz0
    (hℓ.trans hz) (hz₁.trans h₁) (hE.trans h₁)).2 m hm hm'
  refine ⟨a₁, a₂, a₃, fun B hB ↦ ?_⟩
  obtain rfl := eq_deformedTransform ht hz0 hm hm'
  exact (hlaw hX hτ hV ht (ht₁.trans h₂) (ht₂.trans (by gcongr)) (htη.trans (by gcongr))
    (hNr.trans (by gcongr)) hz0 (hℓ.trans hz) (hz₁.trans h₂) (hE.trans h₂) hB).2

/-- The transposed term of the GOE is a derivative in the spectral parameter. -/
@[blueprint "lem:goe-transposed-term"
  (title := /-- The transposed term of the GOE -/)
  (statement := /-- In the situation of \cref{lem:expected-green-square} let $X$ be real with $t_{ab}=t/N$, let $\operatorname{Im}m\ge c>0$, and let the bound $e$ hold for all $|\beta_a|\le1$. Then $|\mathbb E\frac1N\sum_{ab}M_at_{ab}B_aG_{ba}^2|\le\frac1{cN}\big(\frac{2e}\eta+\frac1{st}\big)$ for $|B_a|\le1$. -/)
  (proof := /-- $G$ is symmetric by \cref{lem:green-symmetric,lem:hermitian-real-symmetric}, so $\sum_bG_{ba}^2=(G^2)_{aa}$. Apply \cref{lem:expected-green-square} to $\beta_a=ctB_aM_a$, with \cref{lem:deformed-diagonal-time}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_transpose_le [Nonempty n] {s e c : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n)
      (of fun _ _ ↦ ((t / Fintype.card n : ℝ) : ℂ))) (hre : ∀ ω i j, (X ω i j).im = 0)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hz : 0 < z.im) (hmc : c ≤ m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
    (hf : s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
      t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2))
    (he : ∀ β : n → ℂ, (∀ a, ‖β a‖ ≤ 1) → ∀ w ∈ Metric.sphere z (z.im / 2), ∀ m' : ℂ, 0 < m'.im →
      (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t w m' a = m' →
      ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, β a * (deformedDiag V t w m' a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) w a a) ∂P‖ ≤ e)
    {B : n → ℂ} (hB : ∀ a, ‖B a‖ ≤ 1) :
    ‖∫ ω, (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a *
      ((of fun _ _ ↦ ((t / Fintype.card n : ℝ) : ℂ) : Matrix n n ℂ) a b * (B a *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z b a ^ 2)) ∂P‖ ≤
      1 / (c * Fintype.card n) * (e / (z.im / 2) + 1 / (s * t)) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hm : 0 < m.im := hc.trans_le hmc
  set β : n → ℂ := fun a ↦ ((c * t : ℝ) : ℂ) * (B a * deformedDiag V t z m a)
  have hβ (a : n) : ‖β a‖ ≤ 1 := by
    have hM := norm_deformedDiag_le_one_div V a hz ht hc hmc
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ c * t * (1 * (1 / (c * t))) := by gcongr; exact hB a
      _ = 1 := by field_simp
  have key := norm_integral_average_greenFunction_sq_le hX hs ht hz hm h hf hβ (he β hβ)
  have e₁ (ω : Ω) : (Fintype.card n : ℂ)⁻¹ * ∑ a, ∑ b, deformedDiag V t z m a *
      ((of fun _ _ ↦ ((t / Fintype.card n : ℝ) : ℂ) : Matrix n n ℂ) a b * (B a *
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z b a ^ 2)) =
      ((1 / (c * Fintype.card n) : ℝ) : ℂ) * ((Fintype.card n : ℂ)⁻¹ * ∑ a, β a *
        (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z *
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z) a a) := by
    set G := greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z
    have hsym : G.IsSymm := by
      refine IsSymm.greenFunction (IsSymm.add (isSymm_diagonal _) ?_) z
      exact (hX.isHermitian ω).isSymm_of_im_eq_zero (hre ω)
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hct : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hNC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hsym.apply b a, of_apply]
    simp only [β]
    push_cast
    field_simp
  simp only [e₁]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

/-- **The expected averaged law is better than the fluctuations.** Let `H = diagonal V + √t U` with
`V` regular near `E₀` down to the scale `ℓ` and `U` a GUE or GOE matrix, and let `m` be the
transform of the deformed law. Then `𝔼 ⟨B (M - G)⟩` is of order `(N η)⁻² + (N t)⁻¹`, for `t ≤ c₁`, energies
within `c₁` of `E₀` and heights `2 η₀ ≤ η ≤ c₁`, where `η₀` satisfies `ℓ ≤ η₀`, `t ^ 2 ≤ c₁ η₀`, `t ≤ N ^ 3 η₀ ^ 4` and
`N ≤ (N η₀) ^ r`. The factor `2` leaves room for a circle of radius `η / 2`. -/
@[blueprint "thm:deformed-expected-law"
  (title := /-- The expected averaged law -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There is $c_1>0$, and for every $r\ge1$ a constant $K$, such that the following holds for all $N$, $V$, $t$, $z$, $B$. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, $|B_a|\le1$ and $\eta=\operatorname{Im}z$. Suppose $0<t\le c_1$, $t^2\le c_1\eta_0$, $t\le N^3\eta_0^4$, $N\le(N\eta_0)^r$, $\ell\le\eta_0$, $0<2\eta_0\le\eta\le c_1$ and $|\operatorname{Re}z-E_0|\le c_1$. Let $m=m(z)$ be as in \cref{def:deformed-transform}. Then $\frac1N\sum_aB_a(M_a(m)-G_{aa})$ is integrable and $$\Big|\mathbb E\frac1N\sum_aB_a(M_a(m)-G_{aa})\Big|\le K\Big(\frac1{(N\eta)^2}+\frac1{Nt}\Big),$$ where $G$ is the Green function of $\operatorname{diag}(V)+\sqrt tU$ and $M$ is from \cref{def:deformed-diagonal}. -/)
  (proof := /-- Apply \cref{lem:deformed-expectation-conditional} with the constants of \cref{lem:deformed-bounds}. For the GUE $R=0$. For the GOE use \cref{lem:goe-transposed-term} with $e=2\kappa Q$, which holds on the circle of radius $\eta/2$ because its points have height at least $\eta_0$; see \cref{lem:expectation-second-moment,lem:bounded-deriv-memlp,lem:gaussian-ensemble-sqrt-smul}. -/)
  (latexEnv := "theorem")]
theorem exists_norm_integral_average_sub_le.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∀ r : ℕ, r ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ}
      {V : n → ℝ} {E₀ ℓ t η₀ β : ℝ} {z : ℂ} {B : n → ℂ},
      IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      0 < t → t ≤ c₁ → t ^ 2 ≤ c₁ * η₀ → t ≤ Fintype.card n ^ 3 * η₀ ^ 4 →
      Fintype.card n ≤ (Fintype.card n * η₀) ^ r → 0 < η₀ → ℓ ≤ η₀ →
      2 * η₀ ≤ z.im → z.im ≤ c₁ → |z.re - E₀| ≤ c₁ →
      (∀ a, ‖B a‖ ≤ 1) →
      let x := fun ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, B a *
        (deformedDiag V t z (deformedTransform V t z) a -
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + √t • U ω) z a a)
      Integrable x P ∧
        ‖∫ ω, x ω ∂P‖ ≤ K * ((Fintype.card n * z.im)⁻¹ ^ 2 + (Fintype.card n * t)⁻¹) := by
  obtain ⟨d, hd, s, hs, C₁, hC₁, hlaw⟩ := exists_deformed_bounds.{u, v} hc₀ hc hC
  refine ⟨d / 2, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨κ, hκ, hlaw⟩ := hlaw r hr
  refine ⟨(1 + 1 / s) * (κ ^ 2 / c + 4 * κ / c + 1 / (c * s)), by positivity,
    ?_⟩
  intro n _ _ _ Ω _ P U V E₀ ℓ t η₀ _ z B hU hV ht ht₁ ht₂ htη hNr hη₀ hℓ hz hz₁ hE hB x
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hz0 : 0 < z.im := by linarith
  obtain ⟨hm, hm'⟩ := deformedTransform_spec V ht.le hz0
  set m := deformedTransform V t z
  set Q := (Fintype.card n * z.im)⁻¹
  obtain ⟨τ, hX, hτ, hcase⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  have hP := hX.isProbabilityMeasure
  refine ⟨(hX.integrable_of_hasBoundedEntryDeriv
    (hasBoundedEntryDeriv_average_sub V hz0.ne' _ B)).1, ?_⟩
  have hall := hlaw hX hτ hV ht.le (by linarith) (ht₂.trans (by gcongr; linarith)) htη hNr hη₀ hℓ
  obtain ⟨hmc, -, hf, hl⟩ := hall z (by linarith) (by linarith) (by linarith) m hm hm'
  refine (norm_integral_average_sub_le_of_transpose hX hs ht hc hκ.le hz0 hmc hm' hf hl
    (R := 4 * κ / c * Q ^ 2 + 1 / (c * s) * (Fintype.card n * t)⁻¹) (fun β hβ ↦ ?_) hB).trans ?_
  · rcases hcase with rfl | ⟨rfl, hre⟩
    · simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, integral_zero,
        norm_zero]
      positivity
    refine (norm_integral_transpose_le hX hre hs ht hc hz0 hmc hm' hf (e := κ * (2 * Q))
      (fun β hβ w hw m' hw' hm'' ↦ ?_) hβ).trans_eq ?_
    · have hwz : ‖w - z‖ = z.im / 2 := mem_sphere_iff_norm.1 hw
      have him := (Complex.abs_im_le_norm (w - z)).trans_eq hwz
      have hre' := (Complex.abs_re_le_norm (w - z)).trans_eq hwz
      rw [Complex.sub_im, abs_le] at him
      rw [Complex.sub_re] at hre'
      obtain ⟨-, -, -, havg⟩ := hall w (by linarith) (by linarith)
        ((abs_sub_le w.re z.re E₀).trans (by linarith)) m' hw' hm''
      have hl' := havg β hβ
      have hQ : (Fintype.card n * w.im)⁻¹ ≤ 2 * Q := by
        rw [show 2 * Q = (Fintype.card n * (z.im / 2))⁻¹ by simp only [Q]; field_simp]
        gcongr
        linarith
      have hw0 : 0 < w.im := by linarith
      refine (norm_integral_le_of_integral_sq_le
        (hX.memLp_of_hasBoundedEntryDeriv (hasBoundedEntryDeriv_average_sub V hw0.ne' _ β) 2)
        (a := κ * (Fintype.card n * w.im)⁻¹) (by positivity) hl').trans (by gcongr)
    · simp only [Q]; field_simp; ring
  · have h₁ : 0 ≤ (Fintype.card n * t)⁻¹ := by positivity
    have h₂ : 0 ≤ Q ^ 2 := by positivity
    rw [mul_assoc]
    gcongr
    have h₃ : 0 ≤ κ ^ 2 / c * (Fintype.card n * t)⁻¹ := by positivity
    have h₄ : 0 ≤ 4 * κ / c * (Fintype.card n * t)⁻¹ := by positivity
    have h₅ : 0 ≤ 1 / (c * s) * Q ^ 2 := by positivity
    linarith

end RandomMatrix

end
