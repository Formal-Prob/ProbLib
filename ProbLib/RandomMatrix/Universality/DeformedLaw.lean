/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.Probability.Gaussian.EntryDeriv
public import ProbLib.RandomMatrix.Universality.DeformedStability

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ProbLib.Analysis.Average
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Universality.DeformedMoment

/-!
# The averaged law for a deformed Gaussian matrix

Let `H = diagonal V + √t U` with `V` regular near `E₀` and `U` a GUE or GOE matrix. The averages
`⟨B (M - G)⟩` of the Green function are of order `1 / (N η)` in every `L^p`, with constants that do not
depend on `N`, `t` and `V`, and without a factor `N ^ ε`. The theorem covers heights `η` far below the
scale `√(t / N)`, namely all with `t ≤ N ^ 3 η ^ 4`. Above that scale the moment inequality closes for
every `V`; one step then transfers a lower bound for the imaginary part to smaller heights.

## Main statements

* `RandomMatrix.exists_integral_norm_average_sub_pow_le`: the averaged law.
* `RandomMatrix.im_greenTrace_le_of_le`: `Im g / η` is nonincreasing in the height.

## Tags

random matrix, Green function, deformed semicircle law, local law
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {V : n → ℝ} {t : ℝ} {z m : ℂ} {B : n → ℂ}
  {H : Matrix n n ℂ}

/-! ### Deterministic preparations -/

/-- The trivial bound for one term. -/
@[blueprint "lem:deformed-trivial-term"
  (title := /-- Trivial bound for one term -/)
  (statement := /-- If $H$ is Hermitian, $t\ge0$, $\eta=\operatorname{Im}z>0$ and $\operatorname{Im}m>0$, then $|M_a(m)-G_{aa}|\le2/\eta$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- Both numbers are at most $1/\eta$, the first by \cref{lem:deformed-diagonal-norm}. -/)
  (latexEnv := "lemma")]
private theorem norm_deformedDiag_sub_le (hH : H.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hm : 0 < m.im) (a : n) : ‖deformedDiag V t z m a - greenFunction H z a a‖ ≤ 2 / z.im := by
  have hb : 0 < z.im + t * m.im := by positivity
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (norm_deformedDiag_le V a hb).trans
    (inv_anti₀ hz (le_add_of_nonneg_right (by positivity)))
  have h₂ := hH.norm_greenFunction_apply_le hz.ne' a a
  rw [abs_of_pos hz] at h₂
  calc _ ≤ z.im⁻¹ + z.im⁻¹ := add_le_add h₁ h₂
    _ = _ := by ring

/-- The trivial bound for the error. -/
@[blueprint "lem:deformed-error-trivial"
  (title := /-- Trivial bound for the error -/)
  (statement := /-- If $H$ is Hermitian, $t\ge0$, $|B_a|\le1$ and $\eta=\operatorname{Im}z>0$, then $|P_B|\le2/\eta$, with $P_B$ from \cref{def:deformed-error}. -/)
  (proof := /-- \cref{lem:average-norm-le,lem:deformed-trivial-term,lem:green-trace-im-pos}. -/)
  (latexEnv := "lemma")]
private theorem norm_deformedError_le [Nonempty n] (hH : H.IsHermitian) (hz : 0 < z.im)
    (ht : 0 ≤ t) (hB : ∀ a, ‖B a‖ ≤ 1) : ‖deformedError V t z B H‖ ≤ 2 / z.im :=
  (norm_inv_card_mul_sum_mul_le hB
    (norm_deformedDiag_sub_le hH hz ht (im_greenTrace_pos hH hz))).trans_eq (one_mul _)

/-- The function `η ↦ Im g (E + i η) / η` is nonincreasing. -/
-- leanbrowse: supporting = lower bound at smaller heights
@[blueprint "lem:green-trace-monotone"
  (title := /-- Lower bound at smaller heights -/)
  (statement := /-- If $H$ is Hermitian and $0<\eta^\prime\le\eta$, then $\operatorname{Im}g(E+\mathrm i\eta^\prime)\ge\frac{\eta^\prime}\eta\operatorname{Im}g(E+\mathrm i\eta)$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- This is \cref{lem:stieltjes-im-div-antitone} for the empirical spectral measure, by \cref{lem:green-trace-stieltjes}. -/)
  (latexEnv := "lemma")]
theorem im_greenTrace_le_of_le (hH : H.IsHermitian) (E : ℝ) {η η' : ℝ} (hη' : 0 < η')
    (h : η' ≤ η) :
    η' / η * (greenTrace H ⟨E, η⟩).im ≤ (greenTrace H ⟨E, η'⟩).im := by
  have e {u : ℝ} (hu : 0 < u) : greenTrace H ⟨E, u⟩ =
      resolventTransform hH.empiricalSpectralMeasure (E + u * Complex.I) := by
    rw [greenTrace_eq_resolventTransform hH hu.ne', Complex.mk_eq_add_mul_I]
  have key := antitoneOn_im_resolventTransform_div (μ := hH.empiricalSpectralMeasure) E
    (Set.mem_Ioi.2 hη') (Set.mem_Ioi.2 (hη'.trans_le h)) h
  rw [e hη', e (hη'.trans_le h), div_mul_eq_mul_div, mul_div_assoc, ← le_div_iff₀' hη']
  exact key

/-- Replacing `M_g` by `M` in the error. -/
@[blueprint "lem:deformed-replace"
  (title := /-- Replacing the random argument by the solution -/)
  (statement := /-- If $H$ is Hermitian, $t\ge0$, $|B_a|\le1$, $\operatorname{Im}z>0$ and $\operatorname{Im}m>0$, then $\big|\frac1N\sum_aB_a(M_a(m)-G_{aa})\big|\le|P_B|+\frac tN\sum_a|M_a(m)M_a(g)|\,|g-m|$, with the notation of \cref{def:deformed-error,def:deformed-diagonal}. -/)
  (proof := /-- $M_a(g)-M_a(m)=t(g-m)M_a(m)M_a(g)$ by \cref{lem:deformed-diagonal-sub}, and $\operatorname{Im}g>0$ by \cref{lem:green-trace-im-pos}. -/)
  (latexEnv := "lemma")]
private theorem norm_average_sub_le [Nonempty n] (hH : H.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hB : ∀ a, ‖B a‖ ≤ 1) (hm : 0 < m.im) :
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (deformedDiag V t z m a - greenFunction H z a a)‖ ≤
      ‖deformedError V t z B H‖ + t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ *
        ‖deformedDiag V t z (greenTrace H z) a‖) * ‖greenTrace H z - m‖ := by
  set g := greenTrace H z
  have hg : 0 < g.im := im_greenTrace_pos hH hz
  have h₁ (a : n) : B a * (deformedDiag V t z m a - greenFunction H z a a) =
      B a * (deformedDiag V t z g a - greenFunction H z a a) -
        t * (g - m) * (B a * (deformedDiag V t z m a * deformedDiag V t z g a)) := by
    linear_combination -(B a) * deformedDiag_sub_deformedDiag (V := V)
      (by positivity : 0 < z.im + t * m.im) (by positivity : 0 < z.im + t * g.im) a
  simp only [h₁]
  rw [Finset.sum_sub_distrib, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Finset.mul_sum, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg ht]
  have h₂ : ‖∑ a, B a * (deformedDiag V t z m a * deformedDiag V t z g a)‖ ≤
      ∑ a, ‖deformedDiag V t z m a‖ * ‖deformedDiag V t z g a‖ := by
    refine norm_sum_le_of_le _ fun a _ ↦ ?_
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hB a)
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (t * ‖g - m‖ *
        ∑ a, ‖deformedDiag V t z m a‖ * ‖deformedDiag V t z g a‖) := by gcongr
    _ = _ := by ring

/-- The error `⟨B (M - G)⟩` is a function with bounded entry derivatives. -/
-- leanbrowse: supporting = admissible averages
@[blueprint "lem:deformed-average-bounded-derivatives"
  (title := /-- Averages are admissible for integration by parts -/)
  (statement := /-- For $\operatorname{Im}z\ne0$ and fixed $M,B\in\mathbb C^N$, the function $A\mapsto\frac1N\sum_aB_a(M_a-G_{aa})$, with $G$ the Green function of $\operatorname{diag}(V)+A$, has bounded entry derivatives. -/)
  (proof := /-- The entries of $G$ have bounded entry derivatives, \cref{lem:green-bounded-derivatives}; take a linear combination. -/)
  (latexEnv := "lemma")]
theorem hasBoundedEntryDeriv_average_sub (V : n → ℝ) (hz : z.im ≠ 0) (f B : n → ℂ) :
    HasBoundedEntryDeriv fun A ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, B a * (f a -
      greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) z a a) :=
  (HasBoundedEntryDeriv.sum _ fun a _ ↦ ((HasBoundedEntryDeriv.const (f a)).sub
    ((isHermitian_diagonal_ofReal V).hasBoundedEntryDeriv_greenFunction
      hz a a)).const_mul _).const_mul _

/-! ### The exceptional event -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Matrix n n ℂ}
  {τ : Matrix n n ℂ}

omit [DecidableEq n] in
/-- A random variable with moments of order `1 / (N η)` is small outside an event whose probability is
smaller than any power of `N`. The number `r` says how much larger than `1 / N` the height is. -/
@[blueprint "lem:polynomial-exception"
  (title := /-- Events of polynomially small probability -/)
  (statement := /-- Let $f\ge0$ with $\mathbb Ef^{2rq}\le(\kappa Q)^{2rq}$ and $NQ^r\le1$. Then $N^{2q}\,\mathbb P(f>c_2)\le(\kappa/c_2)^{2rq}$. -/)
  (proof := /-- Markov's inequality. -/)
  (latexEnv := "lemma")]
private theorem card_pow_mul_measureReal_lt_le [Nonempty n] [IsFiniteMeasure P] {f : Ω → ℝ}
    {κ c₂ Q : ℝ} {r q : ℕ} (hκ : 0 ≤ κ) (hc₂ : 0 < c₂) (hQ0 : 0 ≤ Q)
    (hQ : Fintype.card n * Q ^ r ≤ 1) (hf : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω ↦ f ω ^ (2 * (r * q))) P)
    (h : ∫ ω, f ω ^ (2 * (r * q)) ∂P ≤ (κ * Q) ^ (2 * (r * q))) :
    (Fintype.card n : ℝ) ^ (2 * q) * P.real {ω | c₂ < f ω} ≤ (κ / c₂) ^ (2 * (r * q)) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h₂ : c₂ ^ (2 * (r * q)) * P.real {ω | c₂ < f ω} ≤ ∫ ω, f ω ^ (2 * (r * q)) ∂P := by
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ pow_nonneg (hf ω) _) hi (c₂ ^ (2 * (r * q))))
    gcongr
    · exact measure_ne_top _ _
    · exact fun hω ↦ pow_le_pow_left₀ hc₂.le (le_of_lt hω) _
  have h₃ : (Fintype.card n : ℝ) ^ (2 * q) * Q ^ (2 * (r * q)) ≤ 1 := by
    calc _ = (Fintype.card n * Q ^ r) ^ (2 * q) := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by positivity) hQ
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc _ = (Fintype.card n : ℝ) ^ (2 * q) * (c₂ ^ (2 * (r * q)) * P.real {ω | c₂ < f ω}) := by ring
    _ ≤ (Fintype.card n : ℝ) ^ (2 * q) * (κ * Q) ^ (2 * (r * q)) := by gcongr; exact h₂.trans h
    _ = κ ^ (2 * (r * q)) * ((Fintype.card n : ℝ) ^ (2 * q) * Q ^ (2 * (r * q))) := by
        rw [mul_pow κ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₃

omit [Fintype n] [DecidableEq n] mΩ in
/-- The pointwise inequality behind the next lemma; `μ` is the minimum in the rate. -/
@[blueprint "lem:exceptional-pointwise"
  (title := /-- The moment inequality at a point -/)
  (statement := /-- Let $0\le x,y\le2/\eta$ and $0\le\mu\le\frac t{4\eta}$, with $Q\mu\le K$ outside $S$. The number $(1+2Q\mu)Qx^{2q+1}+2(2q+1)(2Q^2+Q\mu Qy)x^{2q}$ is at most the same expression with $K$ in place of $\kappa$, plus $\mathbf 1_SQ^2\frac t{4\eta}(4q+4)(2/\eta)^{2q+1}$. -/)
  (proof := /-- Treat the points of $S$ and the others separately. -/)
  (latexEnv := "lemma")]
private theorem exceptional_pointwise {x y Q K η μ : ℝ} {S : Set Ω} {ω : Ω} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hx' : x ≤ 2 / η) (hy' : y ≤ 2 / η) (hQ : 0 < Q) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hη : 0 < η) (_hμ : 0 ≤ μ) (hμ' : μ ≤ t / (4 * η)) (hκ : ω ∉ S → Q * μ ≤ K) (q : ℕ) :
    (1 + (1 + 1) * (Q * μ)) * Q * x ^ (2 * q + 1) +
      (1 + 1) * (2 * q + 1) * (2 * Q ^ 2 + Q * μ * Q * y) * x ^ (2 * q) ≤
    (1 + 2 * K) * Q * x ^ (2 * q + 1) +
      (4 * (2 * q + 1) * Q ^ 2 + 2 * (2 * q + 1) * K * Q * y) * x ^ (2 * q) +
      S.indicator (fun _ ↦ Q * (t / (4 * η)) * Q * ((4 * q + 4) * (2 / η) ^ (2 * q + 1))) ω := by
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω]
    have h₁ : 2 * (Q * μ) * Q * x ^ (2 * q + 1) + 2 * (2 * q + 1) * (Q * μ) * Q * y * x ^ (2 * q) ≤
        2 * (Q * (t / (4 * η))) * Q * (2 / η) ^ (2 * q + 1) +
          2 * (2 * q + 1) * (Q * (t / (4 * η))) * Q * (2 / η) * (2 / η) ^ (2 * q) := by gcongr
    have h₂ : 0 ≤ 2 * K * Q * x ^ (2 * q + 1) + 2 * (2 * q + 1) * K * Q * y * x ^ (2 * q) := by
      positivity
    have h₃ : (2 / η) * (2 / η) ^ (2 * q) = (2 / η) ^ (2 * q + 1) := by ring
    linear_combination h₁ + h₂ + 2 * (2 * q + 1) * (Q * (t / (4 * η))) * Q * h₃
  · rw [Set.indicator_of_notMem hω, add_zero]
    have h₁ : 2 * (Q * μ) * Q * x ^ (2 * q + 1) + 2 * (2 * q + 1) * (Q * μ) * Q * y * x ^ (2 * q) ≤
        2 * K * Q * x ^ (2 * q + 1) + 2 * (2 * q + 1) * K * Q * y * x ^ (2 * q) := by
      gcongr <;> exact hκ hω
    linear_combination h₁

/-- One step of the moment inequality when the rate is at most `K` outside a small event `S`. -/
@[blueprint "lem:exceptional-step"
  (title := /-- Moment inequality with an exceptional event -/)
  (statement := /-- In \cref{thm:deformed-moment-inequality} let $\theta=1$, $t\le1$ and $Q\le1$. If $\kappa\le K$ outside $S$ and $N^{2q+2}\mathbb P(S)\le E$, then the inequality holds with $K$ in place of $\kappa$ and the additional term $(q+1)2^{2q+1}E\,Q^{2q+2}$. -/)
  (proof := /-- Integrate \cref{lem:exceptional-pointwise}, with \cref{lem:deformed-error-trivial}. Integrability follows from \cref{lem:deformed-error-bounded-derivatives,lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integral_le_add_of_exceptional [Nonempty n] {K E : ℝ}
    {S : Set Ω} (hS : NullMeasurableSet S P)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (hB : ∀ a, ‖B a‖ ≤ 1) (hz : 0 < z.im)
    (hQ : (Fintype.card n * z.im)⁻¹ ≤ 1) (hK : 0 ≤ K)
    (hκ : ∀ ω ∉ S, (Fintype.card n * z.im)⁻¹ * min (t / (4 * z.im))
      (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im⁻¹ ≤ K) (q : ℕ)
    (hSE : (Fintype.card n : ℝ) ^ (2 * q + 2) * P.real S ≤ E) :
    let Q : ℝ := (Fintype.card n * z.im)⁻¹
    let f := fun (B : n → ℂ) ω ↦ ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖
    ∫ ω, f B ω ^ (2 * q + 2) ∂P ≤ ∫ ω, ((1 + 2 * K) * Q * f B ω ^ (2 * q + 1) +
        (4 * (2 * q + 1) * Q ^ 2 + 2 * (2 * q + 1) * K * Q * f 1 ω) * f B ω ^ (2 * q)) ∂P +
      (q + 1) * 2 ^ (2 * q + 1) * E * (Q ^ 2 * Q ^ (2 * q)) := by
  intro Q f
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hQ0 : 0 < Q := by positivity
  have hf (B : n → ℂ) := hasBoundedEntryDeriv_deformedError V B hD hz ht
  have i₁ : Integrable (fun ω ↦ f B ω ^ (2 * q + 1)) P := by
    simpa only [norm_pow] using
      (hX.integrable_of_hasBoundedEntryDeriv ((hf B).pow (2 * q + 1))).1.norm
  have i₂ : Integrable (fun ω ↦ f B ω ^ (2 * q)) P := by
    simpa only [norm_pow] using (hX.integrable_of_hasBoundedEntryDeriv ((hf B).pow (2 * q))).1.norm
  have i₃ : Integrable (fun ω ↦ f 1 ω * f B ω ^ (2 * q)) P := by
    simpa only [norm_mul, norm_pow] using
      (hX.integrable_of_hasBoundedEntryDeriv ((hf 1).mul ((hf B).pow (2 * q)))).1.norm
  have i₄ : Integrable (fun ω ↦ (1 + 2 * K) * Q * f B ω ^ (2 * q + 1) + (4 * (2 * q + 1) * Q ^ 2 +
      2 * (2 * q + 1) * K * Q * f 1 ω) * f B ω ^ (2 * q)) P := by
    refine ((i₁.const_mul ((1 + 2 * K) * Q)).add ((i₂.const_mul (4 * (2 * q + 1) * Q ^ 2)).add
      (i₃.const_mul (2 * (2 * q + 1) * K * Q)))).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]; ring
  -- The bound for the additional terms on the exceptional event.
  set L : ℝ := Q * (t / (4 * z.im)) * Q * ((4 * q + 4) * (2 / z.im) ^ (2 * q + 1))
  have i₅ : Integrable (S.indicator fun _ ↦ L) P := (integrable_const L).indicator₀ hS
  have hL : L * P.real S ≤ (q + 1) * 2 ^ (2 * q + 1) * E * (Q ^ 2 * Q ^ (2 * q)) := by
    have hzQ : z.im⁻¹ = Fintype.card n * Q := by simp only [Q]; field_simp
    calc L * P.real S = (q + 1) * 2 ^ (2 * q + 1) * (Q ^ 2 * Q ^ (2 * q)) * (t * Q ^ 2 *
          ((Fintype.card n : ℝ) ^ (2 * q + 2) * P.real S)) := by
            simp only [L, div_eq_mul_inv, mul_inv, hzQ]; ring
      _ ≤ (q + 1) * 2 ^ (2 * q + 1) * (Q ^ 2 * Q ^ (2 * q)) * (1 * 1 * E) := by
            gcongr; exact pow_le_one₀ hQ0.le hQ
      _ = _ := by ring
  obtain ⟨hR, hle⟩ := integral_norm_deformedError_pow_le V B hX ht zero_le_one
    (by simpa using hτ) hB hz q
  refine hle.trans ((integral_mono hR (i₄.add i₅) fun ω ↦ ?_).trans ((integral_add i₄ i₅).trans_le
    (add_le_add le_rfl ?_)))
  · have hH := hD.add (hX.isHermitian ω)
    have hx : f B ω ≤ 2 / z.im := norm_deformedError_le hH hz ht hB
    have hy : f 1 ω ≤ 2 / z.im := norm_deformedError_le hH hz ht (by simp)
    exact exceptional_pointwise (norm_nonneg _) (norm_nonneg _) hx hy hQ0 hK ht hz
      (by have := im_greenTrace_pos hH hz; positivity) (min_le_left _ _) (hκ ω) q
  · rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_comm]
    exact hL

/-- The moment bound when the rate is at most `K` outside a small event `S`. -/
@[blueprint "lem:exceptional-moments"
  (title := /-- Moments with an exceptional event -/)
  (statement := /-- In the situation of \cref{lem:exceptional-step}, $\mathbb E|P_B|^{2q+2}\le(kQ)^{2q+2}$ with a constant $k$ that depends only on $K$, $E$ and $q$. -/)
  (proof := /-- \cref{thm:self-improving-moment,lem:exceptional-step}, first for $B=1$ and then for general $B$. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_deformedError_pow_le_of_exceptional [Nonempty n] {K E : ℝ}
    {S : Set Ω} (hS : NullMeasurableSet S P)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (hB : ∀ a, ‖B a‖ ≤ 1) (hz : 0 < z.im)
    (hQ : (Fintype.card n * z.im)⁻¹ ≤ 1) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hκ : ∀ ω ∉ S, (Fintype.card n * z.im)⁻¹ * min (t / (4 * z.im))
      (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) z).im⁻¹ ≤ K) (q : ℕ)
    (hSE : (Fintype.card n : ℝ) ^ (2 * q + 2) * P.real S ≤ E) :
    ∫ ω, ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2) ∂P ≤
      ((1 + (1 + 2 * K) + 4 * (2 * q + 1) + 2 * (2 * q + 1) * K + (q + 1) * 2 ^ (2 * q + 1) * E) *
        (Fintype.card n * z.im)⁻¹) ^ (2 * q + 2) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  set Q : ℝ := (Fintype.card n * z.im)⁻¹ with hQd
  have hQ0 : 0 < Q := by positivity
  set E₀ : ℝ := (q + 1) * 2 ^ (2 * q + 1) * E with hE₀
  set k₁ := 1 + (1 + 2 * K) + 4 * (2 * q + 1) + 2 * (2 * q + 1) * K + E₀ with hk₁
  have hE₀' : 0 ≤ E₀ := by positivity
  have hk₁' : 1 ≤ k₁ := by
    have : (0 : ℝ) ≤ (1 + 2 * K) + 4 * (2 * q + 1) + 2 * (2 * q + 1) * K + E₀ := by positivity
    linarith
  set f := fun (B : n → ℂ) ω ↦ deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)
  have hf (B : n → ℂ) := hasBoundedEntryDeriv_deformedError V B hD hz ht
  have hi (B : n → ℂ) (j : ℕ) : Integrable (fun ω ↦ ‖f B ω‖ ^ j) P := by
    simpa only [norm_pow] using (hX.integrable_of_hasBoundedEntryDeriv ((hf B).pow j)).1.norm
  have hi' (B : n → ℂ) (j : ℕ) : Integrable (fun ω ↦ ‖f 1 ω‖ * ‖f B ω‖ ^ j) P := by
    simpa only [norm_mul, norm_pow] using
      (hX.integrable_of_hasBoundedEntryDeriv ((hf 1).mul ((hf B).pow j))).1.norm
  have key (B : n → ℂ) (hB : ∀ a, ‖B a‖ ≤ 1)
      (h : ∫ ω, ‖f 1 ω‖ ^ (2 * q + 2) ∂P ≤
        max (∫ ω, ‖f B ω‖ ^ (2 * q + 2) ∂P) ((k₁ * Q) ^ (2 * q + 2))) :
      ∫ ω, ‖f B ω‖ ^ (2 * q + 2) ∂P ≤ (k₁ * Q) ^ (2 * q + 2) := by
    refine integral_pow_le_of_integral_pow_le (a := (1 + 2 * K) * Q)
      (b := 4 * (2 * q + 1) * Q ^ 2) (d := 2 * (2 * q + 1) * K * Q) (e := E₀ * Q ^ 2)
      (r := fun ω ↦ (1 + 2 * K) * Q * ‖f B ω‖ ^ (2 * q + 1) +
        (4 * (2 * q + 1) * Q ^ 2 + 2 * (2 * q + 1) * K * Q * ‖f 1 ω‖) * ‖f B ω‖ ^ (2 * q))
      (fun ω ↦ norm_nonneg _) (fun ω ↦ norm_nonneg _) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (hi B _) (hi 1 _) (fun ω ↦ by positivity)
      (fun ω ↦ le_rfl) ?_ h ?_
    · refine (integral_le_add_of_exceptional hS hX ht ht₁ hτ hB hz hQ hK hκ q hSE).trans
        (add_le_add le_rfl ?_)
      rw [mul_assoc E₀, ← hQd, ← hE₀]
      gcongr
      exact le_mul_of_one_le_left hQ0.le hk₁'
    · calc _ = ((1 + 2 * K + 4 * (2 * q + 1) + 2 * (2 * q + 1) * K + E₀) * k₁ -
            (4 * (2 * q + 1) + E₀) * (k₁ - 1)) * Q ^ 2 := by ring
        _ ≤ (k₁ * k₁) * Q ^ 2 := by
            gcongr
            have : 0 ≤ (4 * (2 * q + 1) + E₀) * (k₁ - 1) :=
              mul_nonneg (by positivity) (by linarith)
            have : (1 + 2 * K + 4 * (2 * q + 1) + 2 * (2 * q + 1) * K + E₀) * k₁ ≤ k₁ * k₁ := by
              gcongr; linarith
            linarith
        _ = _ := by ring
  have h₁ := key 1 (by simp) (le_max_left _ _)
  exact key B hB (h₁.trans (le_max_right _ _))

/-- The constant in the moment bound at all heights. -/
@[blueprint "def:deformed-moment-constant"
  (title := /-- Constant in the moment bound -/)
  (statement := /-- An explicit function of the constants $c$, $c_2$ of \cref{thm:deformed-stability}, of $r$ and of $q$. -/)]
private noncomputable def momentConst (c c₂ : ℝ) (r q : ℕ) : ℝ :=
  12 * (q + 1) + (1 + (1 + 2 * (2 / c)) + 4 * (2 * q + 1) + 2 * (2 * q + 1) * (2 / c) +
    (q + 1) * 2 ^ (2 * q + 1) * (12 * (r * (q + 1)) / c₂) ^ (2 * (r * (q + 1))))

/-- The constant in the moment bound is positive. -/
@[blueprint "lem:deformed-moment-constant-pos"
  (title := /-- The constant is positive -/)
  (statement := /-- The constant of \cref{def:deformed-moment-constant} is positive for $c,c_2>0$. -/)
  (proof := /-- All terms are nonnegative. -/)
  (latexEnv := "lemma")]
private theorem momentConst_pos {c c₂ : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂) (r q : ℕ) :
    0 < momentConst c c₂ r q := by
  rw [momentConst]; positivity

/-- Below the scale `√(t / N)`, a lower bound for `Im g` at that scale controls the rate. -/
@[blueprint "lem:deformed-rate-below"
  (title := /-- The rate below the scale -/)
  (statement := /-- Let $H$ be Hermitian, $0<\eta\le\eta^\prime\le N\eta^2$ and $\operatorname{Im}g(E+\mathrm i\eta^\prime)\ge c/2$. Then $\frac1{N\eta\operatorname{Im}g(E+\mathrm i\eta)}\le2/c$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- \cref{lem:green-trace-monotone}. -/)
  (latexEnv := "lemma")]
private theorem rate_le [Nonempty n] {c η' : ℝ} (hc : 0 < c) (hH : H.IsHermitian) (hz : 0 < z.im)
    (hzη : z.im ≤ η') (hη : η' ≤ Fintype.card n * z.im ^ 2)
    (hg : c / 2 ≤ (greenTrace H ⟨z.re, η'⟩).im) (u : ℝ) :
    (Fintype.card n * z.im)⁻¹ * min u (greenTrace H z).im⁻¹ ≤ 2 / c := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hη' := hz.trans_le hzη
  have h₁ : z.im / η' * (c / 2) ≤ (greenTrace H z).im :=
    (mul_le_mul_of_nonneg_left hg (by positivity)).trans
      (im_greenTrace_le_of_le hH z.re hz hzη)
  calc _ ≤ (Fintype.card n * z.im)⁻¹ * (z.im / η' * (c / 2))⁻¹ := by
        gcongr
        exact (min_le_right _ _).trans (inv_anti₀ (by positivity) h₁)
    _ = η' / (Fintype.card n * z.im ^ 2) * (2 / c) := by field_simp
    _ ≤ 1 * (2 / c) := by gcongr; exact (div_le_one (by positivity)).2 hη
    _ = _ := one_mul _

/-- **Moments of the error at all heights** `η` with `t ≤ N ^ 3 η ^ 4`. Below the scale `√(t / N)` a
lower bound for the imaginary part at that scale is used. -/
@[blueprint "thm:deformed-moments-all"
  (title := /-- Moments of the error at all heights -/)
  (statement := /-- Let $V$ satisfy the lower bound of \cref{thm:deformed-stability} at height $\sqrt{t/N}$. If $t\le1$, $t\le N^3\eta^4$ and $N\le(N\eta)^r$, then $\mathbb E|P_B|^{2q+2}\le(k/(N\eta))^{2q+2}$ with $k$ from \cref{def:deformed-moment-constant}. -/)
  (proof := /-- If $\eta\ge\sqrt{t/N}$ use \cref{thm:deformed-moments}. Otherwise \cref{lem:polynomial-exception,thm:deformed-moments} at height $\sqrt{t/N}$ give an event of small probability outside which \cref{lem:deformed-rate-below} applies. Conclude with \cref{lem:exceptional-moments}. -/)
  (latexEnv := "theorem")]
private theorem integral_norm_deformedError_pow_le_all [Nonempty n] {c c₂ : ℝ} {r : ℕ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (hr : r ≠ 0) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n)
    (hB : ∀ a, ‖B a‖ ≤ 1) (hz : 0 < z.im) (htη : t ≤ Fintype.card n ^ 3 * z.im ^ 4)
    (hQ : Fintype.card n * (Fintype.card n * z.im)⁻¹ ^ r ≤ 1)
    (hlow : z.im < √(t / Fintype.card n) → ∀ g : ℂ, 0 < g.im →
      ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t ⟨z.re, √(t / Fintype.card n)⟩ g a - g‖ ≤ c₂ →
        c / 2 ≤ g.im) (q : ℕ) :
    ∫ ω, ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2) ∂P ≤
      (momentConst c c₂ r q * (Fintype.card n * z.im)⁻¹) ^ (2 * q + 2) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  set Q : ℝ := (Fintype.card n * z.im)⁻¹ with hQd
  have hQ0 : 0 < Q := by positivity
  set η' := √(t / Fintype.card n) with hη'
  rcases le_or_gt η' z.im with h | h
  · have h₁ : t ≤ 4 * 1 * Fintype.card n * z.im ^ 2 := by
      have := (Real.sqrt_le_left hz.le).1 h
      rw [div_le_iff₀ hN] at this
      nlinarith [mul_pos hN (pow_pos hz 2)]
    refine (integral_norm_deformedError_pow_le_of_le V B hX ht hτ hB hz zero_le_one h₁
      (Nat.succ_ne_zero q)).trans ?_
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one]
    gcongr
    rw [momentConst]
    push_cast
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have hη0 : 0 < η' := hz.trans h
  have hsq : η' ^ 2 = t / Fintype.card n := Real.sq_sqrt (by positivity)
  have hηN : η' ≤ Fintype.card n * z.im ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN]
    linarith
  have hQ1 : Q ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg hQ0.le hr).1 (le_trans ?_ hQ)
    exact le_mul_of_one_le_left (by positivity) hN1
  set S := {ω | c₂ < ‖deformedError V t ⟨z.re, η'⟩ 1 (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖}
  have hf := hasBoundedEntryDeriv_deformedError V 1 hD (z := ⟨z.re, η'⟩) hη0 ht
  have hS : NullMeasurableSet S P := nullMeasurableSet_lt aemeasurable_const
    (hX.integrable_of_hasBoundedEntryDeriv hf).1.norm.aemeasurable
  have hSE : (Fintype.card n : ℝ) ^ (2 * q + 2) * P.real S ≤
      (12 * (r * (q + 1)) / c₂) ^ (2 * (r * (q + 1))) := by
    have hm := integral_norm_deformedError_pow_le_of_le V 1 (z := ⟨z.re, η'⟩) hX ht hτ
      (by simp) hη0 zero_le_one (by dsimp only; rw [hsq]; field_simp; linarith)
      (mul_ne_zero hr (Nat.succ_ne_zero q))
    refine card_pow_mul_measureReal_lt_le (n := n) (r := r) (q := q + 1)
      (Q := (Fintype.card n * η')⁻¹) (by positivity) hc₂ (by positivity) (le_trans ?_ hQ)
      (fun ω ↦ norm_nonneg _) ?_ (hm.trans_eq ?_)
    · rw [hQd]; gcongr
    · simpa only [norm_pow] using
        (hX.integrable_of_hasBoundedEntryDeriv (hf.pow (2 * (r * (q + 1))))).1.norm
    · congr 1; push_cast; ring
  refine (integral_norm_deformedError_pow_le_of_exceptional hS hX ht ht₁ hτ hB hz hQ1
    (by positivity : 0 ≤ 2 / c) (by positivity) (fun ω hω ↦ ?_) q hSE).trans ?_
  · have hH := hD.add (hX.isHermitian ω)
    refine rate_le hc hH hz h.le hηN (hlow h _ (im_greenTrace_pos hH hη0) ?_) _
    rw [← deformedError_one]
    exact not_lt.1 hω
  · gcongr
    rw [momentConst]
    exact le_add_of_nonneg_left (by positivity)

omit [Fintype n] [DecidableEq n] in
/-- Moments of a variable that is controlled by two others outside a small event. -/
@[blueprint "lem:good-event-moments"
  (title := /-- Moments of a variable controlled outside an event -/)
  (statement := /-- Let $x\le y+Dw$ outside $S$ and $x\le2NQ$ everywhere, with $\mathbb Ey^k,\mathbb Ew^k\le(KQ)^k$ and $N^k\mathbb P(S)\le E$. Then $\mathbb Ex^k\le\big((2K+2DK+2(1+E))Q\big)^k$. -/)
  (proof := /-- $(a+b)^k\le(2a)^k+(2b)^k$. -/)
  (latexEnv := "lemma")]
private theorem integral_pow_le_of_good [IsProbabilityMeasure P] {x y w : Ω → ℝ} {S : Set Ω}
    {N Q K D E : ℝ} {k : ℕ} (hk : k ≠ 0) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hx : ∀ ω, 0 ≤ x ω) (hy : ∀ ω, 0 ≤ y ω) (hw : ∀ ω, 0 ≤ w ω)
    (hyi : Integrable (fun ω ↦ y ω ^ k) P) (hwi : Integrable (fun ω ↦ w ω ^ k) P)
    (hS : NullMeasurableSet S P) (hgood : ∀ ω ∉ S, x ω ≤ y ω + D * w ω)
    (hbad : ∀ ω, x ω ≤ 2 * (N * Q)) (hyM : ∫ ω, y ω ^ k ∂P ≤ (K * Q) ^ k)
    (hwM : ∫ ω, w ω ^ k ∂P ≤ (K * Q) ^ k) (hSE : N ^ k * P.real S ≤ E) :
    ∫ ω, x ω ^ k ∂P ≤ ((2 * K + 2 * (D * K) + 2 * (1 + E)) * Q) ^ k := by
  have i₁ : Integrable (S.indicator fun _ ↦ (2 * (N * Q)) ^ k) P :=
    (integrable_const _).indicator₀ hS
  have i₂ : Integrable (fun ω ↦ 2 ^ k * y ω ^ k + (2 * D) ^ k * w ω ^ k) P :=
    (hyi.const_mul _).add (hwi.const_mul _)
  have hpt (ω : Ω) : x ω ^ k ≤ 2 ^ k * y ω ^ k + (2 * D) ^ k * w ω ^ k +
      S.indicator (fun _ ↦ (2 * (N * Q)) ^ k) ω := by
    have h₁ := hy ω
    have h₂ := mul_nonneg hD (hw ω)
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have : 0 ≤ 2 ^ k * y ω ^ k + (2 * D) ^ k * w ω ^ k := by have := hw ω; positivity
      linarith [pow_le_pow_left₀ (hx ω) (hbad ω) k]
    · rw [Set.indicator_of_notMem hω, add_zero, ← mul_pow, ← mul_pow, mul_assoc]
      refine (pow_le_pow_left₀ (hx ω) (hgood ω hω) k).trans ?_
      rcases le_total (y ω) (D * w ω) with h | h
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 2 * (D * w ω)) k).trans
          (le_add_of_nonneg_left (by positivity))
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 2 * y ω) k).trans
          (le_add_of_nonneg_right (by positivity))
  have h₁ : ∫ ω, x ω ^ k ∂P ≤ 2 ^ k * ∫ ω, y ω ^ k ∂P + (2 * D) ^ k * ∫ ω, w ω ^ k ∂P +
      P.real S * (2 * (N * Q)) ^ k := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (hx ω) k) (i₂.add i₁)
      (ae_of_all _ hpt)).trans_eq ?_
    refine (integral_add i₂ i₁).trans ?_
    rw [integral_add (hyi.const_mul _) (hwi.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator₀ hS, setIntegral_const, smul_eq_mul]
  have h₂ : E ≤ (1 + E) ^ k := (by linarith : E ≤ 1 + E).trans (le_self_pow₀ (by linarith) hk)
  calc _ ≤ 2 ^ k * (K * Q) ^ k + (2 * D) ^ k * (K * Q) ^ k + P.real S * (2 * (N * Q)) ^ k := by
        refine h₁.trans ?_; gcongr
    _ = (2 * K * Q) ^ k + (2 * (D * K) * Q) ^ k + (2 * Q) ^ k * (N ^ k * P.real S) := by ring
    _ ≤ (2 * K * Q) ^ k + (2 * (D * K) * Q) ^ k + (2 * Q) ^ k * (1 + E) ^ k := by
        gcongr; exact hSE.trans h₂
    _ = (2 * K * Q) ^ k + (2 * (D * K) * Q) ^ k + (2 * (1 + E) * Q) ^ k := by
        simp only [mul_pow]; ring
    _ ≤ (2 * K * Q + 2 * (D * K) * Q + 2 * (1 + E) * Q) ^ k :=
        (add_le_add (pow_add_pow_le (by positivity) (by positivity) hk) le_rfl).trans
          (pow_add_pow_le (by positivity) (by positivity) hk)
    _ = _ := by ring

/-- **The averaged law for a deformed Gaussian matrix**, in every `L^p`. Let `G` be the Green function of
`diagonal V + X`, where `V` is regular near `E₀` down to the scale `ℓ` and `X` is a Gaussian Hermitian
matrix with parameters `s a b = t / N` and `|τ a b| ≤ t / N`, for instance `√t` times a GUE or GOE
matrix. Let `m` be the transform of the deformed law, the solution of `m = ⟨(V - z - t m)⁻¹⟩`. Then
for `|B a| ≤ 1` the average of `B a * (M a - G a a)` is of order `1 / (N η)` in `L ^ (2 p)`. This holds if `t`
and the height `η` are at most a constant `c₁`, the energy is within `c₁` of `E₀`, and `ℓ ≤ η`,
`t ^ 2 ≤ c₁ η`, `t ≤ N ^ 3 η ^ 4` and `N ≤ (N η) ^ r`. The constants do not depend on `N`, `V`, `t`, `B`, `z`,
and the range `c₁` does not depend on `r`. -/
@[blueprint "thm:deformed-law"
  (title := /-- Averaged law for a deformed Gaussian matrix -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There is $c_1>0$, and for all $r,p\ge1$ a constant $K$, such that the following holds for all $N$, $V$, $t$, $z$ and $B$. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, let $X$ be a Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} with $s_{ab}=t/N$ and $|t_{ab}|\le t/N$, let $|B_a|\le1$ and $\eta=\operatorname{Im}z>0$. Suppose $0\le t\le c_1$, $t^2\le c_1\eta$, $t\le N^3\eta^4$, $N\le(N\eta)^r$, $\ell\le\eta\le c_1$ and $|\operatorname{Re}z-E_0|\le c_1$. Let $m=m(z)$ be as in \cref{def:deformed-transform}. Then $|\frac1N\sum_aB_a(M_a(m)-G_{aa})|^{2p}$ is integrable and $\mathbb E\big|\frac1N\sum_aB_a(M_a(m)-G_{aa})\big|^{2p}\le\big(\frac K{N\eta}\big)^{2p}$, where $G$ is the Green function of $\operatorname{diag}(V)+X$ and $M$ is as in \cref{def:deformed-diagonal}. -/)
  (proof := /-- \cref{thm:deformed-moments-all} applies by \cref{thm:deformed-stability} at height $\sqrt{t/N}$. By \cref{lem:polynomial-exception}, $|P_1|\le c_2$ outside a small event, where \cref{thm:deformed-stability,lem:deformed-replace} apply. Conclude with \cref{lem:good-event-moments,lem:deformed-trivial-term}. -/)
  (latexEnv := "theorem")]
theorem exists_integral_norm_average_sub_pow_le.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∀ r p : ℕ, r ≠ 0 → p ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
      {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t : ℝ} {z : ℂ} {B : n → ℂ},
      IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ →
      (∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) → IsRegularNear V E₀ c₀ c C ℓ →
      0 ≤ t → t ≤ c₁ → t ^ 2 ≤ c₁ * z.im → t ≤ Fintype.card n ^ 3 * z.im ^ 4 →
      Fintype.card n ≤ (Fintype.card n * z.im) ^ r → 0 < z.im → ℓ ≤ z.im → z.im ≤ c₁ →
      |z.re - E₀| ≤ c₁ → (∀ a, ‖B a‖ ≤ 1) →
      let x := fun ω ↦ (Fintype.card n : ℂ)⁻¹ * ∑ a, B a *
        (deformedDiag V t z (deformedTransform V t z) a -
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z a a)
      Integrable (fun ω ↦ ‖x ω‖ ^ (2 * p)) P ∧
        ∫ ω, ‖x ω‖ ^ (2 * p) ∂P ≤ (K * (Fintype.card n * z.im)⁻¹) ^ (2 * p) := by
  obtain ⟨d₁, hd₁, c₂, hc₂, C₁, hC₁, hst⟩ := exists_deformed_stability.{u} hc₀ hc hC
  refine ⟨min (min d₁ (d₁ ^ 2)) 1, by positivity, fun r p hr hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  set K := momentConst c c₂ r q
  set K' := momentConst c c₂ r (r * (q + 1) - 1)
  have hK : 0 < K := momentConst_pos hc hc₂ r q
  have hK' : 0 < K' := momentConst_pos hc hc₂ r _
  refine ⟨2 * K + 2 * (2 * C₁ * K) + 2 * (1 + (K' / c₂) ^ (2 * (r * (q + 1)))), by positivity, ?_⟩
  intro n _ _ _ Ω mΩ P X τ V E₀ ℓ t z B hX hτ hV ht ht₁ ht₂ htη hNr hz hℓ hz₁ hE hB x
  obtain ⟨hm, hm'⟩ := deformedTransform_spec V ht hz
  set m := deformedTransform V t z
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  obtain ⟨⟨ht₃, ht₄⟩, ht₅⟩ : (t ≤ d₁ ∧ t ≤ d₁ ^ 2) ∧ t ≤ 1 := by simpa using ht₁
  have hd : min (min d₁ (d₁ ^ 2)) 1 ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ht₆ {η : ℝ} (hη : z.im ≤ η) : t ^ 2 ≤ d₁ * η := ht₂.trans (by gcongr)
  have hQ : Fintype.card n * (Fintype.card n * z.im)⁻¹ ^ r ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 hNr
  -- The lower bound at the scale `√(t / N)`.
  have hlow (h : z.im < √(t / Fintype.card n)) := (hst V E₀ ℓ t ⟨z.re, √(t / Fintype.card n)⟩ hV ht
    ht₃ (ht₆ h.le) (hz.trans h) (hℓ.trans h.le) (Real.sqrt_le_iff.2 ⟨hd₁.le,
      (div_le_self ht hN1).trans ht₄⟩) (hE.trans hd)).1
  have hmom (B : n → ℂ) (hB : ∀ a, ‖B a‖ ≤ 1) := integral_norm_deformedError_pow_le_all (V := V) hX
    hc hc₂ hr ht ht₅ hτ hB hz htη hQ hlow
  have hi (B : n → ℂ) (k : ℕ) : Integrable (fun ω ↦
      ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ k) P := by
    simpa only [norm_pow] using (hX.integrable_of_hasBoundedEntryDeriv
      ((hasBoundedEntryDeriv_deformedError V B hD hz ht).pow k)).1.norm
  have hq : 2 * (r * (q + 1)) = 2 * (r * (q + 1) - 1) + 2 := by
    have := Nat.pos_of_ne_zero (mul_ne_zero hr q.succ_ne_zero)
    rw [Nat.succ_eq_add_one] at this
    omega
  have hS := card_pow_mul_measureReal_lt_le (n := n) (P := P) (q := q + 1) hK'.le hc₂
    (by positivity) hQ (fun ω ↦ norm_nonneg _) (hi 1 _)
    (by rw [hq]; exact hmom 1 (by simp) (r * (q + 1) - 1))
  refine ⟨by simpa only [norm_pow] using (hX.integrable_of_hasBoundedEntryDeriv
    ((hasBoundedEntryDeriv_average_sub V hz.ne' _ B).pow (2 * (q + 1)))).1.norm, ?_⟩
  refine integral_pow_le_of_good (k := 2 * (q + 1)) (by omega) (by positivity) hK.le (by positivity)
    (by positivity) (fun ω ↦ norm_nonneg _) (fun ω ↦ norm_nonneg _) (fun ω ↦ norm_nonneg _)
    (hi B _) (hi 1 _) (nullMeasurableSet_lt aemeasurable_const
      (by simpa using (hi 1 1).aemeasurable))
    (fun ω hω ↦ ?_) (fun ω ↦ ?_) (hmom B hB q) (hmom 1 (by simp) q) hS
  · have hH := hD.add (hX.isHermitian ω)
    have h₁ := not_lt.1 hω
    rw [deformedError_one] at h₁
    obtain ⟨-, h₂, h₃⟩ := ((hst V E₀ ℓ t z hV ht ht₃ (ht₆ le_rfl) hz hℓ (hz₁.trans hd)
      (hE.trans hd)).2 m hm hm').2.2.2 _ (im_greenTrace_pos hH hz) h₁
    rw [← deformedError_one] at h₂
    refine (norm_average_sub_le hH hz ht hB hm).trans (add_le_add le_rfl ?_)
    rw [mul_assoc 2]
    gcongr
  · refine (norm_inv_card_mul_sum_mul_le hB (norm_deformedDiag_sub_le (hD.add (hX.isHermitian ω))
      hz ht hm)).trans_eq ?_
    field_simp

end RandomMatrix

end
