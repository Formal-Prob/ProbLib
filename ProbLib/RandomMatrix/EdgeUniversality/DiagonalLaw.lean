/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.Analysis.LpNormBound
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.StochasticDomination.Moment
import ProbLib.RandomMatrix.EdgeUniversality.ScalarStability
import ProbLib.RandomMatrix.EdgeUniversality.Schur
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.DeformedMoment

/-!
# The diagonal law at one point of a regular edge

At the critical energy the error in the averaged equation is small compared with the
height. Scalar stability bounds the shift and hence the imaginary part of the trace.
The Schur estimate then gives control of each diagonal entry on the same event.

## Main statements

* `RandomMatrix.exists_forall_measure_edge_green_le` bounds the shift and all diagonal errors.
* `RandomMatrix.im_greenTrace_le_of_norm_shift_le` bounds the imaginary part on that event.

## Tags

Green function, regular edge, Gaussian ensemble, local law
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

section Deterministic

variable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {V : Fin N → ℝ} {A t ξ E η L : ℝ} {z : ℂ}

/-! ### From the averaged equation to the trace -/

/-- The imaginary part of the trace on the event controlling the scalar shift. -/
@[blueprint "cor:edge-trace-im"
  (title := /-- Imaginary part of the trace -/)
  (statement := /-- For $t>0$, $\Im z\ge0$, if $|z+tg-\xi|\le Lt\sqrt\eta$ with $\xi$ real and $g$ as in \cref{def:green-trace}, then $\Im g\le L\sqrt\eta$. -/)
  (proof := /-- Take imaginary parts and divide by $t$. -/)
  (latexEnv := "corollary")]
theorem im_greenTrace_le_of_norm_shift_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (ht : 0 < t) (hz : 0 ≤ z.im)
    (h : ‖z + t * greenTrace H z - ξ‖ ≤ L * t * √η) :
    (greenTrace H z).im ≤ L * √η := by
  have hi := (Complex.im_le_norm _).trans h
  rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im] at hi
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- The scalar residual is minus the error tested against the identity, multiplied by time. -/
@[blueprint "lem:edge-shift-error"
  (title := /-- Scalar shift from the averaged error -/)
  (statement := /-- At a regular saddle of \cref{def:regular-saddle} with $A\ge1$, $t,\eta>0$ and $4A^2\sqrt\eta\le t$, take $z=E+i\eta$ and a nonempty Hermitian matrix $H$. If $t|P_1|\le\eta/2$ for the error of \cref{def:deformed-error}, then $|z+tg-\xi|\le4At\sqrt\eta$. -/)
  (proof := /-- The shift has positive imaginary part by \cref{lem:green-trace-im-pos}. Identify the residual by \cref{lem:deformed-error-one} and apply \cref{thm:saddle-stability}. -/)
  (latexEnv := "lemma")]
private theorem norm_shift_le_of_error [NeZero N] (hs : IsRegularSaddle V t ξ E A)
    (hA : 1 ≤ A) (ht : 0 < t) (hη : 0 < η) (hsmall : 4 * A ^ 2 * √η ≤ t)
    (hH : H.IsHermitian) (hz : z = (E : ℂ) + η * Complex.I)
    (herr : t * ‖deformedError V t z 1 H‖ ≤ η / 2) :
    ‖z + t * greenTrace H z - ξ‖ ≤ 4 * A * t * √η := by
  let h := z + t * greenTrace H z - ξ
  have hz₀ : 0 < z.im := by simpa [hz] using hη
  have hh : 0 < h.im := by
    unfold h
    rw [Complex.sub_im, Complex.add_im,
      Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero]
    exact add_pos hz₀ (mul_pos ht (im_greenTrace_pos hH hz₀))
  apply hs.norm_shift_le hA ht hη hsmall hh
  have hd (k) : (((ξ - V k : ℝ) : ℂ) + h)⁻¹ = -deformedDiag V t z (greenTrace H z) k := by
    rw [deformedDiag, ← inv_neg, Complex.ofReal_sub]
    congr 1
    unfold h
    ring
  simp_rw [hd, Finset.sum_neg_distrib]
  have heq : h + ξ - E + ((t / N : ℝ) : ℂ) * (-(∑ k, deformedDiag V t z
      (greenTrace H z) k)) - η * Complex.I = -(t : ℂ) * deformedError V t z 1 H := by
    rw [deformedError_one, Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_natCast]
    unfold h
    rw [hz]
    ring
  rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact herr

/-! ### Inversion at a distance from the poles -/

/-- Invert a perturbed negative reciprocal when the error is at most half the gap. -/
@[blueprint "lem:edge-invert"
  (title := /-- Inversion away from a pole -/)
  (statement := /-- For $d>0$, if $|x^{-1}+d|\le r$ and $2r\le d$, then $|x+d^{-1}|\le 2r/d^2$. -/)
  (proof := /-- We have $|x^{-1}|\ge d/2$. Subtract the two reciprocals. -/)
  (latexEnv := "lemma")]
private theorem norm_add_inv_le {x : ℂ} {d r : ℝ} (hd : 0 < d)
    (hx : ‖x⁻¹ + d‖ ≤ r) (hr : 2 * r ≤ d) :
    ‖x + (d : ℂ)⁻¹‖ ≤ 2 * r / d ^ 2 := by
  have hlow : d / 2 ≤ ‖x⁻¹‖ := by
    have h := norm_sub_le (x⁻¹ + (d : ℂ)) x⁻¹
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hd.le] at h
    linarith
  have hn := norm_pos_iff.mp ((half_pos hd).trans_le hlow)
  have hd' : -(d : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne')
  have he : x + (d : ℂ)⁻¹ = (x⁻¹)⁻¹ - (-(d : ℂ))⁻¹ := by simp
  rw [he, inv_sub_inv hn hd', norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hd.le, norm_sub_rev, sub_neg_eq_add]
  calc
    _ ≤ r / (d / 2 * d) := by
      have := (norm_nonneg _).trans hx
      gcongr
    _ = _ := by ring

/-- At the trace scale, the three terms of the Schur estimate fit in the shift scale. -/
@[blueprint "lem:edge-schur-size"
  (title := /-- Size of the three row errors -/)
  (statement := /-- For $n,t,\eta>0$, $M,A\ge1$, $Q=(n\eta)^{-1}$, suppose $\sqrt\eta\le t$, $(4A+1)M^2Q\le\sqrt\eta$ and $y\le4A\sqrt\eta$. Then $M(\sqrt{t/n}+t\sqrt{(y+Q)Q}+tQ)\le3t\sqrt\eta$. -/)
  (proof := /-- We have $MQ\le M^2Q\le\sqrt\eta$ and $M^2\le nt\eta$. Square the first two terms separately. -/)
  (latexEnv := "lemma")]
private theorem schur_size_le {n M y : ℝ} (hn : 0 < n) (ht : 0 < t) (hη : 0 < η)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hst : √η ≤ t) (hy : y ≤ 4 * A * √η)
    (hQ : (4 * A + 1) * M ^ 2 * (n * η)⁻¹ ≤ √η) :
    let Q := (n * η)⁻¹
    M * (√t * (√n)⁻¹ + t * √((y + Q) * Q) + t * Q) ≤ 3 * t * √η := by
  intro Q
  have hq : 0 < Q := by unfold Q; positivity
  have h₂ : M ^ 2 * Q ≤ √η := by
    rw [mul_assoc] at hQ
    exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4 * A + 1)).trans hQ
  have h₁ : M * Q ≤ √η :=
    (mul_le_mul_of_nonneg_right (by nlinarith : M ≤ M ^ 2) hq.le).trans h₂
  have h₀ : Q ≤ √η := (le_mul_of_one_le_left hq.le hM).trans h₁
  have hentry : M * (√t * (√n)⁻¹) ≤ t * √η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hn.le, mul_pow,
      Real.sq_sqrt hη.le]
    calc
      _ = M ^ 2 * Q * (t * η) := by unfold Q; field_simp
      _ ≤ t * (t * η) := by gcongr; exact h₂.trans hst
      _ = _ := by ring
  have hquad : M * √((y + Q) * Q) ≤ √η := by
    have hm : 0 < M := by linarith
    rw [← le_div_iff₀' hm, Real.sqrt_le_iff, div_pow, Real.sq_sqrt hη.le,
      le_div_iff₀ (by positivity : 0 < M ^ 2)]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (4 * A * √η + √η) * Q * M ^ 2 := by gcongr
      _ = √η * ((4 * A + 1) * M ^ 2 * Q) := by ring
      _ ≤ √η * √η := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := Real.mul_self_sqrt hη.le
  linarith [mul_le_mul_of_nonneg_left hquad ht.le, mul_le_mul_of_nonneg_left h₁ ht.le]

/-- Combine the shift and Schur errors before inverting at each pole. -/
@[blueprint "lem:edge-diagonal-invert"
  (title := /-- Diagonal entries from the shift -/)
  (statement := /-- Suppose $A\ge1$, $t>0$, $16A^2\sqrt\eta\le t$ at a regular saddle. If $|z+tg-\xi|\le4At\sqrt\eta$ and $|G_{kk}^{-1}-V_k+z+tg|\le3t\sqrt\eta$, then $|G_{kk}+1/d_k|\le16At\sqrt\eta/d_k^2$ where $d_k=\xi-V_k$. -/)
  (proof := /-- The combined error is at most half the gap by \cref{def:regular-saddle}. Apply \cref{lem:edge-invert}. -/)
  (latexEnv := "lemma")]
private theorem norm_diagonal_le (hs : IsRegularSaddle V t ξ E A) (ht : 0 < t) (hA : 1 ≤ A)
    (hsmall : 16 * A ^ 2 * √η ≤ t) (k : Fin N)
    (hh : ‖z + t * greenTrace H z - ξ‖ ≤ 4 * A * t * √η)
    (hrow : ‖(greenFunction H z k k)⁻¹ - V k + z + t * greenTrace H z‖ ≤ 3 * t * √η) :
    ‖greenFunction H z k k + ((ξ - V k : ℝ) : ℂ)⁻¹‖ ≤ 16 * A * t * √η / (ξ - V k) ^ 2 := by
  have hA₀ : 0 < A := by linarith
  rw [show 16 * A * t * √η = 2 * (8 * A * t * √η) by ring]
  refine norm_add_inv_le (sub_pos.mpr (hs.lt k)) ?_ (le_trans ?_ (hs.gap k))
  · rw [Complex.ofReal_sub, show (greenFunction H z k k)⁻¹ + ((ξ : ℂ) - V k) =
        (greenFunction H z k k)⁻¹ - V k + z + t * greenTrace H z -
          (z + t * greenTrace H z - ξ) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add hrow hh).trans ?_)
    linarith [mul_le_mul_of_nonneg_right (show 3 ≤ 4 * A by linarith)
      (show 0 ≤ t * √η by positivity)]
  · rw [le_div_iff₀ hA₀]
    linarith [mul_le_mul_of_nonneg_right hsmall ht.le]

end Deterministic

/-! ### Concentration of the averaged error -/

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {U : ∀ i, Ω i → Matrix (Fin (N i)) (Fin (N i)) ℂ}
  {β t : ι → ℝ} {z : ι → ℂ}

/-- Even moments of the averaged error give stochastic domination above the moment scale. -/
@[blueprint "lem:edge-averaged-domination"
  (title := /-- Concentration of the scalar error -/)
  (statement := /-- For $H=\operatorname{diag}V+\sqrt t U$ with $U$ a Gaussian ensemble and $t,\Im z>0$, if $t\le4N(\Im z)^2$ for all large sizes then $|P_1|\prec (N\Im z)^{-1}$. -/)
  (proof := /-- For the scaled ensemble of \cref{lem:gaussian-ensemble-sqrt-smul}, \cref{thm:deformed-moments} with $K=1$ gives the even moments. Integrability follows from \cref{lem:real-diagonal-adjoint,lem:deformed-error-bounded-derivatives,lem:bounded-deriv-pow,lem:bounded-deriv-integrable}. Apply \cref{lem:elpnorm-of-moment,lem:stoch-dominated-of-moments}. -/)
  (latexEnv := "lemma")]
private theorem stochDominated_norm_deformedError (V : ∀ i, Fin (N i) → ℝ)
    (hU : ∀ i, IsGaussianEnsemble (U i) (P i) (β i)) (ht : ∀ i, 0 < t i)
    (hz : ∀ i, 0 < (z i).im)
    (hscale : ∀ᶠ i in comap N atTop, t i ≤ 4 * N i * (z i).im ^ 2) :
    StochDominated P N (fun i ω ↦ ‖deformedError (V i) (t i) (z i) 1
      (diagonal (fun k ↦ (V i k : ℂ)) + √(t i) • U i ω)‖)
      fun i _ ↦ (N i * (z i).im)⁻¹ := by
  refine .of_eLpNorm_le (Y := fun i ↦ (N i * (z i).im)⁻¹)
    (fun i ↦ by have := hz i; positivity)
    (frequently_atTop.2 fun q ↦ ⟨2 * (q + 1), by omega, ?_⟩)
  refine ⟨6 * (1 + 1) * ((q + 1 : ℕ) : ℝ), ?_⟩
  filter_upwards [hscale, eventually_le_size N 1] with i hi hiN
  have : NeZero (N i) := ⟨Nat.ne_of_gt (by exact_mod_cast hiN)⟩
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul (hU i) (ht i).le
  have hf := hasBoundedEntryDeriv_deformedError (V i) 1 (isHermitian_diagonal_ofReal (V i))
    (hz i) (ht i).le
  have hm := integral_norm_deformedError_pow_le_of_le (V i) 1 hX (ht i).le hτ
    (by simp) (hz i) zero_le_one (by simpa using hi) q.succ_ne_zero
  rw [Fintype.card_fin] at hm
  have hi' := (hX.integrable_of_hasBoundedEntryDeriv (hf.pow (2 * (q + 1)))).1.norm
  simp only [norm_pow] at hi'
  have hz₀ := hz i
  simpa only [max_self, one_mul] using eLpNorm_natCast_le_of_integral_norm_pow_le
    (hX.integrable_of_hasBoundedEntryDeriv hf).1.aestronglyMeasurable
    (by positivity : 2 * (q + 1) ≠ 0) hi' (C := 1)
    (s := 6 * (1 + 1) * ((q + 1 : ℕ) : ℝ) * (N i * (z i).im)⁻¹)
    (by positivity) (by rw [one_mul]; exact hm)

/-- Intersect the two concentration events and apply the deterministic estimates. -/
@[blueprint "lem:edge-diagonal-family"
  (title := /-- Diagonal law with scale inequalities -/)
  (statement := /-- For $H=\operatorname{diag}V+\sqrt t U$ with $U$ as in \cref{def:gaussian-ensemble-beta}, consider a family of regular saddles of \cref{def:regular-saddle} with $A\ge1$, $N,t,\eta>0$, put $M=N^\varepsilon$, $\varepsilon>0$, $Q=(N\eta)^{-1}$. Suppose eventually $16A^2\sqrt\eta\le t$, $2Mt\le N\eta^2$ and $(4A+1)M^2Q\le\sqrt\eta$. At $z=E+i\eta$, with overwhelming probability the shift and each diagonal error times $d_k^2$ are at most $16At\sqrt\eta$. -/)
  (proof := /-- Intersect \cref{lem:edge-averaged-domination,prop:edge-schur} by \cref{lem:overwhelming-inter}. The matrix is Hermitian by \cref{lem:real-diagonal-adjoint,lem:gaussian-ensemble-hermitian}. Apply \cref{lem:edge-shift-error,cor:edge-trace-im}, then \cref{lem:edge-schur-size,lem:edge-diagonal-invert}. -/)
  (latexEnv := "lemma")]
private theorem overwhelminglyLikely_diagonal {A ε : ℝ} {V : ∀ i, Fin (N i) → ℝ}
    {ξ E η : ι → ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hN : ∀ i, 0 < N i)
    (ht : ∀ i, 0 < t i) (hη : ∀ i, 0 < η i)
    (hs : ∀ i, IsRegularSaddle (V i) (t i) (ξ i) (E i) A)
    (hU : ∀ i, IsGaussianEnsemble (U i) (P i) (β i))
    (hscale : ∀ᶠ i in comap N atTop,
      let M := (N i : ℝ) ^ ε
      16 * A ^ 2 * √(η i) ≤ t i ∧ 2 * M * t i ≤ N i * η i ^ 2 ∧
        (4 * A + 1) * M ^ 2 * (N i * η i)⁻¹ ≤ √(η i)) :
    OverwhelminglyLikely P N fun i ↦ {ω |
      let z := (E i : ℂ) + η i * Complex.I
      let H := diagonal (fun k ↦ (V i k : ℂ)) + √(t i) • U i ω
      ‖z + t i * greenTrace H z - ξ i‖ ≤ 16 * A * t i * √(η i) ∧
        ∀ k, ‖greenFunction H z k k + ((ξ i - V i k : ℝ) : ℂ)⁻¹‖ ≤
          16 * A * t i * √(η i) / (ξ i - V i k) ^ 2} := by
  let z := fun i ↦ (E i : ℂ) + η i * Complex.I
  have him (i) : (z i).im = η i := by simp [z]
  have hz (i) : 0 < (z i).im := (him i).symm ▸ hη i
  have hM (i) : 1 ≤ (N i : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hN i) hε.le
  have herror := stochDominated_norm_deformedError V hU ht hz (by
    filter_upwards [hscale] with i hi
    rw [him]
    linarith [hi.2.1, mul_le_mul_of_nonneg_right (hM i) (ht i).le, ht i])
  have hrows := overwhelminglyLikely_forall_norm_schur_le V hU ht hz hε
  refine ((herror ε hε).inter hrows).mono_eventually ?_
  filter_upwards [hscale] with i hi ω ⟨herr, hrow⟩
  obtain ⟨hsmall, htime, hQ⟩ := hi
  have : NeZero (N i) := ⟨(hN i).ne'⟩
  have hn : (0 : ℝ) < N i := by exact_mod_cast hN i
  have ht₀ := ht i
  have hη₀ := hη i
  have hH := (isHermitian_diagonal_ofReal (V i)).add
    (((hU i).isHermitian ω).smul (star_trivial (√(t i))))
  simp only [Set.mem_ofPred_eq, him] at herr hrow
  have hsqrt : 4 * A ^ 2 * √(η i) ≤ t i :=
    le_trans (by gcongr; norm_num) hsmall
  have hh := norm_shift_le_of_error (hs i) hA ht₀ hη₀ hsqrt hH (z := z i) rfl (by
    refine (mul_le_mul_of_nonneg_left herr ht₀.le).trans ?_
    rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    linarith)
  refine ⟨hh.trans (by gcongr; norm_num), fun k ↦ ?_⟩
  refine norm_diagonal_le (hs i) ht₀ hA hsmall k hh ((hrow k).trans ?_)
  have hst : √(η i) ≤ t i := le_trans
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ 4 * A ^ 2 by nlinarith)) hsqrt
  exact schur_size_le hn ht₀ hη₀ hA (hM i) hst
    (im_greenTrace_le_of_norm_shift_le ht₀ (hz i).le hh) hQ

end Family

/-! ### The time and height at the edge -/

/-- Compare the three scales uniformly over the allowed times. -/
@[blueprint "lem:edge-diagonal-powers"
  (title := /-- Power comparisons at the edge -/)
  (statement := /-- For $A\in\mathbb R$, $\kappa\ge1$ and $\varepsilon<1/150$ the three inequalities of \cref{lem:edge-diagonal-family} hold for large dimensions at the time and height of \cref{def:edge-time,def:edge-height}. -/)
  (proof := /-- Apply \cref{lem:size-absorb-const}. The three margins in the exponents are $7/300$, $1/150-\varepsilon$ and $3/100-2\varepsilon$. -/)
  (latexEnv := "lemma")]
private theorem eventually_diagonal_scales {ι : Type*} {N : ι → ℕ} {t : ι → ℝ}
    {κ ε : ℝ} (A : ℝ) (hκ : 1 ≤ κ) (hε : ε < 1 / 150) (ht : ∀ i, IsEdgeTime (N i) κ (t i)) :
    ∀ᶠ i in comap N atTop,
      let η := edgeHeight (N i)
      let M := (N i : ℝ) ^ ε
      16 * A ^ 2 * √η ≤ t i ∧ 2 * M * t i ≤ N i * η ^ 2 ∧
        (4 * A + 1) * M ^ 2 * (N i * η)⁻¹ ≤ √η := by
  filter_upwards [eventually_le_size N 1,
    eventually_const_mul_rpow_le N (κ * (16 * A ^ 2))
      (show -97 / 150 * (1 / 2 : ℝ) < -3 / 10 by norm_num),
    eventually_const_mul_rpow_le N (2 * κ)
      (show ε + -3 / 10 < (-97 / 150 + -97 / 150) + 1 by linarith),
    eventually_const_mul_rpow_le N (4 * A + 1)
      (show ε + ε < (-97 / 150 * (1 / 2) + -97 / 150) + 1 by linarith)]
    with i hN h₁ h₂ h₃
  have hn : (0 : ℝ) < N i := by linarith
  have hκ₀ : 0 < κ := by linarith
  obtain ⟨hlo, hhi⟩ := ht i
  dsimp only [edgeHeight]
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hκ₀
    rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    exact h₁.trans hlo
  · rw [Real.rpow_add hn, Real.rpow_add_one hn.ne', Real.rpow_add hn] at h₂
    refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans ?_
    linarith
  · rw [mul_inv_le_iff₀ (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    rw [Real.rpow_add hn, Real.rpow_add_one hn.ne', Real.rpow_add hn] at h₃
    linarith

/-- Index all admissible data so that the threshold is uniform in the underlying space. -/
@[blueprint "def:edge-diagonal-index"
  (title := /-- Family for the diagonal law -/)
  (statement := /-- For fixed $A,\kappa$ take all positive dimensions, times of \cref{def:edge-time}, regular saddles of \cref{def:regular-saddle} and Gaussian ensembles of \cref{def:gaussian-ensemble-beta}. -/)]
private structure DiagonalIndex.{v} (A κ : ℝ) where
  /-- Matrix dimension. -/
  N : ℕ
  /-- The normalized trace is taken in positive dimension. -/
  pos : 0 < N
  /-- Diagonal deformation. -/
  V : Fin N → ℝ
  /-- Variance parameter. -/
  t : ℝ
  /-- Critical point. -/
  ξ : ℝ
  /-- Critical value. -/
  E : ℝ
  /-- Symmetry parameter. -/
  β : ℝ
  /-- Sample space. -/
  Ω : Type v
  [measurable : MeasurableSpace Ω]
  /-- Probability measure. -/
  P : Measure Ω
  /-- Unscaled Gaussian matrix. -/
  U : Ω → Matrix (Fin N) (Fin N) ℂ
  /-- Time lies in the prescribed range. -/
  time : IsEdgeTime N κ t
  /-- The critical point is regular. -/
  saddle : IsRegularSaddle V t ξ E A
  /-- The noise is GOE or GUE. -/
  ensemble : IsGaussianEnsemble U P β

attribute [local instance] DiagonalIndex.measurable

/-- **Diagonal law at a regular edge.** One event controls both the scalar shift and
all diagonal entries at the critical energy. -/
@[blueprint "thm:edge-diagonal-law"
  (title := /-- Diagonal law at a regular edge -/)
  (statement := /-- Fix $A,\kappa\ge1$ and $D>0$. For all sufficiently large $N$, take a regular saddle with constant $A$ as in \cref{def:regular-saddle} at a time of \cref{def:edge-time}. Put $H=\operatorname{diag}V+\sqrt t U$ with $U$ as in \cref{def:gaussian-ensemble-beta}, $z=E+i\eta$ at the height of \cref{def:edge-height}, and $d_k=\xi-V_k$. Write $G,g$ for the Green function and its normalized trace, \cref{def:green-function,def:green-trace}. Outside probability at most $N^{-D}$ we have $|z+tg-\xi|\le Lt\sqrt\eta$ and $|G_{kk}+1/d_k|\le Lt\sqrt\eta/d_k^2$ for all $k$, with a uniform $L>0$. -/)
  (proof := /-- Use \cref{lem:edge-diagonal-family} on the entire family of \cref{def:edge-diagonal-index}. The scale conditions follow from \cref{lem:edge-diagonal-powers} with $\varepsilon=1/300$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_edge_green_le.{v} (A κ D : ℝ)
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hD : 0 < D) :
    ∃ L : ℝ, 0 < L ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} {V : Fin N → ℝ} {t ξ E β : ℝ}
      {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin N) (Fin N) ℂ},
      N₀ ≤ N → IsEdgeTime N κ t → IsRegularSaddle V t ξ E A → IsGaussianEnsemble U P β →
      let η := edgeHeight N
      let z := (E : ℂ) + η * Complex.I
      let H := fun ω ↦ diagonal (fun k ↦ (V k : ℂ)) + √t • U ω
      P {ω | ‖z + t * greenTrace (H ω) z - ξ‖ ≤ L * t * √η ∧
        ∀ k, ‖greenFunction (H ω) z k k + ((ξ - V k : ℝ) : ℂ)⁻¹‖ ≤
          L * t * √η / (ξ - V k) ^ 2}ᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  let I := DiagonalIndex.{v} A κ
  have hn (i : I) : (0 : ℝ) < i.N := by exact_mod_cast i.pos
  have ht (i : I) : 0 < i.t :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos (hn i) _).trans_le i.time.1) (by linarith)
  have hη (i : I) : 0 < edgeHeight i.N := Real.rpow_pos_of_pos (hn i) _
  have hscale := eventually_diagonal_scales A hκ (show (1 / 300 : ℝ) < 1 / 150 by norm_num)
    (fun i : I ↦ i.time)
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_diagonal hA (by norm_num : (0 : ℝ) < 1 / 300)
    (fun i : I ↦ i.pos) ht hη (fun i ↦ i.saddle) (fun i ↦ i.ensemble) hscale D hD
  refine ⟨16 * A, by positivity, max 1 N₀, ?_⟩
  intro N V t ξ E β Ω m P U hN htime hs hU
  exact h ⟨N, (le_max_left _ _).trans hN, V, t, ξ, E, β, Ω, P, U, htime, hs, hU⟩
    ((le_max_right _ _).trans hN)

end RandomMatrix

end
