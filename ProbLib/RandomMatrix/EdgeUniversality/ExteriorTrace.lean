/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Analysis.Stieltjes.ExteriorReal
import ProbLib.Probability.IntervalGrid
import ProbLib.RandomMatrix.EdgeUniversality.ExteriorLaw
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Exterior trace at the saddle scale

A simultaneous bound on real reciprocal sums allows evaluation at a random critical point.
We raise each grid test by $N^{-13/20}$ and use the linear law. The real part gains
a factor of the height over the gap when we return to the real axis.

## Main statements

* RandomMatrix.exists_forall_measure_exterior_trace_le controls the whole trial window.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

universe u v

/-- Integration against the empirical measure uses the decreasing labels with multiplicity. -/
-- leanbrowse: supporting = conversion to ordered eigenvalues
@[blueprint "lem:matching-sorted-integral"
  (title := /-- Integrals in decreasing order -/)
  (statement := /-- For a Hermitian matrix and any real function $f$, the empirical integral equals $N^{-1}\sum_k f(\lambda_k)$ in decreasing order. -/)
  (proof := /-- Reindex \cref{prop:empirical-integral} using \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
private theorem integral_sorted {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∫ y, f y ∂hM.empiricalSpectralMeasure = (Fintype.card n : ℝ)⁻¹ *
      ∑ k, f (M.sortedEigenvalues k) := by
  rw [hM.integral_empiricalSpectralMeasure, smul_eq_mul, hM.sortedEigenvalues_eq]
  exact congrArg (_ * ·) (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k ↦ f (hM.eigenvalues₀ k)))

/-! ### Lowering a test point -/

/-- The imaginary part of the empirical transform needs only the same error as its real part. -/
@[blueprint "lem:edge-real-trial"
  (title := /-- Real exterior test -/)
  (statement := /-- Let $N,L\ge1$, $\delta>0$, $g=N^{-3/5}/(2L)$, $z=w+iN^{-13/20}$ and $|x-w|\le N^{-2}$. Suppose two probability measures lie below $w-g\le x-g$, their transforms at $z$ differ by at most $N^{\delta-2/5}$ and the second has imaginary part at most $N^{\delta-7/20}$. Their reciprocal integrals at $x$ differ by at most $(2(2L)^2+6L+1)N^{\delta-2/5}$. -/)
  (proof := /-- Use \cref{lem:raised-exterior-real} twice. The first imaginary part is at most twice the bound for the second. -/)
  (latexEnv := "lemma")]
private theorem real_trial_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {N L δ x w : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hδ : 0 < δ) (hw : w ≤ x)
    (hx : x - w ≤ (N ^ 2)⁻¹)
    (hμ : ∀ᵐ y ∂μ, N ^ (-3 / 5 : ℝ) / (2 * L) ≤ w - y)
    (hν : ∀ᵐ y ∂ν, N ^ (-3 / 5 : ℝ) / (2 * L) ≤ w - y) :
    let z : ℂ := w + (N ^ (-13 / 20 : ℝ) : ℝ) * Complex.I
    (resolventTransform ν z).im ≤ N ^ (δ - 7 / 20) →
    ‖resolventTransform μ z - resolventTransform ν z‖ ≤ N ^ (δ - 2 / 5) →
    |(∫ y, 1 / (x - y) ∂μ) - ∫ y, 1 / (x - y) ∂ν| ≤
      (2 * (2 * L) ^ 2 + 6 * L + 1) * N ^ (δ - 2 / 5) := by
  intro z hv he
  have hn : 0 < N := by linarith
  let g := N ^ (-3 / 5 : ℝ) / (2 * L)
  let η := N ^ (-13 / 20 : ℝ)
  have hg : 0 < g := by unfold g; positivity
  have hη : 0 < η := by unfold η; positivity
  have hmesh : |x - w| / g ^ 2 ≤ (2 * L) ^ 2 * N ^ (δ - 2 / 5) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw)]
    refine (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans ?_
    calc
      _ = (2 * L) ^ 2 * N ^ (-4 / 5 : ℝ) := by
        unfold g
        rw [div_pow, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_two N,
          ← Real.rpow_neg hn.le, div_div_eq_mul_div, mul_comm, mul_div_assoc,
          ← Real.rpow_sub hn]
        push_cast
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)
  have hscale : η / g * N ^ (δ - 7 / 20) = 2 * L * N ^ (δ - 2 / 5) := by
    unfold η g
    rw [div_div_eq_mul_div, mul_comm (N ^ (-13 / 20 : ℝ)), mul_div_assoc,
      ← Real.rpow_sub hn, mul_assoc,
      ← Real.rpow_add hn]
    ring_nf
  have h₁ := abs_integral_one_div_add_re_le hη hg
    (hμ.mono fun y hy ↦ hy.trans (sub_le_sub hw le_rfl)) hμ
  have h₂ := abs_integral_one_div_add_re_le hη hg
    (hν.mono fun y hy ↦ hy.trans (sub_le_sub hw le_rfl)) hν
  have hi := (Complex.im_le_norm _).trans he
  have hr := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_im] at hi
  rw [Complex.sub_re, abs_le] at hr
  have hu : (resolventTransform μ z).im ≤ 2 * N ^ (δ - 7 / 20) := by
    linarith [Real.rpow_le_rpow_of_exponent_le hN (by linarith : δ - 2 / 5 ≤ δ - 7 / 20)]
  have h₃ := h₁.trans (add_le_add hmesh (mul_le_mul_of_nonneg_left hu (by positivity)))
  have h₄ := h₂.trans (add_le_add hmesh (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith

/-! ### Uniform trace estimate -/

/-- **Exterior trace.** The bound holds at every trial in the window, including random ones. -/
@[blueprint "thm:edge-exterior-trace"
  (title := /-- Uniform exterior trace -/)
  (statement := /-- Fix $C,\Phi$, $p,\epsilon,D>0$, $L\ge1$ and moments. Under \cref{def:primitive-wigner-type,def:edge-bound} with length one, for all large $N$ except with probability $N^{-D}$, the empirical and deterministic integrals of $(x-y)^{-1}$ differ by at most $N^{\epsilon-2/5}$ whenever $N^{-3/5}/L\le x-b\le LN^{-3/5}$. -/)
  (proof := /-- Use \cref{lem:certified-edge-location,lem:primitive-wigner-variance-profile,lem:edge-exterior-law,lem:interval-grid-tests} at $a=7/20,q=3/10$. Intersect with \cref{lem:certified-edge-exclusion} by \cref{lem:two-power-exceptions}. Use \cref{thm:edge-bound-iff,lem:empirical-ae,lem:sorted-eigenvalues-hermitian,lem:edge-real-trial,lem:matching-sorted-integral,lem:smaller-power-negligible}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_exterior_trace_le (C p Φ L ε D : ℝ) (hp : 0 < p) (hL : 1 ≤ L)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω]
      {P : Measure Ω} {H : Ω → Matrix n n ℂ} {b : ℝ},
      IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) b Φ →
      N₀ ≤ Fintype.card n →
      let N : ℝ := Fintype.card n
      let d := N ^ (-3 / 5 : ℝ)
      P {ω | ∀ x : ℝ, x - b ∈ Set.Icc (d / L) (L * d) →
        |N⁻¹ * ∑ k, 1 / (x - (H ω).sortedEigenvalues k) -
          ∫ y, 1 / (x - y) ∂densityOfStates (varianceMatrix H P)| ≤ N ^ (ε - 2 / 5)}ᶜ ≤
        ENNReal.ofReal (N ^ (-D)) := by
  obtain ⟨N₁, law⟩ := exists_forall_measure_exterior_law_le.{u,v} C p Φ (2 * √C + L) L
    (7 / 20) (3 / 10) (ε / 2) (D + 1 + 4) hp hL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (half_pos hε) (by positivity) μ
  obtain ⟨N₂, top⟩ := exists_forall_measure_sortedEigenvalues_le_of_edgeBound.{u,v}
    C p Φ (1 / 30) (D + 1) hp (by norm_num) (by positivity) μ
  obtain ⟨N₃, large⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop L).and ((Real.eventually_mul_rpow_le
      (by norm_num : (1 : ℝ) / 30 - 2 / 3 < -3 / 5) (2 * L)).and
        (Real.eventually_mul_rpow_le (by linarith : ε / 2 - 2 / 5 < ε - 2 / 5)
          (2 * (2 * L) ^ 2 + 6 * L + 1)))))
  refine ⟨(N₁ ⊔ N₂) ⊔ (N₃ ⊔ 2), ?_⟩
  intro n Ω _ _ _ _ _ P H b hH hb hN N d
  simp only [sup_le_iff] at hN
  have h2 : 2 ≤ N := by unfold N; exact_mod_cast hN.2.2
  have hn : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have h1 : 1 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have hl : 0 < L := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hdL : d / L ≤ L * d := (div_le_self hd.le hL).trans (le_mul_of_one_le_left hd.le hL)
  obtain ⟨hLN, hgap, hscale⟩ := large _ hN.2.1
  have hgap' : N ^ (1 / 30 - 2 / 3 : ℝ) ≤ d / (2 * L) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hgap)
  let σ := densityOfStates (varianceMatrix H P)
  let ν (ω : Ω) := (hH.isWignerType.isHermitian ω).empiricalSpectralMeasure
  let z (w : ℝ) : ℂ := w + (N ^ (-13 / 20 : ℝ) : ℝ) * Complex.I
  let T (w : ℝ) := {ω | (resolventTransform σ (z w)).im ≤ N ^ (ε / 2 - 7 / 20) ∧
    ‖resolventTransform (ν ω) (z w) - resolventTransform σ (z w)‖ ≤ N ^ (ε / 2 - 2 / 5)}
  have tests (w : ℝ) (hw : w ∈ Set.Icc (b + d / L) (b + L * d)) :
      P (T w)ᶜ ≤ ENNReal.ofReal (N ^ (-(D + 1 + 4))) := by
    have hbw : b < w := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hw.1
    have hw' : |w| ≤ 2 * √C + L := by
      obtain ⟨hlb, hub⟩ := abs_le.mp (hb.abs_le hH.isVarianceProfile)
      rw [abs_le]
      constructor <;> nlinarith [hw.2]
    have hsq : N ^ (-(3 / 10) : ℝ) / L ≤ √(w - b) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, ← Real.rpow_mul_natCast h0.le,
        show (-(3 / 10) : ℝ) * ↑(2 : ℕ) = -3 / 5 by norm_num]
      exact (div_le_div_of_nonneg_left hd.le hl (by nlinarith : L ≤ L ^ 2)).trans
        (by linarith [hw.1])
    have h := law hH hb hN.1.1 hw' hbw hsq
    dsimp only at h
    rw [show (7 : ℝ) / 20 - 1 = -13 / 20 by norm_num,
      show ε / 2 + 7 / 20 + 3 / 10 - 1 = ε / 2 - 7 / 20 by ring,
      show ε / 2 + 3 / 10 - 2 * (7 / 20) = ε / 2 - 2 / 5 by ring] at h
    exact h
  have hlen : b + L * d - (b + d / L) ≤ N := by
    change L ≤ N at hLN
    linarith [mul_le_of_le_one_right hl.le hd1, div_pos hd hl]
  have grid := measure_compl_bracket_le (D := D + 1) h2 (by linarith) hlen tests
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_inter_le_rpow h2 (top hH hb hN.1.2) grid)
  rintro ω ⟨htop, hgrid⟩ x ⟨hx, hx'⟩
  obtain ⟨w, hw, y, -, hwx, hxy, hy, ⟨hv, he⟩, -⟩ := hgrid x ⟨by linarith, by linarith⟩
  have hhalf : d / L = d / (2 * L) + d / (2 * L) := by ring
  have hν : ∀ᵐ y ∂ν ω, d / (2 * L) ≤ w - y := by
    rw [(hH.isWignerType.isHermitian ω).ae_empiricalSpectralMeasure_iff]
    rw [Set.mem_ofPred_eq, (hH.isWignerType.isHermitian ω).sortedEigenvalues_eq] at htop
    intro i
    have hi := htop ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    change (hH.isWignerType.isHermitian ω).eigenvalues i ≤ b + N ^ (1 / 30 - 2 / 3 : ℝ) at hi
    linarith [hw.1]
  have hσ : ∀ᵐ y ∂σ, d / (2 * L) ≤ w - y := by
    filter_upwards [Measure.support_mem_ae] with y hy'
    linarith [hw.1, ((edgeBound_iff hH.isVarianceProfile).mp hb).1.2 hy', div_pos hd hl]
  have h := real_trial_le h1 hL (half_pos hε) hwx ((sub_le_sub hxy le_rfl).trans hy)
    hν hσ hv he
  unfold ν at h
  rw [integral_sorted] at h
  exact h.trans hscale

end RandomMatrix

end
