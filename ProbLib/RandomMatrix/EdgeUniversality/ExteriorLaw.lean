/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.EdgeBound
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.IntervalGrid
import ProbLib.QVE.RightEdge.Estimates
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.Counting
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# The averaged law to the right of the spectrum

At height $N^{a-1}$ the linear law applies when the square root of the gap exceeds
$N^{-q}/L$ with $q<a$. We use the same estimate to exclude outliers and to evaluate
the exterior trace at the scale of the Gaussian addition.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

universe u v

/-! ### Error scales -/

/-- The gap makes the linear denominator large and bounds the deterministic imaginary part. -/
@[blueprint "lem:edge-linear-powers"
  (title := /-- Linear scale at a power height -/)
  (statement := /-- Let $N,A,L\ge1$, $2a+q\le1$, $B=AL$, $X=N^a$ and $\eta=N^{a-1}$. If $N^{-q}/L\le s\le A T$, $V\le A\eta/s$ and $BN^\alpha\le N^{a-q}$, then $V\le BN^{a+q-1}$, $TX\ge N^\alpha$ and the error in \cref{def:cubic-linear-error-size} is at most $B(B+1)N^{q-2a}$. -/)
  (proof := /-- Use $T\ge N^{-q}/B$ and $V\le B/X$. -/)
  (latexEnv := "lemma")]
private theorem linear_powers {N A L a q α V T s : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (ha : 2 * a + q ≤ 1) (hlarge : A * L * N ^ α ≤ N ^ (a - q))
    (hs : N ^ (-q) / L ≤ s) (hV : V ≤ A * N ^ (a - 1) / s) (hT : s ≤ A * T) :
    V ≤ A * L * N ^ (a + q - 1) ∧ N ^ α ≤ T * N ^ a ∧
      CubicEquation.linearErrorSize (N ^ a) V T ≤ A * L * (A * L + 1) * N ^ (q - 2 * a) := by
  have hn : 0 < N := by linarith
  have hB : 0 < A * L := by positivity
  have hgap : N ^ (-q) / (A * L) ≤ T := by
    rw [div_mul_eq_div_div_swap, div_le_iff₀ (by positivity), mul_comm T]
    exact hs.trans hT
  have hV' : V ≤ A * L * N ^ (a + q - 1) := by
    refine hV.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq ?_)
    rw [show a + q - 1 = a - 1 - -q by ring, Real.rpow_sub hn (a - 1) (-q)]
    field_simp
  refine ⟨hV', ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hB, mul_comm, ← Real.rpow_add hn,
      show -q + a = a - q by ring]
    exact hlarge
  have hv := hV'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith : a + q - 1 ≤ -a)) hB.le)
  have ht := lt_of_lt_of_le (by positivity : 0 < N ^ (-q) / (A * L)) hgap
  rw [CubicEquation.linearErrorSize, div_le_iff₀ ht]
  refine (add_le_add_left (div_le_div_of_nonneg_right hv (by positivity)) _).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hgap (by positivity)))
  rw [show q - 2 * a = q - (a + a) by ring, Real.rpow_sub hn, Real.rpow_add hn,
    Real.rpow_neg hn.le, Real.rpow_neg hn.le]
  field_simp

/-- The pointwise exterior law controls both imaginary part and trace error. -/
-- leanbrowse: supporting = exterior tests
@[blueprint "lem:edge-exterior-law"
  (title := /-- Averaged exterior law -/)
  (statement := /-- Fix $C,\Phi,R$, $p,\epsilon,D>0$, $L\ge1$, $0<a\le1$, $q<a$, $2a+q\le1$ and moment bounds. For large $N$ under \cref{def:primitive-wigner-type,def:edge-bound} at $b$ with primitivity length one, take $|x|\le R$, $x>b$, $\sqrt{x-b}\ge N^{-q}/L$, $z=x+iN^{a-1}$. Except with probability $N^{-D}$ the imaginary part of the deterministic transform is at most $N^{\epsilon+a+q-1}$ and the empirical transform differs by at most $N^{\epsilon+q-2a}$. -/)
  (proof := /-- Apply the edge estimates and the linear law with unit weights using \cref{lem:primitive-wigner-variance-profile,lem:edge-linear-powers,lem:smaller-power-negligible}. Identify transforms by \cref{lem:trace-difference-average,lem:green-trace-stieltjes,thm:density-of-states-transform,lem:matrix-average-im-integral}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_measure_exterior_law_le (C p Φ R L a q ε D : ℝ) (hp : 0 < p)
    (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) (hq : q < a) (hs : 2 * a + q ≤ 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {b x : ℝ} (hH : IsPrimitiveWignerType H P C p 1 μ), EdgeBound (varianceMatrix H P) b Φ →
      N₀ ≤ Fintype.card n → |x| ≤ R → b < x → (Fintype.card n : ℝ) ^ (-q) / L ≤ √(x - b) →
      let N : ℝ := Fintype.card n
      let z : ℂ := x + (N ^ (a - 1) : ℝ) * Complex.I
      let m := resolventTransform (densityOfStates (varianceMatrix H P)) z
      P {ω | m.im ≤ N ^ (ε + a + q - 1) ∧
        ‖resolventTransform (hH.isWignerType.isHermitian ω).empiricalSpectralMeasure z - m‖ ≤
          N ^ (ε + q - 2 * a)}ᶜ ≤ ENNReal.ofReal (N ^ (-D)) := by
  obtain ⟨A, d, hA, hd, edge⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  let α := min a ((a - q) / 2)
  have hα : 0 < α := lt_min ha (half_pos (sub_pos.mpr hq))
  obtain ⟨N₁, law⟩ := exists_forall_localLaw_linear.{u,v} C p (Φ + 1) (R + 1) 1 hα hα
    (half_pos hε) hD μ
  obtain ⟨N₂, powers⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    ((Real.eventually_mul_rpow_le (by linarith [show α ≤ (a - q) / 2 from min_le_right _ _] :
      α < a - q) (A * L)).and (((tendsto_rpow_atTop hε).eventually_ge_atTop (A * L)).and
        ((tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop (A * L * (A * L + 1))))))
  refine ⟨N₁ ⊔ N₂ ⊔ 1, ?_⟩
  intro n Ω _ _ _ _ _ P H b x hH hb hN hx hbx hgap N z m
  simp only [sup_le_iff] at hN
  have hn : Nonempty n := Fintype.card_pos_iff.mp hN.2
  have h1 : 1 ≤ N := by unfold N; exact_mod_cast hN.2
  have h0 : 0 < N := by linarith
  obtain ⟨hlarge, hV, hE⟩ := powers _ hN.1.2
  have zi : z.im = N ^ (a - 1) := by simp [z]
  have zr : z.re = x := by simp [z]
  have hz : 0 < z.im := zi.symm ▸ (by positivity : 0 < N ^ (a - 1))
  have hR : ‖z‖ ≤ R + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact add_le_add hx (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
  obtain ⟨bound, -, -, scales⟩ := edge hH.isVarianceProfile hb
  have hleft : b - d ≤ z.re := by linarith
  obtain ⟨hv, ht⟩ := (scales z hleft hz).2.2 (by linarith)
  rw [zr, zi] at hv
  rw [zr] at ht
  obtain ⟨hv', hT, he⟩ := linear_powers h1 hA hL hs hlarge hgap hv ht
  have hX : N * z.im = N ^ a := by rw [zi, Real.rpow_sub h0, Real.rpow_one]; field_simp
  have hy : N ^ (-1 + α) ≤ z.im := by
    rw [zi]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [show α ≤ a from min_le_left _ _])
  rw [← hX] at hT he
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (law hH hN.1.1 (fun w hw ↦ bound w ((Set.mem_singleton_iff.mp hw).symm ▸ hleft)) hy hR hT
      (y := fun _ ↦ 1) (by simp))
  intro ω hω
  constructor
  · have him : m.im = averageIm (varianceMatrix H P) z := by
      unfold m
      rw [QVE.resolventTransform_densityOfStates measurable_zero _ hz, averageIm_eq_integral _ hz]
      exact (integral_im (𝕜 := ℂ) .of_finite).symm
    rw [him, show ε + a + q - 1 = ε + (a + q - 1) by ring, Real.rpow_add h0]
    exact hv'.trans (mul_le_mul_of_nonneg_right hV (by positivity))
  have h := hω.2
  simp only [one_mul] at h
  unfold m
  rw [← greenTrace_eq_resolventTransform (hH.isWignerType.isHermitian ω) hz.ne',
    greenTrace_sub_resolventTransform_eq _ _ hz]
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [show ε + q - 2 * a = ε / 2 + (ε / 2 + (q - 2 * a)) by ring, Real.rpow_add h0,
    Real.rpow_add h0 (ε / 2) (q - 2 * a)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (by positivity)) (by positivity)

/-! ### Exclusion above the edge -/

/-- The row sum bound confines the certified edge. -/
-- leanbrowse: supporting = spectral cutoff
@[blueprint "lem:certified-edge-location"
  (title := /-- Location of a certified edge -/)
  (statement := /-- In positive dimension \cref{def:variance-profile,def:edge-bound} with length one imply $|b|\le2\sqrt C$. -/)
  (proof := /-- Combine \cref{thm:edge-bound-iff,lem:flat-row-sum,lem:matrix-density-of-states-support}. -/)
  (latexEnv := "lemma")]
theorem EdgeBound.abs_le {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {b C p Φ : ℝ}
    (hb : EdgeBound s b Φ) (hs : IsVarianceProfile s C p 1) : |b| ≤ 2 * √C :=
  _root_.abs_le.mpr (Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.mpr (densityOfStates_compl_Icc_of_sum_le hs.nonneg hs.isFlat.sum_le))
      ((edgeBound_iff hs).mp hb).1.1)

/-- At the exclusion height the empirical trace forces the integer count below one. -/
@[blueprint "lem:exterior-empty-ball"
  (title := /-- Empty exterior test interval -/)
  (statement := /-- For a nonempty Hermitian matrix let $\eta=N^{1/3-1}$. If the empirical imaginary transform at $x+i\eta$ is at most $2N^{-1/3-r}$ with $4<N^r$, then no eigenvalue lies within $\eta$ of $x$. -/)
  (proof := /-- Apply \cref{prop:eigenvalue-count-stieltjes,lem:eigenvalue-count-ordered,lem:sorted-eigenvalues-hermitian} and use integrality. -/)
  (latexEnv := "lemma")]
private theorem empty_ball_of_im_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {x r : ℝ} (hr : 4 < (Fintype.card n : ℝ) ^ r)
    (hm : (resolventTransform hM.empiricalSpectralMeasure
      (x + ((Fintype.card n : ℝ) ^ (1 / 3 - 1 : ℝ) : ℝ) * Complex.I)).im ≤
        2 * (Fintype.card n : ℝ) ^ (-(1 / 3) - r)) :
    ∀ k, M.sortedEigenvalues k ∉
      Metric.closedBall x ((Fintype.card n : ℝ) ^ (1 / 3 - 1 : ℝ)) := by
  classical
  let N : ℝ := Fintype.card n
  have hn : 0 < N := by unfold N; positivity
  let η := N ^ (1 / 3 - 1 : ℝ)
  have he : 2 * N * η * (2 * N ^ (-(1 / 3) - r)) < 1 := by
    unfold η
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_sub hn, Real.rpow_neg hn.le]
    field_simp
    linarith
  have h := ((hM.eigenvalueCount_closedBall_le_resolventTransform x
    (by unfold η; positivity : 0 < η)).trans (mul_le_mul_of_nonneg_left hm
      (by positivity))).trans_lt he
  have hz := Nat.lt_one_iff.mp (show hM.eigenvalueCount (Metric.closedBall x η) < 1 by
    exact_mod_cast h)
  rw [hM.eigenvalueCount_eq_card_filter₀, Finset.card_eq_zero] at hz
  rw [hM.sortedEigenvalues_eq]
  exact fun k hk ↦ (Finset.notMem_empty k) (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- No label exceeds the certified edge by more than the extreme spacing with a small loss. -/
-- leanbrowse: supporting = exclusion above the certified edge
@[blueprint "lem:certified-edge-exclusion"
  (title := /-- Exclusion above the edge -/)
  (statement := /-- For fixed $C,\Phi$, $p,\epsilon,D>0$ and moment bounds, under \cref{def:primitive-wigner-type,def:edge-bound} with length one, all labels are at most $b+N^{\epsilon-2/3}$ except with probability $N^{-D}$ for large $N$. -/)
  (proof := /-- Use \cref{lem:edge-exterior-law} at $a=1/3$, $q=1/3-\epsilon/2$. Apply \cref{lem:exterior-empty-ball,lem:interval-grid-tests} up to the cutoff from \cref{lem:certified-edge-location,lem:primitive-wigner-variance-profile,thm:norm-constant,cor:sorted-eigenvalues-norm}. Use \cref{lem:two-power-exceptions}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_measure_sortedEigenvalues_le_of_edgeBound (C p Φ ε D : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {b : ℝ}, IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) b Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ k, (H ω).sortedEigenvalues k ≤ b + (Fintype.card n : ℝ) ^ (ε - 2 / 3)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let B := 2 * √C + 1
  let I := PrimitiveWignerIndex.{u,v} C p 1 μ
  obtain ⟨N₁, norm⟩ := overwhelminglyLikely_norm_le_two_mul_sqrt_add
    (P := fun i : I ↦ i.P) (n := fun i ↦ i.n) (H := fun i ↦ i.H)
    (fun i ↦ i.prop.isWignerType) (fun i ↦ i.prop.isFlat) (fun i ↦ i.prop.moments) one_pos
    (D + 1) (by positivity)
  obtain ⟨N₂, law⟩ := exists_forall_measure_exterior_law_le.{u,v} C p Φ B 1 (1 / 3)
    (1 / 3 - ε / 2) (ε / 4) (D + 1 + 4) hp le_rfl (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by positivity) (by positivity) μ
  obtain ⟨N₃, large⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (2 * B)).and
      ((tendsto_rpow_atTop (by positivity : 0 < ε / 4)).eventually_gt_atTop 4)))
  refine ⟨(N₁ ⊔ N₂) ⊔ (N₃ ⊔ 2), ?_⟩
  intro n Ω _ _ _ _ _ P H b hH hb hN
  simp only [sup_le_iff] at hN
  let N : ℝ := Fintype.card n
  have h2 : 2 ≤ N := by unfold N; exact_mod_cast hN.2.2
  have hn : 0 < N := by linarith
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hB : -B ≤ b := by
    unfold B
    linarith [(abs_le.mp (hb.abs_le hH.isVarianceProfile)).1]
  obtain ⟨hs, hr⟩ := large _ hN.2.1
  let a := b + N ^ (ε - 2 / 3)
  let η := N ^ (1 / 3 - 1 : ℝ)
  have ha : b < a := lt_add_of_pos_right _ (by positivity)
  let T (x : ℝ) := {ω | ∀ k, (H ω).sortedEigenvalues k ∉ Metric.closedBall x η}
  have tests : P {ω | ∀ x ∈ Set.Icc a B, ∃ y ∈ Set.Icc a B,
      y ≤ x ∧ x - y ≤ (N ^ 2)⁻¹ ∧ ω ∈ T y}ᶜ ≤ ENNReal.ofReal (N ^ (-(D + 1))) := by
    by_cases hab : a ≤ B
    · refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
        (measure_compl_bracket_le (T := T) h2 hab (by change 2 * B ≤ N at hs; linarith) ?_)
      · intro ω hω x hx
        obtain ⟨y, hy, z, -, h₁, h₂, h₃, hy', -⟩ := hω x hx
        exact ⟨y, hy, h₁, (sub_le_sub h₂ le_rfl).trans h₃, hy'⟩
      rintro x ⟨hx, hx'⟩
      have hgap : N ^ (-(1 / 3 - ε / 2)) / 1 ≤ √(x - b) := by
        rw [div_one]
        apply Real.le_sqrt_of_sq_le
        rw [← Real.rpow_mul_natCast hn.le, show -(1 / 3 - ε / 2) * ↑(2 : ℕ) = ε - 2 / 3 by
          push_cast; ring]
        unfold a at hx
        linarith
      refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
        (law hH hb hN.1.2 (abs_le.mpr ⟨by linarith, hx'⟩) (ha.trans_le hx) hgap)
      rintro ω ⟨hv, he⟩
      apply empty_ball_of_im_le (hH.isWignerType.isHermitian ω) hr
      rw [show ε / 4 + 1 / 3 + (1 / 3 - ε / 2) - 1 = -(1 / 3) - ε / 4 by ring] at hv
      rw [show ε / 4 + (1 / 3 - ε / 2) - 2 * (1 / 3) = -(1 / 3) - ε / 4 by ring] at he
      have h := (Complex.im_le_norm _).trans he
      rw [Complex.sub_im] at h
      linarith
    simp [Set.Icc_eq_empty_of_lt (not_le.mp hab)]
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_inter_le_rpow h2 (norm ⟨n, Ω, P, H, hH⟩ hN.1.1) tests)
  rintro ω ⟨hm, hω⟩ k
  by_contra! h
  obtain ⟨y, -, hy, hy', htest⟩ := hω _ ⟨h.le, (le_abs_self _).trans
    ((abs_sortedEigenvalues_le_norm _ k).trans hm)⟩
  apply htest k
  rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)]
  refine hy'.trans ?_
  rw [← Real.rpow_two, ← Real.rpow_neg hn.le]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end RandomMatrix

end
