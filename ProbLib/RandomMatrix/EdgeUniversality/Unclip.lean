/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.AffineSpectrum
import ProbLib.Probability.ComparisonBounds
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.EdgeUniversality.Coupling
import ProbLib.RandomMatrix.EdgeUniversality.GaussianReference
import ProbLib.RandomMatrix.EdgeUniversality.Saddle
import ProbLib.RandomMatrix.Model.GaussianSubmatrix
import ProbLib.RandomMatrix.Universality.GapComparison

/-!
# Removing the clip at the Gaussian endpoint

Compare a fixed rigid spectrum with a Gaussian input using the same noise. If a reference
label is well inside the window, a small clipped difference is the true difference.
For larger differences we use the bound on the test. We estimate the probability
of reference labels outside the window using their marginal law.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_deformedSpectrum_sub_le` compares the noisy
  spectrum with a Gaussian ensemble once the input edges and critical values match.

## Tags

random matrix, Gaussian ensemble, edge universality, coupling
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RandomMatrix

variable {N m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {U : Ω → Matrix (Fin N) (Fin N) ℂ} {β : ℝ}

/-! ### Spectra with common labels -/

/-- Ordered eigenvalues of the Hermitian part of a diagonal matrix plus noise,
indexed by the original labels.
For negative `t` the noise vanishes, and for `N = 0` the list is empty. -/
-- leanbrowse: supporting = common label type
@[blueprint "def:edge-deformed-spectrum"
  (title := /-- Spectrum after adding noise -/)
  (statement := /-- For $V\in\mathbb R^N$ take the ordered eigenvalues of the Hermitian part of $\operatorname{diag} V+\sqrt t U$, \cref{def:sorted-eigenvalues}, indexed from zero. For $t<0$ the noise vanishes. -/)]
noncomputable def deformedSpectrum (V : Fin N → ℝ) (t : ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) : ℝ :=
  (diagonal (fun k ↦ (V k : ℂ)) + √t • M).sortedEigenvalues (Fin.cast (Fintype.card_fin N).symm j)

/-- Measurability in the noise for fixed input data. -/
@[blueprint "lem:edge-deformed-measurable"
  (title := /-- Measurability in the noise -/)
  (statement := /-- For measurable $U$, \cref{def:edge-deformed-spectrum} is measurable. -/)
  (proof := /-- Use \cref{lem:perturbed-eigenvalues-measurable} in each coordinate. -/)
  (latexEnv := "lemma")]
private theorem measurable_deformedSpectrum (hU : Measurable U) (V : Fin N → ℝ) (t : ℝ) :
    Measurable fun ω ↦ deformedSpectrum V t (U ω) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Fin.cast (Fintype.card_fin N).symm j)).comp
    ((measurable_sortedEigenvalues_add_smul (diagonal fun k ↦ (V k : ℂ)) √t).comp hU)

/-- For `m ≤ N` the scaled and centred vector depends measurably on the spectrum. -/
-- leanbrowse: supporting = edge tests
@[blueprint "lem:edge-vector-measurable"
  (title := /-- Measurability of the edge vector -/)
  (statement := /-- For $m\le N$ the map in \cref{def:edge-vector} is measurable in its spectrum. -/)
  (proof := /-- Each component is affine. -/)
  (latexEnv := "lemma")]
theorem measurable_edgeVector (hm : m ≤ N) (e γ : ℝ) : Measurable (edgeVector hm e γ) :=
  by
    unfold edgeVector
    fun_prop

/-- For Hermitian noise, translating the input translates all noisy labels by the same amount. -/
@[blueprint "lem:edge-deformed-shift"
  (title := /-- Translation of the noisy labels -/)
  (statement := /-- Adding $b$ to each input adds $b$ to each output of \cref{def:edge-deformed-spectrum} for Hermitian noise. -/)
  (proof := /-- Apply \cref{lem:sorted-eigenvalues-diagonal-shift} to the scaled Hermitian noise. -/)
  (latexEnv := "lemma")]
private theorem deformedSpectrum_add (V : Fin N → ℝ) (t b : ℝ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) (j : Fin N) :
    deformedSpectrum (fun k ↦ V k + b) t M j = deformedSpectrum V t M j + b := by
  exact (hM.smul (star_trivial √t)).sortedEigenvalues_diagonal_add_const V b _

/-- For two Gaussian ensembles of the same class and `t ≥ 0`, integrate a bounded measurable
test first over the noise and then over the initial ensemble. -/
@[blueprint "lem:edge-gaussian-marginal"
  (title := /-- Gaussian marginal of the noisy spectrum -/)
  (statement := /-- Let $U,G$ be Gaussian ensembles of size $N$ in the same class on separate spaces, \cref{def:gaussian-ensemble-beta}. Write $\lambda$ for \cref{def:sorted-eigenvalues}. For bounded measurable $f$, the conditional expectation of $f$ of \cref{def:edge-deformed-spectrum} started at $a\lambda(G)$ is integrable and averages to the expectation at $\sqrt{a^2+t}\lambda(G)$ for $t\ge0$. -/)
  (proof := /-- Reindex $G$ by \cref{lem:gaussian-ensemble-reindex,lem:gaussian-ensemble-hermitian,lem:sorted-eigenvalues-reindex} and use \cref{prop:average-initial-spectrum,lem:sorted-eigenvalues-smul}. -/)
  (latexEnv := "lemma")]
private theorem integral_deformedSpectrum {n Ω' : Type*} [Fintype n] [DecidableEq n]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {G : Ω' → Matrix n n ℂ}
    {U : Ω → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ}
    (hU : IsGaussianEnsemble U P β) (hG : IsGaussianEnsemble G P' β)
    (a : ℝ) {t B : ℝ} (ht : 0 ≤ t) {f : (Fin (Fintype.card n) → ℝ) → ℝ}
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    let J := fun w ↦ ∫ ω, f (deformedSpectrum (a • (G w).sortedEigenvalues) t (U ω)) ∂P
    Integrable J P' ∧
      ∫ w, J w ∂P' = ∫ w, f (√(a ^ 2 + t) • (G w).sortedEigenvalues) ∂P' := by
  let N := Fintype.card n
  let e := (Fintype.equivFin n).symm
  let cs := Fin.cast (Fintype.card_fin N).symm
  have key (w : Ω') (j : Fin N) :
      ((G w).submatrix e e).sortedEigenvalues (cs j) = (G w).sortedEigenvalues j :=
    (hG.isHermitian w).sortedEigenvalues_submatrix_equiv e _
  have h := integral_integral_sortedEigenvalues hU (hG.submatrix_equiv e)
    (Φ := fun v ↦ f fun j ↦ v (cs j))
    (hf.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (cs j))) (fun _ ↦ hB _) a ht
  have diag (w : Ω') : a • diagonal (fun j ↦ ((G w).sortedEigenvalues j : ℂ)) =
      diagonal (fun j ↦ (((a • (G w).sortedEigenvalues) j : ℝ) : ℂ)) := by
    rw [← diagonal_smul]
    congr 1
    ext j
    simp
  unfold cs at key h
  simp only [key, diag, ((hG.isHermitian _).submatrix e).sortedEigenvalues_smul
    (Real.sqrt_nonneg _)] at h
  exact h

/-! ### Removing the clip -/

/-- Near an interior value a clipped difference is the true difference. -/
@[blueprint "lem:clip-interior"
  (title := /-- An interior reference label -/)
  (statement := /-- Let $T$ clip to $[-h,h]$. If $|y|\le h/2$ and $|T(x)-T(y)|\le r<h/4$, then $|x-y|\le r$. -/)
  (proof := /-- The clipped value of $x$ is strictly between the endpoints. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_clip {x y h r : ℝ} (hy : |y| ≤ h / 2) (hr : r < h / 4)
    (hd : |max (-h) (min h x) - max (-h) (min h y)| ≤ r) : |x - y| ≤ r := by
  have h₀ : 0 ≤ h := by linarith [abs_nonneg y]
  rw [abs_le] at hy
  rw [min_eq_right (by linarith : y ≤ h), max_eq_right (by linarith : -h ≤ y)] at hd
  rcases le_total x h with hx | hx
  · rw [min_eq_right hx] at hd
    rcases le_total (-h) x with hx' | hx'
    · rwa [max_eq_right hx'] at hd
    · rw [max_eq_left hx', abs_le] at hd
      linarith
  · rw [min_eq_left hx, max_eq_right (by linarith : -h ≤ h), abs_le] at hd
    linarith

/-- The cost of removing a clip, including both centering errors and the reference scale. -/
@[blueprint "lem:edge-test-unclip"
  (title := /-- Test bound from clipped labels -/)
  (statement := /-- Let $m\le N$ and $x,y,z\in\mathbb R^N$. Let $S=N^{2/3}$, $0<\gamma\le A$, $Sh\ge1$ and $0\le q\le h/4$. Suppose the centers $E,E'$ are within $q$ of $e,e'$. On the first $m$ labels suppose $|y-e'|\le h/4$, $|\gamma(y-e')-(z-2)|\le q$, and $|T(x-E)-T(y-E')|\le r$ for $r\ge0$ and clipping $T$ to $[-h,h]$. Then the absolute difference of test values for $x$ at $(e,\gamma)$ and $z$ at $(2,1)$ in \cref{def:edge-vector} is bounded by $(K+B)(3A+10)S(r+q)$ for a $K$-Lipschitz test bounded by $B$. -/)
  (proof := /-- For $r<h/4$ use \cref{lem:clip-interior} and the maximum norm. Otherwise $2B\le8BSr$. -/)
  (latexEnv := "lemma")]
private theorem edge_test_unclip {x y z : Fin N → ℝ} {e e' E E' h q r γ A B : ℝ}
    (hm : m ≤ N) {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hB : ∀ v, |F v| ≤ B) (hγ : 0 < γ) (hA : γ ≤ A)
    (hh : 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * h) (hq : 0 ≤ q) (hqh : q ≤ h / 4)
    (he : |E - e| ≤ q) (he' : |E' - e'| ≤ q) (hr : 0 ≤ r)
    (hy : ∀ j : Fin m, let k := Fin.castLE hm j
      |y k - e'| ≤ h / 4 ∧ |γ * (y k - e') - (z k - 2)| ≤ q)
    (hd : ∀ j : Fin m, let k := Fin.castLE hm j
      |max (-h) (min h (x k - E)) - max (-h) (min h (y k - E'))| ≤ r) :
    |F (edgeVector hm e γ x) - F (edgeVector hm 2 1 z)| ≤
      (K + B) * ((3 * A + 10) * (N : ℝ) ^ (2 / 3 : ℝ)) * (r + q) := by
  let S := (N : ℝ) ^ (2 / 3 : ℝ)
  have hS : 0 ≤ S := by unfold S; positivity
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hA₀ := hγ.trans_le hA
  rw [mul_assoc ((K : ℝ) + B)]
  by_cases hsmall : r < h / 4
  · rw [← Real.dist_eq]
    refine (hF.dist_le_mul _ _).trans (mul_le_mul (by linarith) ?_ dist_nonneg (by positivity))
    refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
    let k := Fin.castLE hm j
    obtain ⟨h₁, h₂⟩ := hy j
    have hloc : |y k - E'| ≤ h / 2 := by
      rw [abs_le] at h₁ he' ⊢
      constructor <;> linarith
    have hdiff := abs_sub_le_of_clip hloc hsmall (hd j)
    have hxy : |(x k - e) - (y k - e')| ≤ r + 2 * q := by
      rw [abs_le] at he he' hdiff ⊢
      constructor <;> linarith
    rw [Real.dist_eq]
    change |γ * S * (x k - e) - 1 * S * (z k - 2)| ≤ (3 * A + 10) * S * (r + q)
    rw [show γ * S * (x k - e) - 1 * S * (z k - 2) =
        S * (γ * ((x k - e) - (y k - e')) + (γ * (y k - e') - (z k - 2))) by ring,
      abs_mul, abs_of_nonneg hS, mul_comm _ S, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hS
    rw [abs_mul, abs_of_pos hγ]
    have h₃ := mul_le_mul hA hxy (abs_nonneg _) hA₀.le
    nlinarith only [h₃, h₂, mul_nonneg hA₀.le hr, mul_nonneg hA₀.le hq, hr, hq]
  · have hlarge : 2 ≤ (3 * A + 10) * S * (r + q) := by
      have h₁ : 1 ≤ 4 * (S * (r + q)) := hh.trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) hS)
      nlinarith only [h₁, mul_nonneg hA₀.le (mul_nonneg hS (add_nonneg hr hq))]
    exact (abs_sub _ _).trans ((add_le_add (hB _) (hB _)).trans
      (by rw [← mul_two]; exact mul_le_mul (by simp) hlarge (by norm_num) (by positivity)))

/-- Each clipped coordinate is integrable under GOE or GUE noise. -/
@[blueprint "lem:edge-clip-integrable"
  (title := /-- Integrability of clipped labels -/)
  (statement := /-- For $U$ as in \cref{def:gaussian-ensemble-beta}, each coordinate of \cref{def:clipped-edge} is integrable. -/)
  (proof := /-- Use \cref{lem:perturbed-eigenvalues-measurable,lem:gaussian-ensemble-measurable}. The bound in \cref{def:clipped-edge,def:edge-height} is integrable by \cref{lem:gaussian-ensemble-probability}. -/)
  (latexEnv := "lemma")]
private theorem integrable_clip (hU : IsGaussianEnsemble U P β) (V : Fin N → ℝ) (t E : ℝ)
    (j : Fin (Fintype.card (Fin N))) :
    Integrable (fun ω ↦ clippedEdge V t E (U ω) j) P := by
  have := hU.isProbabilityMeasure
  have hm := (measurable_pi_apply j).comp
    ((measurable_sortedEigenvalues_add_smul (diagonal fun i ↦ (V i : ℂ)) √t).comp hU.measurable)
  have hη : 0 ≤ edgeHeight N := by unfold edgeHeight; positivity
  refine .of_bound (Measurable.aestronglyMeasurable ?_) (edgeHeight N) (.of_forall fun ω ↦ ?_)
  · exact measurable_const.max (measurable_const.min (hm.sub_const E))
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For `m ≤ N`, mean absolute clipped errors at most `q` under common Gaussian ensemble
noise give a simultaneous bound of mean at most `m * q` for the first `m` labels. -/
@[blueprint "lem:edge-clip-sum"
  (title := /-- Clipped differences after alignment -/)
  (statement := /-- Let $m\le N$ and use common noise $U$ from \cref{def:gaussian-ensemble-beta}. Write $C_j(V,E)$ for \cref{def:clipped-edge} at time $t$, with the cut-off \cref{def:edge-height}. Assume $\mathbb E|C_j(V,E)-C_j(W+b,E'+b)|\le q$ for every label $j$. Then a nonnegative integrable $\Delta$ with $\mathbb E\Delta\le mq$ bounds $|C_j(V,E)-C_j(W,E')|$ simultaneously for $j<m$. -/)
  (proof := /-- Sum the first $m$ absolute differences using \cref{lem:edge-clip-integrable}. In \cref{def:edge-deformed-spectrum} the translation cancels by \cref{lem:gaussian-ensemble-hermitian,lem:edge-deformed-shift}. -/)
  (latexEnv := "lemma")]
private theorem exists_clip_bound {V W : Fin N → ℝ} {t E E' b q : ℝ}
    (hU : IsGaussianEnsemble U P β) (hm : m ≤ N)
    (hc : ∀ j, ∫ ω, |clippedEdge V t E (U ω) j -
      clippedEdge (fun k ↦ W k + b) t (E' + b) (U ω) j| ∂P ≤ q) :
    ∃ Δ : Ω → ℝ, Integrable Δ P ∧ (∀ ω, 0 ≤ Δ ω) ∧ (∫ ω, Δ ω ∂P) ≤ m * q ∧
      ∀ ω (j : Fin m), let k := Fin.castLE hm j
        let T := fun x ↦ max (-edgeHeight N) (min (edgeHeight N) x)
        |T (deformedSpectrum V t (U ω) k - E) -
          T (deformedSpectrum W t (U ω) k - E')| ≤ Δ ω := by
  let cs := fun j : Fin m ↦ Fin.cast (Fintype.card_fin N).symm (Fin.castLE hm j)
  let d := fun j ω ↦ |clippedEdge V t E (U ω) (cs j) -
    clippedEdge (fun k ↦ W k + b) t (E' + b) (U ω) (cs j)|
  have hi (j) : Integrable (d j) P :=
    ((integrable_clip hU _ _ _ _).sub (integrable_clip hU _ _ _ _)).abs
  refine ⟨fun ω ↦ ∑ j, d j ω, integrable_finsetSum _ (fun j _ ↦ hi j),
    fun ω ↦ sum_nonneg fun _ _ ↦ abs_nonneg _, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun j _ ↦ hi j)]
    refine (sum_le_sum (s := univ) fun j _ ↦ hc (cs j)).trans_eq ?_
    simp
  · intro ω j k T
    refine le_trans ?_ (single_le_sum (f := fun i ↦ d i ω) (fun i _ ↦ abs_nonneg _) (mem_univ j))
    change _ ≤ |T (deformedSpectrum V t (U ω) k - E) -
      T (deformedSpectrum (fun i ↦ W i + b) t (U ω) k - (E' + b))|
    rw [deformedSpectrum_add W t b (hU.isHermitian ω), add_sub_add_right_eq_sub]

/-! ### Averaging over the noise -/

/-- Under common GOE or GUE noise, pass from mean absolute clipped errors to bounded
Lipschitz tests, charging the exceptional reference outputs separately. -/
@[blueprint "lem:edge-conditional-test"
  (title := /-- Conditional comparison -/)
  (statement := /-- Let $m\le N$ and use common noise $U$ from \cref{def:gaussian-ensemble-beta}. Write $C_j(V,E)$ for \cref{def:clipped-edge} at time $t$, with the cut-off \cref{def:edge-height}. Assume $\mathbb E|C_j(V,E)-C_j(W+b,E'+b)|\le q$ for every label $j$. Let $X,Y$ be the outputs of \cref{def:edge-deformed-spectrum} from $V,W$. For $\eta$ in \cref{def:edge-height}, assume $N^{2/3}\eta\ge1$, $0\le q\le\eta/4$, $|E-e|,|E'-e'|\le q$ and $0<\gamma\le A$. Let $l$ be real and $S$ measurable with $|y_j-e'|\le\eta/4$ and $|\gamma(y_j-e')-(y_j/l-2)|\le q$ for every $y\in S$, $j<m$. For $K$-Lipschitz $F$ with $|F|\le B$, the expectations on \cref{def:edge-vector} for $X$ at $(e,\gamma)$ and $Y/l$ at $(2,1)$ differ by at most $(K+B)(3A+10)N^{2/3}(mq+q)+2B\mathbb P(Y\notin S)$. -/)
  (proof := /-- Integrate \cref{lem:edge-test-unclip} on $Y\in S$ with the bound from \cref{lem:edge-clip-sum}, charging $2B$ elsewhere. Use \cref{lem:gaussian-ensemble-probability,lem:gaussian-ensemble-measurable,lem:edge-deformed-measurable,lem:edge-vector-measurable}. -/)
  (latexEnv := "lemma")]
private theorem conditional_test {V W : Fin N → ℝ} {e e' t E E' b q γ A B l : ℝ}
    (hU : IsGaussianEnsemble U P β) (hm : m ≤ N)
    {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (hB : ∀ v, |F v| ≤ B)
    (hγ : 0 < γ) (hA : γ ≤ A) (hh : 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * edgeHeight N)
    (hq : 0 ≤ q) (hqh : q ≤ edgeHeight N / 4) (he : |E - e| ≤ q) (he' : |E' - e'| ≤ q)
    (hc : ∀ j, ∫ ω, |clippedEdge V t E (U ω) j -
      clippedEdge (fun k ↦ W k + b) t (E' + b) (U ω) j| ∂P ≤ q)
    {S : Set (Fin N → ℝ)} (hS : MeasurableSet S)
    (hgood : ∀ y ∈ S, ∀ j : Fin m, let k := Fin.castLE hm j
      |y k - e'| ≤ edgeHeight N / 4 ∧ |γ * (y k - e') - (y k / l - 2)| ≤ q) :
    let X := fun ω ↦ deformedSpectrum V t (U ω)
    let Y := fun ω ↦ deformedSpectrum W t (U ω)
    |∫ ω, F (edgeVector hm e γ (X ω)) ∂P -
      ∫ ω, F (edgeVector hm 2 1 (fun k ↦ Y ω k / l)) ∂P| ≤
      (K + B) * ((3 * A + 10) * (N : ℝ) ^ (2 / 3 : ℝ)) * (m * q + q) +
      ∫ ω, Sᶜ.indicator (fun _ ↦ 2 * B) (Y ω) ∂P := by
  intro X Y
  have := hU.isProbabilityMeasure
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hA₀ := hγ.trans_le hA
  let L := (K + B) * ((3 * A + 10) * (N : ℝ) ^ (2 / 3 : ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨Δ, hi, hn, hmean, hd⟩ := exists_clip_bound hU hm hc
  have hY : Measurable Y := measurable_deformedSpectrum hU.measurable W t
  have ix : Integrable (fun ω ↦ F (edgeVector hm e γ (X ω))) P :=
    .of_bound ((hF.continuous.measurable.comp (measurable_edgeVector hm _ _)).comp
      (measurable_deformedSpectrum hU.measurable V t)).aestronglyMeasurable B
      (.of_forall fun _ ↦ hB _)
  have iy : Integrable (fun ω ↦ F (edgeVector hm 2 1 fun k ↦ Y ω k / l)) P :=
    .of_bound ((hF.continuous.measurable.comp (measurable_edgeVector hm _ _)).comp
      (measurable_pi_iff.mpr fun k ↦ ((measurable_pi_apply k).comp hY).div_const l)
      ).aestronglyMeasurable B (.of_forall fun _ ↦ hB _)
  let Z := fun ω ↦ Sᶜ.indicator (fun _ ↦ 2 * B) (Y ω)
  have iz : Integrable Z P := (integrable_const _).indicator (hS.compl.preimage hY)
  have idiff : Integrable (fun ω ↦ L * (Δ ω + q)) P :=
    (hi.add (integrable_const q)).const_mul L
  rw [← integral_sub ix iy, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (idiff.add iz) (.of_forall fun ω ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, Pi.add_apply]
    by_cases hw : Y ω ∈ S
    · rw [show Z ω = 0 from Set.indicator_of_notMem (by simpa using hw) _, add_zero]
      exact edge_test_unclip hm hF hB hγ hA hh hq hqh he he' (hn ω) (hgood _ hw) (hd ω)
    · rw [show Z ω = 2 * B from Set.indicator_of_mem hw _]
      exact (abs_sub _ _).trans ((add_le_add (hB _) (hB _)).trans (by
        linarith [mul_nonneg hL (add_nonneg (hn ω) hq)]))
  · change (∫ ω, L * (Δ ω + q) + Z ω ∂P) ≤ _
    rw [integral_add idiff iz, integral_const_mul, integral_add hi (integrable_const q),
      integral_const, probReal_univ, one_smul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hmean _) hL) _

/-- Average the conditional estimate. The exceptional output is charged under its own law. -/
@[blueprint "lem:edge-average-conditional"
  (title := /-- Averaging the reference error -/)
  (statement := /-- Let $G,U$ be Gaussian ensembles of the same class on separate spaces, \cref{def:gaussian-ensemble-beta,def:sorted-eigenvalues}. Write $Y$ for \cref{def:edge-deformed-spectrum} started at $a\lambda(G)$ with noise $U$. Let $|I|,|f|\le B$, $f$ measurable, $S$ a measurable set of spectra and $l=\sqrt{a^2+t}$ with $t\ge0$. Suppose $p$ holds and $l\lambda(G)\in S$ jointly outside probability $\varepsilon\ge0$. On $p$ assume $|I-E_U f(Y)|\le R+2B P_U(Y\notin S)$ for $R\ge0$. Then $|I-E f(l\lambda(G))|\le R+4B\varepsilon$. -/)
  (proof := /-- Apply \cref{lem:edge-gaussian-marginal} to $f$ and the exceptional cost. Use \cref{lem:gaussian-ensemble-probability,lem:measurable-good-set,lem:expectation-from-event,lem:expectation-from-likely-property,lem:bounded-expectation}. -/)
  (latexEnv := "lemma")]
private theorem average_reference {n Ω' : Type*} [Fintype n] [DecidableEq n]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {G : Ω' → Matrix n n ℂ}
    {U : Ω → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ}
    (hU : IsGaussianEnsemble U P β) (hG : IsGaussianEnsemble G P' β)
    {a t I B R ε : ℝ} (ht : 0 ≤ t) (hI : |I| ≤ B) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    {f : (Fin (Fintype.card n) → ℝ) → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    {S : Set (Fin (Fintype.card n) → ℝ)} (hS : MeasurableSet S) {p : Ω' → Prop}
    (hp : P' {w | p w ∧ √(a ^ 2 + t) • (G w).sortedEigenvalues ∈ S}ᶜ ≤ ENNReal.ofReal ε)
    (hc : ∀ w, p w →
      let Y := fun ω ↦ deformedSpectrum (a • (G w).sortedEigenvalues) t (U ω)
      |I - ∫ ω, f (Y ω) ∂P| ≤ R + ∫ ω, Sᶜ.indicator (fun _ ↦ 2 * B) (Y ω) ∂P) :
    |I - ∫ w, f (√(a ^ 2 + t) • (G w).sortedEigenvalues) ∂P'| ≤ R + 4 * B * ε := by
  have := hG.isProbabilityMeasure
  have := hU.isProbabilityMeasure
  have hB₀ := (abs_nonneg _).trans hI
  let Y := fun w ω ↦ deformedSpectrum (a • (G w).sortedEigenvalues) t (U ω)
  let J := fun w ↦ ∫ ω, f (Y w ω) ∂P
  let Z := Sᶜ.indicator (fun _ ↦ 2 * B)
  let D := fun w ↦ ∫ ω, Z (Y w ω) ∂P
  have hZ (x) : |Z x| ≤ 2 * B := by
    by_cases hx : x ∈ Sᶜ
    · simp [Z, hx, abs_of_nonneg hB₀]
    · simp [Z, hx, hB₀]
  have hd (w) : 0 ≤ D w := integral_nonneg fun _ ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  obtain ⟨hi, he⟩ := integral_deformedSpectrum hU hG a ht hf hB
  obtain ⟨hiD, heD⟩ := integral_deformedSpectrum hU hG a ht
    (measurable_const.indicator hS.compl) hZ
  have cost : ∫ w, D w ∂P' ≤ 2 * B * ε := by
    rw [heD]
    refine (le_abs_self _).trans ?_
    simpa only [zero_add] using abs_integral_le_of_measure_compl_le
      (x := fun w ↦ Z (√(a ^ 2 + t) • (G w).sortedEigenvalues)) hp hε (le_refl 0)
      (fun w hw ↦ by simp [Z, hw.2]) (fun w ↦ hZ _)
  obtain ⟨A, hA, hAε, hAp⟩ := exists_measurableSet_of_measureReal_not_le
    (p := fun w ↦ p w ∧ √(a ^ 2 + t) • (G w).sortedEigenvalues ∈ S)
    (ENNReal.toReal_le_of_le_ofReal hε hp)
  have hu : Integrable (fun w ↦ R + D w) P' := (integrable_const _).add hiD
  have bound (w) : |I - J w| ≤ R + D w + 2 * B := by
    have hj : |J w| ≤ B := abs_integral_le_of_abs_le fun _ ↦ hB _
    exact (abs_sub _ _).trans (by linarith [hd w])
  have h := (abs_integral_le_integral_abs).trans (integral_abs_le_of_event hA hu
    (fun w hw ↦ hc w (hAp w hw).1) bound).1
  change |∫ w, I - J w ∂P'| ≤ (∫ w, R + D w ∂P') + _ at h
  rw [integral_sub (integrable_const I) hi, integral_add (integrable_const R) hiD,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, he] at h
  linarith only [h, cost, mul_le_mul_of_nonneg_left hAε (show 0 ≤ 2 * B by positivity)]

/-! ### Uniform comparison for a fixed input -/

/-- At the chosen times the center error is smaller than the clipped coupling error. -/
@[blueprint "lem:edge-matching-powers"
  (title := /-- Comparison of the matching and coupling scales -/)
  (statement := /-- For any fixed $C$ and $\kappa\ge1$, all large $N$ and times in \cref{def:edge-time}, $t>0$, $CN^{1/3000}/(Nt)\le q=N^{-2023/3000}\le\eta/4$ and $N^{2/3}\eta\ge1$ with $\eta$ from \cref{def:edge-height}. -/)
  (proof := /-- The matching power is $-2099/3000$. Use \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_matching_powers (C κ : ℝ) (hκ : 1 ≤ κ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * edgeHeight N ∧
      (N : ℝ) ^ (-2023 / 3000 : ℝ) ≤ edgeHeight N / 4 ∧
      ∀ t, IsEdgeTime N κ t → 0 < t ∧
        C * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t) ≤ (N : ℝ) ^ (-2023 / 3000 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-2023 / 3000 : ℝ) < -97 / 150) 4),
    tendsto_natCast_atTop_atTop.eventually (Real.eventually_mul_rpow_le
      (by norm_num : (1 / 3000 : ℝ) < (-2023 / 3000 + 1) + -3 / 10) (κ * C))]
    with N hn h₁ h₂
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hN := zero_lt_one.trans_le hn'
  have hk := zero_lt_one.trans_le hκ
  unfold edgeHeight
  rw [← Real.rpow_add hN]
  refine ⟨Real.one_le_rpow hn' (by norm_num), by linarith only [h₁], fun t ht ↦ ?_⟩
  have ht₀ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hN _).trans_le ht.1) hk.le
  refine ⟨ht₀, (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_iff_right₀ hk).mp ?_)⟩
  rw [Real.rpow_add hN, Real.rpow_add_one hN.ne'] at h₂
  rw [← mul_assoc κ]
  refine h₂.trans ?_
  exact (mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ (N : ℝ) ^ (-2023 / 3000 : ℝ) * N by
    positivity)).trans_eq (by ring)

/-- The good reference set for `m ≤ N` is defined by finitely many continuous inequalities. -/
@[blueprint "lem:edge-output-measurable"
  (title := /-- Reference output event -/)
  (statement := /-- For $m\le N$ the bounds on the reference labels in \cref{lem:edge-test-unclip} with $z=y/l$ define a measurable set of $y$. -/)
  (proof := /-- Intersect the two closed conditions over the labels. -/)
  (latexEnv := "lemma")]
private theorem measurableSet_reference (hm : m ≤ N) (l γ e h q : ℝ) :
    MeasurableSet {y : Fin N → ℝ | ∀ j : Fin m, let k := Fin.castLE hm j
      |y k - e| ≤ h / 4 ∧ |γ * (y k - e) - (y k / l - 2)| ≤ q} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hk : Measurable fun y : Fin N → ℝ ↦ y (Fin.castLE hm j) := measurable_pi_apply _
  simp only [← Real.norm_eq_abs]
  exact (measurableSet_le (hk.sub_const e).norm measurable_const).inter
    (measurableSet_le (((hk.sub_const e).const_mul γ).sub
      ((hk.div_const l).sub_const 2)).norm measurable_const)

/-- **Comparison for a fixed input spectrum.** For edge times with `t, |γ - g| ≤ N^(-1/75)`,
`0 < γ ≤ A + 1` and a rigid input with a matching critical value, compare bounded Lipschitz
tests after Gaussian addition with those of a Gaussian ensemble of the same class for
large `N ≥ m`. -/
@[blueprint "prop:edge-fixed-addition"
  (title := /-- Noisy rigid spectrum versus a Gaussian ensemble -/)
  (statement := /-- Fix $A,\kappa\ge1$ and $m$. Suppose $V$ satisfies \cref{def:edge-rigid} at $(b,g)$ with constant $A$ and tolerance \cref{def:edge-tolerance}. Its critical value in \cref{def:edge-saddle} is within $AN^{1/3000}/(Nt)$ of $e$. Suppose \cref{def:edge-time} holds and $t,|\gamma-g|\le N^{-1/75}$ with $0<\gamma\le A+1$. For Gaussian ensembles of the same class \cref{def:gaussian-ensemble-beta} on a discrete index set of size $N\ge m$, the expectations of a $K$-Lipschitz test bounded by $B$ on \cref{def:edge-vector} for \cref{def:edge-deformed-spectrum} at $(e,\gamma)$ and for the ordered Gaussian spectrum \cref{def:sorted-eigenvalues} at $(2,1)$ differ by at most $(K+B)(3(A+1)+10)(m+1)N^{-23/3000}+4BN^{-2}$ for all large $N$. -/)
  (proof := /-- Choose the comparison by \cref{prop:edge-gaussian-reference} with the window in \cref{def:edge-height}. Align the two rigid inputs and their critical values by \cref{lem:edge-rigid-add,lem:edge-saddle-add,lem:edge-rigid-enlarge}. Apply \cref{thm:clipped-edge-coupling,lem:edge-conditional-test,lem:edge-matching-powers}, then \cref{lem:edge-average-conditional,lem:edge-output-measurable,lem:edge-vector-measurable,lem:gaussian-ensemble-probability,lem:bounded-expectation}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_deformedSpectrum_sub_le.{u, v, w}
    (A κ : ℝ) (m : ℕ) (hA : 1 ≤ A) (hκ : 1 ≤ κ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
      {U : Ω → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ}
      {G : Ω' → Matrix n n ℂ} {V : Fin (Fintype.card n) → ℝ} {e γ b g t β ξ E : ℝ},
      IsGaussianEnsemble U P β → IsGaussianEnsemble G P' β →
      N₀ ≤ Fintype.card n → IsEdgeTime (Fintype.card n) κ t →
      let N := Fintype.card n
      IsEdgeRigid V b g A (edgeTolerance N) → IsEdgeSaddle V t ξ E →
      |E - e| ≤ A * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t) →
      t ≤ (N : ℝ) ^ (-1 / 75 : ℝ) → |γ - g| ≤ (N : ℝ) ^ (-1 / 75 : ℝ) →
      0 < γ → γ ≤ A + 1 →
      ∀ (hm : m ≤ N) {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ},
      LipschitzWith K F → (∀ x, |F x| ≤ B) →
      |∫ ω, F (edgeVector hm e γ (deformedSpectrum V t (U ω))) ∂P -
        ∫ w, F (edgeVector hm 2 1 (G w).sortedEigenvalues) ∂P'| ≤
        (K + B) * ((3 * (A + 1) + 10) * (m + 1) * (N : ℝ) ^ (-23 / 3000 : ℝ)) +
          4 * B * (N : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, N₁, href⟩ := exists_forall_gaussian_reference.{u, w} A κ m hA hκ
  obtain ⟨N₂, hclip⟩ := exists_forall_integral_clippedEdge_sub_le.{v} (max A C) κ
    (hA.trans (le_max_left _ _)) hκ
  obtain ⟨N₃, hp⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (eventually_matching_powers (max A C) κ hκ))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' U G V e γ b g t β ξ E hU hG hn htime N hV hs he ht hg
    hγ hγ' hm F K B hF hB
  simp only [max_le_iff] at hn
  obtain ⟨hn₀, hwin, hq, hpow⟩ := hp N hn.2.2
  obtain ⟨ht₀, hscale⟩ := hpow t htime
  obtain ⟨a, b', e', ha, hprob⟩ := href hG hV.le_scale hV.scale_le hn.1 htime ht hg hm
  have := hU.isProbabilityMeasure
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn₀
  let q := (N : ℝ) ^ (-2023 / 3000 : ℝ)
  let l := √(a ^ 2 + t)
  have hl : 0 < l := by unfold l; positivity
  let f := fun y : Fin N → ℝ ↦ F (edgeVector hm 2 1 fun k ↦ y k / l)
  have hf : Measurable f := by
    apply (hF.continuous.measurable.comp (measurable_edgeVector hm 2 1)).comp
    fun_prop
  have recover (x : Fin N → ℝ) : f (l • x) = F (edgeVector hm 2 1 x) := by
    simp [f, Pi.smul_def, mul_div_cancel_left₀ _ hl.ne']
  have hS := measurableSet_reference hm l γ e' (edgeHeight N) q
  let p := fun w ↦ IsEdgeRigid (a • (G w).sortedEigenvalues) b' g C (edgeTolerance N) ∧
    ∃ ξ' E', IsEdgeSaddle (a • (G w).sortedEigenvalues) t ξ' E' ∧
      |E' - e'| ≤ C * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t)
  simp_rw [← recover]
  refine average_reference hU hG (a := a) (p := p) ht₀.le
    (abs_integral_le_of_abs_le fun _ ↦ hB _) (by positivity) (by positivity) hf
    (fun _ ↦ hB _) hS ?_ ?_
  · refine le_trans ?_ hprob
    refine measure_mono (Set.compl_subset_compl.mpr fun w hw ↦ ⟨hw.1, ?_⟩)
    intro j
    change |l * (G w).sortedEigenvalues (Fin.castLE hm j) - e'| ≤ _ ∧
      |γ * (l * (G w).sortedEigenvalues (Fin.castLE hm j) - e') -
        (l * (G w).sortedEigenvalues (Fin.castLE hm j) / l - 2)| ≤ q
    rw [mul_div_cancel_left₀ _ hl.ne']
    exact hw.2 j
  intro w hw
  obtain ⟨hW, ξ', E', hs', he'⟩ := hw
  have hR : 0 ≤ edgeTolerance N := by unfold edgeTolerance; positivity
  have hw' := (hW.mono (zero_lt_one.trans_le hC) (le_max_right A C) hR).add (b - b')
  rw [show b' + (b - b') = b by ring] at hw'
  have hc := hclip hn.2.1 htime (hV.mono (zero_lt_one.trans_le hA) (le_max_left A C) hR)
    hw' hs (hs'.add (b - b')) hU
  have eq : (m + 1) * (N : ℝ) ^ (-23 / 3000 : ℝ) =
      (N : ℝ) ^ (2 / 3 : ℝ) * (m * q + q) := by
    rw [← add_one_mul, mul_left_comm, show (-23 / 3000 : ℝ) = 2 / 3 + -2023 / 3000 by norm_num,
      Real.rpow_add hN]
  rw [mul_assoc (3 * (A + 1) + 10), eq, ← mul_assoc (3 * (A + 1) + 10), ← mul_assoc]
  have small {D : ℝ} (hD : D ≤ max A C) :
      D * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t) ≤ q := by
    refine le_trans ?_ hscale
    gcongr
  exact conditional_test hU hm hF hB hγ hγ' hwin (by positivity) hq
    (he.trans (small (le_max_left _ _))) (he'.trans (small (le_max_right _ _)))
    hc hS (fun _ hy ↦ hy)

end RandomMatrix

end
