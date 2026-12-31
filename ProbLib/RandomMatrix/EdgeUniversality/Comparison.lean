/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.RandomMatrix.EdgeUniversality.Regularity

import Architect
import ProbLib.RandomMatrix.EdgeUniversality.EigenvalueDerivatives
import ProbLib.RandomMatrix.Universality.LabelComparison

/-!
# Gaussian comparison at the right edge

For a positive variance floor, a certificate at the right edge suffices. Interpolation
preserves the edge because the profile does not change. The gain in the third entry derivative
allows times up to `N^(-1/6-b)`.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_edge_interpolation_sub_le_of_contDiff`
  compares tests of the first finitely many eigenvalues on the scale `N^(-2/3)`.

## References

* L. Erdős, H.-T. Yau, J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*.
* J. Alt, L. Erdős, T. Krüger, D. Schröder, *Correlated random matrices: Band rigidity
  and edge universality*, Green function comparison.
-/

public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace RandomMatrix

universe u v

/-- The regular event suffices for the deterministic approximation at every top label. -/
@[blueprint "lem:edge-regular-accuracy"
  (title := /-- Scaled error on the regular event -/)
  (statement := /-- Assume \cref{def:regular-right-edge}, $q,N\ge100$, $Nd^3=Sd^2=1$, $q,d>0$ and $qd\le1$. For every existing label $k<m$ the scaled error is at most $q^{-4}$. -/)
  (proof := /-- Sum the imaginary diagonal bound to obtain $W\operatorname{Im}\operatorname{tr}G\le q^4$, then use \cref{prop:edge-regularized-eigenvalue-accuracy}. -/)
  (latexEnv := "lemma")]
private theorem IsRegularAtRightEdge.label_error {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {m : ℕ} {e q d S : ℝ} (h : IsRegularAtRightEdge A m e q d)
    (hN : (100 : ℝ) ≤ Fintype.card n) (hq : 100 ≤ q) (hd : 0 < d)
    (hnd : Fintype.card n * d ^ 3 = 1) (hs : S * d ^ 2 = 1) (hw : (q * d) ^ 2 ≤ 1)
    {k : Fin (Fintype.card n)} (hk : k.val < m) :
    S * |edgeRegularizedEigenvalue A k e ((q * d) ^ 2) q - A.sortedEigenvalues k| ≤ (q ^ 4)⁻¹ := by
  refine mul_abs_edgeRegularizedEigenvalue_sub_le h.isHermitian (by positivity) hw hq hN ?_ ?_
    h.upper (h.near k hk)
  · linear_combination q ^ 2 * hs
  · rw [trace, im_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h.im i)
      (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination q ^ 4 * hnd

/-- At either endpoint, for a Wigner-type matrix, m ≤ N, q,N ≥ 100, d > 0,
Nd³ = Sd² = 1 and (qd)² ≤ 1, replace the eigenvalues in a C³ test bounded by K through
order three. Assume continuity along Hermitian linear maps and exception bound β. -/
@[blueprint "lem:edge-endpoint-replacement"
  (title := /-- Replacing eigenvalues at an endpoint -/)
  (statement := /-- For a Wigner-type matrix $X$ and $m\le N$ assume $q,N\ge100$, $d>0$, $Nd^3=Sd^2=1$, $(qd)^2\le1$ and failure probability at most $\beta$ in \cref{def:regular-right-edge}. Let $F$ be $C^3$ bounded by $K$ through order three. If the test of the first $m$ regularized eigenvalues of \cref{def:edge-regularized-eigenvalue} centred at $e$ and scaled by $S$ is continuous along every continuous real linear matrix map with Hermitian image, replacing the corresponding eigenvalues by those numbers changes its expectation by at most $Kq^{-4}+2K\beta$. -/)
  (proof := /-- Apply \cref{lem:eigenvalue-approximation-expectation} with \cref{lem:edge-regular-accuracy}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_edgeRegularizedEigenvalue_sub_le {n Ω : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix n n ℂ}
    (h : IsWignerType X P) {m : ℕ} (hm : m ≤ Fintype.card n) {e q d S β K : ℝ}
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hK : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K)
    (hN : (100 : ℝ) ≤ Fintype.card n) (hq : 100 ≤ q) (hd : 0 < d)
    (hnd : Fintype.card n * d ^ 3 = 1) (hs : S * d ^ 2 = 1) (hw : (q * d) ^ 2 ≤ 1) :
    let L := fun (A : Matrix n n ℂ) (j : Fin m) ↦
      edgeRegularizedEigenvalue A (Fin.castLE hm j) e ((q * d) ^ 2) q
    (∀ T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ, (∀ A, (T A).IsHermitian) →
      Continuous fun A ↦ F fun j ↦ S * (L (T A) j - e)) →
    P.real {ω | ¬IsRegularAtRightEdge (X ω) m e q d} ≤ β →
    |∫ ω, F (fun j ↦ S * ((X ω).sortedEigenvalues (Fin.castLE hm j) - e)) ∂P -
      ∫ ω, F (fun j ↦ S * (L (X ω) j - e)) ∂P| ≤ K * (q ^ 4)⁻¹ + 2 * K * β := by
  intro L hc hβ
  have := h.isProbabilityMeasure
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left (by rw [hs]; norm_num) (by positivity)
  exact abs_integral_sortedEigenvalues_sub_approx_le (L := L) (k := Fin.castLE hm) (g := fun _ ↦ e)
    (G := {A | IsRegularAtRightEdge A m e q d}) h.isHermitian h.measurable hF hK
    (by linarith) hS hc (fun _ hB j ↦ IsRegularAtRightEdge.label_error hB hN hq hd hnd hs hw
      j.isLt) hβ

/-- The time restriction absorbs the typical third derivative and the sum over entries. -/
@[blueprint "lem:edge-time-powers"
  (title := /-- Edge comparison time -/)
  (statement := /-- If $N\ge1$, $0<216\theta\le b$, $r\le N^{-1/6-b}$, $Q=N^{108\theta-1/3}$ then $1\le Q\sqrt N$ and $Q\sqrt N r\le N^{-b/2}$. -/)
  (proof := /-- The exponent before multiplication by time is $108\theta+1/6$. -/)
  (latexEnv := "lemma")]
private theorem edge_time_le {N θ b r : ℝ} (hN : 1 ≤ N) (hθ : 0 < θ)
    (hθb : 216 * θ ≤ b) (hr : r ≤ N ^ (-1 / 6 - b)) :
    let Q := (N ^ θ) ^ 108 * N ^ (-1 / 3 : ℝ)
    1 ≤ Q * √N ∧ Q * √N * r ≤ N ^ (-(b / 2)) := by
  have hn : 0 < N := by linarith
  dsimp
  rw [← Real.rpow_mul_natCast hn.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn,
    ← Real.rpow_add hn]
  push_cast
  refine ⟨Real.one_le_rpow hN (by linarith), (mul_le_mul_of_nonneg_left hr
    (by positivity)).trans ?_⟩
  rw [← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Relations between the derivative scales for the two cutoff heights. -/
@[blueprint "lem:edge-derivative-powers"
  (title := /-- Derivative scales at the edge -/)
  (statement := /-- For $N\ge1$, $\theta\le1/1000$, $q=N^\theta$, $d=N^{-1/3}$, $t=N^{-1/9}$ one has $q^{100}\le N$, $q^{40}d\le1$, $(qd)^2\le1$, $t^3=d$, $t\le1$, $N^{-6}\le d$. -/)
  (proof := /-- Compare exponents. -/)
  (latexEnv := "lemma")]
private theorem derivative_scales {N θ : ℝ} (hN : 1 ≤ N) (hθ : θ ≤ 1 / 1000) :
    let q := N ^ θ
    let d := N ^ (-1 / 3 : ℝ)
    let t := N ^ (-1 / 9 : ℝ)
    q ^ 100 ≤ N ∧ q ^ 40 * d ≤ 1 ∧ (q * d) ^ 2 ≤ 1 ∧ t ^ 3 = d ∧ t ≤ 1 ∧ (N ^ 6)⁻¹ ≤ d := by
  have hn : 0 < N := by linarith
  dsimp
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_mul_natCast hn.le]
  push_cast
  refine ⟨Real.rpow_le_self_of_one_le hN (by linarith), Real.rpow_le_one_of_one_le_of_nonpos
    hN (by linarith), Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith),
    by congr 1; ring, Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_neg hn.le]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)


/-- **Right edge comparison.** The expectation of a bounded smooth test of the top `m`
eigenvalues changes by at most `K N^(-ν)` along the covariance-preserving interpolation
up to time `N^(-1/6-b)`. The bound includes the derivative of order zero. -/
@[blueprint "thm:right-edge-gaussian-comparison"
  (title := /-- Gaussian comparison at the right edge -/)
  (statement := /-- Fix $C,p,\Phi,L,m,\mu$ and $b>0$. There exist $\nu>0$ and $N_0$ such that for $N\ge N_0$, $m\le N$, the following holds. Let $H$ satisfy \cref{def:primitive-wigner-type}. Assume either \cref{def:matrix-solution-bounded} with $e$ the largest support point of \cref{def:matrix-density-of-states}, or $L=1$ and \cref{def:edge-bound} at $e$. Let $Z$ be an independent Gaussian Hermitian matrix with the same variances and off-diagonal pseudo-variances. Put $H_r=e^{-r/2}H+\sqrt{1-e^{-r}}Z$ and $X(A)=(N^{2/3}(\lambda_j(A)-e))_{0\le j<m}$ in decreasing order. For $F\in C^3(\mathbb R^m)$ with $\|D^iF\|_\infty\le K$ for $0\le i\le3$ and $0\le r\le N^{-1/6-b}$, one has $|\mathbb EF(X(H_r))-\mathbb EF(X(H))|\le KN^{-\nu}$. -/)
  (proof := /-- Put $\nu=\min(1/1000,b/400)$, $q=N^\nu$. By \cref{lem:interpolation-primitive-wigner,prop:right-edge-regularity}, at each time the regular event fails with probability at most $N^{-12}$. Replace the eigenvalues at both endpoints by \cref{lem:edge-endpoint-replacement}. Use \cref{lem:edge-test-smooth,prop:edge-regularized-eigenvalue-derivative} in \cref{lem:smooth-observable-interpolation} with $Q=q^{108}N^{-1/3}$. By \cref{lem:edge-dimension-powers,lem:edge-time-powers,lem:edge-derivative-powers,lem:regularization-scales} the total error is at most $KN^{-\nu}$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_integral_edge_interpolation_sub_le_of_contDiff
    (C p Φ : ℝ) (L m : ℕ) {b : ℝ} (hb : 0 < b) (μ : ℕ → ℝ) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
      {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      IsGaussianHermitian Z P s t → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      N₀ ≤ Fintype.card n → ∀ (hm : m ≤ Fintype.card n) {e : ℝ},
      ((SolutionBoundedBy (varianceMatrix H P) Φ ∧
        IsGreatest (densityOfStates (varianceMatrix H P)).support e) ∨
        (L = 1 ∧ EdgeBound (varianceMatrix H P) e Φ)) →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 F →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) →
      ∀ {r : ℝ}, 0 ≤ r → r ≤ (Fintype.card n : ℝ) ^ (-1 / 6 - b) →
      |∫ ω, F (fun j ↦ (Fintype.card n : ℝ) ^ (2 / 3 : ℝ) *
          ((Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω).sortedEigenvalues
            (Fin.castLE hm j) - e)) ∂P -
        ∫ ω, F (fun j ↦ (Fintype.card n : ℝ) ^ (2 / 3 : ℝ) *
          ((H ω).sortedEigenvalues (Fin.castLE hm j) - e)) ∂P| ≤
          K * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨μ', hμ'⟩ := exists_isPrimitiveWignerType_interpolation.{u,v} μ
  obtain ⟨A, hA, hder⟩ :=
    exists_forall_norm_iteratedFDeriv_edgeRegularizedEigenvalue_le.{u}
  let θ := min (1 / 1000) (b / 400)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 1000 := min_le_left _ _
  have hθb : 216 * θ ≤ b := by linarith [show θ ≤ b / 400 from min_le_right _ _]
  obtain ⟨N₁, h₁⟩ := exists_forall_measure_compl_isRegularAtRightEdge_le.{u,v} C p Φ L m
    hθ (by linarith) (D := 12) (by norm_num) μ'
  let E := A * (|μ' 3| + 2 * |μ' 1|) * √C ^ 3 + (2 * |μ' 6| + 8 * |μ' 2|) * √C ^ 6 + A ^ 2
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_regularization_scales hθ (by linarith) (b := b) (by linarith) E 1))
  refine ⟨θ, hθ, max N₁ N₂, ?_⟩
  intro n Ω _ _ _ _ _ P H Z s t hH hZ hind hv hp hN hm e he F K hF hK r hr hrb
  let N : ℝ := Fintype.card n
  let q := N ^ θ
  let d := N ^ (-1 / 3 : ℝ)
  let W := (q * d) ^ 2
  let S := N ^ (2 / 3 : ℝ)
  let k := Fin.castLE hm
  let G := {B : Matrix n n ℂ | IsRegularAtRightEdge B m e q d}
  obtain ⟨hn, -, hq, -, hE⟩ := h₂ _ ((le_max_right _ _).trans hN)
  change 100 ≤ q at hq
  change 1 ≤ N at hn
  have hq1 : 1 ≤ q := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hs : 0 < S := by unfold S; positivity
  have hw : 0 < W := by unfold W; positivity
  have hK0 := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  obtain ⟨hnd, hsd, hsN, -, -⟩ := rightEdge_powers hn θ
  obtain ⟨hqN, hsmall, hw1, ht3, ht1, htN⟩ := derivative_scales hn hθ1
  have hn100 : 100 ≤ N := hq.trans ((le_self_pow₀ hq1 (by norm_num)).trans hqN)
  have hsw : S * W = q ^ 2 := by
    change S * d ^ 2 = 1 at hsd
    unfold W
    linear_combination q ^ 2 * hsd
  -- The profile and the deterministic edge are fixed throughout the interpolation.
  have hX {u : ℝ} (hu : 0 ≤ u) := hμ' hH hZ hind hv hp hu
  have hβ {u : ℝ} (hu : 0 ≤ u) :
      P.real {ω | Real.exp (-u / 2) • H ω + √(1 - Real.exp (-u)) • Z ω ∉ G} ≤
        (↑(1 : ℕ) : ℝ) * N ^ (-12 : ℝ) := by
    rw [Nat.cast_one, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h₁ (hX hu).2 (e := e)
      (by rw [(hX hu).1]; exact he) (le_of_max_le_left hN))
  -- Replace the eigenvalues by regularized eigenvalues at both endpoints.
  let L' := fun (B : Matrix n n ℂ) (j : Fin m) ↦ edgeRegularizedEigenvalue B (k j) e W q
  have hsm (T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (hT : ∀ B, (T B).IsHermitian) :=
    exists_forall_norm_iteratedFDeriv_comp_edgeRegularizedEigenvalue_le (V := Matrix n n ℂ)
      (T := T.toLinearMap) hT hn hs hw hq1 hsw
      (((div_le_self hw.le (one_le_pow₀ hq1)).trans hw1).trans (one_le_pow₀ hn))
      (fun j ↦ (k j : ℕ)) e hF hK
  have hrep := fun {X : Ω → Matrix n n ℂ} (h : IsWignerType X P) ↦
    abs_integral_edgeRegularizedEigenvalue_sub_le (e := e) (β := (↑(1 : ℕ) : ℝ) * N ^ (-12 : ℝ))
      h hm hF hK hn100 hq hd hnd hsd hw1 (fun T hT ↦ (hsm T hT).1.continuous)
  have hH0 (ω : Ω) : Real.exp (-0 / 2) • H ω + √(1 - Real.exp (-0)) • Z ω = H ω := by simp
  have a₁ := hrep (hX hr).2.isWignerType (hβ hr)
  have a₂ := hrep hH.isWignerType (by simpa only [hH0, G, Set.mem_ofPred_eq] using hβ le_rfl)
  -- Compare the smooth tests using the gain in the entry derivative.
  obtain ⟨hQ, hQr⟩ := edge_time_le hn hθ hθb hrb
  have a₃ := abs_integral_interpolation_sub_le_of_iteratedFDeriv_le hH.isWignerType hZ hind hv hp
    (ν := fun l ↦ |μ' l|) hH.isFlat (fun _ ↦ abs_nonneg _) hn (Q := q ^ 108 * d)
    (by positivity) hQ hA hK0 (φ := fun B ↦ F fun j ↦ S * (L' B j - e)) (G := G) hsm
    (fun hB i j u ↦ by
      have h := hder hq hqN hs hsN hw hw1 hsw (by positivity) ht1
        (by rw [ht3]; exact hsmall) (by rw [ht3]; exact htN) (fun j ↦ (k j : ℕ)) e hF hK hB i j u
      rw [ht3, mul_assoc A] at h
      exact ⟨h.1, fun hg hu ↦ h.2 (IsRegularAtRightEdge.green hg) (IsRegularAtRightEdge.im hg)
        (hu.trans (IsRegularAtRightEdge.entry hg i j))⟩)
    (fun {u} hu l i j ↦ by
      refine ⟨((hX hu).2.moments l i j).1, ((hX hu).2.moments l i j).2.trans ?_⟩
      rw [(hX hu).1]
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      gcongr
      exact hH.isFlat i j) hβ hr hQr
  have htri := (abs_sub_le _ _ _).trans (add_le_add a₁ ((abs_sub_le _ _ _).trans
    (add_le_add a₃ ((abs_sub_comm _ _).trans_le a₂))))
  refine htri.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hE hK0))
  unfold E q N
  push_cast
  ring

end RandomMatrix

end
