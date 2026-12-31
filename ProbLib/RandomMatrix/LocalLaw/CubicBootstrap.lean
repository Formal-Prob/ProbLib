/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.RandomMatrix.LocalLaw.CubicContinuity

import Architect
import ProbLib.Analysis.Cubic.ErrorBound
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.FluctuationAveraging
import ProbLib.RandomMatrix.Model.Independence

/-!
# The continuity argument on the whole spectrum

The rough bound on the vertical grid improves to an entrywise and an averaged local law.
Each iteration uses fluctuation averaging for two deterministic weights and the excluded
band for the bad component. Every evaluation stays on the line through the target,
where the solution is bounded and the equation is stable.

## Main statements

* `RandomMatrix.overwhelminglyLikely_localLaw_of_scale`: the local law for an abstract scale `e`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Section 4. The continuity argument there distinguishes several types of
  minima of the density; here it uses one set of scales.

## Tags

random matrix, local law, continuity argument, bootstrap, cubic equation, Wigner-type matrix
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (gridPoint_re gridPoint_im_mem gridPoint_self diagonalError)
open scoped Topology
open CubicEquation (errorBound errorBound_nonneg errorBound_sq_le errorBound_le errorBound_le_add
  le_of_le_sqrt_mul_add law_le_of_errorBound)

namespace RandomMatrix

universe u

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C Φ R r K K₂ l γ : ℝ} {μ : ℕ → ℝ} {w t t' : ∀ i, ℂ → n i → ℂ}

namespace ContinuitySetting

/-- **The errors in terms of a bound of the bad component.** -/
@[blueprint "lem:grid-errors-of-projection"
  (title := /-- Errors from a projection bound -/)
  (statement := /-- Under \cref{def:continuity-setting}, if $\theta_j\le T$ throughout the grid with overwhelming probability, $T\ge0$, then the errors and off-diagonal entries are at most $N^\varepsilon\Psi_j(T)$ there with overwhelming probability for each $\varepsilon>0$, with $\Psi$ from \cref{def:cubic-error-bound}. -/)
  (proof := /-- Use \cref{prop:errors-on-grid,lem:sub-diagonal-zero,lem:continuity-card-grid,prop:continuity-rough}. Control the error parameter by \cref{lem:local-error-parameter-le,lem:local-error-parameter-nonneg,lem:matrix-average-im-eq,def:matrix-cubic-stable,lem:self-improving-sqrt} using \cref{lem:continuity-grid,lem:continuity-card-pos,lem:continuity-rpow-le,lem:continuity-scales,lem:cubic-error-bound-nonneg,lem:cubic-error-bound-small,lem:overwhelming-mono-eventually,lem:size-absorb-const}. -/)
  (latexEnv := "lemma")]
private theorem errors (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {T : ι → ℝ} (hT0 : ∀ i, 0 ≤ T i)
    (hθ : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12, badAt H P z i ω j ≤ T i}) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        (∀ k, ‖errorAt H P z i ω j k‖ ≤ (Fintype.card (n i) : ℝ) ^ ε *
          errorBound (Fintype.card (n i)) (averageImAt H P z i j) (T i) (point (n i) (z i) j).im) ∧
        ∀ a b, a ≠ b → ‖greenFunction (H i ω) (point (n i) (z i) j) a b‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε *
            errorBound (Fintype.card (n i)) (averageImAt H P z i j) (T i)
              (point (n i) (z i) j).im} := by
  have hγ := S.γ_pos
  have hK := S.one_le_K
  obtain ⟨δ, hδ, hδε, hδγ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + δ < ε ∧ δ + -(γ / 2) < 0 :=
    ⟨min (ε / 3) (γ / 4), by positivity, by linarith [min_le_left (ε / 3) (γ / 4)],
      by linarith [min_le_right (ε / 3) (γ / 4)]⟩
  have h1 := overwhelminglyLikely_forall_errors_le S.wigner S.flat S.moments
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) hγ
    (κ := fun i ↦ Fin (Fintype.card (n i) ^ 12 + 1)) (Z := fun i j ↦ point (n i) (z i) j) (c := 13)
    (E := fun i j ↦ {ω | CloseAt H P z l i ω j}) eventually_card_grid_le
    (fun i j ↦ (S.grid i (Nat.lt_succ_iff.1 j.isLt)).2.1) S.one_le_K₂ S.l_pos.le S.mul_l_le
    (fun i j ω hω ↦
      let ⟨hpos, _, _, hre, hnorm⟩ := S.grid i (Nat.lt_succ_iff.1 j.isLt)
      S.near i _ hre hpos hnorm _ hω) hδ
  refine ((h1.inter S.rough).inter hθ).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (K + 3) hδγ,
    eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (2 * K + 2) hδε]
    with i hi1 hi2 ω ⟨⟨hω, hcl⟩, hb⟩ j hj
  have hNe := S.nonempty i
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast S.card_pos i
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  obtain ⟨g1, -, -, hre, g2⟩ := S.grid i hj
  obtain ⟨-, v1, v2⟩ := S.scales i hj
  have hcl' := (hcl j hj).1
  obtain ⟨h3, h4⟩ := hω ⟨j, Nat.lt_succ_of_le hj⟩ hcl'
  have hℓ0 := localErrorParameter_nonneg (H i ω) (point (n i) (z i) j)
  set ℓ := localErrorParameter (H i ω) (point (n i) (z i) j)
  have hx0 : 0 < (Fintype.card (n i) : ℝ) * (point (n i) (z i) j).im := by positivity
  have hEB := errorBound_nonneg (Fintype.card (n i)) (averageImAt H P z i j) (T i) g1
  have hl1 : l ≤ 1 := by nlinarith [S.l_pos, S.one_le_K₂, S.mul_l_le]
  have hD1 : (Fintype.card (n i) : ℝ) ^ δ * ℓ ≤ 1 := by
    have h5 := localErrorParameter_le g1 (A := H i ω) (x := l) fun a ↦ by simpa using hcl' a a
    rw [← averageIm_eq _ g1] at h5
    have h6 : ℓ ≤ errorBound (Fintype.card (n i)) (averageImAt H P z i j) l
        (point (n i) (z i) j).im :=
      h5.trans (le_add_of_nonneg_right (by positivity))
    have h7 := h6.trans (errorBound_le (S.card_pos i) v2 hl1 hK hγ S.γ_le (S.rpow_le i hj))
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
    rw [Real.rpow_zero, Real.rpow_add hN0] at hi1
    linarith
  have h5 := (S.stable i).norm_sub_le _ hre g1 g2 (H i ω) _ ((S.wigner i).isHermitian ω) hD1 h3
    fun k ↦ by simpa using (hcl' k k).trans S.l_le
  have h6 := localErrorParameter_le g1 (A := H i ω)
    (x := K * (T i + (Fintype.card (n i) : ℝ) ^ δ * ℓ))
    fun a ↦ (h5 a).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hb j hj) _) (by linarith))
  rw [← averageIm_eq _ g1] at h6
  have h7 := le_of_le_sqrt_mul_add hℓ0 v1.le (hT0 i) (Real.one_le_rpow hN hδ.le) hK hx0
    (by positivity) h6
  have h8 : (Fintype.card (n i) : ℝ) ^ δ * ℓ ≤ (Fintype.card (n i) : ℝ) ^ ε *
      errorBound (Fintype.card (n i)) (averageImAt H P z i j) (T i) (point (n i) (z i) j).im := by
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hi2 hEB)
    rw [Real.rpow_add hN0]
    change _ * (_ * errorBound _ _ _ _) = _
    ring
  exact ⟨fun k ↦ (h3 k).trans h8, fun a b hab ↦ (h4 a b hab).trans h8⟩

/-- **Averages of the errors in terms of a bound of the bad component.** -/
@[blueprint "lem:grid-averages-of-projection"
  (title := /-- Averaged errors from a projection bound -/)
  (statement := /-- In \cref{lem:grid-errors-of-projection}, if $T\le1$ eventually, every uniformly bounded deterministic family of weights gives weighted average errors of modulus at most $N^\varepsilon\Psi_j(T)^2$ on the grid with overwhelming probability. -/)
  (proof := /-- Use \cref{thm:average-diagonal-error,lem:sub-diagonal-zero,lem:grid-errors-of-projection,prop:continuity-rough} and \cref{lem:stoch-dominated-forall,lem:continuity-card-grid}. Check the scale by \cref{lem:continuity-grid,lem:continuity-card-pos,lem:continuity-rpow-le,lem:continuity-scales,lem:cubic-error-bound-nonneg,lem:cubic-error-bound-small,lem:size-absorb-const,lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "lemma")]
private theorem averages (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {T : ι → ℝ} (hT0 : ∀ i, 0 ≤ T i)
    (hT1 : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, T i ≤ 1)
    (hθ : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12, badAt H P z i ω j ≤ T i})
    {y : ∀ i, ℕ → n i → ℂ} {B : ℝ} (hy : ∀ i, ∀ j ≤ Fintype.card (n i) ^ 12, ∀ k, ‖y i j k‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i j k * errorAt H P z i ω j k‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε *
            errorBound (Fintype.card (n i)) (averageImAt H P z i j) (T i)
              (point (n i) (z i) j).im ^ 2} := by
  have hγ := S.γ_pos
  have hγ1 := S.γ_le
  have hK := S.one_le_K
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast S.card_pos i
  let Ψ (q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1)) : ℝ :=
    errorBound (Fintype.card (n q.1)) (averageImAt H P z q.1 q.2) (T q.1)
      (point (n q.1) (z q.1) q.2).im
  have hj (q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1)) : (q.2 : ℕ) ≤ Fintype.card (n q.1) ^ 12 :=
    Nat.lt_succ_iff.1 q.2.isLt
  have hΨ : ∀ᶠ q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1) in
      comap (fun q ↦ Fintype.card (n q.1)) atTop,
      Ψ q ≤ (Fintype.card (n q.1) : ℝ) ^ (-(γ / 4)) := by
    have h := (eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (K + 3)
      (show -(γ / 2) < -(γ / 4) by linarith)).and hT1
    rw [show (fun q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1) ↦ Fintype.card (n q.1)) =
      (fun i ↦ Fintype.card (n i)) ∘ Sigma.fst from rfl, ← comap_comap]
    filter_upwards [h.comap Sigma.fst] with q ⟨h1, h2⟩
    exact (errorBound_le (S.card_pos q.1) (S.scales q.1 (hj q)).2.2 h2 hK hγ hγ1
      (S.rpow_le q.1 (hj q))).trans h1
  have h1 := stochDominated_norm_average_diagonalError
    (ι := Σ i, Fin (Fintype.card (n i) ^ 12 + 1)) (P := fun q ↦ P q.1) (H := fun q ↦ H q.1)
    (z := fun q ↦ point (n q.1) (z q.1) q.2) (c := γ / 4) (K := K₂)
    (Ψ := fun q ↦ min (Ψ q) ((Fintype.card (n q.1) : ℝ) ^ (-(γ / 4))))
    (fun q ↦ S.wigner q.1) (fun q ↦ S.flat q.1) (fun q ↦ S.moments q.1)
    (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) hγ
    (fun q ↦ (S.grid q.1 (hj q)).2.1) (by positivity) (fun q ↦ le_min ?_ ?_)
    (fun q ↦ min_le_right _ _) ?_ ?_ (w := fun q ↦ y q.1 q.2) (B := B) fun q ↦ hy q.1 _ (hj q)
  · have h2 := StochDominated.forall_le (κ := fun i ↦ Fin (Fintype.card (n i) ^ 12 + 1)) (C := 13)
      (U := fun i j ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i j k * errorAt H P z i ω j k‖)
      (V := fun i j _ ↦ min (Ψ ⟨i, j⟩) ((Fintype.card (n i) : ℝ) ^ (-(γ / 4))) ^ 2)
      eventually_card_grid_le h1 hε
    refine h2.mono fun i ω hω j hj' ↦ (hω ⟨j, Nat.lt_succ_of_le hj'⟩).trans ?_
    have := errorBound_nonneg (Fintype.card (n i)) (averageImAt H P z i j) (T i) (S.grid i hj').1
    gcongr
    exact min_le_left _ _
  · have h2 := (S.grid q.1 (hj q)).1
    have h3 := (S.scales q.1 (hj q)).2.1
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hN q.1])]
    exact Real.rpow_le_rpow_of_exponent_le (hN q.1) (by linarith)
  · refine (S.rough.comp Sigma.fst).mono fun q ω hω k ↦ ?_
    obtain ⟨hpos, -, -, hre, hnorm⟩ := S.grid q.1 (hj q)
    have h2 := S.near q.1 _ hre hpos hnorm _ (hω _ (hj q)).1
    exact ⟨h2.norm_diag_le k, h2.norm_inv_diag_le k⟩
  · intro δ hδ
    refine ((S.errors hT0 hθ hδ).comp fun q : Σ q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1),
      {x : n q.1 × n q.1 // x.1 ≠ x.2} ↦ q.1.1).mono_eventually ?_
    have h2 := hΨ.comap (Sigma.fst (β := fun q : Σ i, Fin (Fintype.card (n i) ^ 12 + 1) ↦
      {x : n q.1 × n q.1 // x.1 ≠ x.2}))
    rw [comap_comap] at h2
    filter_upwards [h2] with q hq ω hω
    rw [Set.mem_ofPred_eq, min_eq_left hq]
    exact (hω _ (hj q.1)).2 _ _ q.2.property

/-- **One step of the improvement.** A bound `Q` of the bad component on the grid improves by a power of `N`,
as long as the cubic polynomial at `Q` dominates the averaged errors for `Q`. -/
@[blueprint "lem:grid-improve"
  (title := /-- One improvement of the projection bound -/)
  (statement := /-- Under \cref{def:continuity-setting}, let $0<a\le\gamma$, $B>0$, $Q\ge0$, $X_j=N\operatorname{Im}z_j$. Suppose eventually $N^{-1+7a}\le Q\le1$ and $N^{17a}((v_j+Q)/X_j+X_j^{-2})\le Bp_j(Q)$ throughout the grid of \cref{def:continuity-polynomial}. An overwhelming probability bound $Q$ for all $\theta_j$ improves to $N^{-a}Q$. -/)
  (proof := /-- Apply \cref{prop:continuity-step} with \cref{lem:grid-errors-of-projection,lem:grid-averages-of-projection,prop:continuity-rough} for both weights of \cref{def:matrix-cubic-stable}. Use \cref{lem:continuity-grid,lem:continuity-scales,lem:continuity-rpow-le,lem:continuity-card-pos,lem:cubic-error-bound-nonneg,lem:cubic-error-bound-small,lem:cubic-error-bound-sq,lem:size-absorb-const,lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "lemma")]
private theorem improve (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ γ) {Q : ι → ℝ} {B : ℝ} (hB : 0 < B)
    (hQ0 : ∀ i, 0 ≤ Q i) (hQ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ) ^ (-1 + 7 * ε₀) ≤ Q i ∧ Q i ≤ 1)
    (hcrit : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, ∀ j ≤ Fintype.card (n i) ^ 12,
      (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * ((averageImAt H P z i j + Q i) /
        (Fintype.card (n i) * (point (n i) (z i) j).im) +
          ((Fintype.card (n i) * (point (n i) (z i) j).im) ^ 2)⁻¹) ≤
            B * polynomialAt H P z i j (Q i))
    (hθ : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12, badAt H P z i ω j ≤ Q i}) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        badAt H P z i ω j ≤ Q i / (Fintype.card (n i) : ℝ) ^ ε₀} := by
  have hγ := S.γ_pos
  have hK := S.one_le_K
  have hQ1 : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, Q i ≤ 1 := hQ.mono fun i h ↦ h.2
  have hw (i : ι) (j : ℕ) (hj : j ≤ Fintype.card (n i) ^ 12) (k : n i) :=
    let ⟨hpos, _, _, hre, hnorm⟩ := S.grid i hj
    ((S.stable i).norm_weight_le _ hre hpos hnorm k).2
  have h1 := S.errors hQ0 hθ (show 0 < ε₀ / 4 by positivity)
  have h2 := S.averages hQ0 hQ1 hθ (y := fun i j ↦ t i (point (n i) (z i) j))
    (fun i j hj k ↦ (hw i j hj k).1) (half_pos hε₀)
  have h3 := S.averages hQ0 hQ1 hθ (y := fun i j ↦ t' i (point (n i) (z i) j))
    (fun i j hj k ↦ (hw i j hj k).2) (half_pos hε₀)
  refine S.continuity hε₀ hQ (D := fun i _ j ↦ (Fintype.card (n i) : ℝ) ^ (ε₀ / 4) *
    errorBound (Fintype.card (n i)) (averageImAt H P z i j) (Q i) (point (n i) (z i) j).im)
    (((h1.inter h2).inter (h3.inter S.rough)).mono_eventually ?_)
  filter_upwards [hQ1, hcrit, eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (K + 3)
    (show ε₀ / 4 + -(γ / 2) < 0 by linarith), eventually_const_mul_rpow_le
    (fun i ↦ Fintype.card (n i)) (18 * K ^ 2 * B + 1) (show ε₀ / 2 + 15 * ε₀ < 17 * ε₀ by linarith)]
    with i hQ1 hcrit hi1 hi2 ω ⟨⟨h1, h2⟩, h3, h4⟩ j hj _
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast S.card_pos i
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  obtain ⟨g1, -, -, -, -⟩ := S.grid i hj
  obtain ⟨v0, v1, v2⟩ := S.scales i hj
  have hE0 := errorBound_nonneg (Fintype.card (n i)) (averageImAt H P z i j) (Q i) g1
  have hE1 := errorBound_le (S.card_pos i) v2 hQ1 hK hγ S.γ_le (S.rpow_le i hj)
  have hE2 := errorBound_sq_le (S.card_pos i) v1.le (hQ0 i) g1 hK v0
  have b2 := h2 j hj
  have b3 := h3 j hj
  have hc := hcrit j hj
  set E := errorBound (Fintype.card (n i)) (averageImAt H P z i j) (Q i) (point (n i) (z i) j).im
  set Y := (averageImAt H P z i j + Q i) / (Fintype.card (n i) * (point (n i) (z i) j).im) +
    ((Fintype.card (n i) * (point (n i) (z i) j).im) ^ 2)⁻¹
  have hY : 0 < Y := by
    have := hQ0 i
    positivity
  refine ⟨(h4 j hj).1, ?_, (h1 j hj).1, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hE1 (by positivity)).trans ?_
    rw [Real.rpow_zero, Real.rpow_add hN0] at hi1
    linarith
  · have e0 : ((Fintype.card (n i) : ℝ) ^ (ε₀ / 4)) ^ 2 = (Fintype.card (n i) : ℝ) ^ (ε₀ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    have e1 : ((Fintype.card (n i) : ℝ) ^ ε₀) ^ 15 = (Fintype.card (n i) : ℝ) ^ (15 * ε₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    rw [mul_pow, e0, e1]
    rw [Real.rpow_add hN0] at hi2
    set a := (Fintype.card (n i) : ℝ) ^ (ε₀ / 2)
    set u := (Fintype.card (n i) : ℝ) ^ (15 * ε₀)
    have ha : 0 < a := by positivity
    have hu : 0 < u := by positivity
    have a1 : K * (a * E ^ 2 + a * E ^ 2 + a * E ^ 2) * u ≤ 18 * K ^ 2 * (a * u) * Y := by
      calc _ = 3 * K * (a * u) * E ^ 2 := by ring
        _ ≤ 3 * K * (a * u) * (6 * K * Y) := by gcongr
        _ = _ := by ring
    refine lt_of_le_of_lt (le_trans (by gcongr) a1) (lt_of_mul_lt_mul_left ?_ hB.le)
    calc B * (18 * K ^ 2 * (a * u) * Y) = 18 * K ^ 2 * B * (a * u) * Y := by ring
      _ < (18 * K ^ 2 * B + 1) * (a * u) * Y := by
        have : 0 < a * u * Y := by positivity
        linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_right hi2 hY.le).trans hc

/-- The target `N ^ (17 ε₀) * e` is at most `1` for large `N`. -/
@[blueprint "lem:grid-target-small"
  (title := /-- The target tends below one -/)
  (statement := /-- Under \cref{def:continuity-setting}, if $17a<\delta$ and eventually $e\le BN^{-\delta}$ then eventually $N^{17a}e\le1$. -/)
  (proof := /-- Apply \cref{lem:continuity-card-pos,lem:size-absorb-const}. -/)
  (latexEnv := "lemma")]
private theorem eventually_target_le_one (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε₀ δ B : ℝ} (hεδ : 17 * ε₀ < δ) {e : ι → ℝ}
    (hup : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      e i ≤ B * (Fintype.card (n i) : ℝ) ^ (-δ)) :
    ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e i ≤ 1 := by
  filter_upwards [hup, eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) B
    (show 17 * ε₀ + -δ < 0 by linarith)] with i hi hi'
  have h0 : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast S.card_pos i
  rw [Real.rpow_zero, Real.rpow_add h0] at hi'
  calc _ ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * (B * (Fintype.card (n i) : ℝ) ^ (-δ)) := by
        gcongr
    _ ≤ 1 := by linarith

/-- **The final bound of the bad component on the grid.** Here `e` is any scale such that the cubic polynomial
dominates the averaged errors above `e`. -/
@[blueprint "lem:grid-final"
  (title := /-- Final projection estimate -/)
  (statement := /-- Under \cref{def:continuity-setting}, let $0<a\le\gamma/16$, $17a<\delta$, $B\ge1$ and $e\ge0$. Suppose eventually $N^{-1}\le Be$, $e\le BN^{-\delta}$ and $\tau((v_j+T)/X_j+X_j^{-2})\le Bp_j(T)$ for all grid points, $B\le\tau\le N^\delta$ and $T\ge\tau e$, with notation as in \cref{lem:grid-improve}. Then with overwhelming probability $\theta_j\le N^{17a}e$ throughout the grid. -/)
  (proof := /-- Start with \cref{prop:continuity-rough} and apply \cref{lem:grid-improve} at least $1/a$ times, taking the maximum with the target at each step. Use \cref{lem:grid-target-small,lem:continuity-card-pos,lem:size-absorb-const,lem:size-const-le,lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "lemma")]
private theorem final (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {ε₀ δ B : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ γ / 16) (hεδ : 17 * ε₀ < δ) (hB : 1 ≤ B)
    {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (hlow : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, (Fintype.card (n i) : ℝ)⁻¹ ≤ B * e i)
    (hup : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      e i ≤ B * (Fintype.card (n i) : ℝ) ^ (-δ))
    (hcrit : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, ∀ j ≤ Fintype.card (n i) ^ 12,
      ∀ τ T : ℝ, B ≤ τ → τ ≤ (Fintype.card (n i) : ℝ) ^ δ → τ * e i ≤ T →
        τ * ((averageImAt H P z i j + T) / (Fintype.card (n i) * (point (n i) (z i) j).im) +
          ((Fintype.card (n i) * (point (n i) (z i) j).im) ^ 2)⁻¹) ≤ B * polynomialAt H P z i j T) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12,
        badAt H P z i ω j ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e i} := by
  have hγ := S.γ_pos
  have hγ1 := S.γ_le
  have hB0 : 0 < B := by linarith
  have h1 (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast S.card_pos i
  have h0 (i : ι) : (0 : ℝ) < Fintype.card (n i) := by linarith [h1 i]
  -- lower bound of the target
  have hlow' : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ) ^ (-1 + 7 * ε₀) ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e i := by
    filter_upwards [hlow, eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) B
      (show 7 * ε₀ < 17 * ε₀ by linarith)] with i hi hi'
    refine le_of_mul_le_mul_left ?_ hB0
    calc B * (Fintype.card (n i) : ℝ) ^ (-1 + 7 * ε₀) =
        B * (Fintype.card (n i) : ℝ) ^ (7 * ε₀) * (Fintype.card (n i) : ℝ)⁻¹ := by
          rw [Real.rpow_add (h0 i), Real.rpow_neg_one]; ring
      _ ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * (B * e i) := by have := h0 i; gcongr
      _ = _ := by ring
  have hup' := S.eventually_target_le_one hεδ hup
  have key (k : ℕ) : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j ≤ Fintype.card (n i) ^ 12, badAt H P z i ω j ≤
        max ((Fintype.card (n i) : ℝ) ^ (-(γ / 16) - k * ε₀))
          ((Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e i)} := by
    induction k with
    | zero =>
      refine S.rough.mono fun i ω hω j hj ↦ (hω j hj).2.trans ?_
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact le_max_left _ _
    | succ k ih =>
      refine (S.improve hε₀ (by linarith) hB0 (fun i ↦ ?_) ?_ ?_ ih).mono fun i ω hω j hj ↦
        (hω j hj).trans ?_
      · exact le_max_of_le_left (by positivity)
      · filter_upwards [hlow', hup'] with i hi hi'
        exact ⟨hi.trans (le_max_right _ _), max_le (Real.rpow_le_one_of_one_le_of_nonpos (h1 i)
          (by have : 0 ≤ (k : ℝ) * ε₀ := by positivity
              linarith)) hi'⟩
      · filter_upwards [hcrit, eventually_const_le_rpow (fun i ↦ Fintype.card (n i)) B
          (show 0 < 17 * ε₀ by positivity)] with i hi hi' j hj
        exact hi j hj _ _ hi' (Real.rpow_le_rpow_of_exponent_le (h1 i) hεδ.le) (le_max_right _ _)
      · rw [← max_div_div_right (by have := h0 i; positivity)]
        refine max_le_max (le_of_eq ?_) (div_le_self
          (mul_nonneg (by have := h0 i; positivity) (he i))
          (Real.one_le_rpow (h1 i) hε₀.le))
        rw [← Real.rpow_sub (h0 i)]
        congr 1; push_cast; ring
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / ε₀)
  rw [div_le_iff₀ hε₀] at hk
  refine (key k).mono_eventually ?_
  filter_upwards [hlow'] with i hi ω hω j hj
  refine (hω j hj).trans (max_le (le_trans ?_ hi) le_rfl)
  exact Real.rpow_le_rpow_of_exponent_le (h1 i) (by linarith)

/-- The final bounds of the errors, as inequalities between numbers. -/
@[blueprint "lem:grid-final-errors"
  (title := /-- Final numerical bounds -/)
  (statement := /-- Let $N,K,B\ge1$, $0<\gamma\le1$, $0<\eta\le Kv$, $v\le K$, $X=N\eta\ge N^\gamma$, $a>0$, $e\ge0$, $T=N^{17a}e\le1$ and $(v+e)/X+X^{-2}\le Be$. Suppose $(K+3)N^{a-\gamma/2}\le1$ and $(K(K+5)+K(1+6KB)+6KB)N^{19a}\le N^\varepsilon$. For $D=N^a\Psi(T)$ of \cref{def:cubic-error-bound}, $D\le1$, $K(T+D)\le N^\varepsilon(\sqrt{v/X}+X^{-1}+e)$ and $K(T+D^2)+N^a\Psi(T)^2\le N^\varepsilon e$. -/)
  (proof := /-- Apply \cref{lem:cubic-error-bound-small,lem:cubic-error-bound-sq,lem:cubic-error-bound-sum,lem:cubic-error-bound-final}. -/)
  (latexEnv := "lemma")]
private theorem errorBound_final {N : ℕ} {v e η K B γ ε₀ ε T : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hv : 0 ≤ v) (hvK : v ≤ K)
    (hηv : η ≤ K * v) (hx : (N : ℝ) ^ γ ≤ N * η) (he : 0 ≤ e) (hT : T = (N : ℝ) ^ (17 * ε₀) * e)
    (hT1 : T ≤ 1) (hself : (v + e) / (N * η) + ((N * η) ^ 2)⁻¹ ≤ B * e)
    (hi1 : (K + 3) * (N : ℝ) ^ (ε₀ + -(γ / 2)) ≤ (N : ℝ) ^ (0 : ℝ))
    (hi2 : (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) * (N : ℝ) ^ (19 * ε₀) ≤
      (N : ℝ) ^ ε) :
    (N : ℝ) ^ ε₀ * errorBound N v T η ≤ 1 ∧
      K * (T + (N : ℝ) ^ ε₀ * errorBound N v T η) ≤
        (N : ℝ) ^ ε * (√(v / (N * η)) + (N * η)⁻¹ + e) ∧
      K * (T + ((N : ℝ) ^ ε₀ * errorBound N v T η) ^ 2) +
        (N : ℝ) ^ ε₀ * errorBound N v T η ^ 2 ≤ (N : ℝ) ^ ε * e := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT0 : 0 ≤ T := hT ▸ by positivity
  have hE2 := errorBound_sq_le hN hv hT0 hη hK hηv
  have hE3 := errorBound_le_add hN hv hT0 hη hK hηv
  have ha17 : (N : ℝ) ^ (17 * ε₀) = ((N : ℝ) ^ ε₀) ^ 17 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have ha19 : (N : ℝ) ^ (19 * ε₀) = ((N : ℝ) ^ ε₀) ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  constructor
  · refine (mul_le_mul_of_nonneg_left (errorBound_le hN hvK hT1 hK hγ hγ1 hx)
      (by positivity)).trans ?_
    rw [Real.rpow_zero, Real.rpow_add hN0] at hi1
    linarith
  · rw [ha17] at hT
    rw [ha19] at hi2
    subst hT
    exact law_le_of_errorBound (Real.one_le_rpow hN1 hε₀.le) hK hB he (by positivity) hv hE3 hE2
      hself hi2

/-- The law for one matrix, from the bounds of the errors for the final bound of the bad component. -/
@[blueprint "lem:grid-law-of-errors"
  (title := /-- Entrywise and averaged bounds at the endpoint -/)
  (statement := /-- In \cref{def:continuity-setting} with the numerical assumptions of \cref{lem:grid-final-errors} at $z$, suppose the diagonal is within $r$, $\theta\le T$, errors and off-diagonal entries have modulus at most $D$, and the weighted perturbation estimate (5) of \cref{def:matrix-cubic-stable} holds for $W=1$ and weights $y,y'$ with the $y'$-average error at most $N^a\Psi(T)^2$. Then the entry and $y$-average errors have the respective bounds of \cref{lem:grid-final-errors}. -/)
  (proof := /-- Use \cref{lem:vertical-grid-end,lem:continuity-scales,lem:continuity-card-pos,lem:continuity-rpow-le,lem:continuity-im-pos,lem:cubic-error-bound-nonneg,lem:grid-final-errors}. Combine the perturbation bounds of \cref{def:matrix-cubic-stable} by \cref{lem:norm-sub-diagonal-entry}. -/)
  (latexEnv := "lemma")]
private theorem law_of_errors (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {i : ι} {ω : Ω i} {ε₀ ε B e : ℝ} (hε₀ : 0 < ε₀) (hB : 1 ≤ B) (he : 0 ≤ e)
    (hT1 : (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e ≤ 1)
    (hself : (averageIm (varianceMatrix (H i) (P i)) (z i) + e) / (Fintype.card (n i) * (z i).im) +
      ((Fintype.card (n i) * (z i).im) ^ 2)⁻¹ ≤ B * e)
    (hi1 : (K + 3) * (Fintype.card (n i) : ℝ) ^ (ε₀ + -(γ / 2)) ≤
      (Fintype.card (n i) : ℝ) ^ (0 : ℝ))
    (hi2 : (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) *
      (Fintype.card (n i) : ℝ) ^ (19 * ε₀) ≤ (Fintype.card (n i) : ℝ) ^ ε) {y y' : n i → ℂ}
    (hav : ∀ (A : Matrix (n i) (n i) ℂ) (D : ℝ), A.IsHermitian → D ≤ 1 →
      (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) 0 A (z i) k‖ ≤ D) →
      (∀ k, ‖greenFunction A (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k‖ ≤ r) →
      ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y k * (greenFunction A (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
        K * 1 * (badSize (varianceMatrix (H i) (P i)) A (z i) + D ^ 2) +
          ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y' k *
            diagonalError (varianceMatrix (H i) (P i)) 0 A (z i) k‖)
    (b1 : ∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) 0 (H i ω) (z i) k‖ ≤
      (Fintype.card (n i) : ℝ) ^ ε₀ * errorBound (Fintype.card (n i))
        (averageIm (varianceMatrix (H i) (P i)) (z i)) ((Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e)
        (z i).im)
    (b2 : ∀ a b, a ≠ b → ‖greenFunction (H i ω) (z i) a b‖ ≤
      (Fintype.card (n i) : ℝ) ^ ε₀ * errorBound (Fintype.card (n i))
        (averageIm (varianceMatrix (H i) (P i)) (z i)) ((Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e)
        (z i).im)
    (b3 : ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y' k *
        diagonalError (varianceMatrix (H i) (P i)) 0 (H i ω) (z i) k‖ ≤
      (Fintype.card (n i) : ℝ) ^ ε₀ * errorBound (Fintype.card (n i))
        (averageIm (varianceMatrix (H i) (P i)) (z i)) ((Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e)
        (z i).im ^ 2)
    (hcl : ∀ k, ‖greenFunction (H i ω) (z i) k k -
      QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k‖ ≤ r)
    (b5 : badSize (varianceMatrix (H i) (P i)) (H i ω) (z i) ≤
      (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e) :
    ω ∈ localLawEvent (H i) (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) (z i) y
      ((Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
        (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + e))
      ((Fintype.card (n i) : ℝ) ^ ε * e) := by
  have hK := S.one_le_K
  obtain ⟨v0, v1, v2⟩ := S.scales i le_rfl
  have hxγ := S.rpow_le i le_rfl
  have hgp : point (n i) (z i) (Fintype.card (n i) ^ 12) = z i :=
    gridPoint_self _ (pow_ne_zero _ (S.card_pos i).ne')
  have hzR : ‖z i‖ ≤ R := by linarith [S.norm_le i]
  simp only [averageImAt, hgp] at v0 v1 v2 hxγ
  have hT0 : 0 ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e := by positivity
  have hE0 := errorBound_nonneg (Fintype.card (n i))
    (averageIm (varianceMatrix (H i) (P i)) (z i)) ((Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e)
    (S.im_pos i)
  obtain ⟨hD1, c1, c2⟩ := errorBound_final (S.card_pos i) hK hB hε₀ S.γ_pos S.γ_le (S.im_pos i)
    v1.le v2 v0 hxγ he rfl hT1 hself hi1 hi2
  set T := (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e
  set E := errorBound (Fintype.card (n i)) (averageIm (varianceMatrix (H i) (P i)) (z i)) T (z i).im
  set a := (Fintype.card (n i) : ℝ) ^ ε₀
  have ha : 0 ≤ a := by positivity
  refine ⟨norm_sub_diagonal_apply_le (fun k ↦ ?_) fun k k' h ↦ ?_, ?_⟩
  · refine ((S.stable i).norm_sub_le _ rfl (S.im_pos i) hzR (H i ω) _
      ((S.wigner i).isHermitian ω) hD1
      b1 hcl k).trans (le_trans ?_ c1)
    gcongr
  · refine (b2 k k' h).trans (le_trans ?_ c1)
    calc a * E ≤ K * (a * E) := le_mul_of_one_le_left (by positivity) hK
      _ ≤ K * (T + a * E) := by gcongr; linarith
  · refine (hav (H i ω) _ ((S.wigner i).isHermitian ω) hD1 b1 hcl).trans (le_trans ?_ c2)
    rw [mul_one]
    gcongr

/-- **The law at the target**, for an abstract scale `e` of the averaged error. -/
@[blueprint "lem:grid-law"
  (title := /-- Local law from grid estimates -/)
  (statement := /-- In \cref{def:continuity-setting} suppose the scale conditions of \cref{lem:grid-final} hold with $\delta>0$, and eventually $(v+e)/X+X^{-2}\le Be$ at $X=N\operatorname{Im}z$. For weights of modulus at most one and $\varepsilon>0$ the entrywise and averaged bounds of \cref{lem:grid-law-of-errors} hold with overwhelming probability. -/)
  (proof := /-- Choose $a$ with $17a<\delta$, $19a<\varepsilon$, $0<a\le\gamma/16$. Apply \cref{lem:grid-final,lem:grid-target-small,lem:grid-errors-of-projection,lem:grid-averages-of-projection,prop:continuity-rough} using the weights from \cref{def:matrix-cubic-stable}. At the endpoint use \cref{lem:vertical-grid-end,lem:continuity-card-pos,lem:continuity-im-pos,lem:size-absorb-const,lem:overwhelming-mono-eventually,lem:grid-law-of-errors}. -/)
  (latexEnv := "lemma")]
private theorem law (S : ContinuitySetting H P z C Φ R r K K₂ l γ μ w t t')
    {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (hlow : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, (Fintype.card (n i) : ℝ)⁻¹ ≤ B * e i)
    (hup : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      e i ≤ B * (Fintype.card (n i) : ℝ) ^ (-δ))
    (hcrit : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, ∀ j ≤ Fintype.card (n i) ^ 12,
      ∀ τ T : ℝ, B ≤ τ → τ ≤ (Fintype.card (n i) : ℝ) ^ δ → τ * e i ≤ T →
        τ * ((averageImAt H P z i j + T) / (Fintype.card (n i) * (point (n i) (z i) j).im) +
          ((Fintype.card (n i) * (point (n i) (z i) j).im) ^ 2)⁻¹) ≤ B * polynomialAt H P z i j T)
    (hself : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (averageIm (varianceMatrix (H i) (P i)) (z i) + e i) / (Fintype.card (n i) * (z i).im) +
        ((Fintype.card (n i) * (z i).im) ^ 2)⁻¹ ≤ B * e i)
    {y : ∀ i, n i → ℂ} (hy : ∀ i k, ‖y i k‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + e i)) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * e i} := by
  have hγ := S.γ_pos
  have hK := S.one_le_K
  obtain ⟨ε₀, hε₀, a1, a2, a3⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ γ / 16 ∧ 17 * ε₀ < δ ∧ 19 * ε₀ < ε :=
    ⟨min (γ / 16) (min (δ / 18) (ε / 20)), by positivity, min_le_left _ _,
      by linarith [(min_le_right (γ / 16) _).trans (min_le_left (δ / 18) (ε / 20))],
      by linarith [(min_le_right (γ / 16) _).trans (min_le_right (δ / 18) (ε / 20))]⟩
  have hθ := S.final hε₀ a1 a2 hB he hlow hup hcrit
  have hT0 (i : ι) : 0 ≤ (Fintype.card (n i) : ℝ) ^ (17 * ε₀) * e i :=
    mul_nonneg (by positivity) (he i)
  have hT1 := S.eventually_target_le_one a2 hup
  have hgp (i : ι) : point (n i) (z i) (Fintype.card (n i) ^ 12) = z i :=
    gridPoint_self _ (pow_ne_zero _ (S.card_pos i).ne')
  have hzR (i : ι) : ‖z i‖ ≤ R := by linarith [S.norm_le i]
  choose y' hy' hav using fun i ↦ (S.stable i).average (z i) rfl (S.im_pos i) (hzR i) (y i) 1 (hy i)
  have h2 := S.averages hT0 hT1 hθ (y := fun i _ ↦ y' i) (fun i _ _ k ↦ hy' i k) hε₀
  refine (((S.errors hT0 hθ hε₀).inter h2).inter (S.rough.inter hθ)).mono_eventually ?_
  filter_upwards [hT1, hself, eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (K + 3)
    (show ε₀ + -(γ / 2) < 0 by linarith), eventually_const_mul_rpow_le
    (fun i ↦ Fintype.card (n i)) (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) a3]
    with i hT1 hself hi1 hi2 ω ⟨⟨h1, h2⟩, h3, h4⟩
  have b4 := (h3 _ le_rfl).1
  have b1 := h1 _ le_rfl
  have b3 := h2 _ le_rfl
  have b5 := h4 _ le_rfl
  simp only [CloseAt, badAt, errorAt, averageImAt, hgp] at b1 b3 b4 b5
  exact S.law_of_errors hε₀ hB (he i) hT1 hself hi1 hi2 (hav i) b1.1 b1.2 b3
    (fun k ↦ by simpa using (b4 k k).trans S.l_le) b5

end ContinuitySetting

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hb : ∀ i, SolutionBoundedOn (varianceMatrix (H i) (P i)) {(z i).re} Φ)
  (hst : ∀ i, IsCubicStable (varianceMatrix (H i) (P i)) {(z i).re} R r K (w i) (t i) (t' i))
  (hK : 1 ≤ K)
  (hr : 0 < r) (hne : ∀ i, Nonempty (n i)) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hz1 : ∀ i, (z i).im ≤ 1)
  (hR : ∀ i, ‖z i‖ + 1 ≤ R)

include hW hC hμ hb hst hK hr hne hγ hγ1 hz hz1 hR in
/-- **The local law for an abstract scale.** Consider Wigner-type matrices of dimension `N` with flat
variance matrices, with bounded solution and stability above `Re z`, and
spectral parameters with `N ^ (-1 + γ) ≤ Im z ≤ 1`. Let `e ≥ 0` be such that at every point `x` above `z` the cubic polynomial with the
coefficients at `x` dominates the averaged errors above `e`, in the sense of `hcrit`. Then averages of
`G - m` are at most `N ^ ε * e`, and the entries of `G - diag m` are at most
`N ^ ε * (√(v / (N Im z)) + (N Im z)⁻¹ + e)`. The variance matrices need not be primitive: stability is a
hypothesis. -/
@[blueprint "thm:local-law-abstract-scale"
  (title := /-- The local law for an abstract scale -/)
  (statement := /-- Let $\gamma\in(0,1]$, $\delta,r>0$ and $B,K\ge1$. Consider a family of random matrices $H$ of dimension $N\ge1$ of Wigner type, \cref{def:wigner-type}, with flat variance matrices, \cref{def:flat}, and relative moment bounds, \cref{def:relative-moment-bounds}, with the same constants $C,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$ above $\operatorname{Re}z$, \cref{def:matrix-solution-bounded-on}, and the variance matrices are stable on that line with constants $R,r,K$, \cref{def:matrix-cubic-stable}, and spectral parameters with $N^{-1+\gamma}\le\operatorname{Im}z\le1$, $|z|+1\le R$. Let $v,A$ and $B_x$ be the scales of \cref{def:matrix-average-im,def:matrix-linear-scale,def:matrix-quadratic-scale}. Let $e\ge0$ depend on the index, and suppose that for large $N$: (1) $N^{-1}\le Be$ and $e\le BN^{-\delta}$; (2) if $\operatorname{Re}x=\operatorname{Re}z$, $\operatorname{Im}z\le\operatorname{Im}x\le1$, $B\le\tau\le N^\delta$ and $\tau e\le T$, then $\tau\big(\frac{v(x)+T}{N\operatorname{Im}x}+\frac1{(N\operatorname{Im}x)^2}\big)\le B\big(T^3+B_x(x)T^2+A(x)T\big)$; (3) $\frac{v(z)+e}{N\operatorname{Im}z}+\frac1{(N\operatorname{Im}z)^2}\le Be$. Let $|y_k|\le1$ and $\varepsilon>0$. Then, with overwhelming probability, \cref{def:overwhelming}, $|G_{ab}(z)-m_a(z)\delta_{ab}|\le N^\varepsilon\big(\sqrt{\frac{v(z)}{N\operatorname{Im}z}}+\frac1{N\operatorname{Im}z}+e\big)$ for all $a,b$, and $|\frac1N\sum_ky_k(G_{kk}(z)-m_k(z))|\le N^\varepsilon e$. -/)
  (proof := /-- Construct \cref{def:continuity-setting} from \cref{thm:qve-solution-spec,lem:qve-solution-bounded-solution,lem:variance-nonneg,lem:near-diagonal-of-close-qve}. Apply \cref{lem:grid-law}, using \cref{lem:vertical-grid-re,lem:vertical-grid-im-mem} to restrict the critical inequality to the grid. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_localLaw_of_scale {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i)
    (hlow : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, (Fintype.card (n i) : ℝ)⁻¹ ≤ B * e i)
    (hup : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      e i ≤ B * (Fintype.card (n i) : ℝ) ^ (-δ))
    (hcrit : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, ∀ x : ℂ, x.re = (z i).re →
      (z i).im ≤ x.im → x.im ≤ 1 → ∀ τ T : ℝ, B ≤ τ → τ ≤ (Fintype.card (n i) : ℝ) ^ δ →
        τ * e i ≤ T → τ * ((averageIm (varianceMatrix (H i) (P i)) x + T) /
          (Fintype.card (n i) * x.im) + ((Fintype.card (n i) * x.im) ^ 2)⁻¹) ≤
          B * (T ^ 3 + quadraticScale (varianceMatrix (H i) (P i)) x * T ^ 2 +
            linearScale (varianceMatrix (H i) (P i)) x * T))
    (hself : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (averageIm (varianceMatrix (H i) (P i)) (z i) + e i) / (Fintype.card (n i) * (z i).im) +
        ((Fintype.card (n i) * (z i).im) ^ 2)⁻¹ ≤ B * e i)
    {y : ∀ i, n i → ℂ} (hy : ∀ i k, ‖y i k‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | (∀ a b, ‖(greenFunction (H i ω) (z i) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(averageIm (varianceMatrix (H i) (P i)) (z i) /
          (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + e i)) ∧
        ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, y i k * (greenFunction (H i ω) (z i) k k -
          QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖ ≤
            (Fintype.card (n i) : ℝ) ^ ε * e i} := by
  obtain ⟨K₂, l, hK₂, hl, hKl, hnear⟩ := exists_forall_isNearDiagonal.{u} Φ R 0 C
  have hbd (i : ι) (x : ℂ) (hre : x.re = (z i).re) (hx : 0 < x.im) :=
    (QVE.isSolution_solution (varianceMatrix (H i) (P i)).toKernel measurable_zero
      hx).isBoundedSolution hx (hb i x hre hx)
  have S : ContinuitySetting H P z C Φ R r K K₂ (min l r) γ μ w t t' :=
    { nonempty := hne
      wigner := hW
      flat := hC
      moments := hμ
      stable := hst
      bounded := hbd
      near := fun i x hre hx hxR G hG ↦ by
        have h1 := hnear (varianceMatrix_nonneg _ _) (hC i) (by simp) hxR (hbd i x hre hx)
          fun a b ↦ (hG a b).trans (min_le_left _ _)
        refine ⟨h1.norm_diag_le, h1.norm_inv_diag_le, fun a b hab ↦ ?_⟩
        have h2 := hG a b
        rwa [Matrix.sub_apply, diagonal_apply_ne _ hab, sub_zero] at h2
      one_le_K := hK
      one_le_K₂ := hK₂
      l_pos := lt_min hl hr
      l_le := min_le_right _ _
      mul_l_le := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hKl
      γ_pos := hγ
      γ_le := hγ1
      le_im := hz
      im_le := hz1
      norm_le := hR }
  refine S.law hδ hB he hlow hup (hcrit.mono fun i hi j hj τ T h1 h2 h3 ↦ ?_) hself hy hε
  have h := gridPoint_im_mem (hz1 i) hj
  exact hi _ (gridPoint_re _ _ _) h.1 h.2 τ T h1 h2 h3

end Family

end RandomMatrix

end

end
