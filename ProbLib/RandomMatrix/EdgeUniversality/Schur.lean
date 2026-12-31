/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.LinearAlgebra.Resolvent.Schur
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
import ProbLib.RandomMatrix.Model.Independence

/-!
# Schur complements for a diagonal deformation

Removing a row changes the normalized trace by at most the reciprocal of the dimension times
the inverse height. Together with the Ward identity this bounds the size of the centred
quadratic form in the removed row in terms of the full trace.

## Main statements

* `RandomMatrix.overwhelminglyLikely_forall_norm_schur_le` controls the reciprocals of all
  diagonal entries at one point, uniformly in the deformation and the variance.

## Tags

Green function, Schur complement, Gaussian ensemble, stochastic domination
-/

public section

open Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

/-! ### Removing one row -/

section Row

variable {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}

/-- Delete one row in the normalized trace, then use Ward to estimate the minor. -/
@[blueprint "lem:edge-minor-trace"
  (title := /-- Trace and quadratic scale of a minor -/)
  (statement := /-- For Hermitian $B$, $\eta=\Im z>0$, $Q=(N\eta)^{-1}$, let $g$ and $g_i$ be the traces of the resolvent and its minor omitting $i$, both divided by $N$. Then $|g-g_i|\le Q$ and $\|G^{(i)}\|_{\rm F}/N\le\sqrt{(\Im g+Q)Q}$. -/)
  (proof := /-- Use \cref{cor:trace-minor,lem:green-minor-trace} and sum \cref{prop:ward-minor} over rows. -/)
  (latexEnv := "lemma")]
private theorem trace_and_minor_le (hB : B.IsHermitian) (hz : 0 < z.im) (i : Fin N) :
    let M := greenMinor B {i} z
    let Q := (N * z.im)⁻¹
    ‖greenTrace B z - (N : ℂ)⁻¹ * M.trace‖ ≤ Q ∧
      √(∑ a, ∑ b, ‖M a b‖ ^ 2) / N ≤ √(((greenTrace B z).im + Q) * Q) := by
  intro M Q
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have htr := hB.norm_trace_greenFunction_sub_trace_greenMinor_le hz.ne' {i}
  rw [← trace_greenMinor, Finset.card_singleton, Nat.cast_one, one_mul, abs_of_pos hz] at htr
  have hdel : ‖greenTrace B z - (N : ℂ)⁻¹ * M.trace‖ ≤ Q := by
    rw [greenTrace, Fintype.card_fin, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (by unfold Q; ring)
  refine ⟨hdel, ?_⟩
  have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans hdel)).1
  rw [Complex.sub_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul] at hi
  calc
    _ = √(((N : ℝ)⁻¹ * M.trace.im) * Q) := by
      conv_lhs => rhs; rw [← Real.sqrt_sq hN.le]
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      simp only [M, hB.sum_norm_sq_greenMinor hz.ne', ← Finset.sum_div, trace, diag_apply,
        Complex.im_sum, Q]
      field_simp
    _ ≤ _ := by gcongr; linarith

/-- Off the deleted row the Gaussian variances are constant, including for the GOE. -/
@[blueprint "lem:edge-schur-row"
  (title := /-- A centred Schur complement -/)
  (statement := /-- For a Gaussian ensemble $U$, put $B=U(\omega)-\operatorname{diag}a$ Hermitian at the chosen outcome, $\Im z>0$. Then $|G_{ii}^{-1}+a_i+z+g|$ is bounded by $|U_{ii}|$, the absolute centred quadratic form in the deleted row and $(N\Im z)^{-1}$ added together. -/)
  (proof := /-- Use \cref{cor:schur-hermitian}. The minor vanishes on the removed row, so \cref{lem:green-minor-row-zero,lem:goe-variances,lem:gue-variances} give the same centring. Apply \cref{lem:edge-minor-trace}. -/)
  (latexEnv := "lemma")]
private theorem norm_schur_row_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → Matrix (Fin N) (Fin N) ℂ} {β : ℝ} (hU : IsGaussianEnsemble U P β)
    {a : Fin N → ℝ} {ω : Ω} (heq : B = U ω - diagonal fun j ↦ (a j : ℂ))
    (hB : B.IsHermitian) (hz : 0 < z.im) (i : Fin N) :
    let M := greenMinor B {i} z
    ‖(greenFunction B z i i)⁻¹ + a i + z + greenTrace B z‖ ≤ ‖U ω i i‖ +
      ‖∑ j, ∑ k, B i j * M j k * B k i - ∑ j, varianceMatrix U P i j * M j j‖ +
        (N * z.im)⁻¹ := by
  intro M
  have hc : ∑ j, varianceMatrix U P i j * M j j = (N : ℂ)⁻¹ * M.trace := by
    rw [trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j
      simp [M, greenMinor_apply_of_mem_left]
    rcases hU with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h.varianceMatrix_eq, hij]
  have hii : B i i = U ω i i - a i := by simp [heq]
  rw [hB.inv_greenFunction_apply_self hz.ne', hii, hc]
  refine le_trans ?_ (add_le_add (norm_sub_le _ _) (trace_and_minor_le hB hz i).1)
  refine le_trans ?_ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  unfold M
  ring

end Row

/-! ### Row concentration and change of scale -/

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {U B : ∀ i, Ω i → Matrix (Fin (N i)) (Fin (N i)) ℂ}
  {a : ∀ i, Fin (N i) → ℝ} {β t : ι → ℝ} {z : ι → ℂ}

/-- Concentrate the entry and quadratic form before scaling the ensemble. -/
@[blueprint "lem:edge-schur-domination"
  (title := /-- Schur estimate at variance one -/)
  (statement := /-- For a family of Gaussian ensembles $U$, $B=U-\operatorname{diag}a$, $\Im z>0$, $Q=(N\Im z)^{-1}$, we have $|G_{kk}^{-1}+a_k+z+g|\prec N^{-1/2}+\sqrt{(\Im g+Q)Q}+Q$ uniformly in the row. -/)
  (proof := /-- Apply \cref{lem:wigner-entry-domination,prop:row-quadratic-domination} using \cref{lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,thm:gaussian-hermitian-moments,lem:gaussian-ensemble-variance}. Add the estimates by \cref{lem:stoch-dominated-add,lem:stoch-dominated-refl}. Use \cref{lem:wigner-shift-hermitian,lem:edge-schur-row,lem:edge-minor-trace,lem:stoch-dominated-mono}. -/)
  (latexEnv := "lemma")]
private theorem stochDominated_norm_schur (hU : ∀ i, IsGaussianEnsemble (U i) (P i) (β i))
    (hB : ∀ i ω, B i ω = U i ω - diagonal fun k ↦ (a i k : ℂ))
    (hz : ∀ i, 0 < (z i).im) (k : ∀ i, Fin (N i)) :
    StochDominated P N (fun i ω ↦ ‖(greenFunction (B i ω) (z i) (k i) (k i))⁻¹ +
      a i (k i) + z i + greenTrace (B i ω) (z i)‖) fun i ω ↦
        let Q := (N i * (z i).im)⁻¹
        (√(N i))⁻¹ + √(((greenTrace (B i ω) (z i)).im + Q) * Q) + Q := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian
  have hW (i) := (hU i).isGaussianHermitian.isWignerType
  have hC (i) : IsFlat (varianceMatrix (U i) (P i)) 2 := fun j l ↦
    ((hU i).varianceMatrix_bounds.1 j l).2
  have hm (i) := hμ (hU i).isGaussianHermitian
  have h₁ := stochDominated_norm_entry hW hC hm k k
  have h₂ := stochDominated_norm_quadratic_greenMinor_sub hW hC hm hB (k := k)
    (T := fun i ↦ {k i}) (by simp) z
  simp only [Fintype.card_fin] at h₁ h₂
  have h₃ := StochDominated.refl (P := P) (size := N)
    (X := fun i _ ↦ (N i * (z i).im)⁻¹) (fun i _ ↦ by have := hz i; positivity)
  have hHerm (i ω) := (hW i).isHermitian_of_eq (hB i) ω
  refine ((h₁.add h₂).add h₃).mono
    (fun i ω ↦ norm_schur_row_le (hU i) (hB i ω) (hHerm i ω) (hz i) (k i)) ?_
  exact fun i ω ↦ add_le_add_left (add_le_add_right
    (trace_and_minor_le (hHerm i ω) (hz i) (k i)).2 _) _

/-- Rescale the full resolvent and its trace together. -/
@[blueprint "lem:edge-schur-scale"
  (title := /-- Change of variance -/)
  (statement := /-- For $c>0$, write $B=H/c$, $w=z/c$, $a=-v/c$, $Q=(N\Im z)^{-1}$. Multiplying the row bound with right side $L(N^{-1/2}+\sqrt{(\Im g_B+Q_B)Q_B}+Q_B)$, $Q_B=(N\Im w)^{-1}$, of the Schur estimate for $B,w,a$ by $c$ gives the one for $H,z,v$ with factors $c$ on the entry term and $c^2$ on the other two terms. -/)
  (proof := /-- Both the Green function and its normalized trace acquire a factor $c$ by \cref{lem:green-smul,def:green-trace}, as does $Q$. -/)
  (latexEnv := "lemma")]
private theorem norm_schur_le_of_smul {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    {v c L : ℝ} {u : ℂ} (hc : 0 < c) (k : Fin m)
    (hb : let B := c⁻¹ • H
          let w := ((c⁻¹ : ℝ) : ℂ) * u
          let Q := (m * w.im)⁻¹
          ‖(greenFunction B w k k)⁻¹ + ((-(c⁻¹ * v) : ℝ) : ℂ) + w + greenTrace B w‖ ≤
            L * ((√m)⁻¹ + √(((greenTrace B w).im + Q) * Q) + Q)) :
    let Q := (m * u.im)⁻¹
    ‖(greenFunction H u k k)⁻¹ - v + u + (c ^ 2 : ℝ) * greenTrace H u‖ ≤
      L * (c * (√m)⁻¹ + c ^ 2 * √(((greenTrace H u).im + Q) * Q) + c ^ 2 * Q) := by
  intro Q
  have htr : greenTrace (c⁻¹ • H) (((c⁻¹ : ℝ) : ℂ) * u) = c * greenTrace H u := by
    rw [greenTrace, greenTrace, greenFunction_smul_mul _ _ (inv_pos.mpr hc).ne',
      trace_smul, smul_eq_mul, Complex.ofReal_inv, inv_inv, mul_left_comm]
  have hQ : (m * (c⁻¹ * u.im))⁻¹ = c * Q := by
    unfold Q
    simp only [_root_.mul_inv_rev, inv_inv]
    ring
  dsimp only at hb
  rw [htr, greenFunction_smul_mul _ _ (inv_pos.mpr hc).ne', Matrix.smul_apply, smul_eq_mul,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, hQ, ← mul_add,
    show c * ((greenTrace H u).im + Q) * (c * Q) =
      c ^ 2 * (((greenTrace H u).im + Q) * Q) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le, Complex.ofReal_inv, inv_inv, _root_.mul_inv_rev] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb hc.le).trans_eq (by ring))
  conv_rhs => lhs; rw [← Real.norm_of_nonneg hc.le, ← Complex.norm_real]
  rw [← norm_mul]
  apply le_of_eq
  congr 1
  push_cast
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp
  ring

/-- **Schur estimate at one point.** The trace in the square root is the random trace of
the full matrix. No a priori bound on individual entries of its resolvent is required. -/
@[blueprint "prop:edge-schur"
  (title := /-- Schur estimate for a diagonal deformation -/)
  (statement := /-- For any family $H=\operatorname{diag}V+\sqrt t U$ with $U$ as in \cref{def:gaussian-ensemble-beta}, $t,\Im z>0$, let $Q=(N\Im z)^{-1}$ and $g$ be the normalized trace of \cref{def:green-trace}. For $\varepsilon>0$, with overwhelming probability all rows satisfy $|G_{kk}^{-1}-V_k+z+tg|\le N^\varepsilon(\sqrt{t/N}+t\sqrt{(\Im g+Q)Q}+tQ)$. -/)
  (proof := /-- Apply \cref{lem:edge-schur-domination} to $H/\sqrt t$ at $z/\sqrt t$, take all rows by \cref{lem:stoch-dominated-forall}, and rescale by \cref{lem:edge-schur-scale}. -/)
  (latexEnv := "proposition")]
theorem overwhelminglyLikely_forall_norm_schur_le (V : ∀ i, Fin (N i) → ℝ)
    (hU : ∀ i, IsGaussianEnsemble (U i) (P i) (β i)) (ht : ∀ i, 0 < t i)
    (hz : ∀ i, 0 < (z i).im) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P N fun i ↦ {ω |
      let H := diagonal (fun k ↦ (V i k : ℂ)) + √(t i) • U i ω
      let Q := (N i * (z i).im)⁻¹
      ∀ k, ‖(greenFunction H (z i) k k)⁻¹ - V i k + z i + t i * greenTrace H (z i)‖ ≤
        (N i : ℝ) ^ ε * (√(t i) * (√(N i))⁻¹ +
          t i * √(((greenTrace H (z i)).im + Q) * Q) + t i * Q)} := by
  let c := fun i ↦ √(t i)
  let H := fun i ω ↦ diagonal (fun k ↦ (V i k : ℂ)) + c i • U i ω
  let B := fun i ω ↦ (c i)⁻¹ • H i ω
  let w := fun i ↦ (((c i)⁻¹ : ℝ) : ℂ) * z i
  let a := fun i k ↦ -((c i)⁻¹ * V i k)
  have hc (i) : 0 < c i := Real.sqrt_pos.mpr (ht i)
  have hw (i) : 0 < (w i).im := by
    unfold w
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr (hc i)) (hz i)
  have hB (i ω) : B i ω = U i ω - diagonal fun k ↦ (a i k : ℂ) := by
    simp only [B, H, smul_add, inv_smul_smul₀ (hc i).ne', a, Complex.ofReal_neg,
      Complex.ofReal_mul, sub_eq_add_neg, ← diagonal_neg, neg_neg, add_comm]
    congr 1
    ext k l
    by_cases h : k = l <;> simp [h, Complex.real_smul]
  have hrow := stochDominated_norm_schur (ι := Σ i, Fin (N i)) (fun q ↦ hU q.1)
    (fun q ↦ hB q.1) (fun q ↦ hw q.1) fun q ↦ q.2
  have hall := StochDominated.forall_le (P := P) (size := N) (κ := fun i ↦ Fin (N i))
    (C := 1) (U := fun i k ω ↦ ‖(greenFunction (B i ω) (w i) k k)⁻¹ +
      a i k + w i + greenTrace (B i ω) (w i)‖)
    (V := fun i _ ω ↦
      let Q := (N i * (w i).im)⁻¹
      (√(N i))⁻¹ + √(((greenTrace (B i ω) (w i)).im + Q) * Q) + Q)
    (.of_forall fun i ↦ by simp) hrow hε
  refine hall.mono fun i ω hω k ↦ ?_
  have h := norm_schur_le_of_smul (H := H i ω) (v := V i k) (u := z i)
    (L := (N i : ℝ) ^ ε) (hc i) k (hω k)
  simpa only [c, Real.sq_sqrt (ht i).le] using h

end RandomMatrix

end
