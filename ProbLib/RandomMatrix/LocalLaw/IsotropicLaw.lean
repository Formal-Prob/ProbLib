/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.LocalLaw.GapSize
public import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Bounds
import ProbLib.RandomMatrix.LocalLaw.Bulk
import ProbLib.RandomMatrix.LocalLaw.FullLaw
import ProbLib.RandomMatrix.LocalLaw.IsotropicBootstrap
import ProbLib.RandomMatrix.LocalLaw.IsotropicLargeParameter
import ProbLib.RandomMatrix.LocalLaw.IsotropicOfDiagonal
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# The isotropic local law for Wigner-type matrices

Assume relative moment bounds and a flat, uniformly primitive variance matrix. Let `G` be the Green
function and `m` the solution of the quadratic vector equation. The results for the whole spectrum
assume that `m` is bounded. Fix deterministic vectors `w` and `v` of norm at most one. For each
`z` with `Im z ≥ N ^ (-1 + γ)` the number `|⟨w, (G - diag m) v⟩|` has the bound of the entrywise
local law, up to a factor `N ^ ε`, with overwhelming probability.

## Main statements

* `RandomMatrix.stochDominated_isotropic_of_bounded_solution`: the law for families, with
  any error of the diagonal entries.
* `RandomMatrix.exists_forall_isotropic_localLaw_of_gap`: the law for one matrix, at all energies.
* `RandomMatrix.exists_forall_isotropic_localLaw_of_mem_gap`: the better bound outside the
  spectrum.
* `RandomMatrix.exists_forall_isotropic_localLaw_of_isBulkPoint`: the law in the bulk, without a
  bound for `m`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, isotropic local law, Green function
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open CubicEquation (errorSize)

namespace RandomMatrix

universe u v

/-- The imaginary part of a bounded solution is at most a constant times its average. -/
@[blueprint "lem:im-solution-le-average"
  (title := /-- The imaginary part and its average -/)
  (statement := /-- For all $C,p,\Phi$ and $L$ there is $K\ge1$ such that $\operatorname{Im}m_a(z)\le Kv(z)$ for all $a$ and all $z$ in the upper half-plane, for every matrix as in \cref{def:matrix-bounded-solution} with solution $m$, \cref{def:qve-the-solution}, and average $v$ of $\operatorname{Im}m$, \cref{def:matrix-average-im}. -/)
  (proof := /-- \cref{prop:qve-bounds} applied to the solution, \cref{thm:qve-extended-solves,lem:matrix-global-profile,lem:profile-finite,lem:qve-extended-solution-eq}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_im_solution_le (C p Φ : ℝ) (L : ℕ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      ∀ {z : ℂ}, 0 < z.im → ∀ a, (QVE.solution s.toKernel 0 z a).im ≤ K * averageIm s z := by
  obtain ⟨K, hK, h⟩ := QVE.exists_forall_isBoundedSolution_bounds.{u} C.toNNReal 0 Φ
    (ENNReal.ofReal p) L
  refine ⟨K, hK, fun {n _ _ _ _ _ s} hs {z} hz a ↦ ?_⟩
  have hQ := hs.hasBoundedSolution_profile
  have hm := QVE.isBoundedSolution_extendedSolution hQ trivial hz.le
  obtain ⟨-, -, -, h1⟩ := h hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm a
  rw [averageIm, QVE.averageIm]
  rw [QVE.profileKernel_uniformOn, QVE.extendedSolution_of_im_pos measurable_zero hz] at h1 ⊢
  exact h1

/-- Points above `z`, up to height `1`. -/
@[blueprint "lem:heights-above-bounded"
  (title := /-- Points above a spectral parameter -/)
  (statement := /-- If $0<\operatorname{Im}z\le h\le\max\{\operatorname{Im}z,1\}$ and $|z|\le R$, then $|\operatorname{Re}z+ih|\le2R+1$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_add_mul_I_le {z : ℂ} {h R : ℝ} (hz : 0 < z.im) (hR : ‖z‖ ≤ R)
    (hh : h ∈ Set.Icc z.im (max z.im 1)) : ‖(z.re : ℂ) + h * Complex.I‖ ≤ 2 * R + 1 := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.im_le_norm z
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (hz.le.trans hh.1)]
  have h3 := hh.2.trans (max_le (by linarith : z.im ≤ R + 1) (by linarith [norm_nonneg z]))
  linarith

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C Φ R p r δ γ : ℝ} {L : ℕ} {μ : ℕ → ℝ} {w v : ∀ i, n i → ℂ} {Ψ : ι → ℝ}

variable (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im)

/-! ### The diagonal law with a power of the dimension -/

section Bounded

variable (hb : ∀ i, SolutionBoundedBy (varianceMatrix (H i) (P i)) Φ)

include hH hγ hz hb in
/-- The diagonal entries for bounded solutions and bounded spectral parameters. -/
@[blueprint "lem:diagonal-law-power"
  (title := /-- The diagonal law with a power of the dimension -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $N^{-1+\gamma}\le\operatorname{Im}z$ with $\gamma>0$, and $|z|\le R$. Then $|G_{aa}(z)-m_a(z)|\prec N^{-\gamma/2}$ uniformly in $a$, \cref{def:stoch-dominated}. -/)
  (proof := /-- Let $x=N\operatorname{Im}z\ge1$. By \cref{thm:local-law-whole-spectrum-family} the difference is $\prec\sqrt{\frac vx}+\frac1x+x^{-1/2}$, where $v\le|\Phi|$, \cref{lem:matrix-average-im-eq}. This is at most a constant times $x^{-1/2}\le N^{-\gamma/2}$, \cref{lem:inv-sqrt-dimension-height}. Absorb the constant, \cref{lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "lemma")]
private theorem stochDominated_diagonal_of_bounded [∀ i, Nonempty (n i)] (hR : ∀ i, ‖z i‖ ≤ R) :
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1) q.2‖)
      fun q _ ↦ (Fintype.card (n q.1) : ℝ) ^ (-(γ / 2)) := by
  have h1 : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1) q.2‖)
      fun q _ ↦ √(averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) /
        (Fintype.card (n q.1) * (z q.1).im)) + (Fintype.card (n q.1) * (z q.1).im)⁻¹ +
          errorSize (Fintype.card (n q.1) * (z q.1).im)
            (criticalScale (varianceMatrix (H q.1) (P q.1)) (z q.1)) := fun ε hε ↦
    ((overwhelminglyLikely_localLaw (z := z) hH (fun i x _ ↦ hb i x) hγ hz hR
      (y := fun _ _ ↦ 0) (by simp) hε).comp
      Sigma.fst).mono fun q ω hω ↦ by simpa using hω.1 q.2 q.2
  refine h1.mono_const (c := √|Φ| + 2) (by positivity) (fun q ω ↦ by positivity) fun q ω ↦ ?_
  have hN : (1 : ℝ) ≤ Fintype.card (n q.1) := by exact_mod_cast Fintype.card_pos (α := n q.1)
  obtain ⟨h2, h3⟩ := inv_sqrt_mul_le Fintype.card_pos (hz q.1)
  have h0 : 0 < Fintype.card (n q.1) * (z q.1).im := by positivity
  have h4 : 1 ≤ Fintype.card (n q.1) * (z q.1).im := by
    have h5 : (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ ≤ 1 :=
      h3.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))
    exact Real.one_le_sqrt.1 ((inv_le_one₀ (Real.sqrt_pos.2 h0)).1 h5)
  have h5 : averageIm (varianceMatrix (H q.1) (P q.1)) (z q.1) ≤ |Φ| := by
    rw [averageIm_eq _ h2, inv_mul_le_iff₀ (by linarith)]
    refine (sum_le_sum fun k _ ↦ (Complex.im_le_norm _).trans
      ((hb q.1 _ h2 k).trans (le_abs_self Φ))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h6 : (Fintype.card (n q.1) * (z q.1).im)⁻¹ ≤ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩)
  calc _ ≤ √|Φ| * (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ +
        (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ + (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ := by
        refine add_le_add (add_le_add ?_ h6) (min_le_left _ _)
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (abs_nonneg _), ← div_eq_mul_inv]
        gcongr
    _ = (√|Φ| + 2) * (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ := by ring
    _ ≤ _ := by gcongr

include hH hγ hz hb in
/-- The same at all heights that the isotropic law needs. -/
@[blueprint "lem:diagonal-law-heights"
  (title := /-- The diagonal law at larger heights -/)
  (statement := /-- In the situation of \cref{lem:diagonal-law-power} the bound holds at $\operatorname{Re}z+ih$ for every choice of deterministic heights $h\in[\operatorname{Im}z,\max\{\operatorname{Im}z,1\}]$. -/)
  (proof := /-- \cref{lem:diagonal-law-power} with \cref{lem:heights-above-bounded}, where $\operatorname{Im}z>0$ by \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "lemma")]
private theorem diagonal_heights_of_bounded [∀ i, Nonempty (n i)] (hR : ∀ i, ‖z i‖ ≤ R)
    (h : ι → ℝ) (hh : ∀ i, h i ∈ Set.Icc (z i).im (max (z i).im 1)) :
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) ((z q.1).re + h q.1 * Complex.I) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
          ((z q.1).re + h q.1 * Complex.I) q.2‖)
      fun q _ ↦ (Fintype.card (n q.1) : ℝ) ^ (-(γ / 2)) :=
  stochDominated_diagonal_of_bounded (z := fun i ↦ (z i).re + h i * Complex.I) hH hγ
    (fun i ↦ by simpa using (hz i).trans (hh i).1) hb (R := 2 * R + 1) fun i ↦
      norm_add_mul_I_le (inv_sqrt_mul_le Fintype.card_pos (hz i)).1 (hR i) (hh i)

include hH hγ hz hb in
/-- **All forms of the Green function are bounded.** Consider Wigner-type matrices with flat and
uniformly primitive variance matrices, uniform relative moment bounds and bounded solutions, and
spectral parameters in a bounded set with `Im z ≥ N ^ (-1 + γ)`. Then `|⟨x, G y⟩| ≺ 1`, uniformly
over vectors of norm at most one. -/
-- leanbrowse: supporting = all forms of the green function are bounded
@[blueprint "thm:forms-bounded-solution"
  (title := /-- All forms of the Green function are bounded -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $N^{-1+\gamma}\le\operatorname{Im}z$ with $\gamma>0$, and $|z|\le R$. Then $|\langle x,G(z)y\rangle|\prec1$ uniformly over the vectors $x,y$ of \cref{def:iso-unit-ball}, \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{thm:iso-a-priori} with the diagonal law of \cref{lem:diagonal-law-heights}. The height is positive by \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_form_of_bounded_solution [∀ i, Nonempty (n i)] (hR : ∀ i, ‖z i‖ ≤ R) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖star q.2.1.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.2.val‖) fun _ _ ↦ 1 := by
  have hz0 (i : ι) := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have h := stochDominated_isotropicForm_one (E := fun i ↦ (z i).re) (η := fun i ↦ (z i).im)
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments) hz0 hγ hz
    (half_pos hγ) (fun i h hh a ↦ hb i _ (by simpa using (hz0 i).trans_le hh.1) a)
    (diagonal_heights_of_bounded hH hγ hz hb hR)
  simpa only [isotropicForm, Complex.re_add_im] using h

include hH hγ hz hb in
/-- **The isotropic local law for bounded solutions, for families.** Consider Wigner-type matrices
of dimension `N` with flat and uniformly primitive variance matrices, uniform relative moment bounds
and solutions `m` bounded on the upper half-plane. Let `Im z ≥ N ^ (-1 + γ)`, `x = N * Im z`, and
let `ρ` be the average of `Im m`. If the diagonal entries of `G - diag m` at `z` are stochastically
dominated by `Ψ`, then `|⟨w, (G - diag m) v⟩|` is stochastically dominated by `√(ρ / x) + 1 / x + Ψ`
for deterministic vectors of norm at most one. -/
@[blueprint "thm:isotropic-bounded-solution"
  (title := /-- The isotropic local law for bounded solutions -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N\ge1$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, such that the solutions $m$ of \cref{def:qve-the-solution} for the variance matrices are bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$ with $\gamma>0$, $x=N\operatorname{Im}z$, and let $\rho$ be the average of $\operatorname{Im}m(z)$, \cref{def:matrix-average-im}. If $|G_{aa}(z)-m_a(z)|\prec\Psi$ uniformly in $a$ with deterministic $\Psi\ge0$, \cref{def:stoch-dominated}, then $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\prec\sqrt{\frac\rho x}+\frac1x+\Psi$ for deterministic vectors $w,v$ of norm at most one. -/)
  (proof := /-- Split the family at $|z|=2\sqrt C+2$, \cref{lem:stoch-dominated-split}. For smaller $|z|$ apply \cref{thm:isotropic-of-diagonal} with \cref{lem:diagonal-law-heights}; by \cref{lem:im-solution-le-average,lem:primitive-wigner-bounded-solution,lem:matrix-average-im-pos} $\operatorname{Im}m_a(z)\le K\rho$. For larger $|z|$ apply \cref{thm:isotropic-large-parameter} and compare the errors by \cref{lem:gap-errors-large-parameter}. All heights are positive by \cref{lem:inv-sqrt-dimension-height}. Constants are absorbed, \cref{lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_isotropic_of_bounded_solution [∀ i, Nonempty (n i)]
    (hw : ∀ i, ∑ a, ‖w i a‖ ^ 2 ≤ 1) (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 ≤ 1) (hΨ0 : ∀ i, 0 ≤ Ψ i)
    (hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1) q.2‖)
      fun q _ ↦ Ψ q.1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) *ᵥ v i‖)
      fun i _ ↦ √(averageIm (varianceMatrix (H i) (P i)) (z i) /
        (Fintype.card (n i) * (z i).im)) + (Fintype.card (n i) * (z i).im)⁻¹ + Ψ i := by
  have hz0 (i : ι) := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  have hs (i : ι) := (hH i).isVarianceProfileWithBoundedSolution (hb i)
  have hinv (i : ι) : 0 ≤ (Fintype.card (n i) * (z i).im)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hz0 i).le)
  have hscale (i : ι) := add_nonneg (add_nonneg
    (Real.sqrt_nonneg (averageIm (varianceMatrix (H i) (P i)) (z i) /
      (Fintype.card (n i) * (z i).im))) (hinv i)) (hΨ0 i)
  -- Inside the disk, the diagonal law controls the isotropic error.
  refine .of_subtype (fun i ↦ ‖z i‖ ≤ 2 * √C + 2) ?_ ?_
  · obtain ⟨K, hK, hKv⟩ := exists_forall_im_solution_le.{u} C p Φ L
    have hv0 (i : ι) := averageIm_pos (varianceMatrix (H i) (P i)) (hz0 i)
    have h := stochDominated_isotropic_of_diagonal (ι := {i // ‖z i‖ ≤ 2 * √C + 2})
      (P := fun i ↦ P i) (n := fun i ↦ n i) (H := fun i ↦ H i)
      (E := fun i ↦ (z i).re) (η := fun i ↦ (z i).im) (Ψ := fun i ↦ Ψ i)
      (ρ := fun i ↦ K * averageIm (varianceMatrix (H i) (P i)) (z i)) (w := fun i ↦ w i)
      (v := fun i ↦ v i) hγ (half_pos hγ) (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat)
      (fun i ↦ (hH i).moments) (fun i ↦ hz0 i) (fun i ↦ hz i)
      ((eventually_le_size _ (2 * √C + 2)).mono fun i hi ↦
        ((Complex.im_le_norm _).trans i.property).trans hi)
      (fun i h hh a ↦ hb i _ (by simpa using (hz0 i).trans_le hh.1) a)
      (diagonal_heights_of_bounded (ι := {i // ‖z i‖ ≤ 2 * √C + 2}) (z := fun i ↦ z i)
        (fun i ↦ hH i) hγ (fun i ↦ hz i) (fun i ↦ hb i) fun i ↦ i.property)
      (fun i ↦ mul_nonneg (by linarith) (hv0 i).le)
      (fun i a ↦ by simpa only [Complex.re_add_im] using hKv (hs i) (hz0 i) a) (fun i ↦ hΨ0 i)
      (by simpa only [Complex.re_add_im] using
        hΨ.comp fun q : Σ i : {i // ‖z i‖ ≤ 2 * √C + 2}, n i ↦ (⟨q.1, q.2⟩ : Σ i, n i))
      (fun i ↦ hw i) (fun i ↦ hv i)
    simp only [Complex.re_add_im] at h
    refine h.mono_const (c := √K + 1) (by positivity) (fun i _ ↦ hscale i) fun i ω ↦ ?_
    rw [mul_div_assoc, Real.sqrt_mul (by linarith : 0 ≤ K)]
    have h2 := hΨ0 i
    have h3 := hinv i
    have h4 := Real.sqrt_nonneg (averageIm (varianceMatrix (H i) (P i)) (z i) /
        (Fintype.card (n i) * (z i).im))
    nlinarith [Real.sqrt_nonneg K, mul_nonneg (Real.sqrt_nonneg K) h2,
      mul_nonneg (Real.sqrt_nonneg K) h3]
  · -- Outside the disk, the large-parameter estimate applies directly.
    have hR (i : {i // ¬‖z i‖ ≤ 2 * √C + 2}) : 2 * √C + 2 ≤ ‖z i‖ := (not_le.1 i.property).le
    have hx (i : ι) : 1 ≤ Fintype.card (n i) * (z i).im := by
      have h1 := Real.inv_le_of_rpow_neg_one_add_le (hN i) hγ.le (hz i)
      rwa [inv_le_iff_one_le_mul₀' (by linarith [hN i])] at h1
    refine (stochDominated_isotropic_of_le_norm (ι := {i // ¬‖z i‖ ≤ 2 * √C + 2})
      (n := fun i ↦ n i) (H := fun i ↦ H i) (z := fun i ↦ z i) (w := fun i ↦ w i)
      (v := fun i ↦ v i) (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat)
      (fun i ↦ (hH i).moments) (fun i ↦ ?_) hR (fun i ↦ hw i) fun i ↦ hv i).mono_const (c := 2)
        zero_le_two (fun i _ ↦ hscale i) fun i ω ↦ ?_
    · rw [inv_le_iff_one_le_mul₀' (by linarith [hN i])]
      exact hx i
    · have h1 := (inv_mul_norm_le_of_le_norm (hs i).nonneg (hs i).isFlat (hs i).symm (hz0 i)
        (hR i) (hx i) le_rfl zero_le_one).1
      linarith [hΨ0 i, hinv i]

end Bounded

section Bulk

variable (hr : 0 < r) (hδ : 0 < δ)
  (hbulk : ∀ i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L (z i).re)

include hH hγ hz hr hδ hbulk in
/-- The diagonal entries in the bulk, at all heights that the isotropic law needs. -/
@[blueprint "lem:diagonal-law-heights-bulk"
  (title := /-- The diagonal law at larger heights in the bulk -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$. Let $r,\delta,\gamma>0$, let $\operatorname{Im}z\ge N^{-1+\gamma}$, and let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $m$ be the solution of \cref{def:qve-the-solution}. Then $|G_{aa}(\operatorname{Re}z+ih)-m_a(\operatorname{Re}z+ih)|\prec N^{-\gamma/2}$ uniformly in $a$ for every choice of deterministic heights $h\in[\operatorname{Im}z,\max\{\operatorname{Im}z,1\}]$, \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{thm:local-law-bulk-entrywise} and \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "lemma")]
private theorem diagonal_heights_of_bulk
    (h : ι → ℝ) (hh : ∀ i, h i ∈ Set.Icc (z i).im (max (z i).im 1)) :
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) ((z q.1).re + h q.1 * Complex.I) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
          ((z q.1).re + h q.1 * Complex.I) q.2‖)
      fun q _ ↦ (Fintype.card (n q.1) : ℝ) ^ (-(γ / 2)) := by
  have hzh (i : ι) : (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤
      ((z i).re + h i * Complex.I : ℂ).im := by simpa using (hz i).trans (hh i).1
  refine (stochDominated_norm_greenFunction_sub_solution_of_bulk (ι := Σ i, n i)
    (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
    (z := fun q ↦ (z q.1).re + h q.1 * Complex.I) (fun q ↦ hH q.1) hγ hr hδ
    (fun q ↦ by simpa using hbulk q.1) (fun q ↦ hzh q.1) (fun q ↦ q.2) fun q ↦ q.2).mono
      (fun q ω ↦ by simp) fun q ω ↦ ?_
  exact (inv_sqrt_mul_le (Fintype.card_pos_iff.2 ⟨q.2⟩) (hzh q.1)).2

include hH hz hr hδ hbulk in
/-- The solution in the bulk at all heights that the isotropic law needs. -/
@[blueprint "lem:solution-heights-bulk"
  (title := /-- The solution at larger heights in the bulk -/)
  (statement := /-- In the situation of \cref{lem:diagonal-law-heights-bulk} let $|z|\le R$. There is a constant $\Phi$ such that $|m_a(\operatorname{Re}z+ih)|\le\Phi$ for all $a$ and all $h\in[\operatorname{Im}z,\max\{\operatorname{Im}z,1\}]$. -/)
  (proof := /-- \cref{prop:qve-bulk-point-bounds}, where $\operatorname{Im}z>0$ by \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_heights_norm_solution_le (hR : ∀ i, ‖z i‖ ≤ R) :
    ∃ Φ : ℝ, ∀ i, ∀ h ∈ Set.Icc (z i).im (max (z i).im 1), ∀ a,
      ‖QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 ((z i).re + h * Complex.I) a‖ ≤ Φ := by
  obtain ⟨_, Φ, _, hst⟩ := QVE.exists_forall_isBulkPoint_bounds.{u} C p L hr hδ
    (show 0 < |R| + 1 by positivity)
  refine ⟨Φ, fun i h hh ↦ (hst (z := (z i).re + h * Complex.I) (varianceMatrix_nonneg _ _)
    (hH i).isUniformlyPrimitive (hH i).isFlat (hH i).isWignerType.varianceMatrix_comm ?_ ?_
    (by simpa using hbulk i)).2.1.norm_le⟩
  · have := (hbulk i).nonempty hr
    simpa using (inv_sqrt_mul_le Fintype.card_pos (hz i)).1.trans_le hh.1
  · have h1 := (Complex.im_le_norm (z i)).trans ((hR i).trans (le_abs_self R))
    simpa using hh.2.trans (max_le (by linarith) (by linarith [abs_nonneg R]))

include hH hγ hz hr hδ hbulk in
/-- **All forms of the Green function are bounded in the bulk.** In the situation of
`stochDominated_isotropic_of_bulk`, with bounded spectral parameters, `|⟨x, G y⟩| ≺ 1`, uniformly
over vectors of norm at most one. -/
-- leanbrowse: supporting = all forms of the green function are bounded in the bulk
@[blueprint "thm:forms-bulk"
  (title := /-- All forms of the Green function are bounded in the bulk -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$. Let $r,\delta,\gamma>0$, let $\operatorname{Im}z\ge N^{-1+\gamma}$, and let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $m$ be the solution of \cref{def:qve-the-solution}. Let $|z|\le R$. Then $|\langle x,G(z)y\rangle|\prec1$ uniformly over the vectors $x,y$ of \cref{def:iso-unit-ball}, \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{thm:iso-a-priori} with \cref{lem:diagonal-law-heights-bulk,lem:solution-heights-bulk}. The height is positive by \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_form_of_bulk (hR : ∀ i, ‖z i‖ ≤ R) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖star q.2.1.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.2.val‖) fun _ _ ↦ 1 := by
  have (i : ι) := (hbulk i).nonempty hr
  obtain ⟨Φ, hΦ⟩ := exists_forall_heights_norm_solution_le hH hz hr hδ hbulk hR
  have h := stochDominated_isotropicForm_one (E := fun i ↦ (z i).re) (η := fun i ↦ (z i).im)
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments)
    (fun i ↦ (inv_sqrt_mul_le Fintype.card_pos (hz i)).1) hγ hz (half_pos hγ) hΦ
    (diagonal_heights_of_bulk hH hγ hz hr hδ hbulk)
  simpa only [isotropicForm, Complex.re_add_im] using h

include hH hγ hz hr hδ hbulk in
/-- **The isotropic local law in the bulk, for families.** Consider Wigner-type matrices of
dimension `N` with flat and uniformly primitive variance matrices and uniform relative moment
bounds, and spectral parameters with `N ^ (-1 + γ) ≤ Im z` and `Re z` in the bulk. Then
`|⟨w, (G - diag m) v⟩| ≺ (N * Im z) ^ (-1 / 2)` for deterministic vectors `w`, `v` of norm at most
one. The solution `m` need not be bounded outside the bulk. -/
@[blueprint "thm:isotropic-bulk-family"
  (title := /-- The isotropic local law in the bulk, for families -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$. Let $r,\delta,\gamma>0$, let $\operatorname{Im}z\ge N^{-1+\gamma}$, and let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $m$ be the solution of \cref{def:qve-the-solution}. Then $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\prec(N\operatorname{Im}z)^{-1/2}$ for deterministic vectors $w,v$ of norm at most one, \cref{def:stoch-dominated}. -/)
  (proof := /-- Split the family at $|z|=2\sqrt C+2$, \cref{lem:stoch-dominated-split}. For smaller $|z|$ apply \cref{thm:isotropic-of-diagonal} with \cref{lem:diagonal-law-heights-bulk,lem:solution-heights-bulk,thm:local-law-bulk-entrywise}. For larger $|z|$ apply \cref{thm:isotropic-large-parameter}, where $\sqrt N|z|\ge\sqrt{N\operatorname{Im}z}$. All heights are positive by \cref{lem:inv-sqrt-dimension-height}. Constants are absorbed, \cref{lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_isotropic_of_bulk (hw : ∀ i, ∑ a, ‖w i a‖ ^ 2 ≤ 1)
    (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 ≤ 1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ (greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) *ᵥ v i‖)
      fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹ := by
  have (i : ι) := (hbulk i).nonempty hr
  have hz0 (i : ι) := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  have hx (i : ι) := Real.inv_le_of_rpow_neg_one_add_le (hN i) hγ.le (hz i)
  refine .of_subtype (fun i ↦ ‖z i‖ ≤ 2 * √C + 2) ?_ ?_
  · obtain ⟨Φ, hΦ⟩ := exists_forall_heights_norm_solution_le
      (ι := {i // ‖z i‖ ≤ 2 * √C + 2}) (z := fun i ↦ z i) (fun i ↦ hH i) (fun i ↦ hz i) hr hδ
      (fun i ↦ hbulk i) fun i ↦ i.property
    have h1 := stochDominated_norm_greenFunction_sub_solution_of_bulk
      (ι := Σ i : {i // ‖z i‖ ≤ 2 * √C + 2}, n i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1)
      (H := fun q ↦ H q.1) (z := fun q ↦ z q.1) (fun q ↦ hH q.1) hγ hr hδ (fun q ↦ hbulk q.1)
      (fun q ↦ hz q.1) (fun q ↦ q.2) fun q ↦ q.2
    have h := stochDominated_isotropic_of_diagonal (ι := {i // ‖z i‖ ≤ 2 * √C + 2})
      (P := fun i ↦ P i) (n := fun i ↦ n i) (H := fun i ↦ H i)
      (E := fun i ↦ (z i).re) (η := fun i ↦ (z i).im)
      (Ψ := fun i ↦ (√(Fintype.card (n i) * (z i).im))⁻¹) (ρ := fun _ ↦ |Φ|) (w := fun i ↦ w i)
      (v := fun i ↦ v i) hγ (half_pos hγ) (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat)
      (fun i ↦ (hH i).moments) (fun i ↦ hz0 i) (fun i ↦ hz i)
      ((eventually_le_size _ (2 * √C + 2)).mono fun i hi ↦
        ((Complex.im_le_norm _).trans i.property).trans hi) hΦ
      (diagonal_heights_of_bulk (ι := {i // ‖z i‖ ≤ 2 * √C + 2}) (z := fun i ↦ z i)
        (fun i ↦ hH i) hγ (fun i ↦ hz i) hr hδ fun i ↦ hbulk i)
      (fun i ↦ abs_nonneg Φ)
      (fun i a ↦ (Complex.im_le_norm _).trans
        ((hΦ i _ ⟨le_rfl, le_max_left _ _⟩ a).trans (le_abs_self Φ))) (fun i ↦ by positivity)
      (by simpa only [Complex.re_add_im, Matrix.sub_apply, diagonal_apply_eq] using h1)
      (fun i ↦ hw i) (fun i ↦ hv i)
    simp only [Complex.re_add_im] at h
    refine h.mono_const (c := √|Φ| + 2) (by positivity) (fun i ω ↦ by positivity) fun i ω ↦ ?_
    have h0 : 1 ≤ Fintype.card (n i) * (z i).im :=
      (inv_le_iff_one_le_mul₀' (by linarith [hN i])).1 (hx i)
    have h2 : (Fintype.card (n i) * (z i).im)⁻¹ ≤ (√(Fintype.card (n i) * (z i).im))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
    have h3 : √(|Φ| / (Fintype.card (n i) * (z i).im)) =
        √|Φ| * (√(Fintype.card (n i) * (z i).im))⁻¹ := by
      rw [Real.sqrt_div (abs_nonneg _), div_eq_mul_inv]
    rw [h3]
    linarith
  · have hR (i : {i // ¬‖z i‖ ≤ 2 * √C + 2}) : 2 * √C + 2 ≤ ‖z i‖ := (not_le.1 i.property).le
    refine (stochDominated_isotropic_of_le_norm (ι := {i // ¬‖z i‖ ≤ 2 * √C + 2})
      (n := fun i ↦ n i) (H := fun i ↦ H i) (z := fun i ↦ z i) (w := fun i ↦ w i)
      (v := fun i ↦ v i) (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat)
      (fun i ↦ (hH i).moments) (fun i ↦ hx i) hR (fun i ↦ hw i) fun i ↦ hv i).mono
        (fun i ω ↦ le_rfl) fun i ω ↦ ?_
    have h0 := hz0 i
    have h1 := hN i
    have h2 : 1 ≤ ‖z i‖ := by linarith [hR i, Real.sqrt_nonneg C]
    refine inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr
    exact (Complex.im_le_norm _).trans (by nlinarith)

end Bulk

end Family

/-! ### One matrix -/

/-- From the entrywise law to the isotropic law for one matrix. The relation `𝓔 d z e` says that `e`
is an error of the entrywise law at `z` for the matrix `d`. -/
@[blueprint "lem:isotropic-from-entries"
  (title := /-- From the entrywise law to the isotropic law -/)
  (statement := /-- Let $C,p,\Phi,L,\mu$ and $\gamma>0$ be given, and for every matrix $H$ with these constants, \cref{def:primitive-wigner-type-bundled}, a set $\mathcal E_H$ of pairs $(z,e)$. Suppose that for $(z,e)\in\mathcal E_H$ the solution $m$ of \cref{def:qve-the-solution} is bounded by $\Phi$ on the upper half-plane, $\operatorname{Im}z\ge N^{-1+\gamma}$ and $e\ge0$. Let $B=\sqrt{\frac\rho x}+\frac1x+e$ with $x=N\operatorname{Im}z$ and the average $\rho$ of \cref{def:matrix-average-im}. Suppose that for all $\varepsilon,D>0$ there is $N_0$ such that for $N\ge N_0$ and $(z,e)\in\mathcal E_H$, with probability at least $1-N^{-D}$, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon B$ for all $k,l$. Then for all $\varepsilon,D>0$ there is $N_0$ such that for $N\ge N_0$, $(z,e)\in\mathcal E_H$ and $\|w\|,\|v\|\le1$, with probability at least $1-N^{-D}$, $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\le N^\varepsilon B$. -/)
  (proof := /-- Apply \cref{thm:isotropic-bounded-solution} with $\Psi=B$ to the family of all such data. Here $\operatorname{Im}z>0$ by \cref{lem:inv-sqrt-dimension-height}, so $B\ge0$. The factor $2$ is absorbed, \cref{lem:stoch-dominated-mono-const}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isotropic_of_entries {C p Φ γ : ℝ} {L : ℕ} {μ : ℕ → ℝ} (hγ : 0 < γ)
    {𝓔 : PrimitiveWignerIndex.{u, v} C p L μ → ℂ → ℝ → Prop}
    (h𝓔 : ∀ (d : PrimitiveWignerIndex.{u, v} C p L μ) (z : ℂ) (e : ℝ), Nonempty d.n → 𝓔 d z e →
      SolutionBoundedBy (varianceMatrix d.H d.P) Φ ∧
        (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ z.im ∧ 0 ≤ e)
    (h : ∀ ε D : ℝ, 0 < ε → 0 < D → ∃ N₀ : ℕ, ∀ (d : PrimitiveWignerIndex.{u, v} C p L μ) (z : ℂ)
      (e : ℝ), 𝓔 d z e → N₀ ≤ Fintype.card d.n → d.P {ω | ∀ k l, ‖(greenFunction (d.H ω) z -
          diagonal (QVE.solution (varianceMatrix d.H d.P).toKernel 0 z)) k l‖ ≤
        (Fintype.card d.n : ℝ) ^ ε * (√(averageIm (varianceMatrix d.H d.P) z /
          (Fintype.card d.n * z.im)) + (Fintype.card d.n * z.im)⁻¹ + e)}ᶜ ≤
      ENNReal.ofReal ((Fintype.card d.n : ℝ) ^ (-D)))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (d : PrimitiveWignerIndex.{u, v} C p L μ) (z : ℂ) (e : ℝ), 𝓔 d z e →
      N₀ ≤ Fintype.card d.n → ∀ {w v : d.n → ℂ}, ∑ a, ‖w a‖ ^ 2 ≤ 1 → ∑ a, ‖v a‖ ^ 2 ≤ 1 →
      d.P {ω | ‖star w ⬝ᵥ (greenFunction (d.H ω) z -
          diagonal (QVE.solution (varianceMatrix d.H d.P).toKernel 0 z)) *ᵥ v‖ ≤
        (Fintype.card d.n : ℝ) ^ ε * (√(averageIm (varianceMatrix d.H d.P) z /
          (Fintype.card d.n * z.im)) + (Fintype.card d.n * z.im)⁻¹ + e)}ᶜ ≤
      ENNReal.ofReal ((Fintype.card d.n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : (ℂ × ℝ) × (d.n → ℂ) × (d.n → ℂ) //
    𝓔 d x.1.1 x.1.2 ∧ Nonempty d.n ∧ ∑ a, ‖x.2.1 a‖ ^ 2 ≤ 1 ∧ ∑ a, ‖x.2.2 a‖ ^ 2 ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨heligible, hne, hleft, hright⟩ := data
  let point (i : I) := i.2.val.1.1
  let error (i : I) := i.2.val.1.2
  have hI (i : I) := h𝓔 i.1 (point i) (error i) (hne i) (heligible i)
  have hz0 (i : I) : 0 < (point i).im := (inv_sqrt_mul_le Fintype.card_pos (hI i).2.1).1
  let B (i : I) : ℝ := √(averageIm (varianceMatrix i.1.H i.1.P) (point i) /
    (Fintype.card i.1.n * (point i).im)) + (Fintype.card i.1.n * (point i).im)⁻¹ + (error i)
  have hB (i : I) : 0 ≤ B i := by
    have := hz0 i
    have := (hI i).2.2
    positivity
  have h1 := stochDominated_isotropic_of_bounded_solution (ι := I) (Ω := fun i ↦ i.1.Ω)
    (P := fun i ↦ i.1.P) (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H) (z := point)
    (w := fun i ↦ let (_, w, _) := i.2.val; w) (v := fun i ↦ let (_, _, v) := i.2.val; v)
    (Ψ := B)
    (fun i ↦ i.1.prop) hγ (fun i ↦ (hI i).2.1) (fun i ↦ (hI i).1) hleft
    hright hB fun ε hε D hD ↦ ?_
  · have h2 (i : I) : √(averageIm (varianceMatrix i.1.H i.1.P) (point i) /
        (Fintype.card i.1.n * (point i).im)) + (Fintype.card i.1.n * (point i).im)⁻¹ + B i ≤
        2 * B i := by
      have := (hI i).2.2
      simp only [B]
      linarith
    obtain ⟨N₀, h3⟩ := h1.mono_const zero_le_two (fun i _ ↦ hB i) (fun i _ ↦ h2 i) ε hε D hD
    exact ⟨N₀ ⊔ 1, fun d z e he hN {w v} hw hv ↦ h3 ⟨d, ((z, e), (w, v)), he,
      Fintype.card_pos_iff.1 (le_sup_right.trans hN), hw, hv⟩ (le_sup_left.trans hN)⟩
  · obtain ⟨N₀, h2⟩ := h ε D hε hD
    refine ⟨N₀, fun q hq ↦ (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
      (h2 q.1.1 (point q.1) (error q.1) (heligible q.1) hq)⟩
    have h3 := hω q.2 q.2
    rw [Matrix.sub_apply, diagonal_apply_eq] at h3
    exact h3

/-- **The isotropic local law.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with a flat
and uniformly primitive variance matrix and relative moment bounds, such that the solution `m` is
bounded by `Φ` on the upper half-plane. Let `Im z ≥ N ^ (-1 + γ)` and `x = N * Im z`, and let
`(a, b)` be an interval that does not meet the support of the density of states, with `Re z` in
`[a - δ, b + δ]`. Then, for deterministic vectors `w`, `v` of norm at most one and with probability
at least `1 - N ^ (-D)`, `|⟨w, (G - diag m) v⟩|` is at most `N ^ ε * (√(ρ / x) + 1 / x + e)`, where
`e = min {x ^ (-1 / 2), κ / x}` and `1 / κ = min {1, b - a} ^ (1 / 3) + ρ` with the average `ρ` of
`Im m`. This is the bound of `exists_forall_localLaw_of_gap` for the entries. The choice
`a = b = Re z` is allowed. -/
@[blueprint "thm:isotropic-local-law"
  (title := /-- The isotropic local law -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$, and for all $\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$, with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution $m$ of \cref{def:qve-the-solution} for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$ and $x=N\operatorname{Im}z$. Let $a\le b$ be such that $(a,b)$ does not meet the support of the density of states, \cref{def:matrix-density-of-states}, and $a-\delta\le\operatorname{Re}z\le b+\delta$. Let $\rho$ be the average of $\operatorname{Im}m(z)$, \cref{def:matrix-average-im}, $\kappa=\big(\min\{1,b-a\}^{1/3}+\rho\big)^{-1}$ and $e=\min\{x^{-1/2},\frac\kappa x\}$, \cref{def:cubic-error-size}. Let $w,v\in\mathbb C^N$ be deterministic with $\|w\|,\|v\|\le1$. Then, with probability at least $1-N^{-D}$, $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\le N^\varepsilon\big(\sqrt{\frac\rho x}+\frac1x+e\big)$. -/)
  (proof := /-- \cref{lem:isotropic-from-entries} with the entrywise law of \cref{thm:local-law-gap}. The error is non-negative by \cref{lem:matrix-average-im-pos,lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isotropic_localLaw_of_gap (C p Φ : ℝ) (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {γ ε D : ℝ}, 0 < γ → 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
      a - δ ≤ z.re → z.re ≤ b + δ →
      ∀ {w v : n → ℂ}, ∑ k, ‖w k‖ ^ 2 ≤ 1 → ∑ k, ‖v k‖ ^ 2 ≤ 1 →
      P {ω | ‖star w ⬝ᵥ (greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) *ᵥ v‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              errorSize (Fintype.card n * z.im)
                (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z))}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_localLaw_of_gap.{u, v} C p Φ L
  refine ⟨δ, hδ, fun {γ ε D} hγ hε hD μ ↦ ?_⟩
  refine Exists.imp (fun N₀ h1 ↦ ?_) (exists_forall_isotropic_of_entries.{u, v} (C := C) (p := p)
    (Φ := Φ) (L := L) (μ := μ) hγ (𝓔 := fun d z e ↦
      SolutionBoundedBy (varianceMatrix d.H d.P) Φ ∧
      (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ z.im ∧ ∃ a b : ℝ, a ≤ b ∧ (∀ t ∈ Set.Ioo a b, t ∉
        (densityOfStates (varianceMatrix d.H d.P)).support) ∧
      a - δ ≤ z.re ∧ z.re ≤ b + δ ∧ e = errorSize (Fintype.card d.n * z.im)
        (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix d.H d.P) z))
    (fun d z e _ ⟨hb, hz, a, b, hab, _, _, _, he⟩ ↦ ⟨hb, hz, ?_⟩) (fun ε D hε hD ↦ ?_) hε hD)
  · exact fun {n Ω _ _ _ _ _ P H} hH hb hN {z} hz {a b} hab hg ha hb' {w v} hw hv ↦
      h1 ⟨n, Ω, P, H, hH⟩ z _ ⟨hb, hz, a, b, hab, hg, ha, hb', rfl⟩ hN hw hv
  · have hz0 := (inv_sqrt_mul_le Fintype.card_pos hz).1
    have := averageIm_pos (varianceMatrix d.H d.P) hz0
    have : 0 ≤ min 1 (b - a) := le_min zero_le_one (sub_nonneg.2 hab)
    rw [he, errorSize]
    positivity
  · obtain ⟨N₀, h1⟩ := h hγ hε hD μ
    refine ⟨N₀, fun d z e ⟨hb, hz, a, b, hab, hg, ha, hb', he⟩ hN ↦ ?_⟩
    rw [he]
    refine (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
      (h1 d.prop hb hN hz hab hg ha hb' (y := 0) (by simp))
    exact hω.1

/-- **The isotropic local law outside the spectrum.** In the situation of
`exists_forall_isotropic_localLaw_of_gap` let `Re z` be in the interval `(a, b)`, let `θ` be the
product of `min {1, b - a} ^ (1 / 3) + ρ` and the distance of `z` to the support of the density of
states, and suppose that `N ^ γ' ≤ θ x ^ 2`. Then the law holds with
`e = min {x ^ (-1 / 2), κ / x}`, where `κ = Im z / θ + 1 / (x √θ)`. -/
@[blueprint "thm:isotropic-local-law-in-gap"
  (title := /-- The isotropic local law outside the spectrum -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$, $\gamma,\gamma^\prime,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H,z,x,\rho,w,v$ be as in \cref{thm:isotropic-local-law}, and let $(a,b)$ be an interval that does not meet the support $\mathcal S$ of the density of states, \cref{def:matrix-density-of-states}, with $\operatorname{Re}z\in(a,b)$. Let $\theta=\big(\min\{1,b-a\}^{1/3}+\rho\big)\operatorname{dist}(z,\mathcal S)$ and suppose that $\theta x^2\ge N^{\gamma^\prime}$. Then the conclusion of \cref{thm:isotropic-local-law} holds with $e=\min\{x^{-1/2},\frac\kappa x\}$, where $\kappa=\frac{\operatorname{Im}z}\theta+\frac1{x\sqrt\theta}$, \cref{def:gap-error-size}. -/)
  (proof := /-- \cref{lem:isotropic-from-entries} with the entrywise law of \cref{thm:local-law-in-gap}. The error is non-negative, since $\operatorname{Im}z>0$ by \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isotropic_localLaw_of_mem_gap (C p Φ : ℝ) (L : ℕ) {γ γ' ε D : ℝ}
    (hγ : 0 < γ) (hγ' : 0 < γ') (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      ∀ {a b : ℝ}, (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
      z.re ∈ Set.Ioo a b → ∀ {θ : ℝ},
      θ = (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z) *
        Metric.infDist z (Complex.ofReal '' (densityOfStates (varianceMatrix H P)).support) →
      (Fintype.card n : ℝ) ^ γ' ≤ θ * (Fintype.card n * z.im) ^ 2 →
      ∀ {w v : n → ℂ}, ∑ k, ‖w k‖ ^ 2 ≤ 1 → ∑ k, ‖v k‖ ^ 2 ≤ 1 →
      P {ω | ‖star w ⬝ᵥ (greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) *ᵥ v‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              gapErrorSize (Fintype.card n * z.im) z.im θ)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  refine Exists.imp (fun N₀ h1 ↦ ?_) (exists_forall_isotropic_of_entries.{u, v} (C := C) (p := p)
    (Φ := Φ) (L := L) (μ := μ) hγ (𝓔 := fun d z e ↦
      SolutionBoundedBy (varianceMatrix d.H d.P) Φ ∧
      (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ z.im ∧ ∃ a b θ : ℝ, (∀ t ∈ Set.Ioo a b, t ∉
        (densityOfStates (varianceMatrix d.H d.P)).support) ∧
      z.re ∈ Set.Ioo a b ∧
      θ = (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix d.H d.P) z) *
        Metric.infDist z (Complex.ofReal '' (densityOfStates (varianceMatrix d.H d.P)).support) ∧
      (Fintype.card d.n : ℝ) ^ γ' ≤ θ * (Fintype.card d.n * z.im) ^ 2 ∧
      e = gapErrorSize (Fintype.card d.n * z.im) z.im θ)
    (fun d z e _ ⟨hb, hz, a, b, θ, _, _, _, hθ, he⟩ ↦ ⟨hb, hz, ?_⟩) (fun ε D hε hD ↦ ?_) hε hD)
  · exact fun {n Ω _ _ _ _ _ P H} hH hb hN {z} hz {a b} hg hzI {θ} hθ hθx {w v} hw hv ↦
      h1 ⟨n, Ω, P, H, hH⟩ z _ ⟨hb, hz, a, b, θ, hg, hzI, hθ, hθx, rfl⟩ hN hw hv
  · have hz0 := (inv_sqrt_mul_le Fintype.card_pos hz).1
    have hN : (0 : ℝ) < Fintype.card d.n := by exact_mod_cast Fintype.card_pos
    have hθ0 : 0 < θ := pos_of_mul_pos_left ((Real.rpow_pos_of_pos hN _).trans_le hθ) (sq_nonneg _)
    rw [he, gapErrorSize]
    positivity
  · obtain ⟨N₀, h1⟩ := exists_forall_localLaw_of_mem_gap.{u, v} C p Φ L hγ hγ' hε hD μ
    refine ⟨N₀, fun d z e ⟨hb, hz, a, b, θ, hg, hzI, hθ, hθx, he⟩ hN ↦ ?_⟩
    rw [he]
    refine (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
      (h1 d.prop hb hN hz hg hzI hθ hθx (y := 0) (by simp))
    exact hω.1

/-- **The isotropic local law in the bulk, primitive variance matrices.** Let `H` be a Wigner-type
matrix of dimension `N ≥ N₀` with a flat and uniformly primitive variance matrix and relative moment
bounds. Let `Re z` be in the bulk and `N ^ (-1 + γ) ≤ Im z`. Then with probability at least
`1 - N ^ (-D)` the number `|⟨w, (G - diag m) v⟩|` is at most `N ^ ε * (N * Im z) ^ (-1 / 2)`, for
deterministic vectors `w`, `v` of norm at most one. -/
@[blueprint "thm:isotropic-bulk-primitive"
  (title := /-- The isotropic local law in the bulk, primitive variance matrices -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}, and let $\operatorname{Im}z\ge N^{-1+\gamma}$. Let $m$ be the solution of \cref{def:qve-the-solution}, and let $w,v\in\mathbb C^N$ be deterministic with $\|w\|,\|v\|\le1$. Then, with probability at least $1-N^{-D}$, $|\langle w,(G(z)-\operatorname{diag}m(z))v\rangle|\le\frac{N^\varepsilon}{\sqrt{N\operatorname{Im}z}}$. -/)
  (proof := /-- Apply \cref{thm:isotropic-bulk-family} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isotropic_localLaw_of_isBulkPoint (C p : ℝ) (L : ℕ)
    {r δ γ ε D : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {z : ℂ}, QVE.IsBulkPoint (varianceMatrix H P) r δ L z.re →
      (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      ∀ {w v : n → ℂ}, ∑ k, ‖w k‖ ^ 2 ≤ 1 → ∑ k, ‖v k‖ ^ 2 ≤ 1 →
      P {ω | ‖star w ⬝ᵥ (greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) *ᵥ v‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * z.im))⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : ℂ × (d.n → ℂ) × (d.n → ℂ) //
      QVE.IsBulkPoint (varianceMatrix d.H d.P) r δ L x.1.re ∧
        (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ x.1.im ∧ ∑ k, ‖x.2.1 k‖ ^ 2 ≤ 1 ∧
          ∑ k, ‖x.2.2 k‖ ^ 2 ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hbulk, hheight, hleft, hright⟩ := data
  obtain ⟨N₀, h⟩ := stochDominated_isotropic_of_bulk
    (ι := I)
    (Ω := fun i ↦ i.1.Ω) (P := fun i ↦ i.1.P) (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H)
    (z := fun i ↦ i.2.val.1)
    (w := fun i ↦ let (_, w, _) := i.2.val; w) (v := fun i ↦ let (_, _, v) := i.2.val; v)
    (fun i ↦ i.1.prop) hγ hheight hr hδ hbulk hleft hright ε hε D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {z} hb hz {w v} hw hv ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (z, w, v), hb, hz, hw, hv⟩ hN⟩

end RandomMatrix

end
