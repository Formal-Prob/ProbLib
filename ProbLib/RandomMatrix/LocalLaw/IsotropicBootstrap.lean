/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.Probability.StochasticDomination.Moment
import ProbLib.QVE.Finite
import ProbLib.QVE.Profile
import ProbLib.RandomMatrix.LocalLaw.IsotropicMomentBound
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation

/-!
# The a priori bound for the isotropic local law

## Main statements

* `RandomMatrix.stochDominated_isotropic_step`: bounds for the forms of the Green function in all
  directions give a better bound for `⟨w, (G - diag m) v⟩`.
* `RandomMatrix.stochDominated_isotropicForm_one`: the forms are bounded at heights `η ≥ N ^ (-1 +
  γ)`, if the diagonal entries are close to the solution. The proof lowers the height in finitely
  many steps by factors `N ^ δ`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, isotropic local law, Green function
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

section Step

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ} {m w v : ∀ i, n i → ℂ} {X Y Ψ φ : ι → ℝ}
  {C K : ℝ} {μ : ℕ → ℝ}

/-- The bounds between finitely many vectors hold with overwhelming probability. -/
@[blueprint "lem:iso-bounds-likely"
  (title := /-- The bounds are overwhelmingly likely -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type} with uniformly flat variance matrices and uniform moment bounds, \cref{def:flat,def:relative-moment-bounds}, and $3N+2$ vectors of norm at most one for each index of the family. If $|\langle x,Gy\rangle|\prec X$, $\operatorname{Im}\langle x,Gx\rangle\prec Y$ uniformly over vectors of norm at most one, and $|G_{cc}-m_c|\prec\Psi$ uniformly in $c$, \cref{def:stoch-dominated}, then for every $\varepsilon>0$ these bounds with the factor $N^\varepsilon$, and $|h_{bc}|\le N^{\varepsilon-1/2}$, hold for the given vectors and for all indices together with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- Union bound over at most $N^3$ choices, \cref{lem:stoch-dominated-forall,lem:entries-overwhelming}. -/)
  (latexEnv := "lemma")]
private theorem overwhelminglyLikely_isotropic_bounds (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
    (T : ∀ i, Bool ⊕ Fin 3 × n i → UnitClosedBall (n i))
    (hX : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖star q.2.1.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.2.val‖) fun q _ ↦ X q.1)
    (hY : StochDominated (fun q : Σ i, UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ (star q.2.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.val).im) fun q _ ↦ Y q.1)
    (hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 - m q.1 q.2‖) fun q _ ↦ Ψ q.1)
    {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω |
      (∀ x y, ‖star (T i x).val ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ (T i y).val‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * X i) ∧
      (∀ x, (star (T i x).val ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ (T i x).val).im ≤
        (Fintype.card (n i) : ℝ) ^ ε * Y i) ∧
      (∀ c, ‖greenFunction (H i ω) (z i) c c - m i c‖ ≤ (Fintype.card (n i) : ℝ) ^ ε * Ψ i) ∧
      ∀ b c, ‖H i ω b c‖ ≤ (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)))⁻¹} := by
  have hN := eventually_le_size (fun i ↦ Fintype.card (n i)) 25
  have k₁ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card ((Bool ⊕ Fin 3 × n i) × (Bool ⊕ Fin 3 × n i)) : ℝ) ≤
        (Fintype.card (n i) : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hN] with i hi
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    push_cast
    calc _ ≤ (5 * (Fintype.card (n i) : ℝ)) * (5 * Fintype.card (n i)) := by gcongr <;> linarith
      _ = 25 * (Fintype.card (n i) : ℝ) ^ 2 := by ring
      _ ≤ Fintype.card (n i) * (Fintype.card (n i) : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have k₂ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (Bool ⊕ Fin 3 × n i) : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hN, k₁] with i hi h1
    refine le_trans ?_ h1
    rw [Fintype.card_prod]
    push_cast
    refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
    exact_mod_cast Fintype.card_pos
  have k₃ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hN] with i hi
    exact Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have h1 := StochDominated.forall_le
    (U := fun i (κ : (Bool ⊕ Fin 3 × n i) × (Bool ⊕ Fin 3 × n i)) ω ↦
      ‖star (T i κ.1).val ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ (T i κ.2).val‖)
      (V := fun i _ _ ↦ X i) k₁
    (hX.comp fun q : Σ i, (Bool ⊕ Fin 3 × n i) × (Bool ⊕ Fin 3 × n i) ↦
      ⟨q.1, T q.1 q.2.1, T q.1 q.2.2⟩) hε
  have h2 := StochDominated.forall_le
    (U := fun i (κ : Bool ⊕ Fin 3 × n i) ω ↦
      (star (T i κ).val ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ (T i κ).val).im) (V := fun i _ _ ↦ Y i) k₂
    (hY.comp fun q : Σ i, (Bool ⊕ Fin 3 × n i) ↦ ⟨q.1, T q.1 q.2⟩) hε
  have h3 := StochDominated.forall_le
    (U := fun i (κ : n i) ω ↦ ‖greenFunction (H i ω) (z i) κ κ - m i κ‖) (V := fun i _ _ ↦ Ψ i) k₃
    hΨ hε
  have h4 := overwhelminglyLikely_forall_norm_entry_le hW hC hμ hε
  exact ((h1.inter h2).inter (h3.inter h4)).mono fun i ω ⟨⟨h1, h2⟩, h3, h4⟩ ↦
    ⟨fun x y ↦ h1 (x, y), h2, h3, h4⟩

/-- **One step for the isotropic law, for families.** Bounds `X` and `Y` for the forms of the Green
function in all directions and `Ψ` for its diagonal give the bound `(1 + X) ^ 2 * (φ + X * Ψ)` for
the difference to the solution in fixed directions, where `φ ^ 2` is at least `Y / (N * Im z)` and
`X ^ 2 / N`. -/
@[blueprint "prop:iso-step"
  (title := /-- One step for the isotropic law -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type} with uniformly flat variance matrices and uniform moment bounds, \cref{def:flat,def:relative-moment-bounds}, spectral parameters with $\operatorname{Im}z\ge\frac1N$, solutions of $m_a(z+\sum_cs_{ac}m_c)=-1$ with $|m_a|\le K$, and vectors $w,v$ of norm at most one. Let $X,\Psi,\varphi\ge0$ and $Y$ be deterministic with $X\le N^{1/4}$, $\varphi\ge N^{-2}$, $\varphi^2\ge\frac{X^2}N$ and $\varphi^2\ge\frac Y{N\operatorname{Im}z}$ for large $N$. Suppose that $|\langle x,Gy\rangle|\prec X$ and $\operatorname{Im}\langle x,Gx\rangle\prec Y$ uniformly over vectors of norm at most one and $|G_{aa}-m_a|\prec\Psi$ uniformly in $a$, in the sense of \cref{def:stoch-dominated}. Then $|\langle w,(G-\operatorname{diag}m)v\rangle|\prec(1+X)^2(\varphi+X\Psi)$. -/)
  (proof := /-- Apply \cref{thm:iso-moment-bound} with $a=N^\delta$. Its hypothesis holds with overwhelming probability by \cref{lem:iso-bounds-likely}. The factor $a^7$ is absorbed, \cref{lem:stoch-dominated-of-moments,lem:stoch-dominated-absorb-power}. -/)
  (latexEnv := "proposition")]
theorem stochDominated_isotropic_step (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
    (hm : ∀ i a, m i a * (z i + ∑ c, (varianceMatrix (H i) (P i) a c : ℂ) * m i c) = -1)
    (hK : ∀ i a, ‖m i a‖ ≤ K) (hw : ∀ i, ∑ a, ‖w i a‖ ^ 2 ≤ 1) (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 ≤ 1)
    (hX0 : ∀ i, 0 ≤ X i) (hΨ0 : ∀ i, 0 ≤ Ψ i) (hφ0 : ∀ i, 0 ≤ φ i)
    (hz' : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ)⁻¹ ≤ (z i).im)
    (hXN : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      X i ≤ (Fintype.card (n i) : ℝ) ^ (1 / 4 : ℝ))
    (hφ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      ((Fintype.card (n i) : ℝ) ^ 2)⁻¹ ≤ φ i)
    (hXφ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      X i ^ 2 / Fintype.card (n i) ≤ φ i ^ 2)
    (hYφ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      Y i ≤ Fintype.card (n i) * (z i).im * φ i ^ 2)
    (hX : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖star q.2.1.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.2.val‖) fun q _ ↦ X q.1)
    (hY : StochDominated (fun q : Σ i, UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ (star q.2.val ⬝ᵥ
        greenFunction (H q.1 ω) (z q.1) *ᵥ q.2.val).im) fun q _ ↦ Y q.1)
    (hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2 q.2 - m q.1 q.2‖) fun q _ ↦ Ψ q.1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖star (w i) ⬝ᵥ greenFunction (H i ω) (z i) *ᵥ v i -
        star (w i) ⬝ᵥ diagonal (m i) *ᵥ v i‖)
      fun i _ ↦ (1 + X i) ^ 2 * (φ i + X i * Ψ i) := by
  have hscale (i : ι) : 0 ≤ (1 + X i) ^ 2 * (φ i + X i * Ψ i) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hφ0 i) (mul_nonneg (hX0 i) (hΨ0 i)))
  refine .of_forall_rpow_mul fun ε hε ↦ .of_eLpNorm_le (fun i ↦ ?_)
    (frequently_atTop.2 fun k ↦ ⟨2 * k + 2, by omega, ?_⟩)
  · exact mul_nonneg (by positivity) (hscale i)
  -- Choose the test vectors before taking the high-probability event.
  obtain ⟨D, hD⟩ := exists_forall_eLpNorm_isotropic_le C K μ k
  have tests (i : ι) [Nonempty (n i)] (hz : (Fintype.card (n i) : ℝ)⁻¹ ≤ (z i).im)
      (hsize : |K| + 1 ≤ Fintype.card (n i)) :=
    hD (hW i) (hC i) (hμ i) hz hsize (hm i) (hK i) (hw i) (hv i)
  have : ∀ i, Nonempty (UnitClosedBall (n i)) := fun _ ↦ ⟨⟨0, by simp⟩⟩
  choose! T hT using tests
  set δ := min (ε / 7) (1 / 32) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨|D|, ?_⟩
  filter_upwards [overwhelminglyLikely_iff_eventually.1 (overwhelminglyLikely_isotropic_bounds hW hC
      hμ T hX hY hΨ hδ0) ((2 * (10 * k + 12) : ℕ) : ℝ) (by positivity), hz', hXN, hφ, hXφ, hYφ,
    eventually_le_size (fun i ↦ Fintype.card (n i)) (|K| + 1),
    eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) 8
      (show 2 * δ + 1 / 4 < 1 / 2 by linarith [min_le_right (ε / 7) (1 / 32)])]
    with i likely height_ge X_le φ_ge X_sq_le Y_le size_ge scale_le
  have hN1 : (1 : ℝ) ≤ Fintype.card (n i) := by linarith [abs_nonneg K]
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  have haX : 8 * (((Fintype.card (n i) : ℝ) ^ δ) ^ 2 * X i) ≤ √(Fintype.card (n i)) := by
    rw [Real.sqrt_eq_rpow]
    refine le_trans ?_ scale_le
    rw [Real.rpow_add hN0, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm δ]
    push_cast
    gcongr
  have : Nonempty (n i) := Fintype.card_pos_iff.1 (by exact_mod_cast hN0)
  refine (hT i height_ge size_ge (Real.one_le_rpow hN1 hδ0.le) (hX0 i) (hΨ0 i) φ_ge X_sq_le Y_le
    haX likely fun ω hω ↦ hω).trans (ENNReal.ofReal_le_ofReal ?_)
  -- Our choice of δ pays for all seven powers of the loss.
  have loss_le : ((Fintype.card (n i) : ℝ) ^ δ) ^ 7 ≤ (Fintype.card (n i) : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have := min_le_left (ε / 7) (1 / 32)
    push_cast
    linarith
  exact mul_le_mul (le_abs_self D) (mul_le_mul_of_nonneg_right loss_le (hscale i))
    (mul_nonneg (by positivity) (hscale i)) (abs_nonneg D)

end Step

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {C K γ c : ℝ}
  {μ : ℕ → ℝ} {E η ρ Ψ : ι → ℝ}

/-- The solution at the height `h`. -/
-- leanbrowse: supporting = the solution at a height
@[blueprint "def:iso-solution-height"
  (title := /-- The solution at a height -/)
  (statement := /-- For a family of random matrices, $E,h\in\mathbb R$ depending on the index, let $m(h)$ be the solution of \cref{def:qve-the-solution} for the variance matrix, \cref{def:variance-matrix}, at $E+ih$. -/)]
noncomputable abbrev isotropicSolution (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ)
    (P : ∀ i, Measure (Ω i))
    (E h : ι → ℝ) (i : ι) : n i → ℂ :=
  QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + h i * Complex.I)

/-- The sesquilinear form of the Green function at the height `h`. -/
-- leanbrowse: supporting = the form of the green function at a height
@[blueprint "def:iso-form-height"
  (title := /-- The form of the Green function at a height -/)
  (statement := /-- For an index $i$ of a family of random matrices and $x,y$ as in \cref{def:iso-unit-ball} let $G_{xy}(h)=\langle x,G(E+ih)y\rangle$ with \cref{def:green-function}. -/)]
noncomputable abbrev isotropicForm (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (E h : ι → ℝ)
    (q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i)) (ω : Ω q.1) : ℂ :=
  star q.2.1.val ⬝ᵥ greenFunction (H q.1 ω) (E q.1 + h q.1 * Complex.I) *ᵥ q.2.2.val

/-- The sesquilinear form of the solution at the height `h`. -/
-- leanbrowse: supporting = the form of the solution at a height
@[blueprint "def:iso-solution-form-height"
  (title := /-- The form of the solution at a height -/)
  (statement := /-- For $x,y$ as in \cref{def:iso-unit-ball} and $m(h)$ as in \cref{def:iso-solution-height} let $m_{xy}(h)=\langle x,\operatorname{diag}(m(h))y\rangle$. -/)]
noncomputable abbrev isotropicSolutionForm (H : ∀ i, Ω i → Matrix (n i) (n i) ℂ)
    (P : ∀ i, Measure (Ω i)) (E h : ι → ℝ)
    (q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i)) : ℂ :=
  star q.2.1.val ⬝ᵥ diagonal (isotropicSolution H P E h q.1) *ᵥ q.2.2.val

/-- One step, uniformly in the two vectors. -/
-- leanbrowse: supporting = one step, uniformly in the vectors
@[blueprint "lem:iso-step-uniform"
  (title := /-- One step, uniformly in the vectors -/)
  (statement := /-- In the situation of \cref{prop:iso-step} with $z=E+ih$ and the solution of \cref{def:iso-solution-height}, the bound $|G_{xy}(h)-m_{xy}(h)|\prec(1+X)^2(\varphi+X\Psi)$ holds uniformly in $x,y$, with \cref{def:iso-form-height,def:iso-solution-form-height}. -/)
  (proof := /-- Apply \cref{prop:iso-step} to the family with index $(i,x,y)$, \cref{lem:qve-solution-matrix,lem:size-eventually-family,lem:stoch-dominated-comp}. -/)
  (latexEnv := "lemma")]
theorem stochDominated_isotropicForm_sub (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) {h X Y φ : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hK : ∀ (i : ι) (a : n i), ‖isotropicSolution H P E h i a‖ ≤ K)
    (hX0 : ∀ i, 0 ≤ X i) (hΨ0 : ∀ i, 0 ≤ Ψ i) (hφ0 : ∀ i, 0 ≤ φ i)
    (hev : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (n i) : ℝ)⁻¹ ≤ h i ∧ X i ≤ (Fintype.card (n i) : ℝ) ^ (1 / 4 : ℝ) ∧
      ((Fintype.card (n i) : ℝ) ^ 2)⁻¹ ≤ φ i ∧ X i ^ 2 / Fintype.card (n i) ≤ φ i ^ 2 ∧
      Y i ≤ Fintype.card (n i) * h i * φ i ^ 2)
    (hX : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E h q ω‖) fun q _ ↦ X q.1)
    (hY : StochDominated (fun q : Σ i, UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ (isotropicForm H E h ⟨q.1, q.2, q.2⟩ ω).im)
      fun q _ ↦ Y q.1)
    (hΨ : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (E q.1 + h q.1 * Complex.I) q.2 q.2 -
        isotropicSolution H P E h q.1 q.2‖) fun q _ ↦ Ψ q.1) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖isotropicForm H E h q ω - isotropicSolutionForm H P E h q‖)
      fun q _ ↦ (1 + X q.1) ^ 2 * (φ q.1 + X q.1 * Ψ q.1) := by
  have him (i : ι) : (E i + h i * Complex.I : ℂ).im = h i := by simp
  have hz (i : ι) : 0 < (E i + h i * Complex.I : ℂ).im := by rw [him]; exact hh i
  have hev' :=
    eventually_comap_size_fst (κ := fun i ↦ UnitClosedBall (n i) × UnitClosedBall (n i)) hev
  simp only [eventually_and] at hev'
  obtain ⟨hheight, hsize, hlower, hsquare, himag⟩ := hev'
  refine stochDominated_isotropic_step (ι := Σ i, UnitClosedBall (n i) × UnitClosedBall (n i))
    (H := fun q ↦ H q.1) (z := fun q ↦ E q.1 + h q.1 * Complex.I)
    (m := fun q ↦ isotropicSolution H P E h q.1) (w := fun q ↦ q.2.1.val) (v := fun q ↦ q.2.2.val)
    (X := fun q ↦ X q.1) (Y := fun q ↦ Y q.1) (Ψ := fun q ↦ Ψ q.1) (φ := fun q ↦ φ q.1)
    (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
    (fun q a ↦ by simpa using (QVE.solution_toKernel_spec (varianceMatrix_nonneg (H q.1) (P q.1)) 0
      (hz q.1) a).1) (fun q a ↦ hK q.1 a)
    (fun q ↦ q.snd.fst.property) (fun q ↦ q.snd.snd.property)
      (fun q ↦ hX0 q.1) (fun q ↦ hΨ0 q.1) (fun q ↦ hφ0 q.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [him] using hheight
  · exact hsize
  · exact hlower
  · exact hsquare
  · simpa only [him] using himag
  · exact hX.comp fun q : Σ q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i),
      UnitClosedBall (n q.1) × UnitClosedBall (n q.1) ↦ ⟨q.1.1, q.2⟩
  · exact hY.comp fun q : Σ q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i),
      UnitClosedBall (n q.1) ↦ ⟨q.1.1, q.2⟩
  · exact hΨ.comp fun q : Σ q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i), n q.1 ↦
      ⟨q.1.1, q.2⟩

/-- The heights of the descent. -/
@[blueprint "def:iso-heights"
  (title := /-- The heights of the descent -/)
  (statement := /-- For $\delta>0$ and $k\in\mathbb N$ let $h_k=\max\{\eta,N^{-k\delta}\}$. -/)]
private noncomputable def height (n : ι → Type*) [∀ i, Fintype (n i)] (η : ι → ℝ) (δ : ℝ) (k : ℕ)
    (i : ι) : ℝ :=
  max (η i) ((Fintype.card (n i) : ℝ) ^ (-(k * δ)))

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
@[blueprint "lem:iso-heights-range"
  (title := /-- Range of the heights -/)
  (statement := /-- For $\delta\ge0$ the heights of \cref{def:iso-heights} satisfy $\eta\le h_k\le\max\{\eta,1\}$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem height_mem {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (i : ι) :
    height n η δ k i ∈ Set.Icc (η i) (max (η i) 1) := by
  refine ⟨le_max_left _ _, max_le_max le_rfl ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card (n i)) with h | h
  · rw [h, Nat.cast_zero]
    exact Real.zero_rpow_le_one _
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by
      have : 0 ≤ k * δ := by positivity
      linarith)

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
@[blueprint "lem:iso-heights-decrease"
  (title := /-- The heights decrease -/)
  (statement := /-- For $\delta\ge0$ the heights of \cref{def:iso-heights} satisfy $h_{k+1}\le h_k$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem height_succ_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (i : ι) :
    height n η δ (k + 1) i ≤ height n η δ k i := by
  refine max_le_max le_rfl ?_
  rcases Nat.eq_zero_or_pos (Fintype.card (n i)) with h | h
  · rw [h, Nat.cast_zero]
    rcases hδ.eq_or_lt with rfl | hδ
    · simp
    · rw [Real.zero_rpow (by have : 0 < ((k + 1 : ℕ) : ℝ) * δ := by positivity
                             linarith)]
      positivity
  · refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) ?_
    push_cast
    linarith

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
@[blueprint "lem:iso-heights-ratio"
  (title := /-- Ratio of consecutive heights -/)
  (statement := /-- For $\eta>0$, $\delta\ge0$ and $N\ge1$ the heights of \cref{def:iso-heights} satisfy $h_k/h_{k+1}\le N^\delta$. -/)
  (proof := /-- $N^{-k\delta}=N^\delta N^{-(k+1)\delta}$ and $\eta\le N^\delta\eta$. -/)
  (latexEnv := "lemma")]
private theorem height_div_le (hη0 : ∀ i, 0 < η i) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {i : ι}
    (hi : (1 : ℝ) ≤ Fintype.card (n i)) :
    height n η δ k i / height n η δ (k + 1) i ≤ (Fintype.card (n i) : ℝ) ^ δ := by
  have h1 := Real.one_le_rpow hi hδ
  have h2 : 0 < height n η δ (k + 1) i := (hη0 i).trans_le (le_max_left _ _)
  rw [div_le_iff₀ h2]
  refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_left h2.le h1)) ?_
  calc _ = (Fintype.card (n i) : ℝ) ^ δ * (Fintype.card (n i) : ℝ) ^ (-((k + 1 : ℕ) * δ)) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        push_cast
        ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

omit [∀ i, DiscreteMeasurableSpace (n i)] [∀ i, MeasurableSpace (n i)] in
/-- A bound for the forms at one height gives a bound at a height which is smaller by a factor. -/
@[blueprint "lem:iso-descent"
  (title := /-- Bounded forms at a lower height -/)
  (statement := /-- Let $0<h^\prime\le h$ and $h/h^\prime\le a$ for large $N$. If $|G_{xy}(h)|\prec1$ uniformly in $x,y$, with \cref{def:iso-form-height,def:stoch-dominated}, then $|G_{xy}(h^\prime)|\prec a$ uniformly in $x,y$. -/)
  (proof := /-- \cref{prop:green-form-lower-bound} with the bound for the pairs $(x,y)$, $(x,x)$ and $(y,y)$, \cref{lem:size-eventually-family}. -/)
  (latexEnv := "lemma")]
private theorem form_descent (hW : ∀ i, IsWignerType (H i) (P i)) {h h' a : ι → ℝ}
    (hh : ∀ i, 0 < h' i) (hle : ∀ i, h' i ≤ h i)
    (ha : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop, h i / h' i ≤ a i)
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E h q ω‖) fun _ _ ↦ 1) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E h' q ω‖) fun q _ ↦ a q.1 := by
  intro ε hε
  have hx := (h1.comp fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦
    ⟨q.1, q.2.1, q.2.1⟩) ε hε
  have hy := (h1.comp fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦
    ⟨q.1, q.2.2, q.2.2⟩) ε hε
  refine (((h1 ε hε).inter hx).inter hy).mono_eventually ?_
  filter_upwards [eventually_comap_size_fst
    (κ := fun i ↦ UnitClosedBall (n i) × UnitClosedBall (n i)) ha] with q hq ω ⟨⟨h2, h3⟩, h4⟩
  simp only [Set.mem_ofPred_eq, mul_one] at h2 h3 h4 ⊢
  have h5 (x : ℂ) : x.im ≤ ‖x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm x)
  refine (((hW q.1).isHermitian ω).norm_dotProduct_greenFunction_mulVec_le_of_le (E q.1)
    (hh q.1) (hle q.1) h2 ((h5 _).trans h3) ((h5 _).trans h4)).trans ?_
  rw [mul_comm]
  gcongr

/-- The conditions of one step for powers of `N`. -/
@[blueprint "lem:iso-power-conditions"
  (title := /-- Conditions of a step for powers -/)
  (statement := /-- Let $N\ge1$, $h\ge N^{-1+\gamma}$, $\delta>0$ and $8\delta\le\min\{\frac\gamma2,\frac12\}$. Then $\frac1N\le h$, $N^\delta\le N^{1/4}$, $N^{-2}\le N^{-6\delta}$, $\frac{N^{2\delta}}N\le N^{-12\delta}$ and $N^\delta\le Nh\,N^{-12\delta}$. -/)
  (proof := /-- Compare the exponents. -/)
  (latexEnv := "lemma")]
private theorem power_conditions {N h δ γ : ℝ} (hN : 1 ≤ N) (hh : N ^ (-1 + γ) ≤ h) (hδ0 : 0 < δ)
    (hδγ : 8 * δ ≤ γ / 2) (hδ1 : 8 * δ ≤ 1 / 2) :
    N⁻¹ ≤ h ∧ N ^ δ ≤ N ^ (1 / 4 : ℝ) ∧ (N ^ 2)⁻¹ ≤ N ^ (-(6 * δ)) ∧
      (N ^ δ) ^ 2 / N ≤ (N ^ (-(6 * δ))) ^ 2 ∧ N ^ δ ≤ N * h * (N ^ (-(6 * δ))) ^ 2 := by
  have hN0 : 0 < N := by linarith
  refine ⟨Real.inv_le_of_rpow_neg_one_add_le hN (by linarith) hh, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_neg hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le,
      ← Real.rpow_sub_one hN0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  · calc N ^ δ ≤ N ^ (1 + (-1 + γ) + -(6 * δ) * 2) :=
          Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = N * N ^ (-1 + γ) * (N ^ (-(6 * δ))) ^ 2 := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, Real.rpow_mul hN0.le]
          norm_cast
      _ ≤ _ := by gcongr

section Bootstrap

variable (hW : ∀ i, IsWignerType (H i) (P i))
  (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (hη0 : ∀ i, 0 < η i)
  (hγ : 0 < γ) (hη : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ η i) (hc : 0 < c)
  (hK : ∀ i, ∀ h ∈ Set.Icc (η i) (max (η i) 1), ∀ a,
    ‖QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (E i + h * Complex.I) a‖ ≤ K)
  (hdiag : ∀ h : ι → ℝ, (∀ i, h i ∈ Set.Icc (η i) (max (η i) 1)) →
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (E q.1 + h q.1 * Complex.I) q.2 q.2 -
        QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (E q.1 + h q.1 * Complex.I) q.2‖)
      fun q _ ↦ (Fintype.card (n q.1) : ℝ) ^ (-c))

include hK in
omit [∀ i, DecidableEq (n i)] in
@[blueprint "lem:iso-solution-bounded"
  (title := /-- The solution is bounded at the heights -/)
  (statement := /-- If the solution is bounded by $K$ at all heights in $[\eta,\max\{\eta,1\}]$, then the solution of \cref{def:iso-solution-height} at such a height is bounded by $|K|$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem norm_isotropicSolution_le {h : ι → ℝ} (hh : ∀ i, h i ∈ Set.Icc (η i) (max (η i) 1))
    (i : ι)
    (a : n i) : ‖isotropicSolution H P E h i a‖ ≤ |K| :=
  (hK i _ (hh i) a).trans (le_abs_self K)

omit hγ hc in
include hW hC hμ hη0 hη hK hdiag in
@[blueprint "lem:iso-descent-step"
  (title := /-- One step of the descent -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type} with uniformly flat variance matrices and uniform moment bounds, \cref{def:flat,def:relative-moment-bounds}, and heights $\eta\ge N^{-1+\gamma}$, $\eta>0$, $\gamma>0$. For $h\in[\eta,\max\{\eta,1\}]$ let the solutions at $E+ih$ be bounded by $K$ and let $|G_{aa}(E+ih)-m_a(E+ih)|\prec N^{-c}$ uniformly in $a$, where $c>0$. Let $8\delta\le\min\{\frac\gamma2,c,\frac12\}$, $\delta>0$. If $|G_{xy}(h_k)|\prec1$ uniformly in $x,y$ for the heights of \cref{def:iso-heights}, then $|G_{xy}(h_{k+1})|\prec1$ uniformly in $x,y$. -/)
  (proof := /-- By \cref{lem:iso-descent,lem:iso-heights-ratio,lem:iso-heights-decrease}, $|G_{xy}(h_{k+1})|\prec N^\delta$. Apply \cref{lem:iso-step-uniform} with $X=Y=N^\delta$, $\Psi=N^{-c}$ and $\varphi=N^{-6\delta}$, \cref{lem:iso-power-conditions,lem:iso-heights-range}. The bound is at most $8$. The forms of $\operatorname{diag}m$ are bounded by \cref{lem:diagonal-form-norm,lem:iso-solution-bounded}. -/)
  (latexEnv := "lemma")]
private theorem form_step {δ : ℝ} (hδ0 : 0 < δ) (hδγ : 8 * δ ≤ γ / 2) (hδc : 8 * δ ≤ c)
    (hδ1 : 8 * δ ≤ 1 / 2) (k : ℕ)
    (h1 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E (height n η δ k) q ω‖)
      fun _ _ ↦ 1) :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E (height n η δ (k + 1)) q ω‖)
      fun _ _ ↦ 1 := by
  set N : ι → ℝ := fun i ↦ Fintype.card (n i) with hN
  have hmem := height_mem (n := n) (η := η) hδ0.le (k + 1)
  have hpos (i : ι) : 0 < height n η δ (k + 1) i := (hη0 i).trans_le (hmem i).1
  have hNev := eventually_le_size (fun i ↦ Fintype.card (n i)) 1
  have hX : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E (height n η δ (k + 1)) q ω‖)
      fun q _ ↦ N q.1 ^ δ :=
    form_descent hW hpos (height_succ_le hδ0.le k)
      (hNev.mono fun i hi ↦ height_div_le hη0 hδ0.le k hi) h1
  have hstep := stochDominated_isotropicForm_sub hW hC hμ hpos (norm_isotropicSolution_le hK hmem)
    (X := fun i ↦ N i ^ δ)
    (Y := fun i ↦ N i ^ δ) (Ψ := fun i ↦ N i ^ (-c)) (φ := fun i ↦ N i ^ (-(6 * δ)))
    (fun i ↦ by positivity) (fun i ↦ by positivity) (fun i ↦ by positivity) ?_ hX
    ((hX.comp fun q : Σ i, UnitClosedBall (n i) ↦ ⟨q.1, q.2, q.2⟩).mono
      (fun q ω ↦ (le_abs_self _).trans (Complex.abs_im_le_norm _)) fun q ω ↦ le_rfl) (hdiag _ hmem)
  · have h2 : StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
        (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E (height n η δ (k + 1)) q ω -
          isotropicSolutionForm H P E (height n η δ (k + 1)) q‖) fun _ _ ↦ (8 : ℝ) := by
      refine hstep.trans (.of_le ?_ (.of_forall fun q ω ↦ by norm_num))
      filter_upwards [eventually_comap_size_fst
        (κ := fun i ↦ UnitClosedBall (n i) × UnitClosedBall (n i)) hNev] with q hq ω
      have hq0 : 0 < N q.1 := by linarith
      have h3 : 1 ≤ N q.1 ^ δ := Real.one_le_rpow hq hδ0.le
      have h4 : N q.1 ^ (-c) ≤ N q.1 ^ (-(8 * δ)) :=
        Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      have h5 : N q.1 ^ (-(8 * δ)) = ((N q.1 ^ δ) ^ 8)⁻¹ := by
        rw [Real.rpow_neg hq0.le, mul_comm, Real.rpow_mul hq0.le]; norm_cast
      have h6 : N q.1 ^ (-(6 * δ)) = ((N q.1 ^ δ) ^ 6)⁻¹ := by
        rw [Real.rpow_neg hq0.le, mul_comm, Real.rpow_mul hq0.le]; norm_cast
      rw [h5] at h4
      rw [h6]
      set b := N q.1 ^ δ
      have hb : 0 < b := by linarith
      calc _ ≤ (2 * b) ^ 2 * ((b ^ 2)⁻¹ + b * (b ^ 3)⁻¹) := by
            have h7 : (b ^ 6)⁻¹ ≤ (b ^ 2)⁻¹ := by gcongr; norm_num
            have h8 : (b ^ 8)⁻¹ ≤ (b ^ 3)⁻¹ := by gcongr; norm_num
            gcongr
            · linarith
            · exact h4.trans h8
        _ = 8 := by field_simp; norm_num
    have h3 := h2.add
      (.refl (X := fun (q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i)) _ ↦ |K|)
        (P := fun q ↦ P q.1) (size := fun q ↦ Fintype.card (n q.1)) fun _ _ ↦ abs_nonneg K)
    refine (h3.mono (fun q ω ↦ ?_) fun q ω ↦ le_rfl).mono_const (c := 8 + |K|) (by positivity)
      (fun _ _ ↦ zero_le_one) fun q ω ↦ by simp
    have h4 := norm_dotProduct_diagonal_le (abs_nonneg K) (norm_isotropicSolution_le hK hmem q.1)
      q.snd.fst.property q.snd.snd.property
    have h5 := norm_add_le (isotropicForm H E (height n η δ (k + 1)) q ω -
      isotropicSolutionForm H P E (height n η δ (k + 1)) q)
      (isotropicSolutionForm H P E (height n η δ (k + 1)) q)
    rw [sub_add_cancel] at h5
    exact h5.trans (add_le_add_right h4 _)
  · filter_upwards [hNev] with i hi
    exact power_conditions hi ((hη i).trans (hmem i).1) hδ0 hδγ hδ1

include hW hC hμ hη0 hγ hη hc hK hdiag in
/-- The a priori bound: all forms at the height `η` are bounded. -/
@[blueprint "thm:iso-a-priori"
  (title := /-- A priori bound in all directions -/)
  (statement := /-- Consider a family of random matrices as in \cref{def:wigner-type} with uniformly flat variance matrices and uniform moment bounds, \cref{def:flat,def:relative-moment-bounds}, real numbers $E$ and heights $\eta\ge N^{-1+\gamma}$, $\eta>0$, where $\gamma>0$. Suppose that the solutions of \cref{def:qve-the-solution} at $E+ih$ are bounded by $K$ for $h\in[\eta,\max\{\eta,1\}]$ and that, with $c>0$, $|G_{aa}(E+ih)-m_a(E+ih)|\prec N^{-c}$ uniformly in $a$ for every choice of such heights. Then $|\langle x,G(E+i\eta)y\rangle|\prec1$ uniformly over vectors of norm at most one, \cref{def:stoch-dominated}. -/)
  (proof := /-- At the height $h_0\ge1$ the forms are at most one, \cref{lem:unit-form-opnorm,prop:green-norm}. A fixed number of steps of \cref{lem:iso-descent-step} through the heights of \cref{def:iso-heights} leads to the height $\eta$. -/)
  (latexEnv := "theorem")]
theorem stochDominated_isotropicForm_one :
    StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E η q ω‖) fun _ _ ↦ 1 := by
  set δ := min (min (γ / 2) c) (1 / 2) / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := min_le_left (min (γ / 2) c) (1 / 2)
  have h2 := min_le_right (min (γ / 2) c) (1 / 2)
  have h3 := min_le_left (γ / 2) c
  have h4 := min_le_right (γ / 2) c
  have hk (k : ℕ) :
      StochDominated (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦ P q.1)
        (fun q ↦ Fintype.card (n q.1)) (fun q ω ↦ ‖isotropicForm H E (height n η δ k) q ω‖)
        fun _ _ ↦ 1 := by
    induction k with
    | zero =>
      refine .of_le (.of_forall fun q ω ↦ ?_) (.of_forall fun q ω ↦ zero_le_one)
      have h5 : 1 ≤ height n η δ 0 q.1 := by simp [height]
      have h6 : (E q.1 + height n η δ 0 q.1 * Complex.I : ℂ).im = height n η δ 0 q.1 := by simp
      refine ((norm_dotProduct_mulVec_le_l2_opNorm _ q.2.1.property q.2.2.property).trans
        (((hW q.1).isHermitian ω).norm_greenFunction_le (by rw [h6]; linarith))).trans ?_
      rw [h6, abs_of_pos (by linarith)]
      exact inv_le_one_of_one_le₀ h5
    | succ k ih =>
      exact form_step hW hC hμ hη0 hη hK hdiag hδ0 (by linarith) (by linarith) (by linarith)
        k ih
  refine StochDominated.trans (.of_le ?_ (.of_forall fun q ω ↦ norm_nonneg _)) (hk ⌈1 / δ⌉₊)
  filter_upwards [eventually_le_size (fun q : Σ i, UnitClosedBall (n i) × UnitClosedBall (n i) ↦
    Fintype.card (n q.1)) 1] with q hq ω
  have h5 : height n η δ ⌈1 / δ⌉₊ q.1 = η q.1 := by
    refine max_eq_left (le_trans ?_ (hη q.1))
    refine Real.rpow_le_rpow_of_exponent_le hq ?_
    have h6 := Nat.le_ceil (1 / δ)
    rw [div_le_iff₀ hδ0] at h6
    linarith
  simp only [isotropicForm, h5, le_refl]

end Bootstrap

end Family

end RandomMatrix

end
