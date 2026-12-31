/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.LinearAlgebra.ColumnRotation
import ProbLib.RandomMatrix.Model.GaussianSubmatrix

/-!
# One step of the tridiagonal reduction

We test a bordered matrix against functions invariant under changes of basis fixing the
first vector. A fixed column can be rotated inside the tail integral. Once the column is on
the first axis, the resulting test on the tail has the same invariance.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace RandomMatrix.Tridiagonal

/-! ### Action of the tail unitary -/

variable {r : ℕ}

/-- Adjoin a real diagonal and a column to a square block. An empty block leaves a scalar. -/
@[blueprint "def:tw-border"
  (title := /-- Bordering a matrix -/)
  (statement := /-- Put $B(d,v,T)=\left(\begin{smallmatrix}d&v^*\\v&T\end{smallmatrix}\right)$. -/)]
def border (d : ℝ) (v : Fin r → ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons (d : ℂ) (star v)) fun i ↦ Fin.cons (v i) (T i))

/-- A real multiple of the first vector, with value zero in dimension zero. -/
@[blueprint "def:tw-axis"
  (title := /-- First axis -/)
  (statement := /-- Set $a(x)_i=x$ at index zero and zero elsewhere. -/)]
def axis (x : ℝ) (i : Fin r) : ℂ := if i.val = 0 then x else 0

/-- Tests invariant under unitaries fixing the first vector. In size zero this is vacuous. -/
@[blueprint "def:tw-conj-invariant"
  (title := /-- Endpoint invariance -/)
  (statement := /-- For Hermitian $T$ require $f(UTU^*)=f(T)$ when $U$ is unitary and fixes \cref{def:tw-axis}. -/)]
def IsConjInvariantFixingFirst (f : Matrix (Fin r) (Fin r) ℂ → ℝ≥0∞) : Prop :=
  ∀ U : Matrix (Fin r) (Fin r) ℂ, U ∈ unitaryGroup _ _ →
    (∀ x, U *ᵥ axis x = axis x) → ∀ T, T.IsHermitian → f (U * T * Uᴴ) = f T

variable {T U : Matrix (Fin r) (Fin r) ℂ}

/-- Bordering preserves Hermitian symmetry. -/
@[blueprint "lem:tw-border-hermitian"
  (title := /-- Hermitian border -/)
  (statement := /-- If $T=T^*$ then \cref{def:tw-border} is Hermitian. -/)
  (proof := /-- Check the four blocks. -/)
  (latexEnv := "lemma")]
private theorem hermitian_border (d : ℝ) (v : Fin r → ℂ) (hT : T.IsHermitian) :
    (border d v T).IsHermitian := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, hT.apply]

/-- A unitary on the tail extends by the identity on the first coordinate. -/
@[blueprint "lem:tw-border-unitary"
  (title := /-- Extension by the identity -/)
  (statement := /-- For unitary $U$, $B(1,0,U)$ of \cref{def:tw-border} is unitary. -/)
  (proof := /-- Split the inner products at the first coordinate. -/)
  (latexEnv := "lemma")]
private theorem unitary_border (hU : U ∈ unitaryGroup _ _) :
    border 1 0 U ∈ unitaryGroup _ _ := by
  rw [mem_unitaryGroup_iff] at *
  have h (i j) := congrFun (congrFun hU i) j
  simp [Matrix.mul_apply, Matrix.one_apply] at h
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, h, eq_comm]

/-- The tail unitary acts on the border column by matrix multiplication. -/
@[blueprint "lem:tw-border-conj"
  (title := /-- Conjugating a border -/)
  (statement := /-- In \cref{def:tw-border}, $1\oplus U$ sends $(v,T)$ to $(Uv,UTU^*)$ by conjugation. -/)
  (proof := /-- Split both sums at zero. -/)
  (latexEnv := "lemma")]
private theorem conj_border (d : ℝ) (v : Fin r → ℂ) :
    border 1 0 U * border d v T * (border 1 0 U)ᴴ = border d (U *ᵥ v) (U * T * Uᴴ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct, mul_comm]

variable {f : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → ℝ≥0∞}

/-- Rotating the column and the tail together preserves a test fixing the endpoint. -/
@[blueprint "lem:tw-border-test"
  (title := /-- Rotation under a test -/)
  (statement := /-- A test from \cref{def:tw-conj-invariant} on \cref{def:tw-border} is unchanged by rotating the column and Hermitian tail together. -/)
  (proof := /-- Extend the unitary by one on \cref{def:tw-axis} and apply \cref{lem:tw-border-unitary,lem:tw-border-hermitian,lem:tw-border-conj}. -/)
  (latexEnv := "lemma")]
private theorem IsConjInvariantFixingFirst.rotate (hf : IsConjInvariantFixingFirst f) (d : ℝ)
    (v : Fin r → ℂ) (hU : U ∈ unitaryGroup _ _) (hT : T.IsHermitian) :
    f (border d (U *ᵥ v) (U * T * Uᴴ)) = f (border d v T) := by
  rw [← conj_border]
  refine hf _ (unitary_border hU) ?_ _ (hermitian_border d v hT)
  intro x
  funext i
  cases i using Fin.cases <;> simp [mulVec, dotProduct, axis, border]

/-- An axial coupling passes endpoint invariance to the smaller matrix. -/
-- leanbrowse: supporting = induction on the block size
@[blueprint "lem:tw-border-conj-invariant"
  (title := /-- Passing to the tail -/)
  (statement := /-- For $v$ on \cref{def:tw-axis}, testing \cref{def:tw-border} preserves \cref{def:tw-conj-invariant}. -/)
  (proof := /-- The column is fixed in \cref{lem:tw-border-test}. -/)
  (latexEnv := "lemma")]
theorem IsConjInvariantFixingFirst.tail (hf : IsConjInvariantFixingFirst f) (d x : ℝ) :
    IsConjInvariantFixingFirst (fun T ↦ f (border d (axis x) T)) := by
  intro V hV hfix A hA
  simpa only [hfix] using hf.rotate d (axis x) hV hA

/-- A measurable diagonal, column and tail give a measurable matrix. -/
-- leanbrowse: supporting = measurability
@[blueprint "lem:tw-border-meas"
  (title := /-- Measurable assembly -/)
  (statement := /-- The operation in \cref{def:tw-border} preserves measurability. -/)
  (proof := /-- Check each block. -/)
  (latexEnv := "lemma")]
theorem measurable_border {α : Type*} [MeasurableSpace α] {d : α → ℝ}
    {v : α → Fin r → ℂ} {A : α → Matrix (Fin r) (Fin r) ℂ}
    (hd : Measurable d) (hv : Measurable v) (hA : Measurable A) :
    Measurable fun a ↦ border (d a) (v a) (A a) := by
  apply Measurable.of_eval_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [border, of_apply, Fin.cons_zero, Fin.cons_succ, Pi.star_apply] <;> fun_prop

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
  {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ}

/-! ### Rotation at the original variance scale -/

/-- Euclidean length of a column, zero for the empty column. -/
@[blueprint "def:tw-radius"
  (title := /-- Column length -/)
  (statement := /-- Set $\rho(v)=\sqrt{\sum_i \lvert v_i\rvert^2}$. -/)]
def radius (v : Fin r → ℂ) : ℝ := √(∑ i, ‖v i‖ ^ 2)

/-- Rotate a fixed column while preserving the law of a principal block at its original scale. -/
@[blueprint "lem:tw-tail-rotation"
  (title := /-- Rotation preserving the tail law -/)
  (statement := /-- Given a fixed column $v$ (real for GOE), some unitary sends it to $a(\rho(v))$ of \cref{def:tw-axis,def:tw-radius} and preserves the law of a principal block of \cref{def:gaussian-ensemble-beta} by conjugation. -/)
  (proof := /-- Normalize the block by \cref{lem:gaussian-ensemble-submatrix}. In \cref{def:goe,def:gue} apply \cref{lem:tw-rotate,lem:tw-orthogonal,thm:goe-invariance,thm:gue-invariance,lem:gaussian-ensemble-same-law}. Cancel the scale using measurability from \cref{def:gaussian-hermitian,lem:gaussian-ensemble-parameters}. The empty block is unique. -/)
  (latexEnv := "lemma")]
private theorem exists_rotation (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) (v : Fin r → ℂ) (hv : β = 1 → ∀ i, (v i).im = 0) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ, U ∈ unitaryGroup _ _ ∧ U *ᵥ v = axis (radius v) ∧
      P.map (fun ω ↦ U * (G ω).submatrix e e * Uᴴ) =
        P.map (fun ω ↦ (G ω).submatrix e e) := by
  cases r with
  | zero =>
    refine ⟨1, (unitaryGroup _ _).one_mem, Subsingleton.elim _ _, ?_⟩
    congr 1
    exact Subsingleton.elim _ _
  | succ r =>
    let c := √(Fintype.card n / Fintype.card (Fin (r + 1)))
    let X := fun ω ↦ (G ω).submatrix e e
    have hn := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨e 0⟩)
    have hc : c ≠ 0 := by unfold c; positivity
    have hx : Measurable X := .of_eval_matrix _ fun i j ↦
      hG.isGaussianHermitian.measurable (e i) (e j)
    have hs : IsGaussianEnsemble (fun ω ↦ c • X ω) P β := hG.sqrt_smul_submatrix he
    suffices ∃ U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, U ∈ unitaryGroup _ _ ∧
        U *ᵥ v = axis (radius v) ∧ IsGaussianEnsemble (fun ω ↦ U * (c • X ω) * Uᴴ) P β by
      obtain ⟨U, hU, hu, h⟩ := this
      refine ⟨U, hU, hu, ?_⟩
      have hy : Measurable (fun ω ↦ U * X ω * Uᴴ) := by fun_prop
      have hm := measurableEmbedding_const_smul₀ (α := Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) hc
      apply hm.map_injective
      rw [Measure.map_map hm.measurable hy, Measure.map_map hm.measurable hx]
      simpa only [Function.comp_def, Matrix.mul_smul, Matrix.smul_mul] using h.map_eq hs
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · let w : EuclideanSpace ℝ _ := WithLp.toLp 2 fun i ↦ (v i).re
      obtain ⟨O, hO, ho⟩ := exists_unitary_mulVec_eq_single 0 w
      have hw (i) : (w i : ℂ) = v i := Complex.ext rfl (hv rfl i).symm
      have hn' : radius v = ‖w‖ := by
        unfold radius
        conv_lhs => arg 1; arg 2; ext i; rw [← hw i, Complex.norm_real]
        rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
      refine ⟨_, mem_unitaryGroup_map_ofReal hO, ?_, Or.inl ⟨rfl, h.conj hO⟩⟩
      funext i
      have hi := congrArg Complex.ofReal (congrFun ho i)
      cases i using Fin.cases <;>
        simpa [mulVec, dotProduct, hw, axis, hn'] using hi
    · let w : EuclideanSpace ℂ _ := WithLp.toLp 2 v
      obtain ⟨U, hU, hu⟩ := exists_unitary_mulVec_eq_single 0 w
      refine ⟨U, hU, hu.trans ?_, Or.inr ⟨rfl, h.conj hU⟩⟩
      have hn' : radius v = ‖w‖ := by
        rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.norm_sq_eq]
        rfl
      funext i
      cases i using Fin.cases <;> simp [axis, hn']

/-- At a fixed column the inner integral depends only on its length. -/
-- leanbrowse: supporting = rotation inside an integral
@[blueprint "lem:tw-inner"
  (title := /-- Rotation inside the integral -/)
  (statement := /-- For \cref{def:gaussian-ensemble-beta}, a measurable \cref{def:tw-conj-invariant} test on \cref{def:tw-border} has the same tail average after replacing a fixed column (real for GOE) by \cref{def:tw-axis,def:tw-radius}. -/)
  (proof := /-- Use \cref{lem:tw-tail-rotation,lem:tw-border-test} on the Hermitian tail from \cref{lem:gaussian-ensemble-hermitian}. Change variables by \cref{lem:gaussian-ensemble-measurable,lem:tw-border-meas}. -/)
  (latexEnv := "lemma")]
theorem lintegral_rotate (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) (hf : IsConjInvariantFixingFirst f) (hm : Measurable f)
    (d : ℝ) (v : Fin r → ℂ) (hv : β = 1 → ∀ i, (v i).im = 0) :
    (∫⁻ ω, f (border d v ((G ω).submatrix e e)) ∂P) =
      ∫⁻ ω, f (border d (axis (radius v)) ((G ω).submatrix e e)) ∂P := by
  obtain ⟨U, hU, hu, hmap⟩ := exists_rotation hG he v hv
  have hx : Measurable (fun ω ↦ (G ω).submatrix e e) := by
    have := hG.measurable
    fun_prop
  have hy : Measurable (fun ω ↦ U * (G ω).submatrix e e * Uᴴ) := by fun_prop
  have ht : Measurable fun T ↦ f (border d (U *ᵥ v) T) :=
    hm.comp (measurable_border measurable_const measurable_const measurable_id)
  rw [← hu, ← lintegral_map ht hx, ← hmap, lintegral_map ht hy]
  exact lintegral_congr fun ω ↦ (hf.rotate d v hU ((hG.isHermitian ω).submatrix e)).symm

end RandomMatrix.Tridiagonal

end

end
