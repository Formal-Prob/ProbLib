/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import ProbLib.LinearAlgebra.Resolvent.Minor
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.RandomMatrix.Model.EraseIndex

/-!
# Independence of the Green function of a minor

The Green function of the minor of a Wigner-type matrix without the indices in `T` is independent of
the rows and columns with index in `T`. This is what makes the large deviation bounds of
`ProbLib.Probability.Concentration.LargeDeviation` applicable to the row formulas for resolvents.

The Green function may belong to `A = H - diag a` for a deterministic real vector `a`. This is the form
in which deformed matrices enter the local laws. The sign is that of the shift in the quadratic vector
equation `-1 / m = z + a + S m`. For `a = 0` use `RandomMatrix.eq_sub_diagonal_zero`.

## Main statements

* `RandomMatrix.IsWignerType.measurable_greenMinor`: measurability of the Green function of a minor.
* `RandomMatrix.IsWignerType.indepFun_greenMinor`: the independence.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

/-! ### A deterministic shift of the diagonal -/

/-- A matrix is its own difference with the zero shift. It supplies the hypothesis `A ω = H ω - diag a` of
the theorems with a shift for `a = 0` and `A = H`. -/
@[blueprint "lem:sub-diagonal-zero"
  (title := /-- The shift zero -/)
  (statement := /-- $A=A-\operatorname{diag}(0)$ for every matrix $A$. -/)
  (proof := /-- Trivial. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = the case without shift
theorem eq_sub_diagonal_zero {n : Type*} [DecidableEq n] (A : Matrix n n ℂ) :
    A = A - diagonal fun k ↦ (((0 : n → ℝ) k : ℝ) : ℂ) := by
  simp

/-- A form in the rows `k` and `l` does not see the diagonal of the matrix if both rows are removed. -/
@[blueprint "lem:row-form-shift"
  (title := /-- Forms do not depend on the diagonal -/)
  (statement := /-- Let $A=H-\operatorname{diag}a$ and $B$ be $N\times N$ matrices and $k,l\in T$. Then $\sum_{i,j}A_{ki}G^{(T)}_{ij}A_{jl}=\sum_{i,j}H_{ki}G^{(T)}_{ij}H_{jl}$ for the Green function $G^{(T)}$ of the minor of $B$, \cref{def:green-minor}. -/)
  (proof := /-- $G^{(T)}_{ij}=0$ for $i=k$ and for $j=l$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = removes the shift from Schur's formula
theorem sum_sum_mul_greenMinor_eq {m : Type*} [Fintype m] [DecidableEq m]
    {H A B : Matrix m m ℂ} {a : m → ℝ} {z : ℂ} (hA : A = H - diagonal fun k ↦ (a k : ℂ))
    {T : Finset m} {k l : m} (hk : k ∈ T) (hl : l ∈ T) :
    ∑ i, ∑ j, A k i * greenMinor B T z i j * A j l =
      ∑ i, ∑ j, H k i * greenMinor B T z i j * H j l := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i = k
  · simp [greenMinor_apply_of_mem_left (hi ▸ hk)]
  by_cases hj : j = l
  · simp [greenMinor_apply_of_mem_right (hj ▸ hl)]
  simp [hA, diagonal_apply_ne' _ hi, diagonal_apply_ne _ hj]

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {H A : Ω → Matrix n n ℂ}
  {P : Measure Ω} {a : n → ℝ}

omit [Fintype n] in
/-- A Wigner-type matrix with a real shift of the diagonal is Hermitian. -/
@[blueprint "lem:wigner-shift-hermitian"
  (title := /-- Shifted matrices are Hermitian -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, and $a$ is a real vector, then $H-\operatorname{diag}a$ is Hermitian. -/)
  (proof := /-- Both terms are Hermitian. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine
theorem IsWignerType.isHermitian_of_eq (h : IsWignerType H P)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (ω : Ω) : (A ω).IsHermitian := by
  rw [hA]
  exact (h.isHermitian ω).sub (isHermitian_diagonal_of_self_adjoint _ (by ext; simp))

/-- The Green function of a minor of `H - diag a` is a random variable. -/
@[blueprint "lem:wigner-green-minor-measurable"
  (title := /-- Measurability of the Green functions of minors -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, and $a$ is a real vector, then the entries of $G^{(T)}(z)$, \cref{def:green-minor}, for $H-\operatorname{diag}a$ are measurable. -/)
  (proof := /-- \cref{cor:green-minor-measurable}. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.measurable_greenMinor {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {H A : Ω → Matrix n n ℂ} {P : Measure Ω} {a : n → ℝ}
    (h : IsWignerType H P) (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ))
    (T : Finset n) (z : ℂ) (k l : n) : Measurable fun ω ↦ greenMinor (A ω) T z k l := by
  have h1 : Measurable A := .of_eval_matrix _ fun i j ↦ by
    simpa only [hA, Matrix.sub_apply] using (h.measurable i j).sub_const _
  exact (h1.greenMinor measurable_const T).eval_matrix

/-- The entries of a Wigner-type matrix with at least one index in `T` are jointly independent of the
Green function of the minor of `H - diag a` without the indices in `T`, for every deterministic `a`. -/
@[blueprint "prop:wigner-green-minor"
  (title := /-- Independence of the Green function of a minor -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, $a$ a deterministic real vector, $T$ a finite set of indices and $z\in\mathbb C$. The family $(h_{ij})$ of all entries with $i\in T$ or $j\in T$ is independent of the matrix $G^{(T)}(z)$ of \cref{def:green-minor} for $H-\operatorname{diag}a$. -/)
  (proof := /-- By \cref{lem:green-minor-measurable-minor} $G^{(T)}(z)$ is a measurable function of the entries $h_{ij}$ with $i,j\notin T$. Apply \cref{prop:wigner-disjoint-entries}. -/)
  (latexEnv := "proposition")]
theorem IsWignerType.indepFun_greenMinor (h : IsWignerType H P)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (T : Finset n) (z : ℂ) :
    IndepFun (fun ω (p : {p : n × n // p.1 ∈ T ∨ p.2 ∈ T}) ↦ H ω p.val.1 p.val.2)
      (fun ω ↦ greenMinor (A ω) T z) P := by
  obtain ⟨f, hf, hfG⟩ := exists_measurable_greenMinor_eq T z
  have h1 := h.indepFun_entries (fun p : {p : n × n // p.1 ∈ T ∨ p.2 ∈ T} ↦ p.val)
    (fun p : {i // i ∉ T} × {i // i ∉ T} ↦ (p.1.val, p.2.val)) (by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ he
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
  have h0 : Measurable fun x : {i // i ∉ T} × {i // i ∉ T} → ℂ ↦
      f (Matrix.of fun k l ↦ x (k, l) - diagonal (fun k ↦ (a k : ℂ)) k.val l.val) :=
    hf.comp (.of_eval_matrix _ fun k l ↦ (measurable_pi_apply (k, l)).sub_const _)
  simp only [hfG, hA]
  exact h1.comp measurable_id h0

end RandomMatrix

end
