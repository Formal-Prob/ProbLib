/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.Chi
public import ProbLib.RandomMatrix.Tridiagonal.Border
public import ProbLib.RandomMatrix.Tridiagonal.Defs

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import ProbLib.RandomMatrix.Model.EraseIndex
import ProbLib.RandomMatrix.Model.SecondMoments

/-!
# Gaussian coordinates at a fixed ambient size

We compute the joint law of a diagonal and the length of a column below it.
The real coordinates within each entry are independent by Gaussianity. Wigner independence
separates entries and also separates the column from the remaining principal submatrix.
All variances use the original matrix size, even for a column in a smaller block.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace RandomMatrix.Tridiagonal

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
  {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ} {i j : n} {r : ℕ}

/-! ### Coordinates of an entry -/

/-- Project onto the real coordinate for zero and the imaginary coordinate otherwise. -/
@[blueprint "def:tw-part"
  (title := /-- Real coordinates -/)
  (statement := /-- Let $p_0=\Re$ and $p_k=\Im$ for $k>0$. -/)]
private def part (k : ℕ) : ℂ →L[ℝ] ℝ := if k = 0 then reCLM else imCLM

/-- Evaluation of a matrix entry is real linear. -/
@[blueprint "def:tw-eval"
  (title := /-- Evaluating entries -/)
  (statement := /-- Take $E_{ij}(A)=A_{ij}$, with no evaluations in size zero. -/)]
private def entry (i j : n) : (n → n → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) i)

/-- A diagonal has twice the variance of one active off-diagonal coordinate. -/
@[blueprint "lem:tw-coordinate"
  (title := /-- Coordinate laws -/)
  (statement := /-- For \cref{def:gaussian-ensemble-beta} the real part and, only off the diagonal for GUE, the imaginary part in \cref{def:tw-part} are centered normals of variance $(1+\delta_{ij})/(\beta N)$. -/)
  (proof := /-- Project \cref{def:gaussian-hermitian,lem:gaussian-ensemble-parameters} by \cref{def:tw-eval}. On \cref{lem:gaussian-ensemble-probability} use \cref{lem:gaussian-matrix-entries,lem:integral-re-mul-sq,lem:gaussian-hermitian-variance-matrix} with $w=1,i$ in \cref{def:goe,def:gue}. -/)
  (latexEnv := "lemma")]
private theorem coordinate_law (hG : IsGaussianEnsemble G P β) (i j : n) (k : ℕ)
    (hk : k = 0 ∨ (β = 2 ∧ i ≠ j)) :
    HasLaw (fun ω ↦ part k (G ω i j))
      (gaussianReal 0 ((if i = j then 2 else 1) / (β * Fintype.card n) : ℝ).toNNReal) P := by
  have h := hG.isGaussianHermitian
  have hp : HasGaussianLaw (fun ω i j ↦ G ω i j) P := h.hasGaussianLaw
  have hx : HasGaussianLaw (fun ω ↦ part k (G ω i j)) P :=
    hp.map_fun ((part k).comp (entry i j))
  have := hG.isProbabilityMeasure
  have hm := h.hasGaussianLaw.memLp_two_apply i j
  have h0 : ∫ ω, part k (G ω i j) ∂P = 0 := by
    rw [(part k).integral_comp_comm (hm.integrable one_le_two), h.integral_eq_zero, map_zero]
  refine ⟨hx.aemeasurable, ?_⟩
  rw [hx.map_eq_gaussianReal, h0, variance_of_integral_eq_zero hx.aemeasurable h0]
  congr 2
  have hv : ∫ ω, ‖G ω i j‖ ^ 2 ∂P = _ := h.varianceMatrix_apply i j
  by_cases hk0 : k = 0
  · have he := integral_re_mul_sq hm 1
    rw [hv, h.integral_mul] at he
    simp only [part, hk0, ↓reduceIte, reCLM_apply]
    simp only [star_one, one_mul] at he
    refine he.trans ?_
    rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      by_cases hij : i = j <;> simp [hij] <;> ring
  · obtain ⟨rfl, hij⟩ := hk.resolve_left hk0
    have he := integral_re_mul_sq hm I
    rw [hv, h.integral_mul] at he
    simp only [part, hk0, ↓reduceIte, imCLM_apply]
    simp only [RCLike.star_def, conj_I, neg_mul, neg_re, mul_re, I_re, I_im, zero_mul,
      one_mul, zero_sub, neg_neg] at he
    refine he.trans ?_
    simp [hij]
    ring

/-- The two projections of an entry are uncorrelated since its second moment is real. -/
@[blueprint "lem:tw-uncorrelated"
  (title := /-- Mixed second moment -/)
  (statement := /-- In \cref{def:gaussian-ensemble-beta} real and imaginary parts of one entry have zero covariance. -/)
  (proof := /-- Use \cref{lem:gaussian-ensemble-probability,lem:gaussian-matrix-entries} and take imaginary parts of the second moment in \cref{def:gaussian-hermitian,lem:gaussian-ensemble-parameters}. -/)
  (latexEnv := "lemma")]
private theorem covariance_re_im (hG : IsGaussianEnsemble G P β) (i j : n) :
    cov[fun ω ↦ (G ω i j).re, fun ω ↦ (G ω i j).im; P] = 0 := by
  have := hG.isProbabilityMeasure
  have h := hG.isGaussianHermitian
  have hm := h.hasGaussianLaw.memLp_two_apply i j
  have h0 : ∫ ω, (G ω i j).re ∂P = 0 := by
    exact (integral_re (hm.integrable one_le_two)).trans (by rw [h.integral_eq_zero]; rfl)
  have hr : MemLp (fun ω ↦ (G ω i j).re) 2 P := hm.re
  have hi' : MemLp (fun ω ↦ (G ω i j).im) 2 P := hm.im
  rw [covariance_eq_sub hr hi', h0, zero_mul, sub_zero]
  have hprod : Integrable (fun ω ↦ G ω i j * G ω i j) P := hm.integrable_mul hm
  have hi : ∫ ω, (G ω i j * G ω i j).im ∂P = 0 := by
    refine (integral_im hprod).trans ?_
    rw [h.integral_mul]
    split_ifs <;> simp
  have he (z : ℂ) : (z * z).im = 2 * (z.re * z.im) := by rw [mul_im]; ring
  simp only [he, integral_const_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left two_ne_zero

/-- The active coordinates of one entry are independent. -/
@[blueprint "lem:tw-gaussian-parts"
  (title := /-- Independence within an entry -/)
  (statement := /-- The first $\lfloor\beta\rfloor$ projections in \cref{def:tw-part} are independent for \cref{def:gaussian-ensemble-beta}. -/)
  (proof := /-- The projections are jointly Gaussian by \cref{def:gaussian-hermitian,lem:gaussian-ensemble-parameters,def:tw-eval}. In \cref{def:goe,def:gue} there are at most two, so apply \cref{lem:tw-uncorrelated}. -/)
  (latexEnv := "lemma")]
private theorem indep_parts (hG : IsGaussianEnsemble G P β) (i j : n) :
    iIndepFun (fun (k : Fin ⌊β⌋₊) ω ↦ part k.val (G ω i j)) P := by
  have hp : HasGaussianLaw (fun ω i j ↦ G ω i j) P := hG.isGaussianHermitian.hasGaussianLaw
  have hx : HasGaussianLaw (fun ω (k : Fin ⌊β⌋₊) ↦ part k.val (G ω i j)) P :=
    hp.map_fun (ContinuousLinearMap.pi fun k : Fin ⌊β⌋₊ ↦ (part k.val).comp (entry i j))
  refine hx.iIndepFun_of_covariance_eq_zero fun k l hkl ↦ ?_
  have hb : ⌊β⌋₊ ≤ 2 := by rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  rcases (show k.val = 0 ∧ l.val ≠ 0 ∨ k.val ≠ 0 ∧ l.val = 0 by omega) with h | h
  · simpa [part, h.1, h.2] using covariance_re_im hG i j
  · rw [covariance_comm]
    simpa [part, h.1, h.2] using covariance_re_im hG i j

/-! ### Column length -/

/-- Standardizing one active coordinate gives a standard normal variable. -/
@[blueprint "lem:tw-standard"
  (title := /-- Standardization -/)
  (statement := /-- Off the diagonal, multiply \cref{def:tw-part} for $k<\lfloor\beta\rfloor$ by $\sqrt{\beta N}$ in \cref{def:gaussian-ensemble-beta} to obtain a standard normal. -/)
  (proof := /-- In \cref{def:goe,def:gue} scale \cref{lem:tw-coordinate} to variance one. -/)
  (latexEnv := "lemma")]
private theorem standard_law (hG : IsGaussianEnsemble G P β) (hij : i ≠ j)
    (k : Fin ⌊β⌋₊) :
    HasLaw (fun ω ↦ √(β * Fintype.card n) * part k.val (G ω i j)) (gaussianReal 0 1) P := by
  have hb : 0 < β := by rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hn := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨i⟩)
  have hk : k.val = 0 ∨ β = 2 ∧ i ≠ j := by
    rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hf : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
      exact .inl (by omega)
    · exact .inr ⟨rfl, hij⟩
  have h := gaussianReal_const_mul (coordinate_law hG i j k.val hk) √(β * Fintype.card n)
  rw [ite_eq_right hij, mul_zero] at h
  convert h using 2
  ext
  change (1 : ℝ) = √(β * Fintype.card n) ^ 2 * ↑(1 / (β * Fintype.card n)).toNNReal
  rw [Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
  field_simp

/-- Real coordinates account for the full squared length, also in the real ensemble. -/
@[blueprint "lem:tw-length"
  (title := /-- Squared length -/)
  (statement := /-- For \cref{def:gaussian-ensemble-beta} the squares of the active \cref{def:tw-part} sum to the squared modulus. -/)
  (proof := /-- Expand the squared modulus. In \cref{def:goe} the imaginary part vanishes and in \cref{def:gue} both parts occur. -/)
  (latexEnv := "lemma")]
private theorem sum_parts_sq (hG : IsGaussianEnsemble G P β) (ω : Ω) (i j : n) :
    ∑ k : Fin ⌊β⌋₊, (part k.val (G ω i j)) ^ 2 = ‖G ω i j‖ ^ 2 := by
  rcases hG with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [Nat.floor_one, Complex.sq_norm, normSq_apply]
    simp [part, h.im_eq_zero, sq]
  · rw [Nat.floor_ofNat, Fin.sum_univ_two, Complex.sq_norm, normSq_apply]
    simp [part, sq]

/-- The length of a column on distinct off-diagonal sites has the scaled chi law. -/
@[blueprint "lem:tw-chi-column"
  (title := /-- Chi radius -/)
  (statement := /-- In \cref{def:gaussian-ensemble-beta} the \cref{def:tw-radius} of $r$ distinct off-diagonal entries in one column has \cref{def:tw-chi} with $\beta r$ degrees divided by $\sqrt{\beta N}$. -/)
  (proof := /-- For \cref{def:goe,def:gue} separate entries by \cref{lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,def:wigner-type,lem:wigner-entries}. Flatten the independent coordinates from \cref{def:tw-part,lem:tw-gaussian-parts,lem:tw-standard} and sum their squares by \cref{lem:tw-length}. -/)
  (latexEnv := "lemma")]
private theorem radius_law (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) (hj : ∀ i, e i ≠ j) :
    HasLaw (fun ω ↦ radius (fun i ↦ G ω (e i) j))
      ((chiLaw (⌊β⌋₊ * r)).map fun x ↦ x / √(β * Fintype.card n)) P := by
  let c := √(β * Fintype.card n)
  let X (i : Fin r) (k : Fin ⌊β⌋₊) (ω : Ω) := part k.val (G ω (e i) j)
  have hw := hG.isGaussianHermitian.isWignerType
  have hcol := hw.iIndepFun_entries (fun i ↦ (e i, j)) fun i l hil ↦ by
    rcases Sym2.eq_iff.mp hil with h | h
    · exact he h.1
    · exact (hj i h.1).elim
  have hX := iIndepFun_uncurry' (X := X)
    (fun i k ↦ (part k.val).measurable.comp (hw.measurable _ _))
    (hcol.comp (fun _ z (k : Fin ⌊β⌋₊) ↦ part k.val z) (by fun_prop))
    (fun i ↦ indep_parts hG (e i) j)
  let a : Fin (⌊β⌋₊ * r) ≃ Fin r × Fin ⌊β⌋₊ := Fintype.equivOfCardEq (by simp [mul_comm])
  let Y (l : Fin (⌊β⌋₊ * r)) (ω : Ω) := c * X (a l).1 (a l).2 ω
  have hi : iIndepFun Y P :=
    (hX.precomp a.injective).comp (fun _ x ↦ c * x) (by fun_prop)
  have hy : HasLaw (fun ω l ↦ Y l ω) (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    hi.hasLaw_pi fun l ↦ standard_law hG (hj (a l).1) (a l).2
  have hz : HasLaw (fun ω ↦ √(∑ l, Y l ω ^ 2)) (chiLaw (⌊β⌋₊ * r)) P :=
    HasLaw.comp (Y := fun z : Fin (⌊β⌋₊ * r) → ℝ ↦ √(∑ l, z l ^ 2))
      ⟨Measurable.aemeasurable (by fun_prop), rfl⟩ hy
  refine (HasLaw.comp (Y := fun x ↦ x / c) ⟨by fun_prop, rfl⟩ hz).congr
    (ae_of_all _ fun ω ↦ ?_)
  have hb : 0 < β := by rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hn := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨j⟩)
  have hc : 0 < c := by unfold c; positivity
  change radius _ = √(∑ l, (c * X (a l).1 (a l).2 ω) ^ 2) / c
  rw [a.sum_comp (fun p ↦ (c * X p.1 p.2 ω) ^ 2), Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, X, sum_parts_sq hG, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, mul_div_cancel_left₀ _ hc.ne']
  rfl

/-! ### One independent row -/

/-- The diagonal and the column length give an independent Gaussian and chi pair. -/
@[blueprint "lem:tw-pair-law"
  (title := /-- The first pair -/)
  (statement := /-- The diagonal and \cref{def:tw-radius} on $r$ other sites in its column have \cref{def:tw-pair} for \cref{def:gaussian-ensemble-beta}. -/)
  (proof := /-- Use \cref{lem:gaussian-ensemble-probability,lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,prop:wigner-disjoint-entries} to separate the diagonal projection of \cref{def:tw-part,lem:tw-coordinate} from the radius of \cref{def:tw-chi,lem:tw-chi-column}. -/)
  (latexEnv := "lemma")]
private theorem hasLaw_pair (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) (hj : ∀ i, e i ≠ j) :
    HasLaw (fun ω ↦ ((G ω j j).re, radius fun i ↦ G ω (e i) j))
      (pairLaw β (Fintype.card n) r) P := by
  have := hG.isProbabilityMeasure
  have hi := hG.isGaussianHermitian.isWignerType.indepFun_entries (fun _ : Unit ↦ (j, j))
    (fun i ↦ (e i, j)) fun _ i h ↦ by
      rcases Sym2.eq_iff.mp h with h | h
      exacts [hj i h.1.symm, hj i h.2.symm]
  have hd := coordinate_law hG j j 0 (.inl rfl)
  rw [ite_eq_left (rfl : j = j)] at hd
  have hm : Measurable (radius (r := r)) := by unfold radius; fun_prop
  exact (hi.comp (show Measurable fun x : Unit → ℂ ↦ (x ()).re by fun_prop) hm).hasLaw_prod
    hd (radius_law hG he hj)

omit [Fintype n] [DecidableEq n] in
/-- The first column, including the diagonal, is independent of the trailing square. -/
@[blueprint "lem:tw-gaussian-split"
  (title := /-- Independence of the tail -/)
  (statement := /-- For \cref{def:wigner-type} the first column of a principal block is independent of the remaining square. -/)
  (proof := /-- Use \cref{prop:wigner-disjoint-entries} for the two index sets. -/)
  (latexEnv := "lemma")]
private theorem indep_tail (h : IsWignerType G P) (j : n) {e : Fin r → n}
    (hj : ∀ i, e i ≠ j) :
    IndepFun (fun ω ↦ ((G ω j j).re, fun i ↦ G ω (e i) j))
      (fun ω ↦ (G ω).submatrix e e) P := by
  have hi := h.indepFun_entries (fun i ↦ (i, j)) (fun p : Fin r × Fin r ↦ (e p.1, e p.2))
    fun _ p hp ↦ by
      rcases Sym2.eq_iff.mp hp with h | h
      exacts [hj p.2 h.2.symm, hj p.1 h.2.symm]
  let A (x : n → ℂ) := ((x j).re, fun i ↦ x (e i))
  let B (x : Fin r × Fin r → ℂ) := Matrix.of fun i k ↦ x (i, k)
  exact hi.comp (show Measurable A by unfold A; fun_prop)
    (show Measurable B from .of_eval_matrix _ fun i k ↦ measurable_pi_apply (i, k))

/-- Average a principal block by sampling its first Jacobi pair and an independent tail. -/
-- leanbrowse: supporting = induction on the block size
@[blueprint "lem:tw-step"
  (title := /-- One reduction step -/)
  (statement := /-- For \cref{def:gaussian-ensemble-beta} average a measurable \cref{def:tw-conj-invariant} test by bordering the remaining block with \cref{def:tw-pair,def:tw-axis,def:tw-border}. -/)
  (proof := /-- On \cref{lem:gaussian-ensemble-probability} separate by \cref{lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,def:wigner-type,lem:tw-gaussian-split}. In \cref{def:goe,def:gue} rotate by \cref{lem:tw-inner}. Integrate \cref{def:tw-radius} by \cref{lem:tw-pair-law,lem:tw-border-meas}. -/)
  (latexEnv := "lemma")]
theorem lintegral_step (hG : IsGaussianEnsemble G P β) {e : Fin r → n}
    (he : Function.Injective e) (hj : ∀ i, e i ≠ j)
    {f : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → ℝ≥0∞} (hf : IsConjInvariantFixingFirst f)
    (hm : Measurable f) :
    (∫⁻ ω, f (border (G ω j j).re (fun i ↦ G ω (e i) j) ((G ω).submatrix e e)) ∂P) =
      ∫⁻ x, ∫⁻ ω, f (border x.1 (axis x.2) ((G ω).submatrix e e)) ∂P
        ∂pairLaw β (Fintype.card n) r := by
  have := hG.isProbabilityMeasure
  have hw := hG.isGaussianHermitian.isWignerType
  let X (ω : Ω) := ((G ω j j).re, fun i ↦ G ω (e i) j)
  let T (ω : Ω) := (G ω).submatrix e e
  let F (x : ℝ × (Fin r → ℂ)) (A : Matrix (Fin r) (Fin r) ℂ) := f (border x.1 x.2 A)
  have hx : Measurable X := (reCLM.measurable.comp (hw.measurable j j)).prodMk
    (measurable_pi_iff.mpr fun i ↦ hw.measurable (e i) j)
  have ht : Measurable T := .of_eval_matrix _ fun i k ↦ hw.measurable _ _
  have hF : Measurable (Function.uncurry F) :=
    hm.comp (measurable_border (by fun_prop) (by fun_prop) (by fun_prop))
  have hXT : HasLaw (fun ω ↦ (X ω, T ω)) ((P.map X).prod (P.map T)) P :=
    (indep_tail hw j hj).hasLaw_prod ⟨hx.aemeasurable, rfl⟩ ⟨ht.aemeasurable, rfl⟩
  have ha : Measurable (axis (r := r)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    unfold axis
    split <;> fun_prop
  have hr : Measurable (fun x : ℝ × ℝ ↦ ∫⁻ ω, f (border x.1 (axis x.2) (T ω)) ∂P) :=
    Measurable.lintegral_prod_right (hm.comp (measurable_border (by fun_prop)
      (ha.comp (by fun_prop)) (ht.comp measurable_snd)))
  refine (hXT.lintegral_comp hF.aemeasurable).trans ?_
  refine (lintegral_prod _ hF.aemeasurable).trans ?_
  refine (lintegral_map (hF.lintegral_prod_right (ν := P.map T)) hx).trans ?_
  refine Eq.trans ?_ ((hasLaw_pair hG he hj).lintegral_comp hr.aemeasurable)
  refine lintegral_congr fun ω ↦ ?_
  have hm' : Measurable (F (X ω)) := hF.comp (measurable_const.prodMk measurable_id)
  refine (lintegral_map hm' ht).trans (lintegral_rotate hG he hf hm _ _ ?_)
  intro hb i
  rcases hG with ⟨-, h⟩ | ⟨h, -⟩
  · exact h.im_eq_zero _ _ _
  · norm_num [hb] at h

end RandomMatrix.Tridiagonal

end

end
