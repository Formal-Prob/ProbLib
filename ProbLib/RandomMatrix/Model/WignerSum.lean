/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.SecondMoments

import Architect

/-!
# Multiples and independent sums of Wigner-type matrices

Real multiples of Wigner-type matrices and sums of independent Wigner-type matrices are of Wigner
type. Moment bounds relative to the variances are preserved, with constants that depend only on the
given constants.

## Main statements

* `RandomMatrix.IsWignerType.smul`, `RandomMatrix.IsWignerType.add`: multiples and independent sums.
* `RandomMatrix.IsWignerType.comp_measurePreserving`: change of the probability space.
* `RandomMatrix.HasRelativeMomentBounds.smul`, `RandomMatrix.HasRelativeMomentBounds.add`: moment
  bounds.

## Tags

random matrix, Wigner-type matrix, independent sum
-/

public section

open MeasureTheory ProbabilityTheory

namespace RandomMatrix

variable {n Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H H' : Ω → Matrix n n ℂ}

/-- Joining two independent families of independent `σ`-algebras index by index. -/
@[blueprint "lem:independent-families-join"
  (title := /-- Joining independent families -/)
  (statement := /-- Let $(\mathcal A_i)$ and $(\mathcal B_i)$ be families of independent $\sigma$-algebras with $\mathcal A_i\subset\mathcal A$, $\mathcal B_i\subset\mathcal B$ for all $i$, where $\mathcal A$ and $\mathcal B$ are independent. Then the $\sigma$-algebras $\mathcal A_i\vee\mathcal B_i$ are independent. -/)
  (proof := /-- The sets $A\cap B$ with $A\in\mathcal A_i$, $B\in\mathcal B_i$ form a $\pi$-system that generates $\mathcal A_i\vee\mathcal B_i$. For such sets $\mathbb P(\bigcap_iA_i\cap B_i)=\prod_i\mathbb P(A_i)\prod_i\mathbb P(B_i)=\prod_i\mathbb P(A_i\cap B_i)$. -/)
  (latexEnv := "lemma")]
private theorem iIndep_sup {ι : Type*} {a b : ι → MeasurableSpace Ω} {A B : MeasurableSpace Ω}
    (ha : iIndep a P) (hb : iIndep b P) (haA : ∀ i, a i ≤ A) (hbB : ∀ i, b i ≤ B) (hA : A ≤ mΩ)
    (hB : B ≤ mΩ) (hAB : Indep A B P) : iIndep (fun i ↦ a i ⊔ b i) P := by
  let π (i : ι) : Set (Set Ω) :=
    {s | ∃ u v, MeasurableSet[a i] u ∧ MeasurableSet[b i] v ∧ u ∩ v = s}
  refine iIndepSets.iIndep (fun i ↦ sup_le ((haA i).trans hA) ((hbB i).trans hB)) π ?_ ?_ ?_
  · rintro i _ ⟨u, v, hu, hv, rfl⟩ _ ⟨u', v', hu', hv', rfl⟩ -
    exact ⟨u ∩ u', v ∩ v', hu.inter hu', hv.inter hv', by ext; simp; tauto⟩
  · refine fun i ↦ le_antisymm (sup_le (fun u hu ↦ ?_) fun v hv ↦ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨u, Set.univ, hu, MeasurableSet.univ, Set.inter_univ u⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, v, MeasurableSet.univ, hv, Set.univ_inter v⟩
    · rintro _ ⟨u, v, hu, hv, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : a i ≤ a i ⊔ b i) u hu)
        ((le_sup_right : b i ≤ a i ⊔ b i) v hv)
  · rw [iIndepSets_iff]
    intro s f hf
    choose! u v hu hv huv using hf
    have h₁ (i : ι) (hi : i ∈ s) : P (f i) = P (u i) * P (v i) := by
      rw [← huv i hi]
      exact (Indep_iff _ _ _).1 hAB _ _ (haA i _ (hu i hi)) (hbB i _ (hv i hi))
    have h₂ : ⋂ i ∈ s, f i = (⋂ i ∈ s, u i) ∩ ⋂ i ∈ s, v i := by
      simp only [← Set.iInter_inter_distrib]
      exact Set.iInter₂_congr fun i hi ↦ (huv i hi).symm
    rw [h₂, (Indep_iff _ _ _).1 hAB _ _
      (Finset.measurableSet_biInter _ fun i hi ↦ haA i _ (hu i hi))
      (Finset.measurableSet_biInter _ fun i hi ↦ hbB i _ (hv i hi)), ha.meas_biInter hu,
      hb.meas_biInter hv, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ (h₁ i hi).symm

/-- A real multiple of a Wigner-type matrix is of Wigner type. -/
@[blueprint "lem:wigner-smul"
  (title := /-- Multiples of a Wigner-type matrix -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, and $c\in\mathbb R$, then $cH$ is of Wigner type. -/)
  (proof := /-- $\sigma(ch_{ij})\subset\sigma(h_{ij})$. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.smul (h : IsWignerType H P) (c : ℝ) :
    IsWignerType (fun ω ↦ c • H ω) P where
  isHermitian ω := (h.isHermitian ω).smul (star_trivial c)
  measurable i j := (h.measurable i j).const_smul c
  iIndep := by
    refine iIndep_of_iIndep_of_le h.iIndep fun e ↦ iSup_mono fun p ↦ ?_
    have hc : Measurable fun z : ℂ ↦ c • z := measurable_id.const_smul c
    exact ((hc.comp (comap_measurable fun ω ↦ H ω p.val.1 p.val.2))).comap_le
  integral_eq_zero i j :=
    (integral_smul c fun ω ↦ H ω i j).trans (by rw [h.integral_eq_zero, smul_zero])
  memLp_two i j := (h.memLp_two i j).const_smul c

/-- **The sum of two independent Wigner-type matrices is of Wigner type.** -/
@[blueprint "thm:wigner-add"
  (title := /-- Sums of independent Wigner-type matrices -/)
  (statement := /-- If $H$ and $H'$ are independent and of Wigner type, \cref{def:wigner-type}, then $H+H'$ is of Wigner type. -/)
  (proof := /-- $\sigma(h_{ij}+h'_{ij},h_{ji}+h'_{ji})\subset\sigma(h_{ij},h_{ji})\vee\sigma(h'_{ij},h'_{ji})$, and these $\sigma$-algebras are independent by \cref{lem:independent-families-join}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.add (h : IsWignerType H P) (h' : IsWignerType H' P)
    (hind : IndepFun H H' P) : IsWignerType (fun ω ↦ H ω + H' ω) P where
  isHermitian ω := (h.isHermitian ω).add (h'.isHermitian ω)
  measurable i j := (h.measurable i j).add (h'.measurable i j)
  iIndep := by
    have hle (M : Ω → Matrix n n ℂ) (e : Sym2 n) :
        (⨆ p : {p : n × n // s(p.1, p.2) = e},
          MeasurableSpace.comap (fun ω ↦ M ω p.val.1 p.val.2) inferInstance) ≤
          MeasurableSpace.comap M inferInstance := by
      refine iSup_le fun p ↦ ?_
      exact (Matrix.measurable_apply.comp (comap_measurable M)).comap_le
    refine iIndep_of_iIndep_of_le (iIndep_sup h.iIndep h'.iIndep (hle H) (hle H')
      (Measurable.of_eval_matrix _ h.measurable).comap_le
      (Measurable.of_eval_matrix _ h'.measurable).comap_le ((IndepFun_iff_Indep _ _ _).1 hind))
      fun e ↦ iSup_le fun p ↦ ?_
    refine Measurable.comap_le (f := fun ω ↦ H ω p.val.1 p.val.2 + H' ω p.val.1 p.val.2) ?_
    have h₁ (M : Ω → Matrix n n ℂ) := le_iSup (fun p : {p : n × n // s(p.1, p.2) = e} ↦
      MeasurableSpace.comap (fun ω ↦ M ω p.val.1 p.val.2) inferInstance) p
    exact ((comap_measurable fun ω ↦ H ω p.val.1 p.val.2).mono ((h₁ H).trans le_sup_left)
      le_rfl).add
      ((comap_measurable fun ω ↦ H' ω p.val.1 p.val.2).mono ((h₁ H').trans le_sup_right) le_rfl)
  integral_eq_zero i j := by
    have := h.iIndep.isProbabilityMeasure
    have h₁ := integral_add ((h.memLp_two i j).integrable one_le_two)
      ((h'.memLp_two i j).integrable one_le_two)
    exact h₁.trans (by rw [h.integral_eq_zero, h'.integral_eq_zero, add_zero])
  memLp_two i j := (h.memLp_two i j).add (h'.memLp_two i j)

/-- The Wigner-type property is preserved under composition with a measure preserving map. -/
@[blueprint "lem:wigner-comp"
  (title := /-- Wigner-type matrices on another probability space -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, and $\varphi$ is measure preserving, then $H\circ\varphi$ is of Wigner type. -/)
  (proof := /-- The events generated by the entries of $H\circ\varphi$ are the preimages of those generated by the entries of $H$. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.comp_measurePreserving {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'}
    {φ : Ω' → Ω} (h : IsWignerType H P) (hφ : MeasurePreserving φ P' P) :
    IsWignerType (fun x ↦ H (φ x)) P' where
  isHermitian x := h.isHermitian (φ x)
  measurable i j := (h.measurable i j).comp hφ.measurable
  iIndep := by
    have e (p : n × n) : MeasurableSpace.comap (fun x ↦ H (φ x) p.1 p.2) inferInstance =
        (MeasurableSpace.comap (fun ω ↦ H ω p.1 p.2) inferInstance).comap φ :=
      (MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace ℂ))
        (f := fun ω ↦ H ω p.1 p.2) (g := φ)).symm
    simp only [fun p : n × n ↦ e p, ← MeasurableSpace.comap_iSup]
    rw [iIndep_iff]
    intro s f hf
    choose! g hg hgf using hf
    have hm (i : Sym2 n) (hi : i ∈ s) : MeasurableSet (g i) :=
      iSup_le (fun p ↦ (h.measurable _ _).comap_le) _ (hg i hi)
    have h₁ : ⋂ i ∈ s, f i = φ ⁻¹' ⋂ i ∈ s, g i := by
      rw [Set.preimage_iInter₂]
      exact Set.iInter₂_congr fun i hi ↦ (hgf i hi).symm
    rw [h₁, hφ.measure_preimage (Finset.measurableSet_biInter _ hm).nullMeasurableSet,
      h.iIndep.meas_biInter hg]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← hgf i hi, hφ.measure_preimage (hm i hi).nullMeasurableSet]
  integral_eq_zero i j := by
    rw [← h.integral_eq_zero i j, ← hφ.map_eq, integral_map hφ.measurable.aemeasurable
      (h.measurable i j).aestronglyMeasurable]
  memLp_two i j := (h.memLp_two i j).comp_measurePreserving hφ

/-- The integral of a function of one entry does not change under a measure preserving map. In
particular variances, pseudo-variances and moment bounds do not change. -/
@[blueprint "lem:entry-integral-comp"
  (title := /-- Moments and change of the probability space -/)
  (statement := /-- If $\varphi$ is measure preserving, $H$ has measurable entries and $f$ is continuous, then $\mathbb Ef(h_{ij}\circ\varphi)=\mathbb Ef(h_{ij})$. -/)
  (proof := /-- Change of variables. -/)
  (latexEnv := "lemma")]
theorem integral_entry_comp_measurePreserving {E Ω' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {_ : MeasurableSpace Ω'} {P' : Measure Ω'} {φ : Ω' → Ω}
    (hφ : MeasurePreserving φ P' P) {i j : n} (hm : Measurable fun ω ↦ H ω i j) {f : ℂ → E}
    (hf : Continuous f) : ∫ x, f (H (φ x) i j) ∂P' = ∫ ω, f (H ω i j) ∂P := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
    (hf.comp_aestronglyMeasurable hm.aestronglyMeasurable)]

/-! ### Moment bounds -/

variable {μ ν : ℕ → ℝ}

/-- Moment bounds are preserved under a measure preserving map. -/
@[blueprint "lem:moment-bounds-comp"
  (title := /-- Moment bounds and change of the probability space -/)
  (statement := /-- If $H$ has relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}, and measurable entries, and $\varphi$ is measure preserving, then $H\circ\varphi$ has relative moment bounds $(\mu_k)$. -/)
  (proof := /-- \cref{lem:entry-integral-comp}. -/)
  (latexEnv := "lemma")]
theorem HasRelativeMomentBounds.comp_measurePreserving {Ω' : Type*} {_ : MeasurableSpace Ω'}
    {P' : Measure Ω'} {φ : Ω' → Ω} (h : HasRelativeMomentBounds H P μ)
    (hm : ∀ i j, Measurable fun ω ↦ H ω i j) (hφ : MeasurePreserving φ P' P) :
    HasRelativeMomentBounds (fun x ↦ H (φ x)) P' μ := by
  intro k i j
  have e₁ := integral_entry_comp_measurePreserving hφ (hm i j) (f := fun z ↦ ‖z‖ ^ k) (by fun_prop)
  have e₂ : varianceMatrix (fun x ↦ H (φ x)) P' i j = varianceMatrix H P i j :=
    integral_entry_comp_measurePreserving hφ (hm i j) (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)
  exact ⟨hφ.integrable_comp_of_integrable (h k i j).1, by rw [e₁, e₂]; exact (h k i j).2⟩

/-- A real multiple has the same relative moment bounds. -/
@[blueprint "lem:moment-bounds-smul"
  (title := /-- Moment bounds of a multiple -/)
  (statement := /-- If $H$ has relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}, then so has $cH$ for every $c\in\mathbb R$. -/)
  (proof := /-- Both sides scale with $|c|^k$, see \cref{lem:variance-matrix-smul}. -/)
  (latexEnv := "lemma")]
theorem HasRelativeMomentBounds.smul (h : HasRelativeMomentBounds H P μ) (c : ℝ) :
    HasRelativeMomentBounds (fun ω ↦ c • H ω) P μ := by
  intro k i j
  have e (ω : Ω) : ‖(c • H ω) i j‖ ^ k = |c| ^ k * ‖H ω i j‖ ^ k := by
    rw [Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs]
  simp only [e]
  refine ⟨(h k i j).1.const_mul _, ?_⟩
  rw [integral_const_mul, (varianceMatrix_smul H P c i j).1, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h k i j).2 (by positivity)

/-- **Moment bounds of an independent sum.** The constants depend only on the given constants. -/
@[blueprint "thm:moment-bounds-add"
  (title := /-- Moment bounds of an independent sum -/)
  (statement := /-- Let $H,H'$ be independent Wigner type matrices, \cref{def:wigner-type}, with relative moment bounds $(\mu_k)$ and $(\nu_k)$, \cref{def:relative-moment-bounds}. Then $H+H'$ has the relative moment bounds $2^k(|\mu_k|+|\nu_k|)$. -/)
  (proof := /-- $|x+y|^k\le2^k(|x|^k+|y|^k)$, and the variances of $H$ and $H'$ are at most that of $H+H'$ by \cref{lem:variance-matrix-add}. -/)
  (latexEnv := "theorem")]
theorem HasRelativeMomentBounds.add (hμ : HasRelativeMomentBounds H P μ)
    (hν : HasRelativeMomentBounds H' P ν) (h : IsWignerType H P) (h' : IsWignerType H' P)
    (hind : IndepFun H H' P) :
    HasRelativeMomentBounds (fun ω ↦ H ω + H' ω) P fun k ↦ 2 ^ k * (|μ k| + |ν k|) := by
  intro k i j
  set v := varianceMatrix H P i j
  set v' := varianceMatrix H' P i j
  have hv : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg _
  have hv' : 0 ≤ v' := integral_nonneg fun ω ↦ sq_nonneg _
  have hs : varianceMatrix (fun ω ↦ H ω + H' ω) P i j = v + v' :=
    (h.varianceMatrix_add h' hind i j).1
  have hle (ω : Ω) : ‖(H ω + H' ω) i j‖ ^ k ≤ 2 ^ k * (‖H ω i j‖ ^ k + ‖H' ω i j‖ ^ k) := by
    set a := ‖H ω i j‖
    set b := ‖H' ω i j‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hmax : max a b ^ k ≤ a ^ k + b ^ k := by
      rcases max_choice a b with h | h <;> rw [h]
      · linarith [pow_nonneg hb k]
      · linarith [pow_nonneg ha k]
    calc ‖(H ω + H' ω) i j‖ ^ k ≤ (2 * max a b) ^ k := by
          gcongr
          exact (norm_add_le _ _).trans (by linarith [le_max_left a b, le_max_right a b])
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hbd := ((hμ k i j).1.add (hν k i j).1).const_mul (2 ^ k)
  have hint : Integrable (fun ω ↦ ‖(H ω + H' ω) i j‖ ^ k) P :=
    hbd.mono' (((h.measurable i j).add (h'.measurable i j)).norm.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa using hle ω)
  refine ⟨hint, (integral_mono hint hbd hle).trans ?_⟩
  have h₁ : ∫ ω, ‖H ω i j‖ ^ k ∂P ≤ |μ k| * √(v + v') ^ k :=
    (hμ k i j).2.trans (by gcongr; exacts [le_abs_self _, le_add_of_nonneg_right hv'])
  have h₂ : ∫ ω, ‖H' ω i j‖ ^ k ∂P ≤ |ν k| * √(v + v') ^ k :=
    (hν k i j).2.trans (by gcongr; exacts [le_abs_self _, le_add_of_nonneg_left hv])
  have h₃ := integral_add (hμ k i j).1 (hν k i j).1
  rw [hs, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h₃.trans_le (add_le_add h₁ h₂)) (by positivity)).trans_eq ?_
  ring

end RandomMatrix

end
