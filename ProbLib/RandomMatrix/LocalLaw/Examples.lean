/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.GlobalLaw.Semicircle
public import ProbLib.RandomMatrix.LocalLaw.GeneralizedWigner
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

/-!
# Examples: how to apply the theorems on random matrices

Each example checks the hypotheses of a general theorem for a concrete model.

* The semicircle law for matrices of random signs, or phases, divided by `√N`.
* The semicircle law for the GOE, including the diagonal correction.
* The local semicircle law for the GUE at the energy `1`.
* The unit eigenvectors of the GOE are delocalised.

## Tags

random matrix, example, semicircle law, local law, delocalization
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory RandomMatrix
open scoped BoundedContinuousFunction Topology

/-- **Semicircle law for random signs.** Let `H k` be a Hermitian matrix of dimension `k + 1` whose entries
are centred, independent up to symmetry, and of absolute value `1 / √(k + 1)`. For every bounded continuous
`f` the probability that `∫ f` against the empirical spectral measure differs from the integral against the
semicircle distribution by at least `ε` tends to zero. All variances are `1 / N`, and all moments are
bounded relative to the variances with constant `1`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ∀ k : ℕ, Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (h : ∀ k, IsWignerType (H k) P)
    (hH : ∀ k ω i j, ‖H k ω i j‖ = (√(k + 1))⁻¹) (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ |∫ x, f x ∂((h k).isHermitian ω).empiricalSpectralMeasure -
      ∫ x, f x ∂semicircle 0 1|}) atTop (𝓝 0) := by
  have := (h 0).isProbabilityMeasure
  have hs (k : ℕ) (i j) : varianceMatrix (H k) P i j = (Fintype.card (Fin (k + 1)) : ℝ)⁻¹ := by
    simp [varianceMatrix, hH, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1)]
  have flat : ∀ k, IsFlat (varianceMatrix (H k) P) 1 := fun k i j ↦ by rw [hs, one_div]
  have moments : ∀ k, HasRelativeMomentBounds (H k) P (fun _ ↦ 1) := by
    intro k q i j
    simp only [hH, hs]
    exact ⟨integrable_const _, by simp⟩
  have grow : Tendsto (fun k ↦ Fintype.card (Fin (k + 1))) atTop atTop := by
    simpa using tendsto_add_atTop_nat 1
  exact weaklyAsymptoticInProb_empiricalSpectralMeasure_semicircle h flat grow
    (tendsto_const_nhds.congr fun k ↦ by
      simp [hs, mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)])
    (fun _ ha ↦ tendsto_lindebergSum_of_hasRelativeMomentBounds h flat moments grow ha) f ε hε

section

universe u v

variable {ι : Type*} {l : Filter ι} {n : ι → Type u} [∀ k, Fintype (n k)]
  [∀ k, DecidableEq (n k)] {Ω : ι → Type v} [∀ k, MeasurableSpace (Ω k)]
  {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ} {P : ∀ k, Measure (Ω k)}
variable [∀ k, Nonempty (n k)]

/-- **GOE semicircle law.** The extra diagonal variance changes each row sum by `1 / N`. -/
example (h : ∀ k, IsGOE (H k) (P k))
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop) :
    WeaklyAsymptoticInProb P l
      (fun k ω ↦ ((h k).isWignerType.isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ semicircle 0 1 := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{u, v}
  have flat : ∀ k, IsFlat (varianceMatrix (H k) (P k)) 2 := by
    intro k i j
    rw [(h k).varianceMatrix_eq]
    split_ifs
    · exact le_rfl
    · gcongr
      norm_num
  have hW := fun k ↦ (h k).isWignerType
  refine weaklyAsymptoticInProb_empiricalSpectralMeasure_semicircle hW flat hN ?_
    fun _ ha ↦ tendsto_lindebergSum_of_hasRelativeMomentBounds hW flat
      (fun k ↦ hμ (h k).toIsGaussianHermitian) hN ha
  refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).congr fun k ↦ ?_
  have hk : (Fintype.card (n k) : ℝ) ≠ 0 := by simp
  have rowError (i : n k) : ∑ j, varianceMatrix (H k) (P k) i j - 1 =
      (Fintype.card (n k) : ℝ)⁻¹ := by
    have e (j : n k) : varianceMatrix (H k) (P k) i j = (Fintype.card (n k) : ℝ)⁻¹ +
        if i = j then (Fintype.card (n k) : ℝ)⁻¹ else 0 := by
      rw [(h k).varianceMatrix_eq]; split_ifs <;> ring
    simp [e, Finset.sum_add_distrib, hk]
  simp [rowError, hk]

end

/-- **The local law at the energy `1`.** For a GUE matrix of large dimension `N` and every `η ≥ N ^ (-9 / 10)`,
the entries of the Green function at `1 + i η` are within `N ^ ε / √(N η)` of those of `m` times the
identity, with probability at least `1 - N ^ (-D)`. -/
example {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {n Ω : Type} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
      {H : Ω → Matrix n n ℂ}, IsGUE H P → N₀ ≤ Fintype.card n → ∀ η : ℝ,
      (Fintype.card n : ℝ) ^ (-1 + 1 / 10 : ℝ) ≤ η →
      P {ω | ∀ k l, ‖(greenFunction (H ω) (1 + η * Complex.I) - diagonal fun _ : n ↦
          resolventTransform (semicircle 0 1) (1 + η * Complex.I)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * η))⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{0, 0}
  obtain ⟨N₀, law⟩ := exists_forall_localLaw_semicircle.{0, 0} 1 (κ := 1 / 2) (γ := 1 / 10)
    one_pos (by norm_num) (by norm_num) (by norm_num) hε hD μ
  refine ⟨N₀ ⊔ 1, fun {n Ω _ _ _ P H} hH hN η hη ↦ ?_⟩
  have : Nonempty n := Fintype.card_pos_iff.1 (le_sup_right.trans hN)
  have variance (i j : n) : varianceMatrix H P i j = 1 / Fintype.card n := by
    rw [hH.varianceMatrix_eq, one_div]
  have bound := law hH.isWignerType (hμ hH.toIsGaussianHermitian)
    (fun i j ↦ (variance i j).ge) (fun i j ↦ (variance i j).le)
    (fun i ↦ by simp [hH.varianceMatrix_eq]) (le_sup_left.trans hN)
    (z := 1 + η * Complex.I) (by norm_num) (by simpa using hη)
  refine (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans bound
  simpa using hω.1

/-- **Delocalisation for the GOE.** With probability at least `1 - N ^ (-D)` no coordinate of any unit
eigenvector of a GOE matrix has a square larger than `N ^ (-1 + ε)`. -/
example {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {n Ω : Type} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
      {H : Ω → Matrix n n ℂ}, IsGOE H P → N₀ ≤ Fintype.card n →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u → ∑ j, ‖u j‖ ^ 2 = 1 →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{0, 0}
  obtain ⟨N₀, law⟩ := exists_forall_norm_sq_eigenvector_le_of_sum_eq_sum.{0, 0} 2 one_pos hε hD μ
  refine ⟨N₀, fun {n Ω _ _ _ P H} hH hN ↦ ?_⟩
  have ensemble : IsGaussianEnsemble H P 1 := .inl ⟨rfl, hH⟩
  have bounds := ensemble.varianceMatrix_bounds.1
  have bound := law hH.isWignerType (hμ hH.toIsGaussianHermitian)
    (fun i j ↦ (bounds i j).1) (fun i j ↦ (bounds i j).2)
    (fun i j ↦ by simp [hH.varianceMatrix_eq, Finset.sum_ite, Finset.filter_eq,
      Finset.filter_ne]) hN
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans bound
  intro ω hω u E hu h1 k
  simpa [h1] using hω u E hu k

end
