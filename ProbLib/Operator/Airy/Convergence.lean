/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.Defs

import Architect
import ProbLib.Analysis.Airy.Levels
import ProbLib.Operator.Airy.Localization
import ProbLib.Operator.Airy.Sampling

/-!
# Convergence of the largest eigenvalues of Jacobi matrices

Let the Jacobi matrix sizes tend to infinity and let `h = N^(−1/3)`.
Suppose the noise paths converge uniformly on each compact interval of the half-line to a
continuous path, their local oscillations satisfy a common growth bound and the bond errors
are at most `√h` in absolute value. Then each fixed number of leading eigenvalues, centered at
two and scaled by `N^(2/3)`, converges to the corresponding negated Airy levels.

Sampling a continuum trial space gives one inequality in the min–max comparison.
For the converse we cut off the entire low spectral subspace before interpolating it.
The strict gap between trial thresholds allows for the errors from both operations.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

open Module

variable {N m : ℕ} {j : Fin m} {r : JacobiRow N}

/-! ## Courant–Fischer at the soft edge -/

/-- An upper bound on the negated edge coordinate is a subspace bound for the lattice form. -/
@[blueprint "lem:tw-minmax"
  (title := /-- Discrete min--max principle -/)
  (statement := /-- For $j<N$, $N^{2/3}(2-\lambda_j)\le b$ iff a real $(j+1)$-plane has \cref{def:tw-lattice-form} at most $b$ times \cref{def:tw-mass-grid} (\cref{def:tw-jacobi,def:tw-top,def:tw-row}). -/)
  (proof := /-- Apply Courant--Fischer at $2-h^2 b$ and multiply by $h^{-2}$ using \cref{lem:tw-hermitian-jacobi,lem:sorted-eigenvalues-hermitian,thm:le-eigenvalues-iff,lem:tw-mesh-pos,lem:tw-mesh-scale,lem:tw-lattice-form-eq,lem:tw-trapezoid-sum} (\cref{def:tw-cells,def:tw-mesh,def:tw-trapezoid,def:sorted-eigenvalues}). -/)
  (latexEnv := "lemma")]
private theorem minmax (hj : j.val < N) (r : JacobiRow N) (b : ℝ) :
    -scaledLeadingEigenvalues m (jacobi r) j ≤ b ↔
      ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)), finrank ℝ W = j.val + 1 ∧
        ∀ x ∈ W, latticeForm r x.ofLp ≤ b * gridMass x.ofLp := by
  have hn : 0 < N := by omega
  have hh := mesh_pos hn
  have hJ := isHermitian_jacobi r
  have hk : j.val < Fintype.card (Fin N) := by simpa
  let k : Fin (Fintype.card (Fin N)) := ⟨j.val, hk⟩
  have scale : -scaledLeadingEigenvalues m (jacobi r) j ≤ b ↔
      2 - mesh N ^ 2 * b ≤ hJ.eigenvalues₀ k := by
    rw [scaledLeadingEigenvalues, dite_eq_left hk, hJ.sortedEigenvalues_eq]
    nth_rw 1 [Fintype.card_fin]
    rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hh)]
    have he := congrArg (· * (hJ.eigenvalues₀ k - 2)) (mesh_scale hn)
    change -((N : ℝ) ^ (2 / 3 : ℝ) * (hJ.eigenvalues₀ k - 2)) * mesh N ^ 2 ≤ _ ↔ _
    constructor <;> intro h <;> linarith
  rw [scale, IsHermitian.eigenvalues₀,
    (isSymmetric_toEuclideanLin_iff.mpr hJ).le_eigenvalues_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
    forall_congr' fun _ ↦ ?_
  rw [latticeForm_eq hn, gridMass, cells_trapezoidSq, div_le_iff₀ hh,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, RCLike.re_to_real,
    star_trivial]
  change (2 - mesh N ^ 2 * b) * (∑ i, x.ofLp i ^ 2) ≤
    dotProduct x.ofLp (jacobi r *ᵥ x.ofLp) ↔ _
  constructor <;> intro h <;> linarith

/-- A strict bound on the coefficient sphere extends to all nonzero coefficients. -/
@[blueprint "lem:tw-normalize"
  (title := /-- Homogeneity -/)
  (statement := /-- For positive size, a linear map to lattice vectors with strict bound at $b$ for unit coefficients has the same strict bound on nonzero coefficients (\cref{def:tw-lattice-form,def:tw-row,def:tw-mass-grid}). -/)
  (proof := /-- Normalize a vector and cancel the squared factor via \cref{lem:tw-lattice-form-eq,lem:tw-trapezoid-sum} (\cref{def:tw-cells,def:tw-mesh,def:tw-trapezoid,def:tw-jacobi}). -/)
  (latexEnv := "lemma")]
private theorem normalize {d : ℕ} (hn : 0 < N) (b : ℝ)
    (T : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (h : ∀ c, ‖c‖ = 1 → latticeForm r (T c).ofLp < b * gridMass (T c).ofLp)
    {c : Fin d → ℝ} (hc : c ≠ 0) :
    latticeForm r (T c).ofLp < b * gridMass (T c).ofLp := by
  let t := ‖c‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hc)
  have he : ‖t • c‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  have hu := h _ he
  rw [map_smul, WithLp.ofLp_smul, latticeForm_eq hn, gridMass, cells_trapezoidSq,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hu
  have hs : ∑ i, (t • (T c).ofLp) i ^ 2 = t ^ 2 * ∑ i, (T c).ofLp i ^ 2 := by
    simp [Pi.smul_apply, mul_pow, Finset.mul_sum]
  rw [hs] at hu
  rw [latticeForm_eq hn, gridMass, cells_trapezoidSq, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)]
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

/-- A strict sampled trial on the coefficient sphere bounds the eigenvalue. -/
@[blueprint "lem:tw-trial-upper"
  (title := /-- Trial subspace -/)
  (statement := /-- For $j<N$, a family of $j+1$ tests whose unit combinations sample strictly below $b$ gives $N^{2/3}(2-\lambda_j)\le b$ (\cref{def:tw-jacobi,def:tw-lattice-form,def:tw-top,def:tw-combine,def:tw-row,def:tw-mass-grid,def:tw-sample}). -/)
  (proof := /-- Apply \cref{lem:tw-normalize,lem:tw-minmax} to the range of the sampling map. Strictness excludes a kernel by \cref{lem:tw-lattice-form-eq,lem:tw-trapezoid-sum} (\cref{def:tw-cells,def:tw-mesh,def:tw-trapezoid}). -/)
  (latexEnv := "lemma")]
private theorem trial_upper (hj : j.val < N) (b : ℝ) (f : Fin (j.val + 1) → ℝ → ℝ)
    (h : ∀ c : Fin (j.val + 1) → ℝ, ‖c‖ = 1 →
      let u := sample N (combine f c)
      latticeForm r u < b * gridMass u) : -scaledLeadingEigenvalues m (jacobi r) j ≤ b := by
  let T : (Fin (j.val + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun c ↦ WithLp.toLp 2 (sample N (combine f c))
      map_add' := by
        intro c d
        ext i
        simp [sample, combine, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t c
        ext i
        simp [sample, combine, Finset.mul_sum, mul_assoc] }
  have hn : 0 < N := by omega
  have hs {c} (hc : c ≠ 0) := normalize (r := r) hn b T h hc
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun c hc ↦ Classical.byContradiction fun hne ↦ ?_
    have hh := hs hne
    simp [hc, latticeForm_eq hn, gridMass, cells_trapezoidSq] at hh
  refine (minmax hj r b).mpr ⟨T.range, by rw [LinearMap.finrank_range_of_inj hinj]; simp, ?_⟩
  rintro _ ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc, latticeForm_eq hn, gridMass, cells_trapezoidSq]
  exact (hs hc).le

/-- A common cutoff and interpolation give continuum trials from a discrete plane. -/
@[blueprint "lem:tw-trial-lower"
  (title := /-- Interpolating a plane -/)
  (statement := /-- If all nonzero vectors of a $(k+1)$-plane yield strict chord bounds at $b$ after the same multiplier, $b$ belongs to \cref{def:tw-below} (\cref{def:tw-mesh,def:tw-energy,def:tw-mass,def:tw-chord,def:tw-sample-mul}). -/)
  (proof := /-- Interpolate a basis by \cref{lem:tw-chord-test}. Use \cref{lem:tw-chord-linear} and linearity of the cutoff (\cref{def:tw-test,def:tw-combine}). -/)
  (latexEnv := "lemma")]
private theorem trial_lower {Y : ℝ → ℝ} {b : ℝ} {k : ℕ} (hh : 0 < mesh N)
    (w : ℝ → ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hd : finrank ℝ W = k + 1)
    (h : ∀ x ∈ W, x ≠ 0 →
      let f := chord (mesh N) (sampleMul w x.ofLp)
      energy Y f < b * mass f) : b ∈ below Y k := by
  let B := finBasisOfFinrankEq ℝ W hd
  let v := fun i ↦ sampleMul w (B i).val.ofLp
  refine ⟨fun i ↦ chord (mesh N) (v i), fun i ↦ (chord_test hh _).1, fun c hc ↦ ?_⟩
  let x := B.equivFun.symm c
  have hx : x.val ≠ 0 := fun he ↦ hc (B.equivFun.symm.map_eq_zero_iff.mp
    (Subtype.ext he))
  have he : sampleMul w x.val.ofLp = fun i ↦ ∑ j, c j * v j i := by
    have hx' : x.val = ∑ i, c i • (B i).val := by
      unfold x
      rw [B.equivFun_symm_apply]
      simp
    rw [hx', WithLp.ofLp_sum]
    funext i
    simp only [v, sampleMul, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hb := h x.val x.property hx
  dsimp only at hb
  rw [he, chord_linear] at hb
  exact hb

/-! ## Limiting inequalities -/

/-- The local limit inherits the same oscillation bound. -/
@[blueprint "lem:tw-growth-limit"
  (title := /-- Closed growth bound -/)
  (statement := /-- Under uniform convergence on compact intervals of the half-line, a common \cref{def:tw-growth} bound passes to the limit. -/)
  (proof := /-- Pass to the limit at the two arguments of the oscillation inequality. -/)
  (latexEnv := "lemma")]
private theorem growth_limit {F : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} {A : ℝ}
    (hl : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F Y atTop (Icc 0 R))
    (hg : ∀ l, Growth A (F l)) : Growth A Y := by
  have ht (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun l ↦ F l x) atTop (𝓝 (Y x)) := by
    exact (hl (x + 1) (by positivity)).tendsto_at ⟨hx, by linarith⟩
  intro x y hx hy hxy
  exact le_of_tendsto (((ht x hx).sub (ht y hy)).abs.pow 3)
    (.of_forall fun l ↦ hg l x y hx hy hxy)

/-- The scaled largest Jacobi eigenvalues converge jointly to the negated Airy levels. -/
@[blueprint "lem:tw-deterministic"
  (title := /-- Deterministic spectral convergence -/)
  (statement := /-- Let $N\to\infty$ with common control \cref{def:tw-controlled}. If \cref{def:tw-noise-path} converges uniformly on each $[0,R]$ to continuous $Y$, the first $m$ scaled eigenvalues of \cref{def:tw-row,def:tw-jacobi,def:tw-top} converge to the negated levels in \cref{def:tw-level}. -/)
  (proof := /-- Apply \cref{lem:tw-growth-limit,lem:tw-cut}. Sample by \cref{lem:tw-sample-upper,lem:tw-trial-upper}. Conversely use \cref{lem:tw-minmax,lem:tw-localize,lem:tw-mesh-limit,lem:tw-mesh-pos,lem:tw-transfer,lem:tw-trial-lower} (\cref{def:tw-lattice-form,def:tw-mass,def:tw-combine,def:tw-chord,def:tw-sample,def:tw-mass-grid,def:tw-energy,def:tw-mesh,def:tw-supported-below,def:tw-deviation,def:tw-growth,def:tw-below,def:tw-test,def:tw-sample-mul}). -/)
  (latexEnv := "lemma")]
theorem tendsto_scaledLeadingEigenvalues_jacobi
    {N : ℕ → ℕ} {r : ∀ l, JacobiRow (N l)} {Y : ℝ → ℝ} {A : ℝ}
    (hN : Tendsto N atTop atTop) (hY : Continuous Y)
    (hloc : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun l ↦ noisePath (r l)) Y atTop (Set.Icc 0 R))
    (hctl : ∀ l, Controlled A (r l)) (m : ℕ) :
    Tendsto (fun l ↦ scaledLeadingEigenvalues m (jacobi (r l))) atTop
      (𝓝 (fun j : Fin m ↦ -level Y j.val)) := by
  have hg := growth_limit hloc (fun l ↦ (hctl l).1)
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcut := below_eq_Ioi hY hg j.val
  have hj := hN.eventually (eventually_gt_atTop j.val)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    have hlt : level Y j.val < -t := by linarith
    obtain ⟨a, ha, hat⟩ := exists_between hlt
    obtain ⟨b, hab, hb⟩ := exists_between hat
    have hw : a ∈ below Y j.val := by rw [hcut]; exact ha
    obtain ⟨f, hf, hfam⟩ := hw
    filter_upwards [hj, sample_upper hN hY hloc hctl hf hfam hab] with l hl hu
    have h := trial_upper (j := j) (r := r l) hl b f hu
    linarith
  · intro t ht
    have hlt : -t < level Y j.val := by linarith
    obtain ⟨a, ha, hab⟩ := exists_between hlt
    obtain ⟨S, hs, w, hw⟩ := exists_cutoff_of_lt A ha
    have hm : Tendsto (fun l ↦ √(mesh (N l))) atTop (𝓝 0) := by
      simpa using (tendsto_mesh.comp hN).sqrt
    filter_upwards [hj, eventually_strict_form_bounds hN hY hloc hctl hs hab,
      hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with l hl hu hsmall
    by_contra! he
    have hh := mesh_pos (show 0 < N l from Nat.zero_lt_of_lt hl)
    obtain ⟨W, hd, hq⟩ := (minmax (j := j) hl (r l) (-t)).mp (neg_le_neg he)
    have hwit : level Y j.val ∈ below Y j.val := by
      apply trial_lower hh w W hd
      intro x hx hx'
      obtain ⟨hshort, hbound⟩ := hw (hctl l) hh hsmall.le x.ofLp
      exact (hu _ hshort).2 (hbound (mt (WithLp.ofLp_eq_zero 2).mp hx') (hq x hx))
    rw [hcut] at hwit
    exact lt_irrefl _ hwit

end Airy

end

end
