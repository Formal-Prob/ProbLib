/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.FullyIndecomposable
public import ProbLib.Probability.Kernel.UniformlyPrimitive
public import ProbLib.QVE.Boundedness.NearZero
public import ProbLib.QVE.Profile

import Architect
import ProbLib.Analysis.FiberIntegral
import ProbLib.Probability.Kernel.Integrable

/-!
# Block fully indecomposable kernels

A kernel is block fully indecomposable if there is a partition into `K` sets of equal mass and a
fully indecomposable `K × K` matrix `Z` such that `κ x ≥ φ π` on the `j`-th set whenever `x` lies in
the `i`-th set and `Z i j ≠ 0`. This is assumption B1 of Ajanki, Erdős and Krüger. It is stronger
than irreducibility of the blocks: it excludes the block structure of Gram matrices, for which the
solution of the quadratic vector equation without shift can be unbounded near `z = 0`.

This file bounds the solution on the imaginary axis for such kernels, above and below, by constants
that depend only on `φ`, `K` and a bound for the total masses. The proof discretizes the variational
principle of `ProbLib.QVE.Boundedness.NearZero`: the means of the solution over the blocks lie in a
sublevel set of the scaling functional of `Z`, which is bounded by
`Matrix.exists_forall_isFullyIndecomposable_le`.

## Main definitions

* `QVE.IsBlockFullyIndecomposable`: assumption B1.

## Main statements

* `QVE.IsBlockFullyIndecomposable.isUniformlyPrimitive`: assumption B1 implies A3.
* `QVE.IsProfile.isBlockFullyIndecomposable`: a profile that is bounded below on blocks.
* `QVE.isBlockFullyIndecomposable_one`: a kernel that dominates `φ π`.
* `QVE.exists_forall_im_solution_mul_I_mem_Icc`: the bound on the imaginary axis.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 6.2 and Appendix A.4

## Tags

quadratic vector equation, fully indecomposable matrix, Gram matrix
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {π : Measure X} {φ : ℝ≥0} {K : ℕ}

/-- Assumption B1 of Ajanki, Erdős and Krüger. The sets of the partition are the fibers of `b`. They
have mass `1 / K`, and `κ x` dominates `φ π` on the fiber over `j` if the entry of the fully
indecomposable matrix `Z` at `(b x, j)` is not zero. The definition is meant for `φ > 0`; for `φ =
0` only the partition is required. For `K = 0` it forces `X` to be empty. For the uniform measure on
`Fin N` it forces `K` to divide `N`, because every fiber has `N / K` points. -/
@[blueprint "def:qve-block-indecomposable"
  (title := /-- Block fully indecomposable kernel -/)
  (statement := /-- A kernel $\kappa$ on $X$ is block fully indecomposable with respect to a measure $\pi$, with constants $\varphi\ge0$ and $K\in\mathbb N$, if there are a measurable partition $X=I_1\cup\dots\cup I_K$ with $\pi(I_i)=1/K$ and a fully indecomposable matrix $Z\in\mathbb N^{K\times K}$, \cref{def:fully-indecomposable}, such that $\kappa_x\ge\varphi\,\pi|_{I_j}$ for all $x\in I_i$ and all $j$ with $Z_{ij}\ne0$. -/)]
def IsBlockFullyIndecomposable (κ : Kernel X X) (π : Measure X) (φ : ℝ≥0) (K : ℕ) : Prop :=
  ∃ (b : X → Fin K) (Z : Matrix (Fin K) (Fin K) ℕ), Measurable b ∧
    (∀ i, π (b ⁻¹' {i}) = (K : ℝ≥0∞)⁻¹) ∧ Z.IsFullyIndecomposable ∧
    ∀ x j, Z (b x) j ≠ 0 → φ • π.restrict (b ⁻¹' {j}) ≤ κ x

/-- The kernel of a profile dominates `φ π` on a set on which the row is at least `φ`. -/
-- leanbrowse: supporting = lower bound of a row
@[blueprint "lem:qve-profile-kernel-ge"
  (title := /-- Lower bound of a row -/)
  (statement := /-- Let $\pi$ be s-finite, $S$ a profile, \cref{def:qve-profile}, with kernel $\kappa$, \cref{def:qve-profile-kernel}, and $A$ a measurable set with $S_{xy}\ge\varphi$ for $y\in A$. Then $\kappa_x\ge\varphi\,\pi|_A$. -/)
  (proof := /-- The kernel has the density $S_x$ by \cref{lem:profile-kernel-apply}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.smul_restrict_le [SFinite π] {S : X → X → ℝ} {M : ℝ≥0} (h : IsProfile π S M)
    {x : X} {A : Set X} (hA : MeasurableSet A) (hS : ∀ y ∈ A, φ ≤ S x y) :
    φ • π.restrict A ≤ profileKernel π S x := by
  rw [h.profileKernel_apply]
  refine Measure.le_iff.2 fun B hB ↦ ?_
  calc (φ • π.restrict A) B = ∫⁻ _ in B ∩ A, φ ∂π := by
        rw [setLIntegral_const, smul_apply, Measure.restrict_apply hB]; rfl
    _ ≤ ∫⁻ y in B ∩ A, ENNReal.ofReal (S x y) ∂π := by
        refine setLIntegral_mono' (hB.inter hA) fun y hy ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hS y hy.2)
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (S x y) ∂π := lintegral_mono_set inter_subset_left
    _ = _ := (withDensity_apply _ hB).symm

/-- A profile that is at least `φ` on the blocks where a fully indecomposable matrix does not vanish
has a block fully indecomposable kernel. -/
@[blueprint "lem:qve-block-indecomposable-profile"
  (title := /-- Profiles that are bounded below on blocks -/)
  (statement := /-- Let $\pi$ be a probability measure, $X=I_1\cup\dots\cup I_K$ a measurable partition with $\pi(I_i)=1/K$ and $Z$ a fully indecomposable $K\times K$ matrix, \cref{def:fully-indecomposable}. If $S$ is a profile, \cref{def:qve-profile}, with $S_{xy}\ge\varphi$ for $x\in I_i$, $y\in I_j$ and $Z_{ij}\ne0$, then its kernel is block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}. -/)
  (proof := /-- Use \cref{lem:qve-profile-kernel-ge}, and replace $Z$ by the indicator of its nonzero entries, \cref{lem:fully-indecomposable-mono}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isBlockFullyIndecomposable [SFinite π] {S : X → X → ℝ} {M : ℝ≥0}
    (h : IsProfile π S M) {b : X → Fin K} (hb : Measurable b)
    (hπ : ∀ i, π (b ⁻¹' {i}) = (K : ℝ≥0∞)⁻¹) {R : Type*} [Zero R] {Z : Matrix (Fin K) (Fin K) R}
    (hZ : Z.IsFullyIndecomposable) (hS : ∀ x y, Z (b x) (b y) ≠ 0 → φ ≤ S x y) :
    IsBlockFullyIndecomposable (profileKernel π S) π φ K := by
  classical
  refine ⟨b, .of fun i j ↦ if Z i j ≠ 0 then 1 else 0, hb, hπ,
    hZ.of_ne_zero fun i j hij ↦ by simp [hij], fun x j hj ↦ ?_⟩
  have hj' : Z (b x) j ≠ 0 := by simpa using hj
  exact h.smul_restrict_le (hb (measurableSet_singleton j)) fun y hy ↦
    hS x y (by rwa [show b y = j from hy])

/-- A kernel that dominates `φ π` at every point, with a probability measure `π`, is block fully
indecomposable with one block. -/
@[blueprint "lem:qve-block-indecomposable-one"
  (title := /-- One block -/)
  (statement := /-- If $\pi$ is a probability measure and $\kappa_x\ge\varphi\,\pi$ for all $x\in X$, then $\kappa$ is block fully indecomposable with constants $\varphi$ and $K=1$, \cref{def:qve-block-indecomposable}. -/)
  (proof := /-- Take the matrix with the single entry $1$. -/)
  (latexEnv := "lemma")]
theorem isBlockFullyIndecomposable_one [IsProbabilityMeasure π] (h : ∀ x, φ • π ≤ κ x) :
    IsBlockFullyIndecomposable κ π φ 1 := by
  refine ⟨fun _ ↦ 0, 1, measurable_const, fun i ↦ ?_, fun I J ⟨i, hi⟩ ⟨j, hj⟩ _ ↦
    ⟨i, hi, j, hj, by rw [Subsingleton.elim i j, Matrix.one_apply_eq]; exact one_ne_zero⟩,
    fun x j _ ↦ ?_⟩
  · simp [Subsingleton.elim i 0]
  · simpa [Subsingleton.elim j 0] using h x

namespace IsBlockFullyIndecomposable

/-- Block full indecomposability passes to kernels that dominate a multiple of the given one. -/
-- leanbrowse: supporting = comparison
@[blueprint "lem:qve-block-indecomposable-mono"
  (title := /-- Comparison of kernels -/)
  (statement := /-- If $\kappa$ is block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}, and $P_x\ge c\,\kappa_x$ for all $x$, then $P$ is block fully indecomposable with constants $c\varphi$ and $K$. -/)
  (proof := /-- Use the same partition and the same matrix. -/)
  (latexEnv := "lemma")]
theorem mono (h : IsBlockFullyIndecomposable κ π φ K) {P : Kernel X X} {c : ℝ≥0}
    (hP : ∀ x, c • κ x ≤ P x) : IsBlockFullyIndecomposable P π (c * φ) K := by
  obtain ⟨b, Z, hb, hπ, hZ, hκ⟩ := h
  refine ⟨b, Z, hb, hπ, hZ, fun x j hj ↦ le_trans ?_ (hP x)⟩
  rw [mul_smul]
  gcongr
  exact hκ x j hj

/-- The powers of a block fully indecomposable kernel dominate a multiple of `π`, from the power
`K - 1` on. -/
@[blueprint "lem:qve-block-indecomposable-pow"
  (title := /-- Powers of a block fully indecomposable kernel -/)
  (statement := /-- Let $\kappa$ be block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}. If $k\ge1$ and $k\ge K-1$, then $\kappa^k_x\ge\varphi^kK^{-(k-1)}\,\pi$ for all $x\in X$. -/)
  (proof := /-- By induction on $k$, $\kappa^k_x\ge\varphi^kK^{-(k-1)}\,\pi|_{I_j}$ if $x\in I_i$ and $(Z^k)_{ij}\ne0$. For $k\ge K-1$ all entries of $Z^k$ are positive by \cref{prop:fully-indecomposable-pow}. Sum over the sets of the partition. -/)
  (latexEnv := "lemma")]
theorem smul_le_pow (h : IsBlockFullyIndecomposable κ π φ K) {k : ℕ} (hk : K ≤ k + 2) (x : X) :
    (φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) • π ≤ (κ ^ (k + 1)) x := by
  obtain ⟨b, Z, hb, hπ, hZ, hκ⟩ := h
  have hm : ∀ i, MeasurableSet (b ⁻¹' {i}) := fun i ↦ hb (measurableSet_singleton i)
  have hK : (K : ℝ≥0) ≠ 0 := by simpa using (Fin.pos (b x)).ne'
  have key : ∀ k x j, (Z ^ (k + 1)) (b x) j ≠ 0 →
      (φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) • π.restrict (b ⁻¹' {j}) ≤ (κ ^ (k + 1)) x := by
    intro k
    induction k with
    | zero => intro x j hj; simpa using hκ x j (by simpa using hj)
    | succ k ih =>
      intro x j hj
      rw [pow_succ, Matrix.mul_apply] at hj
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      refine Measure.le_iff.2 fun A hA ↦ ?_
      rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ hA]
      calc _ = (φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) •
            ∫⁻ _ in b ⁻¹' {l}, (φ • π.restrict (b ⁻¹' {j})) A ∂π := by
            rw [setLIntegral_const, hπ, smul_apply, smul_apply]
            simp only [ENNReal.smul_def, smul_eq_mul]
            push_cast [ENNReal.coe_inv hK]
            ring
        _ ≤ (φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) • ∫⁻ y in b ⁻¹' {l}, κ y A ∂π := by
            have hle : ∫⁻ _ in b ⁻¹' {l}, (φ • π.restrict (b ⁻¹' {j})) A ∂π ≤
                ∫⁻ y in b ⁻¹' {l}, κ y A ∂π := setLIntegral_mono' (hm l) fun y hy ↦ ?_
            · gcongr
            refine hκ y j ?_ A
            rw [show b y = l from hy]
            exact right_ne_zero_of_mul hl
        _ = ∫⁻ y, κ y A ∂((φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) • π.restrict (b ⁻¹' {l})) := by
            rw [lintegral_smul_measure]
        _ ≤ _ := lintegral_mono' (ih x l (left_ne_zero_of_mul hl)) le_rfl
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hsum : ∀ ν : Measure X, ν A = ∑ j, ν (A ∩ b ⁻¹' {j}) := fun ν ↦ by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (fun i j hij ↦
      ((disjoint_singleton.2 hij).preimage b).mono inter_subset_right inter_subset_right)
      fun j ↦ hA.inter (hm j), ← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton,
      preimage_univ, inter_univ]
  rw [hsum, hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := key k x j (hZ.pow_pos (fun _ _ ↦ Nat.zero_le _) (by simpa using hk) (b x) j).ne'
    (A ∩ b ⁻¹' {j})
  rwa [smul_apply, Measure.restrict_apply (hA.inter (hm j)), inter_assoc, inter_self,
    ← smul_apply] at hj

/-- **Assumption B1 implies A3**: a block fully indecomposable kernel is uniformly primitive, with
the power `k + 1` for every `k ≥ K - 2`. -/
@[blueprint "prop:qve-block-indecomposable-primitive"
  (title := /-- Block fully indecomposable kernels are primitive -/)
  (statement := /-- Let $\kappa$ be block fully indecomposable with constants $\varphi>0$ and $K$, \cref{def:qve-block-indecomposable}, and let $k\ge1$, $k\ge K-1$. If $X$ is not empty, then $\kappa$ is uniformly primitive with constants $\varphi^kK^{-(k-1)}$ and $k$, \cref{def:kernel-uniformly-primitive}. -/)
  (proof := /-- This is \cref{lem:qve-block-indecomposable-pow}. -/)
  (latexEnv := "proposition")]
theorem isUniformlyPrimitive [Nonempty X] (h : IsBlockFullyIndecomposable κ π φ K) (hφ : 0 < φ)
    {k : ℕ} (hk : K ≤ k + 2) :
    κ.IsUniformlyPrimitive π (φ ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k : ℝ≥0) (k + 1) := by
  refine ⟨?_, k.succ_ne_zero, h.smul_le_pow hk⟩
  obtain ⟨b, -⟩ := h
  have : (0 : ℝ≥0) < K := by exact_mod_cast Fin.pos (b (Classical.arbitrary X))
  exact ENNReal.coe_pos.2 (by positivity)

end IsBlockFullyIndecomposable

/-! ### The bound on the imaginary axis -/

section Discretize

variable [IsFiniteKernel κ] {b : X → Fin K} {Z : Matrix (Fin K) (Fin K) ℕ}
  {v : X → ℝ}

/-- Integration over a block against the kernel. -/
-- leanbrowse: supporting = lower bound on blocks
@[blueprint "lem:qve-block-sum-le"
  (title := /-- Lower bound by the integrals over blocks -/)
  (statement := /-- Let $\kappa$, $\varphi$, $I_1,\dots,I_K$ and $Z$ be as in \cref{def:qve-block-indecomposable} and let $v\ge0$ be bounded and measurable. Then $\int v\,d\kappa_x\ge\varphi\sum_{j:Z_{ij}\ne0}\int_{I_j}v\,d\pi$ for $x\in I_i$. -/)
  (proof := /-- Split the integral over the sets of the partition with \cref{lem:integral-fibers}. -/)
  (latexEnv := "lemma")]
private theorem sum_blocks_le_integral (hb : Measurable b)
    (hκ : ∀ x j, Z (b x) j ≠ 0 → φ • π.restrict (b ⁻¹' {j}) ≤ κ x) (hvm : Measurable v)
    (hv0 : ∀ x, 0 ≤ v x) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D) (x : X) :
    ∑ j, (if Z (b x) j ≠ 0 then φ * ∫ y in b ⁻¹' {j}, v y ∂π else 0) ≤ ∫ y, v y ∂κ x := by
  have hi : ∀ μ : Measure X, [IsFiniteMeasure μ] → Integrable v μ := fun μ _ ↦
    .of_bound hvm.aestronglyMeasurable D (.of_forall hvD)
  rw [← sum_setIntegral_fiber hb (hi (κ x))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · have h1 := Measure.restrict_mono (subset_refl (b ⁻¹' {j})) (hκ x j hj)
    rw [Measure.restrict_smul, Measure.restrict_restrict (hb (measurableSet_singleton j)),
      inter_self] at h1
    have h2 := integral_mono_measure h1 (.of_forall hv0) (hi _)
    rwa [integral_smul_nnreal_measure] at h2
  · exact integral_nonneg hv0

/-- The scaling functional of the block means is at most `K` times the scaling functional of the
function. -/
@[blueprint "lem:qve-discretize"
  (title := /-- Discretization of the scaling functional -/)
  (statement := /-- Let $\kappa$, $\varphi$, $I_1,\dots,I_K$ and $Z$ be as in \cref{def:qve-block-indecomposable}, with a finite measure $\pi$, let $\eta\ge0$ and let $v>0$ be bounded and measurable with $\log v$ integrable. Set $w_i=K\int_{I_i}v\,d\pi$ and suppose $w_i>0$. Then $\frac\varphi K\sum_{Z_{ij}\ne0}w_iw_j-2\sum_i\log w_i\le K J_\eta(v)$ for the functional of \cref{def:qve-scaling-energy}. -/)
  (proof := /-- For the quadratic form use \cref{lem:qve-block-sum-le} and \cref{lem:integral-fibers}. For the logarithm, $\log v\le\log w_i+(v-w_i)/w_i$ on $I_i$ gives $\int_{I_i}\log v\,d\pi\le\frac1K\log w_i$. The integrals exist by \cref{lem:kernel-integrable-mul}. -/)
  (latexEnv := "lemma")]
private theorem sum_sub_log_le_scalingEnergy [IsFiniteMeasure π] (hb : Measurable b)
    (hπ : ∀ i, π (b ⁻¹' {i}) = (K : ℝ≥0∞)⁻¹)
    (hκ : ∀ x j, Z (b x) j ≠ 0 → φ • π.restrict (b ⁻¹' {j}) ≤ κ x) (hvm : Measurable v)
    (hv0 : ∀ x, 0 < v x) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D)
    (hvl : Integrable (fun x ↦ Real.log (v x)) π) {η : ℝ} (hη : 0 ≤ η) {w : Fin K → ℝ}
    (hw : ∀ i, w i = K * ∫ x in b ⁻¹' {i}, v x ∂π) (hw0 : ∀ i, 0 < w i) (hK : 0 < K) :
    ∑ i, ∑ j, w i * (if Z i j ≠ 0 then (φ / K : ℝ) else 0) * w j - 2 * ∑ i, Real.log (w i) ≤
      K * scalingEnergy κ π η v := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hm : ∀ i, MeasurableSet (b ⁻¹' {i}) := fun i ↦ hb (measurableSet_singleton i)
  have hi : Integrable v π := .of_bound hvm.aestronglyMeasurable D (.of_forall hvD)
  set V : Fin K → ℝ := fun i ↦ ∫ x in b ⁻¹' {i}, v x ∂π with hV
  set q : Fin K → ℝ := fun i ↦ ∑ j, if Z i j ≠ 0 then φ * V j else 0 with hq
  have hqi : Integrable (fun x ↦ v x * q (b x)) π :=
    hi.mul_bdd (c := ∑ i, ‖q i‖) ((measurable_of_finite q).comp hb).aestronglyMeasurable
      (.of_forall fun x ↦ Finset.single_le_sum (f := fun i ↦ ‖q i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_univ (b x)))
  have hquad : ∑ i, V i * q i ≤ ∫ x, v x * ∫ y, v y ∂κ x ∂π := by
    calc ∑ i, V i * q i = ∑ i, ∫ x in b ⁻¹' {i}, v x * q (b x) ∂π := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setIntegral_congr_fun (g := fun x ↦ v x * q i) (hm i) fun x hx ↦ by
            simp only [show b x = i from hx], integral_mul_const]
      _ = ∫ x, v x * q (b x) ∂π := sum_setIntegral_fiber hb hqi
      _ ≤ _ := integral_mono hqi (κ.integrable_mul_integral π hvm hvm hvD hvD) fun x ↦
          mul_le_mul_of_nonneg_left
            (sum_blocks_le_integral hb hκ hvm (fun x ↦ (hv0 x).le) hvD x) (hv0 x).le
  have hlog : ∀ i, ∫ x in b ⁻¹' {i}, Real.log (v x) ∂π ≤ Real.log (w i) / K := fun i ↦ by
    have hreal : π.real (b ⁻¹' {i}) = (K : ℝ)⁻¹ := by rw [measureReal_def, hπ]; simp
    calc ∫ x in b ⁻¹' {i}, Real.log (v x) ∂π
        ≤ ∫ x in b ⁻¹' {i}, (Real.log (w i) - 1 + (w i)⁻¹ * v x) ∂π := by
          refine setIntegral_mono hvl.integrableOn
            ((integrable_const _).add (hi.const_mul _)).integrableOn fun x ↦ ?_
          have h1 := Real.log_le_sub_one_of_pos (div_pos (hv0 x) (hw0 i))
          rw [Real.log_div (hv0 x).ne' (hw0 i).ne', div_eq_inv_mul] at h1
          linarith
      _ = Real.log (w i) / K := by
          rw [integral_add (integrable_const _) (hi.const_mul _).integrableOn, integral_const,
            integral_const_mul, measureReal_restrict_apply_univ, hreal, smul_eq_mul]
          have h2 : ∫ x in b ⁻¹' {i}, v x ∂π = w i / K := by rw [hw i]; field_simp
          rw [h2]
          have := (hw0 i).ne'
          field_simp
          ring
  have hlog' : ∫ x, Real.log (v x) ∂π ≤ (∑ i, Real.log (w i)) / K := by
    rw [← sum_setIntegral_fiber hb hvl, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hlog i
  have hform : ∑ i, ∑ j, w i * (if Z i j ≠ 0 then (φ / K : ℝ) else 0) * w j =
      K * ∑ i, V i * q i := by
    simp only [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw i, hw j]
    split_ifs
    · simp only [hV]; field_simp
    · simp
  have hpos : 0 ≤ 2 * η * ∫ x, v x ∂π :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ (hv0 x).le)
  rw [hform, scalingEnergy]
  rw [le_div_iff₀ hK'] at hlog'
  nlinarith [mul_le_mul_of_nonneg_left hquad hK'.le, mul_nonneg hK'.le hpos]

/-- A solution of the equation on the imaginary axis is bounded above if its block means are bounded
below, and then it is bounded below. -/
-- leanbrowse: supporting = from means to values
@[blueprint "lem:qve-block-means-bound"
  (title := /-- From block means to values -/)
  (statement := /-- Let $\kappa$, $\varphi>0$, $I_1,\dots,I_K$ and $Z$ be as in \cref{def:qve-block-indecomposable}, let $\kappa_x(X)\le M$, $0<\eta\le1$, and let $v>0$ be bounded and measurable with $v_x(\eta+\int v\,d\kappa_x)=1$. If $K\int_{I_j}v\,d\pi\ge C^{-1}$ for all $j$, then $(1+MKC/\varphi)^{-1}\le v\le KC/\varphi$. -/)
  (proof := /-- Every row of $Z$ has a nonzero entry, \cref{lem:fully-indecomposable-row}, so \cref{lem:qve-block-sum-le} gives $\int v\,d\kappa_x\ge\varphi\int_{I_j}v\,d\pi\ge\varphi/(KC)$ for some $j$. The equation gives the upper bound, hence $\int v\,d\kappa_x\le MKC/\varphi$, and then the lower bound. -/)
  (latexEnv := "lemma")]
private theorem mem_Icc_of_block_means (hφ : 0 < φ) (hb : Measurable b)
    (hZ : Z.IsFullyIndecomposable)
    (hκ : ∀ x j, Z (b x) j ≠ 0 → φ • π.restrict (b ⁻¹' {j}) ≤ κ x) (hvm : Measurable v)
    (hv0 : ∀ x, 0 < v x) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (heq : ∀ x, v x * (η + ∫ y, v y ∂κ x) = 1) {M C : ℝ} (hC : 0 < C)
    (hM : ∀ x, (κ x).real univ ≤ M) (hw : ∀ j, C⁻¹ ≤ K * ∫ x in b ⁻¹' {j}, v x ∂π) (x : X) :
    v x ∈ Icc (1 + M * (K * C / φ))⁻¹ (K * C / φ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast Fin.pos (b x)
  have hφ' : (0 : ℝ) < φ := hφ
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM x)
  set C₂ : ℝ := K * C / φ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  have hup : ∀ x, v x ≤ C₂ := fun x ↦ by
    obtain ⟨j, hj⟩ := hZ.exists_ne_zero (b x)
    have h1 : φ * ∫ y in b ⁻¹' {j}, v y ∂π ≤ ∫ y, v y ∂κ x := by
      refine le_trans ?_ (sum_blocks_le_integral hb hκ hvm (fun x ↦ (hv0 x).le) hvD x)
      refine le_of_eq_of_le (ite_eq_left hj).symm (Finset.single_le_sum
        (f := fun j ↦ if Z (b x) j ≠ 0 then φ * ∫ y in b ⁻¹' {j}, v y ∂π else 0) (fun j _ ↦ ?_)
        (Finset.mem_univ j))
      split_ifs
      · exact mul_nonneg φ.coe_nonneg (integral_nonneg fun x ↦ (hv0 x).le)
      · exact le_rfl
    have h2 : C⁻¹ / K ≤ ∫ y in b ⁻¹' {j}, v y ∂π := (div_le_iff₀' hK').2 (hw j)
    have h3 : C₂⁻¹ ≤ ∫ y, v y ∂κ x := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h2 φ.coe_nonneg).trans h1)
      rw [hC₂]
      field_simp
    refine le_of_mul_le_mul_right ?_ (inv_pos.2 hC₂0)
    rw [mul_inv_cancel₀ hC₂0.ne', ← heq x]
    exact mul_le_mul_of_nonneg_left (h3.trans (le_add_of_nonneg_left hη.le)) (hv0 x).le
  refine ⟨?_, hup x⟩
  have h4 : ∫ y, v y ∂κ x ≤ M * C₂ := by
    refine (integral_mono_of_nonneg (.of_forall fun y ↦ (hv0 y).le) (integrable_const C₂)
      (.of_forall hup)).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hM x) hC₂0.le
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  exact (heq x).symm.trans_le (mul_le_mul_of_nonneg_left (by linarith) (hv0 x).le)

end Discretize

/-- **Bound on the imaginary axis.** For block fully indecomposable kernels the solution without
shift at `iη`, `0 < η ≤ 1`, has imaginary part in `[C⁻¹, C]`, where `C` depends only on the
constants `φ` and `K` and on a bound `M` for the total masses. -/
@[blueprint "thm:qve-imaginary-axis-bound"
  (title := /-- Bound on the imaginary axis -/)
  (statement := /-- For all $\varphi>0$, $K\in\mathbb N$ and $M\ge0$ there is $C\ge1$ such that the following holds. Let $\pi$ be a probability measure on $X$ and $\kappa$ a finite kernel that is reversible with respect to $\pi$, block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}, and satisfies $\kappa_x(X)\le M$ for all $x$. Then $C^{-1}\le\operatorname{Im}m_x(i\eta)\le C$ for all $x\in X$ and $0<\eta\le1$, where $m$ is the function of \cref{def:qve-the-solution} for $a=0$. -/)
  (proof := /-- Let $v=\operatorname{Im}m(i\eta)$ and $w_i=K\int_{I_i}v\,d\pi$. By \cref{lem:qve-discretize,cor:qve-scaling-energy-le}, with \cref{lem:qve-imaginary-axis-log}, $w$ lies in a sublevel set of the scaling functional of the matrix $\frac\varphi K\mathbf 1(Z_{ij}\ne0)$, with level $K(M+2)$. Hence $w$ is bounded below by \cref{prop:scaling-bound,lem:fully-indecomposable-mono}. Conclude with \cref{lem:qve-imaginary-axis-equation,lem:qve-block-means-bound}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_im_solution_mul_I_mem_Icc (hφ : 0 < φ) (K : ℕ) (M : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
      (κ : Kernel X X) [IsFiniteKernel κ], κ.IsReversible π → (∀ x, κ x univ ≤ M) →
      IsBlockFullyIndecomposable κ π φ K → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x,
        (solution κ 0 (η * Complex.I) x).im ∈ Icc C⁻¹ C := by
  rcases K.eq_zero_or_pos with rfl | hK
  · refine ⟨1, le_rfl, fun _ _ _ _ _ _ ⟨b, _⟩ _ _ _ x ↦ (b x).elim0⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hφ' : (0 : ℝ) < φ := hφ
  obtain ⟨C₁, hC₁, hbound⟩ := Matrix.exists_forall_isFullyIndecomposable_le (Fin K)
    (div_pos hφ' hK') (K * (M + 2))
  have hC₂0 : 0 < K * C₁ / φ := by positivity
  refine ⟨max (1 + M * (K * C₁ / φ)) (K * C₁ / φ),
    le_max_of_le_left (by simpa using by positivity), ?_⟩
  intro X _ π _ κ _ hκ hM ⟨b, Z, hb, hπ, hZ, hκZ⟩ η hη hη1
  have hMr : ∀ x, (κ x).real univ ≤ M := fun x ↦ ENNReal.toReal_mono ENNReal.coe_ne_top (hM x)
  have hm := isSolution_solution κ (a := 0) measurable_const (z := η * Complex.I) (by simpa)
  obtain ⟨hle, ⟨c, hc, hcv⟩, hvl⟩ := im_solution_mul_I_bounds (κ := κ) (π := π) hη
  set v : X → ℝ := fun x ↦ (solution κ 0 (η * Complex.I) x).im with hv
  have hv0 : ∀ x, 0 < v x := hm.im_pos
  have hvm : Measurable v := Complex.measurable_im.comp hm.measurable
  have heq : ∀ x, v x * (η + ∫ y, v y ∂κ x) = 1 := im_solution_mul_I_mul_add hη
  have hvi : Integrable v π := .of_bound hvm.aestronglyMeasurable _ (.of_forall hle)
  set w : Fin K → ℝ := fun i ↦ K * ∫ x in b ⁻¹' {i}, v x ∂π with hw
  have hw0 : ∀ i, 0 < w i := fun i ↦ by
    refine mul_pos hK' (lt_of_lt_of_le ?_ (setIntegral_mono (integrable_const c).integrableOn
      hvi.integrableOn hcv))
    rw [setIntegral_const, measureReal_def, hπ]
    simpa using by positivity
  have hw1 := hbound (.of fun i j ↦ if Z i j ≠ 0 then (φ / K : ℝ) else 0)
    (hZ.of_ne_zero fun i j hij ↦ by simp [hij, hφ.ne', hK.ne'])
    (fun i j hij ↦ by
      have : Z i j ≠ 0 := fun h0 ↦ hij (by simp [h0])
      simp [this]) w hw0
    ((sum_sub_log_le_scalingEnergy hb hπ hκZ hvm hv0 hle hvl hη.le (fun _ ↦ rfl) hw0 hK).trans
      (mul_le_mul_of_nonneg_left ((scalingEnergy_solution_le_add hκ hη hMr).trans (by linarith))
        hK'.le))
  intro x
  obtain ⟨h1, h2⟩ := mem_Icc_of_block_means hφ hb hZ hκZ hvm hv0 hle hη hη1 heq
    (one_pos.trans_le hC₁) hMr (fun j ↦ (hw1 j).1) x
  exact ⟨(inv_anti₀ (by positivity) (le_max_left _ _)).trans h1, h2.trans (le_max_right _ _)⟩

end QVE

end
