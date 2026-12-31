/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.UniformOn
public import ProbLib.Probability.Kernel.Matrix

import Architect
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Uniformly primitive kernels and matrices

A kernel is uniformly primitive with respect to a measure `π` if one of its powers dominates a
positive multiple of `π` at every point. For Markov kernels this is Doeblin's minorisation
condition. For the kernel of a variance profile it is assumption A3 of Ajanki, Erdős and Krüger.
Mathlib's `Matrix.IsPrimitive` is the qualitative notion, without constants.

## Main definitions

* `ProbabilityTheory.Kernel.IsUniformlyPrimitive`: the condition for kernels.
* `Matrix.IsUniformlyPrimitive`: the condition for matrices, relative to the dimension.

## Main statements

* `ProbabilityTheory.Kernel.IsUniformlyPrimitive.of_smul_le`: stability under domination.
* `ProbabilityTheory.Kernel.IsUniformlyPrimitive.pow_mul_integral_le`: a Harnack inequality.
* `Matrix.isUniformlyPrimitive_toKernel_iff`: the two notions agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X : Type*} [MeasurableSpace X]

/-- The `L`-th power of the kernel `κ` is at least `ρ • π` at every point, where `ρ > 0` and
`L ≥ 1`. The condition is empty if `π = 0`. -/
@[blueprint "def:kernel-uniformly-primitive"
  (title := /-- Uniformly primitive kernel -/)
  (statement := /-- A kernel $\kappa$ on $X$ is uniformly primitive with respect to a measure $\pi$, with constants $\rho>0$ and $L\ge1$, if $\kappa^L_x\ge\rho\,\pi$ for every $x\in X$. -/)]
structure IsUniformlyPrimitive (κ : Kernel X X) (π : Measure X) (ρ : ℝ≥0∞) (L : ℕ) : Prop where
  /-- The constant is positive. -/
  pos : 0 < ρ
  /-- The power is at least one. -/
  ne_zero : L ≠ 0
  /-- The power dominates the measure at every point. -/
  smul_le_pow : ∀ x, ρ • π ≤ (κ ^ L) x

/-- A lower bound for a kernel by a multiple of another one passes to the powers. -/
-- leanbrowse: supporting = domination of powers
@[blueprint "lem:kernel-pow-smul-le"
  (title := /-- Domination of powers of kernels -/)
  (statement := /-- Let $\kappa,\eta$ be kernels on $X$ and $t\in[0,\infty]$ with $\kappa_x\ge t\,\eta_x$ for every $x$. Then $\kappa^n_x\ge t^n\eta^n_x$ for all $n$ and $x$. -/)
  (proof := /-- Induction on $n$, integrating the bound for the $n$-th powers against the bound for the kernels. -/)
  (latexEnv := "lemma")]
theorem pow_smul_pow_le {κ η : Kernel X X} {t : ℝ≥0∞} (h : ∀ x, t • η x ≤ κ x) (n : ℕ) (x : X) :
    t ^ n • (η ^ n) x ≤ (κ ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hm : Measurable fun b ↦ (η ^ n) b s := Kernel.measurable_coe _ hs
    rw [smul_apply, smul_eq_mul, add_comm, Kernel.pow_add_apply_eq_lintegral _ _ _ _ hs,
      Kernel.pow_add_apply_eq_lintegral _ _ _ _ hs, pow_one, pow_one, _root_.pow_add, pow_one,
      mul_assoc, ← lintegral_const_mul _ hm, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' (h x) fun b ↦ by simpa using ih b s

/-- A kernel that dominates a multiple of a uniformly primitive kernel is uniformly primitive. -/
@[blueprint "lem:uniformly-primitive-of-smul-le"
  (title := /-- Domination and uniform primitivity -/)
  (statement := /-- Let $\eta$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, and let $\kappa_x\ge t\,\eta_x$ for every $x$, with $t\in(0,\infty]$. Then $\kappa$ is uniformly primitive with constants $t^L\rho,L$. -/)
  (proof := /-- Apply \cref{lem:kernel-pow-smul-le} to the $L$-th powers. -/)
  (latexEnv := "lemma")]
theorem IsUniformlyPrimitive.of_smul_le {κ η : Kernel X X} {π : Measure X} {t ρ : ℝ≥0∞} {L : ℕ}
    (hη : η.IsUniformlyPrimitive π ρ L) (ht : t ≠ 0) (h : ∀ x, t • η x ≤ κ x) :
    κ.IsUniformlyPrimitive π (t ^ L * ρ) L where
  pos := by
    have := hη.pos.ne'
    positivity
  ne_zero := hη.ne_zero
  smul_le_pow x := by
    rw [mul_smul]
    refine le_trans (Measure.le_iff.2 fun s _ ↦ ?_) (pow_smul_pow_le h L x)
    change t ^ L * (ρ • π) s ≤ t ^ L * (η ^ L) x s
    gcongr
    exact hη.smul_le_pow x

/-- Powers of finite kernels are finite. -/
@[blueprint "inst:kernel-pow-finite"
  (title := /-- Powers of finite kernels -/)
  (statement := /-- If $\kappa$ is a finite kernel on $X$, so is $\kappa^n$ for every $n$. -/)
  (proof := /-- Induction on $n$, since compositions of finite kernels are finite. -/)
  (latexEnv := "lemma")]
instance isFiniteKernel_pow (κ : Kernel X X) [IsFiniteKernel κ] (n : ℕ) :
    IsFiniteKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsFiniteKernel (Kernel.id : Kernel X X))
  | succ n ih => rw [pow_succ']; exact inferInstanceAs (IsFiniteKernel (κ ∘ₖ (κ ^ n)))

/-- The constant of a uniformly primitive finite kernel is finite. -/
-- leanbrowse: supporting = constant
@[blueprint "lem:uniformly-primitive-toreal-pos"
  (title := /-- The constant of a uniformly primitive kernel -/)
  (statement := /-- If a finite kernel is uniformly primitive with constants $\rho,L$ with respect to $\pi\ne0$, \cref{def:kernel-uniformly-primitive}, then $0<\rho<\infty$. -/)
  (proof := /-- Compare the total masses of $\rho\,\pi$ and of $\kappa^L_x$, which is finite by \cref{inst:kernel-pow-finite}. -/)
  (latexEnv := "lemma")]
theorem IsUniformlyPrimitive.toReal_pos {κ : Kernel X X} [IsFiniteKernel κ] {π : Measure X}
    [NeZero π] {ρ : ℝ≥0∞} {L : ℕ} (h : κ.IsUniformlyPrimitive π ρ L) : 0 < ρ.toReal := by
  obtain ⟨x⟩ : Nonempty X := π.nonempty_of_neZero
  refine ENNReal.toReal_pos h.pos.ne' fun ht ↦ ?_
  have := (h.smul_le_pow x Set.univ).trans_lt (measure_lt_top _ _)
  rw [ht, smul_apply, smul_eq_mul, ENNReal.top_mul (by simpa using NeZero.ne π)] at this
  exact this.ne rfl

/-- **Harnack inequality for a uniformly primitive kernel.** If a non-negative function `u`
satisfies `c ∫ u ∂κ x ≤ u x` at every point, then `∫ u ∂κ x` is at least `c ^ (L - 1) ρ ∫ u ∂π`. -/
@[blueprint "lem:uniformly-primitive-harnack"
  (title := /-- Harnack inequality -/)
  (statement := /-- Let $\kappa$ be a finite kernel, uniformly primitive with constants $\rho,L$ with respect to $\pi$, \cref{def:kernel-uniformly-primitive}. Let $u\ge0$ be bounded and measurable and $c\ge0$ with $c\int u\,d\kappa_x\le u_x$ for every $x$. Then $c^{L-1}\rho\int u\,d\pi\le\int u\,d\kappa_x$ for every $x$. -/)
  (proof := /-- By kernel composition and induction, $c^n\int u\,d\kappa^{n+1}_x\le\int u\,d\kappa_x$, where \cref{inst:kernel-pow-finite} makes the integrals finite. Take $n=L-1$. -/)
  (latexEnv := "lemma")]
theorem IsUniformlyPrimitive.pow_mul_integral_le {κ : Kernel X X} [IsFiniteKernel κ]
    {π : Measure X} {ρ : ℝ≥0∞} {L : ℕ} (h : κ.IsUniformlyPrimitive π ρ L) {u : X → ℝ}
    (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x) (hub : ∃ C, ∀ x, u x ≤ C) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x, c * ∫ y, u y ∂κ x ≤ u x) (x : X) :
    c ^ (L - 1) * (ρ.toReal * ∫ y, u y ∂π) ≤ ∫ y, u y ∂κ x := by
  obtain ⟨C, hC⟩ := hub
  have hC' (x) : ‖u x‖ ≤ C := by rw [Real.norm_of_nonneg (hu₀ x)]; exact hC x
  have hi (ν : Measure X) [IsFiniteMeasure ν] : Integrable u ν :=
    .of_bound hu.aestronglyMeasurable C (.of_forall hC')
  have step (n : ℕ) : c ^ n * ∫ y, u y ∂(κ ^ (n + 1)) x ≤ ∫ y, u y ∂κ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      have hpow : κ ^ (n + 1 + 1) = κ ∘ₖ (κ ^ (n + 1)) := pow_succ' _ _
      rw [hpow, Kernel.integral_comp (hi _), pow_succ, mul_assoc, ← integral_const_mul]
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun y ↦ ?_) (hi _)
        (.of_forall hle)) (by positivity)
      exact mul_nonneg hc (integral_nonneg hu₀)
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := Nat.exists_eq_succ_of_ne_zero h.ne_zero
  refine le_trans ?_ (step n)
  rw [Nat.add_sub_cancel, ← smul_eq_mul ρ.toReal, ← integral_smul_measure]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure (h.smul_le_pow x) (.of_forall hu₀) (hi _))
    (by positivity)

end ProbabilityTheory.Kernel

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every entry of the `L`-th power of the matrix is at least `ρ / N`, where `ρ > 0`, `L ≥ 1` and
`N` is the dimension. -/
@[blueprint "def:matrix-uniformly-primitive"
  (title := /-- Uniformly primitive matrix -/)
  (statement := /-- An $N\times N$ matrix $s$ is uniformly primitive with constants $\rho>0$ and $L\ge1$ if $(s^L)_{ij}\ge\rho/N$ for all $i,j$. -/)]
structure IsUniformlyPrimitive (s : Matrix n n ℝ) (ρ : ℝ) (L : ℕ) : Prop where
  /-- The constant is positive. -/
  pos : 0 < ρ
  /-- The power is at least one. -/
  ne_zero : L ≠ 0
  /-- The entries of the power are bounded below. -/
  div_card_le_pow : ∀ i j, ρ / Fintype.card n ≤ (s ^ L) i j

/-- A non-negative matrix is uniformly primitive if and only if its kernel is, with respect to the
uniform measure (zero for an empty index set). -/
@[blueprint "lem:uniformly-primitive-iff"
  (title := /-- Matrices and kernels -/)
  (statement := /-- A matrix with non-negative entries satisfies \cref{def:matrix-uniformly-primitive} if and only if its kernel, \cref{def:matrix-kernel}, satisfies \cref{def:kernel-uniformly-primitive} for the uniform measure, with the same constants. -/)
  (proof := /-- Compare the masses of points, using \cref{lem:matrix-kernel-pow}, and sum over the points of a set. -/)
  (latexEnv := "lemma")]
theorem isUniformlyPrimitive_toKernel_iff [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} (hs : ∀ i j, 0 ≤ s i j)
    {ρ : ℝ} {L : ℕ} :
    s.toKernel.IsUniformlyPrimitive (uniformOn Set.univ) (ENNReal.ofReal ρ) L ↔
      s.IsUniformlyPrimitive ρ L := by
  have hu : ∀ j : n, uniformOn Set.univ {j} = (Fintype.card n : ℝ≥0∞)⁻¹ := fun j ↦ by
    rw [uniformOn_univ, Measure.count_singleton, one_div]
  have hpow : ∀ i j, 0 ≤ (s ^ L) i j := Matrix.pow_apply_nonneg hs L
  have key : ∀ i j, (ENNReal.ofReal ρ • uniformOn Set.univ) {j} ≤ (s.toKernel ^ L) i {j} ↔
      ρ / Fintype.card n ≤ (s ^ L) i j := fun i j ↦ by
    have : Nonempty n := ⟨i⟩
    have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    rw [toKernel_pow_singleton hs, smul_apply, hu, smul_eq_mul, ← div_eq_mul_inv,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hN,
      ENNReal.ofReal_le_ofReal_iff (hpow i j)]
  constructor
  · exact fun h ↦ ⟨by simpa using h.pos, h.ne_zero, fun i j ↦ (key i j).1 (h.smul_le_pow i {j})⟩
  · refine fun h ↦ ⟨by simpa using h.pos, h.ne_zero, fun i ↦ Measure.le_iff.2 fun A _ ↦ ?_⟩
    classical
    have hA : ∀ ν : Measure n, ν A = ∑ j ∈ A.toFinite.toFinset, ν {j} := fun ν ↦ by
      rw [sum_measure_singleton]; simp
    rw [hA, hA]
    exact Finset.sum_le_sum fun j _ ↦ (key i j).2 (h.div_card_le_pow i j)

end Matrix

end
