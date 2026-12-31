/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import ProbLib.Operator.Airy.Defs
public import ProbLib.Probability.Diffusion.WienerReal
public import ProbLib.RandomMatrix.TracyWidom.BlockNoise
public import ProbLib.RandomMatrix.Tridiagonal.Defs

import Architect

/-!
# Hermite rows from a single Brownian path

We sample a tridiagonal row array from alternating standardized half increments.
The first half supplies the diagonal and the second supplies a normal input to the chi
transport. The noise path is a sum of three prefixes, one of which ends a site early.

## Tags

Brownian motion, Hermite ensemble, soft edge
-/

@[expose] public section

noncomputable section

open Airy Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RandomMatrix.HermiteCoupling

variable {β : ℝ} {N i : ℕ} {T : ℕ → ℝ → ℝ}

/-! ### The half grid -/

/-- The half-grid time at index i. All times are zero for an empty row. -/
@[blueprint "def:tw-tick"
  (title := /-- Half grid -/)
  (statement := /-- Set $t_i=ih/2$ with $h$ from \cref{def:tw-mesh}. -/)]
def tick (N i : ℕ) : ℝ≥0 := ((i : ℝ) * (mesh N / 2)).toNNReal

/-- Negated standardized half increments. At size zero they vanish. -/
@[blueprint "def:tw-normal"
  (title := /-- Half increments -/)
  (statement := /-- On \cref{def:tw-tick} use $Z_i=-(b(t_{i+1})-b(t_i))/\sqrt{h/2}$ with \cref{def:tw-mesh}. -/)]
def normal (N i : ℕ) (b : C(ℝ≥0, ℝ)) : ℝ :=
  (-1 / √(mesh N / 2)) * (b (tick N (i + 1)) - b (tick N i))

/-- Evaluation at fixed times makes each half increment measurable. -/
-- leanbrowse: supporting = measurability on the half grid
@[blueprint "lem:tw-normal-meas"
  (title := /-- Measurable increments -/)
  (statement := /-- Each variable of \cref{def:tw-normal} is measurable. -/)
  (proof := /-- Evaluations on the fixed grid \cref{def:tw-tick,def:tw-mesh} are continuous. -/)
  (latexEnv := "lemma")]
lemma measurable_normal (N i : ℕ) : Measurable (normal N i) := by
  unfold normal
  apply Continuous.measurable
  fun_prop

/-- The whole sequence of half increments is independent at each size. -/
-- leanbrowse: supporting = independence on the half grid
@[blueprint "lem:tw-normal-indep"
  (title := /-- Independence on the grid -/)
  (statement := /-- For fixed size the variables of \cref{def:tw-normal} are independent under \cref{def:tw-wiener}. -/)
  (proof := /-- Use independent increments of \cref{lem:tw-brownian-coordinate} on the increasing grid \cref{def:tw-tick,def:tw-mesh}. -/)
  (latexEnv := "lemma")]
lemma iIndepFun_normal (N : ℕ) : iIndepFun (normal N) wienerReal := by
  have ht : Monotone (tick N) := by
    intro i j hij
    unfold tick mesh
    gcongr
  exact (isPreBrownianReal_wienerReal.hasIndepIncrements.nat ht).comp
    (fun _ x ↦ (-1 / √(mesh N / 2)) * x) fun _ ↦ by fun_prop

/-- Every half increment at positive size is standard normal. -/
-- leanbrowse: supporting = law on the half grid
@[blueprint "lem:tw-normal-law"
  (title := /-- Normal law -/)
  (statement := /-- At $N>0$ each \cref{def:tw-normal} has standard normal law under \cref{def:tw-wiener}. -/)
  (proof := /-- The time difference on \cref{def:tw-tick} is half \cref{def:tw-mesh}. Scale the increment law from \cref{lem:tw-mesh-pos,lem:tw-brownian-coordinate}. -/)
  (latexEnv := "lemma")]
lemma hasLaw_normal (hN : 0 < N) (i : ℕ) :
    HasLaw (normal N i) (gaussianReal 0 1) wienerReal := by
  have hh := half_pos (mesh_pos hN)
  have ht (j : ℕ) : (tick N j : ℝ) = j * (mesh N / 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hd : (nnDist (tick N (i + 1) : ℝ) (tick N i : ℝ) : ℝ) = mesh N / 2 := by
    rw [coe_nnDist, Real.dist_eq, ht, ht, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_sub_cancel_left, abs_of_pos hh]
  refine HasLaw.fun_comp (Y := fun z : ℝ ↦ (-1 / √(mesh N / 2)) * z)
    ⟨by fun_prop, ?_⟩ (isPreBrownianReal_wienerReal.hasLaw_sub (tick N (i + 1)) (tick N i))
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  erw [NNReal.coe_mul, NNReal.coe_mk, hd, NNReal.coe_one, div_pow, Real.sq_sqrt hh.le]
  have : 0 < mesh N := by linarith
  field_simp

/-! ### The row law -/

/-- Chi degrees at a zero-based site. They vanish at and beyond the last site. -/
@[blueprint "def:tw-degrees"
  (title := /-- Degrees -/)
  (statement := /-- Use $d_i=\lfloor\beta\rfloor_+(N-(i+1))$ with natural subtraction. -/)]
def degrees (β : ℝ) (N i : ℕ) : ℕ := ⌊β⌋₊ * (N - (i + 1))

/-- Coupled diagonal and right radius. At size zero the array is empty. -/
@[blueprint "def:tw-coupled-row"
  (title := /-- Coupled array -/)
  (statement := /-- Fill \cref{def:tw-row} with $(\sqrt2 Z_{2i},T_{d_i}(Z_{2i+1}))/\sqrt{\beta N}$ from \cref{def:tw-normal,def:tw-degrees}. -/)]
def row (T : ℕ → ℝ → ℝ) (β : ℝ) (N : ℕ) (b : C(ℝ≥0, ℝ)) : JacobiRow N :=
  fun i ↦ ((√2 / √(β * N)) * normal N (2 * i.val) b,
    T (degrees β N i.val) (normal N (2 * i.val + 1) b) / √(β * N))

/-- Even and odd half increments give independent vectors after separate transformations. -/
@[blueprint "lem:tw-split-increments"
  (title := /-- Separating the two halves -/)
  (statement := /-- Measurable coordinatewise transforms of the even and odd subsequences of \cref{def:tw-normal} through $N$ pairs give independent vectors under \cref{def:tw-wiener}. -/)
  (proof := /-- Restrict \cref{lem:tw-normal-indep,lem:tw-normal-meas} to disjoint index sets. -/)
  (latexEnv := "lemma")]
private lemma split_increments (N : ℕ) {f g : Fin N → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    IndepFun (fun b (i : Fin N) ↦ f i (normal N (2 * i.val) b))
      (fun b (i : Fin N) ↦ g i (normal N (2 * i.val + 1) b)) wienerReal := by
  let S := {i : ℕ | i % 2 = 0}
  have hd := (iIndepFun_normal N).indepFun_set S Sᶜ disjoint_compl_right (measurable_normal N)
  let e (i : Fin N) : S := ⟨2 * i.val, by simp [S]⟩
  let o (i : Fin N) : ↥Sᶜ := ⟨2 * i.val + 1, by simp [S, Nat.add_mod]⟩
  exact hd.comp (φ := fun (x : S → ℝ) i ↦ f i (x (e i)))
    (ψ := fun (x : ↥Sᶜ → ℝ) i ↦ g i (x (o i)))
    (Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply _))
    (Measurable.of_eval fun i ↦ (hg i).comp (measurable_pi_apply _))

/-- The coupled row has the prescribed product law, also at size zero. -/
-- leanbrowse: supporting = product law of the coupled rows
@[blueprint "lem:tw-row-law"
  (title := /-- Hermite row law -/)
  (statement := /-- For positive $\beta$ and measurable $T_d$ taking standard normals to \cref{def:tw-chi}, the array of \cref{def:tw-row,def:tw-coupled-row} is measurable with law \cref{def:tw-rows} under \cref{def:tw-wiener}. -/)
  (proof := /-- Apply \cref{lem:tw-normal-law,lem:tw-normal-indep,lem:tw-normal-meas} to \cref{def:tw-normal} with \cref{def:tw-degrees}. Use \cref{inst:chi} and pair the products by \cref{lem:tw-split-increments,lem:tw-wiener-prob}. -/)
  (latexEnv := "lemma")]
lemma hasLaw_row (hβ : 0 < β) (hm : ∀ d, Measurable (T d))
    (hT : ∀ d, HasLaw (T d) (chiLaw d) (gaussianReal 0 1)) (N : ℕ) :
    Measurable (row T β N) ∧ HasLaw (row T β N) (hermiteRows β N) wienerReal := by
  let f (_ : Fin N) (z : ℝ) := (√2 / √(β * N)) * z
  let g (i : Fin N) (z : ℝ) := T (degrees β N i.val) z / √(β * N)
  let μ (_ : Fin N) := gaussianReal 0 (2 / (β * N)).toNNReal
  let ν (i : Fin N) := (chiLaw (degrees β N i.val)).map fun x ↦ x / √(β * N)
  have hf (i : Fin N) : Measurable (f i) := measurable_const.mul measurable_id
  have hg (i : Fin N) : Measurable (g i) := (hm _).div_const _
  refine ⟨Measurable.of_eval fun i ↦ ((hf i).comp (measurable_normal _ _)).prodMk
    ((hg i).comp (measurable_normal _ _)), ?_⟩
  have hfl (i : Fin N) : HasLaw (f i) (μ i) (gaussianReal 0 1) := by
    refine ⟨(hf i).aemeasurable, ?_⟩
    unfold f μ
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.coe_toNNReal _ (by positivity), div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  have hgl (i : Fin N) : HasLaw (g i) (ν i) (gaussianReal 0 1) :=
    HasLaw.fun_comp (Y := fun x : ℝ ↦ x / √(β * N)) ⟨by fun_prop, rfl⟩ (hT _)
  have hν (i : Fin N) : IsProbabilityMeasure (ν i) := by
    rw [← (hgl i).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
  have he := (iIndepFun_normal N).precomp (g := fun i : Fin N ↦ 2 * i.val)
    (fun i j e ↦ Fin.ext (by dsimp at e; omega))
  have ho := (iIndepFun_normal N).precomp (g := fun i : Fin N ↦ 2 * i.val + 1)
    (fun i j e ↦ Fin.ext (by dsimp at e; omega))
  have h1 := (he.comp f hf).hasLaw_pi (μ := μ) fun i ↦
    (hfl i).comp (hasLaw_normal (Nat.zero_lt_of_lt i.isLt) _)
  have h2 := (ho.comp g hg).hasLaw_pi (μ := ν) fun i ↦
    (hgl i).comp (hasLaw_normal (Nat.zero_lt_of_lt i.isLt) _)
  have pair := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) μ ν).symm
  exact pair.hasLaw.comp (IndepFun.hasLaw_prod h1 h2 (split_increments N hf hg))

/-! ### Mesh normalization -/

/-- Dividing by the square root of the size contributes three half powers of the mesh. -/
@[blueprint "lem:tw-coefficient-scale"
  (title := /-- Coefficient scale -/)
  (statement := /-- For $\beta,N>0$, $1/\sqrt{\beta N}=h\sqrt h/\sqrt\beta$ with \cref{def:tw-mesh}. -/)
  (proof := /-- Square using \cref{lem:tw-mesh-pos,lem:tw-mesh-unit}. -/)
  (latexEnv := "lemma")]
private lemma scale_eq (hβ : 0 < β) (hN : 0 < N) :
    1 / √(β * N) = mesh N * (√(mesh N) / √β) := by
  have hh := mesh_pos hN
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le,
    Real.sq_sqrt hβ.le]
  field_simp
  nlinarith [mul_mesh_cube hN]

/-- The diagonal numerator. Its value is zero at size zero. -/
@[blueprint "def:tw-diag-noise"
  (title := /-- Diagonal numerator -/)
  (statement := /-- Set $U_i=\sqrt2 Z_{2i}$ using \cref{def:tw-normal}. -/)]
def diagonal (N i : ℕ) (b : C(ℝ≥0, ℝ)) : ℝ := √2 * normal N (2 * i) b

/-- The radius fluctuation in chi units. The exterior edge contributes zero. -/
@[blueprint "def:tw-edge-noise"
  (title := /-- Radius numerator -/)
  (statement := /-- Set $V_i=T_{d_i}(Z_{2i+1})-\sqrt{d_i}$ for $i+1<N$ and zero otherwise, using \cref{def:tw-normal,def:tw-degrees}. -/)]
def radius (T : ℕ → ℝ → ℝ) (β : ℝ) (N i : ℕ) (b : C(ℝ≥0, ℝ)) : ℝ :=
  if i + 1 < N then
    T (degrees β N i) (normal N (2 * i + 1) b) - √(degrees β N i : ℝ)
  else 0

/-- Scaling the root of the degrees gives the deterministic edge profile. -/
@[blueprint "lem:tw-root-profile"
  (title := /-- Square-root profile -/)
  (statement := /-- For $\beta=1,2$ and $i+1<N$, $\sqrt{d_i}/\sqrt{\beta N}=\sqrt{1-(i+1)/N}$ in \cref{def:tw-degrees}. -/)
  (proof := /-- Cast the natural subtraction and divide under the root. -/)
  (latexEnv := "lemma")]
private lemma root_profile (hβ : β = 1 ∨ β = 2) (hi : i + 1 < N) :
    √(degrees β N i : ℝ) / √(β * N) = √(1 - ((i + 1 : ℕ) : ℝ) / N) := by
  have hb : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hN : 0 < N := by omega
  have hfloor : (⌊β⌋₊ : ℝ) = β := by rcases hβ with rfl | rfl <;> norm_num
  rw [← Real.sqrt_div (by positivity), degrees, Nat.cast_mul, hfloor, Nat.cast_sub hi.le]
  congr 1
  field_simp

/-- The coupled deviation is a scaled radius fluctuation, including the last edge. -/
-- leanbrowse: supporting = radius normalization
@[blueprint "lem:tw-scaled-deviation"
  (title := /-- Deviation formula -/)
  (statement := /-- For $\beta=1,2$, edge $i+1$ of \cref{def:tw-coupled-row} has \cref{def:tw-deviation} $h\sqrt h V_i/\sqrt\beta$ with \cref{def:tw-mesh,def:tw-edge-noise}. -/)
  (proof := /-- With \cref{def:tw-normal,def:tw-degrees}, subtract \cref{lem:tw-root-profile} and use \cref{lem:tw-coefficient-scale}. Exterior terms vanish. -/)
  (latexEnv := "lemma")]
lemma scaled_deviation (hβ : β = 1 ∨ β = 2) (b : C(ℝ≥0, ℝ)) (i : ℕ) :
    deviation (row T β N b) (i + 1) =
      mesh N * (√(mesh N) / √β) * radius T β N i b := by
  by_cases hi : i + 1 < N
  · have hb : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
    simp only [deviation, Nat.succ_pos, hi, and_self, dite_true, row, Nat.add_sub_cancel,
      radius, ite_true,
      ← root_profile hβ hi, ← scale_eq hb (Nat.zero_lt_of_lt hi)]
    ring
  · simp [deviation, hi, radius]

/-! ### The noise path -/

/-- The left edges sum to a prefix one term shorter than the right edges. -/
@[blueprint "lem:tw-left-edges"
  (title := /-- Left edges -/)
  (statement := /-- For $\beta=1,2$ the deviations at indices $0$ through $k-1$ of \cref{def:tw-coupled-row} sum to $h\sqrt h S_V(k-1)/\sqrt\beta$ with \cref{def:tw-mesh,def:tw-deviation,def:tw-prefix,def:tw-edge-noise}. -/)
  (proof := /-- Split off index zero and apply \cref{lem:tw-scaled-deviation}. -/)
  (latexEnv := "lemma")]
private lemma left_edges (hβ : β = 1 ∨ β = 2) (b : C(ℝ≥0, ℝ)) (k : ℕ) :
    (∑ i ∈ range k, deviation (row T β N b) i) =
      mesh N * (√(mesh N) / √β) * prefixSum (radius T β N) (k - 1) b := by
  cases k with
  | zero => simp [prefixSum]
  | succ k =>
    rw [sum_range_succ']
    simp_rw [scaled_deviation hβ]
    simp [deviation, prefixSum, mul_sum]

/-- The noise path is a diagonal prefix and two overlapping radius prefixes. -/
-- leanbrowse: supporting = noise path decomposition
@[blueprint "lem:tw-noise-path-prefix"
  (title := /-- Three prefixes -/)
  (statement := /-- For $\beta=1,2$, $N>0$ and $x\ge0$, \cref{def:tw-noise-path} of \cref{def:tw-coupled-row} is $-\sqrt{h/\beta}(S_U(k)+S_V(k)+S_V(k-1))$ with $k=K(x)$ and \cref{def:tw-mesh,def:tw-sites,def:tw-prefix,def:tw-diag-noise,def:tw-edge-noise}. -/)
  (proof := /-- Cut off the sum on \cref{def:tw-row} by \cref{lem:tw-mesh-pos,lem:tw-cutoff}. Use \cref{def:tw-normal,def:tw-degrees,def:tw-deviation}. Scale the diagonal by \cref{lem:tw-coefficient-scale} and use \cref{lem:tw-scaled-deviation,lem:tw-left-edges} for the two edges. -/)
  (latexEnv := "lemma")]
lemma noisePath_eq (hβ : β = 1 ∨ β = 2) (hN : 0 < N) (b : C(ℝ≥0, ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    let k := sites N (mesh N) x
    noisePath (row T β N b) x = -(√(mesh N) / √β) *
      (prefixSum (diagonal N) k b + prefixSum (radius T β N) k b +
        prefixSum (radius T β N) (k - 1) b) := by
  have hb : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hh := mesh_pos hN
  let k := sites N (mesh N) x
  let c := mesh N * (√(mesh N) / √β)
  let r := row T β N b
  have hdiag (i : Fin N) : (r i).1 = c * diagonal N i.val b := by
    unfold c r row diagonal
    rw [← scale_eq hb hN]
    ring
  have hcut (i : Fin N) : ((i.val : ℝ) + 1) * mesh N ≤ x ↔ i.val < k := by
    rw [← le_div_iff₀ hh, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      ← Nat.le_floor_iff (div_nonneg hx hh.le)]
    simp [k, sites, lt_min_iff, i.isLt]
  let f (i : ℕ) := -(c * diagonal N i b + deviation r i + deviation r (i + 1)) / mesh N
  change noisePath r x = _
  unfold noisePath
  simp_rw [hcut, hdiag]
  rw [sum_cutoff f (show k ≤ N from min_le_left _ _)]
  unfold f
  rw [← sum_div, sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  unfold r
  rw [left_edges hβ]
  simp_rw [scaled_deviation hβ]
  rw [← mul_sum]
  unfold c prefixSum
  dsimp only [k]
  field_simp
  ring

end RandomMatrix.HermiteCoupling

end

end
