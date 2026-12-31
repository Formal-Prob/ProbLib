/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Suprema over compact spaces as limits of finite maxima

An inequality for the expected maximum of a random function over finite sets, which does not depend
on the set, holds for the supremum over a nonempty compact separable space. The passage uses one
sequence of points that works for all random functions with continuous paths and an integrable bound.

## Main results

* `exists_seq_tendsto_integral_iSup`: the expected maximum over the first points of a sequence tends
  to the expected supremum.
* `iSup_sphere_inner`: the norm in an inner product space as a supremum over the unit sphere.

## Tags

supremum, compact space, dense sequence
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- The maxima over the first points of a dense sequence tend to the supremum. -/
@[blueprint "lem:dense-maxima"
  (title := /-- Maxima along a dense sequence -/)
  (statement := /-- For continuous $F:T\to\mathbb R$ on compact $T$ and a dense sequence $x$ in $T$, $\max_{k\le N}F(x_k)\to\sup_T F$. -/)
  (proof := /-- Every open superlevel set below the maximum contains a term of the sequence. -/)
  (latexEnv := "lemma")]
private theorem tendsto_iSup_fin {x : ℕ → T} (hx : DenseRange x) {F : T → ℝ} (hF : Continuous F) :
    Tendsto (fun N ↦ ⨆ k : Fin (N + 1), F (x k)) atTop (𝓝 (⨆ t, F t)) := by
  have : Nonempty T := ⟨x 0⟩
  have hb : BddAbove (range F) := (isCompact_range hF).bddAbove
  obtain ⟨t, ht⟩ : ∃ t, F t = ⨆ t, F t := by
    simpa [sSup_range] using (isCompact_range hF).sSup_mem (range_nonempty F)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun N ↦
    (ciSup_le fun k ↦ le_ciSup hb _).trans_lt ha⟩
  obtain ⟨n, hn⟩ := hx.exists_mem_open (isOpen_lt continuous_const hF) ⟨t, ht.symm ▸ ha⟩
  filter_upwards [eventually_ge_atTop n] with N hN
  exact lt_of_lt_of_le hn (le_ciSup (f := fun k : Fin (N + 1) ↦ F (x k))
    (Set.finite_range _).bddAbove ⟨n, by omega⟩)

/-- **From finite sets to a compact space.** On a nonempty compact separable space `T` there is a
sequence `x` such that for every random function `F` on `T` with continuous paths and an integrable
bound, the expected maximum of `F` over `x 0, …, x N` tends to the expected supremum over `T`. The
sequence does not depend on `F`. For infima apply the result to `-F`. -/
@[blueprint "lem:finite-maxima"
  (title := /-- From finite sets to a compact space -/)
  (statement := /-- Let $T$ be a nonempty compact separable space. There is a sequence $(x_k)$ in $T$ with the following property. If $F(t)$, $t\in T$, are random variables with continuous paths $t\mapsto F(t)$ and $\sup_t|F(t)|\le B$ with $\mathbb EB<\infty$, then $\mathbb E\max_{k\le N}F(x_k)\to\mathbb E\sup_tF(t)$. -/)
  (proof := /-- Take a dense sequence. By \cref{lem:dense-maxima} the maxima converge pointwise, and they are bounded by $B$. Use dominated convergence. -/)
  (latexEnv := "lemma")]
theorem exists_seq_tendsto_integral_iSup (T : Type*) [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace.SeparableSpace T] [Nonempty T] :
    ∃ x : ℕ → T, ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → T → ℝ} {B : Ω → ℝ},
      (∀ ω, Continuous (F ω)) → (∀ t, AEMeasurable (fun ω ↦ F ω t) P) → Integrable B P →
      (∀ ω t, |F ω t| ≤ B ω) →
      Tendsto (fun N ↦ ∫ ω, ⨆ k : Fin (N + 1), F ω (x k) ∂P) atTop (𝓝 (∫ ω, ⨆ t, F ω t ∂P)) := by
  refine ⟨TopologicalSpace.denseSeq T, fun {Ω _ P F B} hF hm hB hFB ↦ ?_⟩
  refine tendsto_integral_of_dominated_convergence B
    (fun N ↦ (AEMeasurable.iSup fun k ↦ hm _).aestronglyMeasurable) hB
    (fun N ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ tendsto_iSup_fin (TopologicalSpace.denseRange_denseSeq T) (hF ω))
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite
    (f := fun k : Fin (N + 1) ↦ F ω (TopologicalSpace.denseSeq T k))
  rw [← hk]
  exact hFB ω _

-- leanbrowse: supporting = norm as a supremum over the unit sphere
/-- The norm of a vector is the supremum of its inner products with unit vectors. In the trivial
space the empty supremum and the norm are both zero. -/
@[blueprint "lem:norm-sphere-sup"
  (title := /-- The norm as a supremum over the sphere -/)
  (statement := /-- In a real inner product space $E$, $\|w\|=\sup_{\|u\|=1}\langle u,w\rangle$, with empty supremum zero. -/)
  (proof := /-- The Cauchy--Schwarz inequality gives one inequality. For the other take $u=w/\|w\|$ if $w\ne0$. -/)
  (latexEnv := "lemma")]
theorem iSup_sphere_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) :
    ⨆ u : Metric.sphere (0 : E) 1, ⟪(u : E), w⟫ = ‖w‖ := by
  have h (u : Metric.sphere (0 : E) 1) : ⟪(u : E), w⟫ ≤ ‖w‖ := by
    simpa using real_inner_le_norm (u : E) w
  refine le_antisymm (Real.iSup_le h (norm_nonneg _)) ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.iSup_const_zero]
  · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    refine le_trans (le_of_eq ?_) (le_ciSup (f := fun u : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), w⟫)
      ⟨‖w‖, forall_mem_range.2 h⟩ ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw']⟩)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

end
