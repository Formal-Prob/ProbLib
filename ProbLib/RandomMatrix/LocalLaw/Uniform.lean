/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.StochasticDomination.Net
import ProbLib.QVE.VerticalGrid
import ProbLib.RandomMatrix.LocalLaw.Bulk

/-!
# The local law in the bulk, uniformly in the spectral parameter

The bounds of `ProbLib.RandomMatrix.LocalLaw.Bulk` hold with overwhelming probability at every single
spectral parameter. Here we show that they hold at all spectral parameters of a bounded domain on one
event. Both sides are Lipschitz in `z` with a constant that is a power of the dimension, so that it
suffices to consider a net whose cardinality is a power of the dimension.

The heights are at most a constant `T` here. For large heights the bounds for one `z` are available
without such a restriction.

## Main statements

* `RandomMatrix.overwhelminglyLikely_forall_norm_greenFunction_sub_solution_le`: the entrywise law.
* `RandomMatrix.overwhelminglyLikely_forall_norm_average_sub_solution_le`: the averaged law.
* `RandomMatrix.exists_forall_localLaw_uniform`: both laws for one matrix, with a threshold for `N` that
  is chosen before the matrix, the set and the weights.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, Green function, net argument
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (norm_greenFunction_sub_solution_sub_le)
open scoped Topology

namespace RandomMatrix

universe u v

/-- The spectral domain above `I` with heights between `N ^ (-1 + γ)` and `T`. -/
private def domain (I : Set ℝ) (N : ℕ) (γ T : ℝ) : Set ℂ :=
  {z | z.re ∈ I ∧ (N : ℝ) ^ (-1 + γ) ≤ z.im ∧ z.im ≤ T}

private theorem im_pos_of_mem_domain {I : Set ℝ} {N : ℕ} {γ T : ℝ} (hN : (1 : ℝ) ≤ N) {z : ℂ}
    (hz : z ∈ domain I N γ T) : 0 < z.im :=
  (Real.rpow_pos_of_pos (by linarith) _).trans_le hz.2.1

private theorem one_le_mul_im_of_mem_domain {I : Set ℝ} {N : ℕ} {γ T : ℝ} (hγ : 0 < γ)
    (hN : (1 : ℝ) ≤ N) {z : ℂ} (hz : z ∈ domain I N γ T) : 1 ≤ N * z.im := by
  have h := mul_le_mul_of_nonneg_left (Real.inv_le_of_rpow_neg_one_add_le hN hγ.le hz.2.1)
    (by linarith : (0 : ℝ) ≤ N)
  rwa [mul_inv_cancel₀ (by linarith)] at h

private theorem abs_mul_im_sub_le {N : ℕ} (z z' : ℂ) : |N * z.im - N * z'.im| ≤ N * ‖z - z'‖ := by
  rw [← mul_sub, abs_mul, Nat.abs_cast, ← Complex.sub_im]
  gcongr
  exact Complex.abs_im_le_norm _

private theorem abs_inv_sub_inv_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |x⁻¹ - y⁻¹| ≤ |x - y| := by
  rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm,
    abs_of_pos (by positivity : 0 < x * y)]
  exact div_le_self (abs_nonneg _) (by nlinarith)

private theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |√x - √y| ≤ |x - y| := by
  have h1 : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have h2 : 1 ≤ √y := Real.one_le_sqrt.2 hy
  have h3 : x - y = (√x - √y) * (√x + √y) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x), Real.sq_sqrt (by linarith : 0 ≤ y)]
  rw [h3, abs_mul, abs_of_pos (by linarith : 0 < √x + √y)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}

/-- The net argument for functions on the spectral domain. -/
private theorem forall_domain_le {size : ι → ℕ} {I : ι → Set ℝ} {γ T R K c : ℝ} (hγ : 0 < γ)
    (hR : 0 ≤ R) (hc : 0 < c) {U : ∀ i, ℂ → Ω i → ℝ} {V : ι → ℂ → ℝ}
    (hD : ∀ i, ∀ z ∈ domain (I i) (size i) γ T, ‖z‖ ≤ R)
    (hU : ∀ i ω, 1 ≤ (size i : ℝ) → ∀ z ∈ domain (I i) (size i) γ T,
      ∀ z' ∈ domain (I i) (size i) γ T, |U i z ω - U i z' ω| ≤ K * (‖z - z'‖ / (z.im * z'.im)))
    (hV : ∀ i, 1 ≤ (size i : ℝ) → ∀ z ∈ domain (I i) (size i) γ T,
      ∀ z' ∈ domain (I i) (size i) γ T, |V i z - V i z'| ≤ size i * ‖z - z'‖)
    (hVc : ∀ i, 1 ≤ (size i : ℝ) → ∀ z ∈ domain (I i) (size i) γ T, c * (size i : ℝ)⁻¹ ≤ V i z)
    (h : StochDominated (fun q : Σ i, domain (I i) (size i) γ T ↦ P q.1) (fun q ↦ size q.1)
      (fun q ↦ U q.1 q.2) fun q _ ↦ V q.1 q.2) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P size fun i ↦
      {ω | ∀ z ∈ domain (I i) (size i) γ T, U i z ω ≤ (size i : ℝ) ^ ε * V i z} := by
  obtain ⟨S, hS, hnet⟩ := Complex.exists_finset_card_le_rpow size (a := 3 + 2) hR (by norm_num) hD
  refine (StochDominated.forall_le_of_net (T := fun i ↦ domain (I i) (size i) γ T)
    (U := fun i z ↦ U i z) (V := fun i z _ ↦ V i z) (L := 3) (b := 2) hS hnet
    (.of_forall ?_) (.of_forall ?_) (.of_forall ?_) h hε).mono fun i ω hω z hz ↦ hω ⟨z, hz⟩
  · filter_upwards [eventually_le_size size (1 ⊔ K)] with i hi ω z z'
    have hN := (le_max_left _ _).trans hi
    have h1 := Real.inv_le_of_rpow_neg_one_add_le hN hγ.le z.property.2.1
    have h2 := Real.inv_le_of_rpow_neg_one_add_le hN hγ.le z'.property.2.1
    have h0 : (0 : ℝ) < size i := by linarith
    have i₁ := im_pos_of_mem_domain hN z.property
    have i₂ := im_pos_of_mem_domain hN z'.property
    calc |U i z ω - U i z' ω| ≤ K * (‖(z : ℂ) - z'‖ / ((z : ℂ).im * (z' : ℂ).im)) :=
          hU i ω hN z z.property z' z'.property
      _ ≤ size i * (‖(z : ℂ) - z'‖ / ((size i : ℝ)⁻¹ * (size i : ℝ)⁻¹)) := by
          gcongr
          exact (le_max_right _ _).trans hi
      _ = (size i : ℝ) ^ (3 : ℝ) * dist z z' := by
          rw [Subtype.dist_eq, dist_eq_norm, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp
  · filter_upwards [eventually_le_size size 1] with i hN ω z z'
    refine (hV i hN z z.property z' z'.property).trans ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    gcongr
    exact Real.self_le_rpow_of_one_le hN (by norm_num)
  · filter_upwards [eventually_le_size size (1 ⊔ c⁻¹)] with i hi ω z
    have hN := (le_max_left _ _).trans hi
    have h0 : (0 : ℝ) < size i := by linarith
    refine le_trans ?_ (hVc i hN z z.property)
    rw [Real.rpow_neg h0.le, Real.rpow_two, sq, mul_inv]
    gcongr
    exact inv_le_of_inv_le₀ hc ((le_max_right _ _).trans hi)

variable {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)]
  {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {I : ι → Set ℝ} {C γ p r δ : ℝ}
  {L : ℕ} {μ : ℕ → ℝ}

variable (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hγ : 0 < γ) (hr : 0 < r)
  (hδ : 0 < δ)
  (hbulk : ∀ i, ∀ τ ∈ I i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L τ)

include hH hr hbulk in
private theorem norm_le_of_mem_domain (T : ℝ) (i : ι) :
    ∀ z ∈ domain (I i) (Fintype.card (n i)) γ T, ‖z‖ ≤ 2 * √C + |T| := by
  intro z hz
  have hre : |z.re| ≤ 2 * √C :=
    (hbulk i _ hz.1).abs_le hr (varianceMatrix_nonneg _ _) (hH i).isFlat.sum_le
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre ?_)
  rw [abs_of_nonneg (le_trans (by positivity) hz.2.1)]
  exact hz.2.2.trans (le_abs_self T)

include hH hγ hr hδ hbulk in
/-- **Entrywise local law, uniformly in the spectral parameter.** Consider Wigner-type matrices with
flat and uniformly primitive variance matrices and uniform relative moment bounds, and sets `I` of
points of the bulk. Then, with overwhelming probability,
`|G k l - m k * δ k l| ≤ N ^ ε * (N * Im z) ^ (-1 / 2)` for all `k, l` and all `z` with `Re z ∈ I` and
`N ^ (-1 + γ) ≤ Im z ≤ T`. If `I` is empty, nothing is claimed. -/
@[blueprint "thm:local-law-bulk-entrywise-uniform"
  (title := /-- Entrywise local law, uniformly in the spectral parameter -/)
  (statement := /-- Let $T\in\mathbb R$ and $r,\delta,\gamma,\varepsilon>0$. Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, and sets $I\subset\mathbb R$ of points in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Then, with overwhelming probability, \cref{def:overwhelming}, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon(N\operatorname{Im}z)^{-1/2}$ for all $k,l$ and all $z$ with $\operatorname{Re}z\in I$ and $N^{-1+\gamma}\le\operatorname{Im}z\le T$. -/)
  (proof := /-- The domain is bounded by \cref{lem:bulk-energy-bound}. On the domain both sides are Lipschitz in $z$ with constants that are powers of $N$, \cref{lem:green-sub-solution-lipschitz}, and the right-hand side is at least a negative power of $N$. Apply \cref{thm:local-law-bulk-entrywise} on a net, \cref{lem:stoch-dominated-net,lem:complex-net-size}, and take the union bound over $k,l$. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_forall_norm_greenFunction_sub_solution_le (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ z : ℂ, z.re ∈ I i →
      (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ T → ∀ k l,
      ‖(greenFunction (H i ω) z -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 z)) k l‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * z.im))⁻¹} := by
  have h1 := forall_domain_le (ι := Σ i, n i × n i) (P := fun q ↦ P q.1)
    (size := fun q ↦ Fintype.card (n q.1)) (I := fun q ↦ I q.1) (T := T) (K := 2)
    (c := (|T| + 1)⁻¹) hγ (by positivity) (by positivity)
    (U := fun q z ω ↦ ‖(greenFunction (H q.1 ω) z -
      diagonal (QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 z)) q.2.1 q.2.2‖)
    (V := fun q z ↦ (√(Fintype.card (n q.1) * z.im))⁻¹)
    (fun q ↦ norm_le_of_mem_domain hH hr hbulk T q.1) (fun q ω hN z hz z' hz' ↦ ?_)
    (fun q hN z hz z' hz' ↦ ?_) (fun q hN z hz ↦ ?_)
    (stochDominated_norm_greenFunction_sub_solution_of_bulk
      (ι := Σ q : Σ i, n i × n i, domain (I q.1) (Fintype.card (n q.1)) γ T)
      (z := fun q ↦ q.2) (fun q ↦ hH q.1.1) hγ hr hδ (fun q ↦ hbulk q.1.1 _ q.2.property.1)
      (fun q ↦ let ⟨_, height, _⟩ := q.2.property; height)
      (fun q ↦ q.1.2.1) fun q ↦ q.1.2.2) hε
  · refine (OverwhelminglyLikely.iInter (κ := fun i ↦ n i × n i) (C := 2) (A := fun i x ↦
      {ω | ∀ z ∈ domain (I i) (Fintype.card (n i)) γ T, ‖(greenFunction (H i ω) z -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 z)) x.1 x.2‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * z.im))⁻¹}) (.of_forall fun i ↦ by
      rw [Real.rpow_two, sq]
      exact_mod_cast (Fintype.card_prod _ _).le) h1).mono fun i ω hω z hI hz hT k l ↦ ?_
    exact Set.mem_iInter.1 hω (k, l) z ⟨hI, hz, hT⟩
  · have i₁ := im_pos_of_mem_domain hN hz
    have i₂ := im_pos_of_mem_domain hN hz'
    exact (abs_norm_sub_norm_le _ _).trans
      (norm_greenFunction_sub_solution_sub_le _ _ ((hH q.1).isWignerType.isHermitian ω) i₁ i₂ _ _)
  · have h1 := one_le_mul_im_of_mem_domain hγ hN hz
    have h2 := one_le_mul_im_of_mem_domain hγ hN hz'
    exact (abs_inv_sub_inv_le (Real.one_le_sqrt.2 h1) (Real.one_le_sqrt.2 h2)).trans
      ((abs_sqrt_sub_sqrt_le h1 h2).trans (abs_mul_im_sub_le z z'))
  · have h1 := one_le_mul_im_of_mem_domain hγ hN hz
    have h2 : √(Fintype.card (n q.1) * z.im) ≤ Fintype.card (n q.1) * z.im :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) (h2.trans ?_)
    rw [mul_comm]
    gcongr
    linarith [hz.2.2, le_abs_self T]

include hH hγ hr hδ hbulk in
/-- **Averaged local law, uniformly in the spectral parameter.** In the situation of
`overwhelminglyLikely_forall_norm_greenFunction_sub_solution_le`, averages of `G k k - m k` with fixed
bounded weights are at most `N ^ ε * (N * Im z)⁻¹` for all `z` of the domain, with overwhelming
probability. -/
@[blueprint "thm:local-law-bulk-averaged-uniform"
  (title := /-- Averaged local law, uniformly in the spectral parameter -/)
  (statement := /-- Let $T\in\mathbb R$ and $r,\delta,\gamma,\varepsilon>0$. Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, sets $I\subset\mathbb R$ of points in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}, and deterministic weights $w$ with $|w_k|\le B$. Then, with overwhelming probability, \cref{def:overwhelming}, $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\le N^\varepsilon(N\operatorname{Im}z)^{-1}$ for all $z$ with $\operatorname{Re}z\in I$ and $N^{-1+\gamma}\le\operatorname{Im}z\le T$. -/)
  (proof := /-- The domain is bounded by \cref{lem:bulk-energy-bound}. Both sides are Lipschitz in $z$ on it with constants that are powers of $N$, \cref{lem:green-sub-solution-lipschitz}. Apply \cref{thm:local-law-bulk-averaged} on a net, \cref{lem:stoch-dominated-net,lem:complex-net-size}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_forall_norm_average_sub_solution_le (T : ℝ) {w : ∀ i, n i → ℂ} {B : ℝ}
    (hw : ∀ i k, ‖w i k‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ z : ℂ, z.re ∈ I i →
      (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ T →
      ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (H i ω) z k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 z k)‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) * z.im)⁻¹} := by
  refine (forall_domain_le (size := fun i ↦ Fintype.card (n i)) (I := I) (T := T) (K := B * 2)
    (c := (|T| + 1)⁻¹) hγ (by positivity) (by positivity)
    (U := fun i z ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (H i ω) z k k -
      QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 z k)‖)
    (V := fun i z ↦ (Fintype.card (n i) * z.im)⁻¹)
    (norm_le_of_mem_domain hH hr hbulk T) (fun i ω hN z hz z' hz' ↦ ?_)
    (fun i hN z hz z' hz' ↦ (abs_inv_sub_inv_le (one_le_mul_im_of_mem_domain hγ hN hz)
      (one_le_mul_im_of_mem_domain hγ hN hz')).trans (abs_mul_im_sub_le z z'))
    (fun i hN z hz ↦ ?_) (stochDominated_norm_average_sub_solution_of_bulk
      (ι := Σ i, domain (I i) (Fintype.card (n i)) γ T)
      (z := fun q ↦ q.2) (fun q ↦ hH q.1) hγ hr hδ (fun q ↦ hbulk q.1 _ q.2.property.1)
        (fun q ↦ let ⟨_, height, _⟩ := q.2.property; height)
      fun q ↦ hw q.1) hε).mono fun i ω hω z hI hz hT ↦ hω z ⟨hI, hz, hT⟩
  · have i₁ := im_pos_of_mem_domain hN hz
    have i₂ := im_pos_of_mem_domain hN hz'
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by linarith), ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    have h1 := norm_greenFunction_sub_solution_sub_le (varianceMatrix (H i) (P i)) 0
      ((hH i).isWignerType.isHermitian ω) i₁ i₂ k k
    simp only [Matrix.sub_apply, diagonal_apply_eq] at h1
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul (hw i k) h1 (norm_nonneg _) ((norm_nonneg _).trans (hw i k))
  · have h1 := one_le_mul_im_of_mem_domain hγ hN hz
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [mul_comm]
    gcongr
    linarith [hz.2.2, le_abs_self T]

end Family

/-- **Uniform local law in the bulk for one matrix.** Let `H` be a Wigner-type matrix of dimension `N` with
a flat and uniformly primitive variance matrix and relative moment bounds, and let `I` be a set of points
of the bulk. Then with probability at least `1 - N ^ (-D)` the entrywise and the averaged local law hold
at all `z` with `Re z ∈ I` and `N ^ (-1 + γ) ≤ Im z ≤ T`. The threshold `N₀` depends only on the constants. -/
@[blueprint "thm:local-law-bulk-uniform"
  (title := /-- Local law in the bulk, uniformly in the spectral parameter -/)
  (statement := /-- For all $C,p,T\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, let $I\subset\mathbb R$ be a set of points in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}, and let $|w_k|\le1$. Then, with probability at least $1-N^{-D}$, for all $z$ with $\operatorname{Re}z\in I$ and $N^{-1+\gamma}\le\operatorname{Im}z\le T$ one has $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, and $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\le N^\varepsilon(N\operatorname{Im}z)^{-1}$. -/)
  (proof := /-- Apply \cref{thm:local-law-bulk-entrywise-uniform,thm:local-law-bulk-averaged-uniform} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_uniform (C p : ℝ) (L : ℕ) (T : ℝ) {r δ γ ε D : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {I : Set ℝ}, (∀ τ ∈ I, QVE.IsBulkPoint (varianceMatrix H P) r δ L τ) →
      ∀ {w : n → ℂ}, (∀ k, ‖w k‖ ≤ 1) →
      P {ω | ∀ z : ℂ, z.re ∈ I → (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ T →
        (∀ k l, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * z.im))⁻¹) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * (Fintype.card n * z.im)⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let ι := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : Set ℝ × (d.n → ℂ) //
    (∀ τ ∈ x.1, QVE.IsBulkPoint (varianceMatrix d.H d.P) r δ L τ) ∧ ∀ k, ‖x.2 k‖ ≤ 1}
  have data := fun i : ι ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hbulkSet, hweight⟩ := data
  have h1 := overwhelminglyLikely_forall_norm_greenFunction_sub_solution_le (ι := ι)
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (I := fun i ↦ i.2.val.1) (fun i ↦ i.1.prop) hγ hr hδ
    hbulkSet T hε
  have h2 := overwhelminglyLikely_forall_norm_average_sub_solution_le (ι := ι)
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (I := fun i ↦ i.2.val.1) (fun i ↦ i.1.prop) hγ hr hδ
    hbulkSet T (w := fun i ↦ i.2.val.2) hweight hε
  obtain ⟨N₀, h⟩ := (h1.inter h2) D hD
  refine ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {I} hI {w} hw ↦ (measure_mono ?_).trans
    (h ⟨⟨n, Ω, P, H, hH⟩, (I, w), hI, hw⟩ hN)⟩
  exact Set.compl_subset_compl.2 fun ω hω z hz hz1 hz2 ↦ ⟨hω.1 z hz hz1 hz2, hω.2 z hz hz1 hz2⟩

end RandomMatrix

end
