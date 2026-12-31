/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ModelRoot
public import ProbLib.QVE.Shape.SmallValues

import Architect
import ProbLib.Analysis.Cubic.MinimumBranchShape
import ProbLib.QVE.Regularity.Extension
import ProbLib.QVE.Shape.Data
import ProbLib.QVE.Shape.EdgeExpansion
import ProbLib.QVE.Shape.MinimumExpansion
import ProbLib.QVE.Shape.Support

/-!
# The shape of the density

The density of states of a bounded solution under uniform primitivity has support
on finitely many disjoint intervals. Small values on the support occur near endpoints
or small interior minima. We combine the expansions there to describe each component
by a multiple of an explicit shape function up to a quadratic error.
All constants depend only on the parameters of the equation.

## Main definitions

* `QVE.HasShapeExpansion`: the density near a point is a multiple of a shape function up to a quadratic error.
* `QVE.IsEdgeGap`: the length of the gap next to an end of the support, with the value `1` for the
  outer ends.

## Main statements

* `QVE.exists_forall_density_shape`: the shape of the density.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6. The proof is different from the one in the paper.
-/

@[expose] public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The functions `v · x` have the shape `Ψ` near the point `τ₀`: for `ω ∈ I` the increment
`v (τ₀ + ω) x - v τ₀ x` is `h x * Ψ ω` up to the error `C * ((v τ₀ x) ^ 2 + (Ψ ω) ^ 2)`. The factor `h x` is between
`C⁻¹` and `C` and does not depend on `ω`. The property is of interest where `v τ₀ x` and `Ψ ω` are small. -/
@[blueprint "def:shape-expansion"
  (title := /-- Expansion with a shape function -/)
  (statement := /-- Let $v_x(\tau)$ be real for $x\in X$ and $\tau\in\mathbb R$, $\tau_0\in\mathbb R$, $I\subseteq\mathbb R$, $\Psi\colon\mathbb R\to\mathbb R$ and $C\ge1$. The functions $v_x$ have the \emph{shape} $\Psi$ at $\tau_0$ on $I$ with constant $C$ if there is $h\colon X\to[C^{-1},C]$ with \[|v_x(\tau_0+\omega)-v_x(\tau_0)-h_x\Psi(\omega)|\le C\bigl(v_x(\tau_0)^2+\Psi(\omega)^2\bigr)\] for all $x\in X$ and $\omega\in I$. -/)]
def HasShapeExpansion {X : Type*} (v : ℝ → X → ℝ) (τ₀ : ℝ) (I : Set ℝ) (Ψ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∃ h : X → ℝ, (∀ x, C⁻¹ ≤ h x ∧ h x ≤ C) ∧ ∀ x, ∀ ω ∈ I,
    |v (τ₀ + ω) x - v τ₀ x - h x * Ψ ω| ≤ C * (v τ₀ x ^ 2 + Ψ ω ^ 2)

/-- The constant in an expansion can be increased. -/
@[blueprint "lem:shape-expansion-mono"
  (title := /-- A larger constant in an expansion -/)
  (statement := /-- If $v$ has the shape $\Psi$ at $\tau_0$ on $I$ with a constant $C>0$, \cref{def:shape-expansion}, and $C\le C^\prime$, then also with the constant $C^\prime$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem HasShapeExpansion.mono {X : Type*} {v : ℝ → X → ℝ} {τ₀ : ℝ} {I : Set ℝ} {Ψ : ℝ → ℝ}
    {C C' : ℝ} (h : HasShapeExpansion v τ₀ I Ψ C) (hC : 0 < C) (hCC : C ≤ C') :
    HasShapeExpansion v τ₀ I Ψ C' := by
  obtain ⟨f, hf, h1⟩ := h
  exact ⟨f, fun x ↦ ⟨(inv_anti₀ hC hCC).trans (hf x).1, (hf x).2.trans hCC⟩,
    fun x ω hω ↦ (h1 x ω hω).trans (by gcongr)⟩

/-- The number `Δ` is the length of the gap of `K` next to the point `e` on the side `-i`, where `i = 1` or
`i = -1`: the points `e - i r` with `0 < r < Δ` are not in `K`, and `e - i Δ` is in `K`. If `K` has no
points on this side of `e`, then `Δ = 1` by convention. -/
@[blueprint "def:edge-gap"
  (title := /-- The gap next to an edge -/)
  (statement := /-- Let $K\subseteq\mathbb R$, $e\in\mathbb R$ and $i\in\{1,-1\}$. A number $\Delta>0$ is the \emph{length of the gap} of $K$ next to $e$ on the side $-i$ if $e-ir\notin K$ for $0<r<\Delta$ and if either $e-i\Delta\in K$, or $\Delta=1$ and $e-ir\notin K$ for all $r>0$. -/)]
structure IsEdgeGap (K : Set ℝ) (e i Δ : ℝ) : Prop where
  /-- The length is positive. -/
  pos : 0 < Δ
  /-- The gap contains no points of the set. -/
  notMem : ∀ r ∈ Ioo 0 Δ, e - i * r ∉ K
  /-- The gap ends at a point of the set, or there are no points on this side. -/
  mem_or : e - i * Δ ∈ K ∨ Δ = 1 ∧ ∀ r, 0 < r → e - i * r ∉ K

/-- The length of a gap is unique. -/
@[blueprint "lem:edge-gap-unique"
  (title := /-- Uniqueness of the gap length -/)
  (statement := /-- The set $K$, the point $e$ and the side determine the length of the gap, \cref{def:edge-gap}. -/)
  (proof := /-- Let $\Delta<\Delta^\prime$ be two lengths. Then $e-i\Delta\notin K$, so $\Delta=1$ and $e-ir\notin K$ for all $r>0$. Hence also $\Delta^\prime=1$, a contradiction. -/)
  (latexEnv := "lemma")]
theorem IsEdgeGap.unique {K : Set ℝ} {e i Δ Δ' : ℝ} (h : IsEdgeGap K e i Δ)
    (h' : IsEdgeGap K e i Δ') : Δ = Δ' := by
  wlog hlt : Δ < Δ' generalizing Δ Δ'
  · exact (not_lt.1 hlt).eq_or_lt.elim Eq.symm fun h1 ↦ (this h' h h1).symm
  obtain ⟨h1, h2⟩ := h.mem_or.resolve_left (h'.notMem Δ ⟨h.pos, hlt⟩)
  exact h1.trans (h'.mem_or.resolve_left (h2 Δ' h'.pos)).1.symm

/-- There is a gap next to each end of an interval of a finite disjoint union. -/
@[blueprint "lem:edge-gap-exists"
  (title := /-- Existence of the gap length -/)
  (statement := /-- Let $K$ be the union of finitely many disjoint intervals $[\alpha,\beta]$. Let $e$ be a point of one of them, $[\alpha_0,\beta_0]$, and $i\in\{1,-1\}$ with $e-ir\notin[\alpha_0,\beta_0]$ for all $r>0$. Then the gap next to $e$ on the side $-i$ has a length, \cref{def:edge-gap}. -/)
  (proof := /-- The union of the other intervals is closed and does not contain $e$. So there is $d>0$ with $e-ir\notin K$ for $0<r<d$. If $\{r>0:e-ir\in K\}$ is not empty, its infimum is attained because $K$ is closed. -/)
  (latexEnv := "lemma")]
private theorem exists_isEdgeGap {K : Set ℝ} {s : Finset (ℝ × ℝ)} (hK : K = ⋃ p ∈ s, Icc p.1 p.2)
    (hs : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2) {p : ℝ × ℝ} (hp : p ∈ s)
    {e i : ℝ} (hi : |i| = 1) (he : e ∈ Icc p.1 p.2) (hei : ∀ r, 0 < r → e - i * r ∉ Icc p.1 p.2) :
    ∃ Δ, IsEdgeGap K e i Δ := by
  classical
  have hKc : IsClosed K := hK ▸ s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc
  have hF : IsClosed (⋃ q ∈ s.erase p, Icc q.1 q.2) :=
    (s.erase p).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc
  have heF : e ∈ (⋃ q ∈ s.erase p, Icc q.1 q.2)ᶜ := fun h ↦ by
    obtain ⟨q, hq, heq⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hs (Finset.mem_of_mem_erase hq) hp (Finset.ne_of_mem_erase hq)) heq he
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl e heF
  have hgap (r : ℝ) (hr : 0 < r) (hrd : r < d) : e - i * r ∉ K := fun h ↦ by
    rw [hK] at h
    obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 h
    refine hball (a := e - i * r) ?_ (mem_iUnion₂.2 ⟨q, Finset.mem_erase.2 ⟨?_, hq⟩, hrq⟩)
    · rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, hi, one_mul,
        abs_of_pos hr]
    · rintro rfl
      exact hei r hr hrq
  by_cases hE : ∀ r, 0 < r → e - i * r ∉ K
  · exact ⟨1, one_pos, fun r hr ↦ hE r hr.1, .inr ⟨rfl, hE⟩⟩
  push Not at hE
  obtain ⟨r₀, hr₀, hr₀K⟩ := hE
  set E := Ici d ∩ (fun r ↦ e - i * r) ⁻¹' K
  have hEb : BddBelow E := ⟨d, fun r hr ↦ hr.1⟩
  have hmem : sInf E ∈ E := (isClosed_Ici.inter (hKc.preimage (by fun_prop))).csInf_mem
    ⟨r₀, not_lt.1 fun h ↦ hgap r₀ hr₀ h hr₀K, hr₀K⟩ hEb
  refine ⟨sInf E, hd.trans_le hmem.1, fun r hr hrK ↦ ?_, .inl hmem.2⟩
  exact (csInf_le hEb ⟨not_lt.1 fun h ↦ hgap r hr.1 h hrK, hrK⟩).not_gt hr.2

/-- The expansion at an edge in terms of `QVE.HasShapeExpansion`. -/
@[blueprint "lem:shape-expansion-edge"
  (title := /-- The expansion at an edge -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $e$ be in the support $K$ of the density of states, \cref{def:density-of-states}, $i\in\{1,-1\}$, and let $\Delta$ be the length of the gap of $K$ next to $e$ on the side $-i$, \cref{def:edge-gap}. Then $v_x=\operatorname{Im}\hat m_x$, \cref{def:qve-extended-solution}, has the shape $\Delta^{1/3}\Psi_{\mathrm{edge}}(|\omega|/\Delta)$, \cref{def:shape-edge}, at $e$ on $\{\omega:i\omega\ge0\}$ with constant $C$, \cref{def:shape-expansion}. -/)
  (proof := /-- This is \cref{thm:density-shape-edge}. For $\omega=0$ it gives $v_x(e)=0$, because $\Psi_{\mathrm{edge}}(0)=0$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_hasShapeExpansion_edge (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e i Δ : ℝ, |i| = 1 → e ∈ (densityOfStates (profileKernel π S) a π).support →
        IsEdgeGap (densityOfStates (profileKernel π S) a π).support e i Δ →
        HasShapeExpansion (fun t x ↦ (extendedSolution (profileKernel π S) a t x).im) e
          {ω | 0 ≤ i * ω} (fun ω ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) C := by
  obtain ⟨C, hC, hedge⟩ := exists_forall_abs_im_sub_shapeEdge_le.{u} M A Φ ρ L
  refine ⟨C, hC, fun {X _ π _ S a} hQ e i Δ hi he hΔ ↦ ?_⟩
  obtain ⟨hf, hfv⟩ := hedge hQ e i Δ hi hΔ.pos he hΔ.notMem hΔ.mem_or
  have h0 (x) : (extendedSolution (profileKernel π S) a e x).im = 0 := by
    simpa [show shapeEdge 0 = 0 by simp [shapeEdge]] using hfv x 0 le_rfl
  refine ⟨_, hf, fun x ω hω ↦ ?_⟩
  have h2 := hfv x (i * ω) hω
  have hii : i * i = 1 := by rw [← abs_mul_abs_self, hi, one_mul]
  have hiω : i * ω = |ω| := (abs_of_nonneg hω).symm.trans (by rw [abs_mul, hi, one_mul])
  rw [← mul_assoc, hii, one_mul, hiω] at h2
  beta_reduce
  rwa [h0, sub_zero, zero_pow two_ne_zero, zero_add]

/-- The trivial expansion for values that are not small. -/
@[blueprint "lem:shape-expansion-large"
  (title := /-- The expansion for large values -/)
  (statement := /-- Let $0\le v\le\Phi$, $0<c\le v_0\le\Phi$ and $\Psi\ge0$. Then $|v-v_0-\Psi|\le\bigl(\frac{\Phi+1}{c^2}+1\bigr)(v_0^2+\Psi^2)$. -/)
  (proof := /-- The left side is at most $\Phi+\Psi\le\Phi+1+\Psi^2$, and $\Phi+1\le\frac{\Phi+1}{c^2}v_0^2$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_sub_le {v v₀ Ψ Φ c : ℝ} (hv : 0 ≤ v) (hv' : v ≤ Φ) (h0 : c ≤ v₀)
    (h0' : v₀ ≤ Φ) (hc : 0 < c) (hΨ : 0 ≤ Ψ) :
    |v - v₀ - Ψ| ≤ ((Φ + 1) / c ^ 2 + 1) * (v₀ ^ 2 + Ψ ^ 2) := by
  have h1 : c ^ 2 ≤ v₀ ^ 2 := by gcongr
  have hΦ : 0 ≤ Φ := hv.trans hv'
  have h2 : Φ + 1 ≤ (Φ + 1) / c ^ 2 * v₀ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  have h3 : 0 ≤ (Φ + 1) / c ^ 2 * Ψ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Ψ - 1), sq_nonneg v₀]

/-- The expansion at every interior local minimum. -/
@[blueprint "lem:shape-expansion-minimum"
  (title := /-- The expansion at a local minimum -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}, $V=\int v_x\,\pi(dx)$, and let $\gamma$ be a local minimum of $V$ in the interior of the support of the density of states, \cref{def:density-of-states}. There is $r\in[C^{-1}V(\gamma),CV(\gamma)]$ such that $v_x$ has the shape $\Psi_r$ of \cref{def:scaled-shape-min} at $\gamma$ on $\mathbb R$ with constant $C$, \cref{def:shape-expansion}. -/)
  (proof := /-- If $V(\gamma)$ is small, use \cref{thm:density-shape-minimum}, which applies by \cref{thm:small-minimum-sigma}. By \cref{prop:qve-bounds}, $r$ is at most a constant times $v_x(\gamma)$, so \cref{lem:minimum-increment-quadratic} gives the quadratic error. Otherwise $v_x(\gamma)$ is bounded below by \cref{prop:qve-bounds}, because $\hat m$ is a bounded solution, \cref{thm:qve-extended-solves}. Then take $h_x=1$ and $r=V(\gamma)$, \cref{lem:shape-expansion-large,lem:scaled-shape-min-lower}. Take the larger constant, \cref{lem:shape-expansion-mono}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_hasShapeExpansion_minimum (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ γ ∈ interior (densityOfStates (profileKernel π S) a π).support,
        IsLocalMin (fun t : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) γ →
        ∃ r, C⁻¹ * ∫ x, (extendedSolution (profileKernel π S) a γ x).im ∂π ≤ r ∧
          r ≤ C * ∫ x, (extendedSolution (profileKernel π S) a γ x).im ∂π ∧
          HasShapeExpansion (fun t x ↦ (extendedSolution (profileKernel π S) a t x).im) γ univ
            (scaledShapeMin r) C := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨ε₂, P, hε₂, -, hσ⟩ := exists_forall_abs_shapeSigma_le_of_mem_smallMinima.{u} M A Φ ρ L
  obtain ⟨ε₃, _, C₃, hε₃, _, hC₃, hmin⟩ :=
    exists_forall_abs_im_sub_scaledShapeMin_mul_le.{u} M A Φ ρ L P
  have hε : 0 < min ε₂ ε₃ := lt_min hε₂ hε₃
  have hC₁0 : 0 < C₁ := by linarith
  have hC₃0 : 0 < C₃ := by linarith
  have hD : 0 ≤ (|Φ| + 1) / (min ε₂ ε₃ / C₁) ^ 2 := by positivity
  set D := (|Φ| + 1) / (min ε₂ ε₃ / C₁) ^ 2
  set F := max 675 (C₃ * C₁)
  set E := 2 * C₃ * F ^ 2
  have hE : 0 ≤ E := by positivity
  refine ⟨C₃ + E + (D + 1), by linarith, fun {X _ π _ S a} hQ γ hγ hloc ↦ ?_⟩
  have hm (t : ℝ) := isBoundedSolution_extendedSolution hQ trivial (z := (t : ℂ)) (by simp)
  have hV : 0 ≤ ∫ x, (extendedSolution (profileKernel π S) a γ x).im ∂π :=
    integral_nonneg (hm γ).im_nonneg
  rcases le_or_gt (∫ x, (extendedSolution (profileKernel π S) a γ x).im ∂π) (min ε₂ ε₃) with h1 | h1
  · obtain ⟨f, r, hf, hr1, hr2, hfv, _⟩ := hmin hQ γ (interior_subset hγ)
      (h1.trans (min_le_right _ _)) (hσ hQ γ ⟨hγ, hloc, h1.trans (min_le_left _ _)⟩)
    have hr := (mul_nonneg (inv_pos.2 hC₃0).le hV).trans hr1
    have hle : C₃ ≤ C₃ + E + (D + 1) := by linarith
    refine ⟨r, (mul_le_mul_of_nonneg_right (inv_anti₀ hC₃0 hle) hV).trans hr1,
      hr2.trans (mul_le_mul_of_nonneg_right hle hV), f,
      fun x ↦ ⟨(inv_anti₀ hC₃0 hle).trans (hf x).1, (hf x).2.trans hle⟩, fun x ω _ ↦ ?_⟩
    have hrv : r ≤ F * (extendedSolution (profileKernel π S) a γ x).im := by
      have hv := (hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm γ) x).2.2.1
      refine (hr2.trans (mul_le_mul_of_nonneg_left hv hC₃0.le)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ((hm γ).im_nonneg x)
    exact (abs_sub_scaledShapeMin_le_of_mul_le hr hrv (le_max_left _ _) hC₃0.le
      (by intro hω; simp [hω]) (hfv x ω)).trans
        (mul_le_mul_of_nonneg_right (show E ≤ C₃ + E + (D + 1) by linarith) (by positivity))
  · have hle (t : ℝ) (x : X) : (extendedSolution (profileKernel π S) a t x).im ≤ |Φ| :=
      (le_abs_self _).trans ((abs_im_le_norm _).trans (((hm t).norm_le x).trans (le_abs_self Φ)))
    refine ⟨_, mul_le_of_le_one_left hV (inv_le_one_of_one_le₀ (by linarith)),
      le_mul_of_one_le_left hV (by linarith), HasShapeExpansion.mono (C := D + 1)
        ⟨fun _ ↦ 1, fun x ↦ ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩, fun x ω _ ↦ ?_⟩
        (by linarith) (by linarith)⟩
    rw [one_mul]
    refine abs_sub_sub_le ((hm _).im_nonneg x) (hle _ x) ?_ (hle γ x) (by positivity)
      (scaledShapeMin_nonneg_and_le hV ω).1
    rw [div_le_iff₀' hC₁0]
    exact h1.le.trans (hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm γ) x).2.2.1

/-- **The shape of the density.** Let the solution of the quadratic vector equation be bounded. Let `K` be the
support of the density of states, `v t x` the imaginary part of the extended solution at the real point `t`, and
`V` its average over `x`. The constant `C` depends only on the parameters.

1. `K` is a subset of `[-C, C]`. It is the union of the disjoint intervals `[p.1, p.2]`, `p ∈ s`. There is at least
  one interval and at most `C`, and the lengths are at least `C⁻¹`.
2. For every `ε > 0` there is a finite set `Γ` of interior local minima of `V` with values at most `ε` that
  describes the set where `V ≤ ε`, see `QVE.IsMinimaCover`. The set `Γ` can be empty.
3. At a left end `p.1`, and at a right end `p.2`, let `Δ` be the length of the gap of `K` next to it, with `Δ = 1` at
  the two outer ends. At this end `v` is zero for every `x`. At the distance `|ω|` from it inside the interval, `v`
  has the shape `Δ ^ (1 / 3) * shapeEdge (|ω| / Δ)`.
4. At every interior local minimum `γ` of `V`, for instance at the points of `Γ`, `v` has the shape
  `scaledShapeMin r` with a number `r` comparable to `V γ`. If `V γ = 0`, this is a cubic root cusp.

The shapes in the last two parts are understood as in `QVE.HasShapeExpansion`, up to a quadratic error. -/
@[blueprint "thm:density-shape"
  (title := /-- The shape of the density -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}, $V=\int v_x\,\pi(dx)$, and let $K$ be the support of the density of states, \cref{def:density-of-states}. \begin{enumerate}\item $K\subseteq[-C,C]$ is the union of at least one and at most $C$ disjoint intervals $[\alpha,\beta]$ with $\beta-\alpha\ge C^{-1}$. \item For every $\varepsilon>0$ there is a finite, possibly empty set $\Gamma$ of interior local minima of $V$ that is a cover of the small values with $\varepsilon$ and $C$, \cref{def:minima-cover}. \item Let $\Delta$ be the length of the gap of $K$ next to one of the ends $\alpha$ or $\beta$, \cref{def:edge-gap}. Then $v_x(\alpha)=v_x(\beta)=0$ for every $x\in X$, and $v$ has the shape $\Delta^{1/3}\Psi_{\mathrm{edge}}(|\omega|/\Delta)$, \cref{def:shape-edge}, at $\alpha$ on $[0,\infty)$ and at $\beta$ on $(-\infty,0]$, respectively, with constant $C$, \cref{def:shape-expansion}. \item At every local minimum $\gamma$ of $V$ in the interior of $K$ there is $r\in[C^{-1}V(\gamma),CV(\gamma)]$ such that $v$ has the shape $\Psi_r$ of \cref{def:scaled-shape-min} at $\gamma$ on $\mathbb R$ with constant $C$. \end{enumerate} -/)
  (proof := /-- The first part is \cref{thm:support-finite-union}, and the support is bounded and not empty by \cref{thm:shape-data-exists}. The second part is \cref{thm:small-density-cover}. The gaps exist by \cref{lem:edge-gap-exists}, and the expansions in the third part are \cref{lem:shape-expansion-edge}. By \cref{thm:support-finite-union}, $V(\alpha)=V(\beta)=0$, so $v_x(\alpha)=v_x(\beta)=0$ by \cref{lem:solution-real-of-average}. The last part is \cref{lem:shape-expansion-minimum}. Take the largest constant, \cref{lem:minima-cover-mono,lem:shape-expansion-mono}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_density_shape (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      let K : Set ℝ := (densityOfStates (profileKernel π S) a π).support
      let v : ℝ → X → ℝ := fun t x ↦ (extendedSolution (profileKernel π S) a t x).im
      let V : ℝ → ℝ := fun t ↦ ∫ x, v t x ∂π
      ∃ s : Finset (ℝ × ℝ),
        (K ⊆ Icc (-C) C ∧ K = ⋃ p ∈ s, Icc p.1 p.2 ∧
          (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
          s.Nonempty ∧ s.card ≤ C ∧ ∀ p ∈ s, p.1 + C⁻¹ ≤ p.2) ∧
        (∀ ε, 0 < ε → ∃ Γ : Finset ℝ, IsMinimaCover K s V Γ ε C) ∧
        (∀ p ∈ s,
          (∃ Δ, IsEdgeGap K p.1 1 Δ ∧
            HasShapeExpansion v p.1 (Ici 0) (fun ω ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) C) ∧
          ∃ Δ, IsEdgeGap K p.2 (-1) Δ ∧
            HasShapeExpansion v p.2 (Iic 0) (fun ω ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) C) ∧
        (∀ p ∈ s, ∀ x, v p.1 x = 0 ∧ v p.2 x = 0) ∧
        ∀ γ ∈ interior K, IsLocalMin V γ → ∃ r, C⁻¹ * V γ ≤ r ∧ r ≤ C * V γ ∧
          HasShapeExpansion v γ univ (scaledShapeMin r) C := by
  obtain ⟨_, C₀, -, hC₀, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨ℓ, N, hℓ, hsupp⟩ := exists_forall_support_eq_biUnion_Icc.{u} M A Φ ρ L
  obtain ⟨C₁, hC₁, hcov⟩ := exists_forall_isMinimaCover.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, hedge⟩ := exists_forall_hasShapeExpansion_edge.{u} M A Φ ρ L
  obtain ⟨C₃, hC₃, hmin⟩ := exists_forall_hasShapeExpansion_minimum.{u} M A Φ ρ L
  have hℓ' : 0 < ℓ⁻¹ := inv_pos.2 hℓ
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  set C := C₀ + C₁ + C₂ + C₃ + ℓ⁻¹ + N
  refine ⟨C, by linarith, ?_⟩
  intro X _ π _ S a hQ K v V
  have h := hd hQ
  obtain ⟨s, hcard, hlen, hdisj, hK, hends⟩ := hsupp hQ
  refine ⟨s, ⟨h.support_subset.trans (Icc_subset_Icc (by linarith) (by linarith)), hK, hdisj, ?_,
    (Nat.cast_le.2 hcard).trans (by linarith), fun p hps ↦ ?_⟩, fun ε hε ↦ ?_, fun p hps ↦ ?_,
    fun p hps x ↦ ⟨im_extendedSolution_eq_zero hQ (hends p hps).1 x,
      im_extendedSolution_eq_zero hQ (hends p hps).2.2.1 x⟩, fun γ hγ hloc ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h.support_nonempty
    rw [hK] at ht
    exact ⟨_, (mem_iUnion₂.1 ht).choose_spec.choose⟩
  · linarith [hlen p hps, inv_le_of_inv_le₀ hℓ (show ℓ⁻¹ ≤ C by linarith)]
  · obtain ⟨Γ, hΓ⟩ := hcov hQ s hK (fun p hps ↦
      have h4 := hends p hps
      ⟨h4.1, h4.2.1.ne', h4.2.2.1, h4.2.2.2.ne⟩) ε hε
    exact ⟨Γ, hΓ.mono hε.le (by linarith) (by linarith)⟩
  · have h4 : p.1 ≤ p.2 := by linarith [hlen p hps]
    have hside {e i : ℝ} {I : Set ℝ} (hI : {ω | 0 ≤ i * ω} = I) (hi : |i| = 1)
        (he : e ∈ Icc p.1 p.2) (hout : ∀ r, 0 < r → e - i * r ∉ Icc p.1 p.2) :
        ∃ Δ, IsEdgeGap K e i Δ ∧
        HasShapeExpansion v e I (fun ω ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) C := by
      subst hI
      obtain ⟨Δ, hΔ⟩ := exists_isEdgeGap hK hdisj hps hi he hout
      exact ⟨Δ, hΔ, (hedge hQ e i Δ hi (hK ▸ mem_iUnion₂.2 ⟨p, hps, he⟩) hΔ).mono
        (by linarith) (by linarith)⟩
    constructor
    · exact hside (by ext; simp) abs_one (left_mem_Icc.2 h4) fun r hr h5 ↦ by linarith [h5.1]
    · exact hside (by ext; simp) (by simp) (right_mem_Icc.2 h4) fun r hr h5 ↦ by linarith [h5.2]
  · obtain ⟨r, hr1, hr2, hr⟩ := hmin hQ γ hγ hloc
    have hV : 0 ≤ V γ := h.nonneg γ (by simp)
    have h5 : 0 < C₃ := by linarith
    exact ⟨r, le_trans (by gcongr; linarith) hr1, hr2.trans (by gcongr; linarith),
      hr.mono h5 (by linarith)⟩

end QVE

end
