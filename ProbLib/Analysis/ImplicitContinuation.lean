/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic

import Architect
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuation of implicit functions under a priori bounds

The implicit function theorem solves `F (z, g) = 0` for `g` near one zero `(z₀, g₀)`, in a
neighbourhood of `z₀` whose size depends on the second derivatives of `F`. We show that the solution
exists on a given connected open set `D`, if every solution over `D` in a ball around `g₀` satisfies
an a priori bound that keeps it away from the boundary of the ball, and if the linearised equation
has an a priori bound at these solutions. No smallness of the second derivative is needed.

## Main statements

* `exists_differentiableOn_implicit_of_forall_norm_le`: the continuation.

## Tags

implicit function theorem, continuity method, a priori bound
-/

public section

open Filter Set
open scoped Topology

variable {𝕜 E B : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- An operator near an invertible operator with a bound for the inverse is invertible. -/
@[blueprint "lem:unit-of-close-lower-bound"
  (title := /-- Invertibility of nearby operators -/)
  (statement := /-- Let $T,T'$ be bounded operators on a Banach space, let $T$ be invertible, $K>0$ and $\|h\|\le K\|Th\|$ for all $h$. If $\|T'-T\|<1/K$, then $T'$ is invertible. -/)
  (proof := /-- $\|T^{-1}\|\le K$, and $T'=T(1+T^{-1}(T'-T))$. -/)
  (latexEnv := "lemma")]
private theorem isUnit_of_norm_sub_lt [CompleteSpace B] {T T' : B →L[𝕜] B} (hT : IsUnit T) {K : ℝ}
    (hK : 0 < K) (h : ∀ x, ‖x‖ ≤ K * ‖T x‖) (hd : ‖T' - T‖ < K⁻¹) : IsUnit T' := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (B →L[𝕜] B) := ⟨fun S S' ↦ ContinuousLinearMap.ext fun x ↦
      Subsingleton.elim _ _⟩
    exact isUnit_of_subsingleton T'
  · obtain ⟨u, rfl⟩ := hT
    have h₁ : ‖(↑u⁻¹ : B →L[𝕜] B)‖ ≤ K := ContinuousLinearMap.opNorm_le_bound _ hK.le fun x ↦ by
      refine (h _).trans_eq ?_
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    exact ⟨u.ofNearby T' (hd.trans_le (inv_anti₀ (Units.norm_pos u⁻¹) h₁)), rfl⟩

/-- The implicit function theorem at a zero with invertible partial derivative. -/
@[blueprint "lem:local-implicit-family"
  (title := /-- Local solutions -/)
  (statement := /-- Let $E,B$ be Banach spaces, $F\colon E\times B\to B$ continuously differentiable, $F(z,g)=0$, and let $\partial_gF(z,g)$ be invertible. There is $\varphi\colon E\to B$, differentiable at $z$, with $\varphi(z)=g$, $F(w,\varphi(w))=0$ and $\partial_gF(w,\varphi(w))$ invertible for all $w$ near $z$. -/)
  (proof := /-- This is the implicit function theorem. The invertible operators form an open set. -/)
  (latexEnv := "lemma")]
private theorem exists_local_implicit [CompleteSpace E] [CompleteSpace B] {F : E × B → B}
    (hF : ContDiff 𝕜 1 F) {z : E} {g : B} (h0 : F (z, g) = 0)
    (hu : IsUnit (fderiv 𝕜 F (z, g) ∘L .inr 𝕜 E B)) :
    ∃ φ : E → B, DifferentiableAt 𝕜 φ z ∧ φ z = g ∧
      ∀ᶠ w in 𝓝 z, F (w, φ w) = 0 ∧ IsUnit (fderiv 𝕜 F (w, φ w) ∘L .inr 𝕜 E B) := by
  have hi : (fderiv 𝕜 F (z, g) ∘L .inr 𝕜 E B).IsInvertible :=
    .of_isHomeomorph (by
      obtain ⟨u, hu⟩ := hu
      rw [← hu]
      exact (ContinuousLinearEquiv.unitsEquiv 𝕜 B u).toHomeomorph.isHomeomorph)
  have hc : ContDiffAt 𝕜 1 F (z, g) := hF.contDiffAt
  have hd := (hc.contDiffAt_implicitFunction one_ne_zero hi).differentiableAt one_ne_zero
  have hs : hc.implicitFunction one_ne_zero hi z = g :=
    hc.implicitFunction_apply_self one_ne_zero hi
  refine ⟨hc.implicitFunction one_ne_zero hi, hd, hs, ?_⟩
  have hcont : Continuous fun p : E × B ↦ fderiv 𝕜 F p ∘L .inr 𝕜 E B :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have h₂ : ContinuousAt (fun w ↦ fderiv 𝕜 F (w, hc.implicitFunction one_ne_zero hi w) ∘L
      .inr 𝕜 E B) z :=
    hcont.continuousAt.comp (continuousAt_id.prodMk hd.continuousAt)
  filter_upwards [hc.eventually_apply_implicitFunction one_ne_zero hi,
    h₂.eventually_mem (Units.isOpen.mem_nhds (by rw [hs]; exact hu))] with w h₁ h₃
  exact ⟨h₁.trans h0, h₃⟩

/-- **Continuation of an implicit function under a priori bounds.** Let `F (z₀, g₀) = 0` with
bijective derivative in the second variable. Suppose that all zeros `(z, g)` with `z ∈ D` and
`‖g - g₀‖ ≤ ρ` satisfy the strict bound `‖g - g₀‖ < ρ`, that they depend on `z` in a Lipschitz way,
and that the derivative in the second variable is bounded below there. Then there is a
differentiable solution on the whole of `D`. By the second assumption it is the only solution with
values in the ball. -/
@[blueprint "thm:implicit-continuation"
  (title := /-- Continuation of an implicit function -/)
  (statement := /-- Let $E,B$ be Banach spaces over $\mathbb R$ or $\mathbb C$, $F\colon E\times B\to B$ continuously differentiable, $D\subseteq E$ open and connected, $z_0\in D$, $F(z_0,g_0)=0$, and let $\partial_gF(z_0,g_0)$ be bijective. Let $\varrho\ge0$ and $K\in\mathbb R$, and let $Z$ be the set of all $(z,g)$ with $z\in D$, $\|g-g_0\|\le\varrho$ and $F(z,g)=0$. Suppose that for all $(z,g),(z',g')\in Z$ and $h\in B$: $\|g-g_0\|<\varrho$, $\|g-g'\|\le K\|z-z'\|$ and $\|h\|\le K\|\partial_gF(z,g)h\|$. Then there is a differentiable $G\colon D\to B$ with $F(z,G(z))=0$ and $\|G(z)-g_0\|<\varrho$ for all $z\in D$. -/)
  (proof := /-- Let $D_0$ be the set of $z\in D$ for which there is $(z,g)\in Z$ with $\partial_gF(z,g)$ invertible. It is open by \cref{lem:local-implicit-family} and the first assumption. If $z_n\in D_0$ converge to $z\in D$, then the corresponding $g_n$ form a Cauchy sequence by the second assumption, and the limit $g$ satisfies $(z,g)\in Z$. By \cref{lem:unit-of-close-lower-bound} the operator $\partial_gF(z,g)$ is invertible. So $D_0=D$. The solutions are unique by the second assumption, hence near each point they agree with the local solution of \cref{lem:local-implicit-family}, which is differentiable. -/)
  (latexEnv := "theorem")]
theorem exists_differentiableOn_implicit_of_forall_norm_le [CompleteSpace E] [CompleteSpace B]
    {F : E × B → B} (hF : ContDiff 𝕜 1 F) {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z₀ : E} (hz₀ : z₀ ∈ D) {g₀ : B} (h0 : F (z₀, g₀) = 0)
    (hu : Function.Bijective fun h ↦ fderiv 𝕜 F (z₀, g₀) (0, h)) {ρ K : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : ∀ z ∈ D, ∀ g, F (z, g) = 0 → ‖g - g₀‖ ≤ ρ → ‖g - g₀‖ < ρ)
    (h₂ : ∀ z ∈ D, ∀ z' ∈ D, ∀ g g', F (z, g) = 0 → F (z', g') = 0 → ‖g - g₀‖ ≤ ρ →
      ‖g' - g₀‖ ≤ ρ → ‖g - g'‖ ≤ K * ‖z - z'‖)
    (h₃ : ∀ z ∈ D, ∀ g, F (z, g) = 0 → ‖g - g₀‖ ≤ ρ → ∀ h, ‖h‖ ≤ K * ‖fderiv 𝕜 F (z, g) (0, h)‖) :
    ∃ G : E → B, DifferentiableOn 𝕜 G D ∧ ∀ z ∈ D, F (z, G z) = 0 ∧ ‖G z - g₀‖ < ρ := by
  let P (z : E) (g : B) : Prop :=
    F (z, g) = 0 ∧ ‖g - g₀‖ ≤ ρ ∧ IsUnit (fderiv 𝕜 F (z, g) ∘L .inr 𝕜 E B)
  have hloc {z : E} (hz : z ∈ D) {g : B} (h : P z g) :
      ∃ φ : E → B, DifferentiableAt 𝕜 φ z ∧ φ z = g ∧ ∀ᶠ w in 𝓝 z, w ∈ D ∧ P w (φ w) := by
    obtain ⟨φ, hd, hφ, he⟩ := exists_local_implicit hF h.1 h.2.2
    have hn : ∀ᶠ w in 𝓝 z, ‖φ w - g₀‖ < ρ :=
      (hd.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (by simpa only [Pi.sub_apply, hφ] using h₁ z hz g h.1 h.2.1)
    refine ⟨φ, hd, hφ, ?_⟩
    filter_upwards [he, hn, hD.mem_nhds hz] with w a₁ a₂ a₃ using ⟨a₃, a₁.1, a₂.le, a₁.2⟩
  have hall : D ⊆ {z | z ∈ D ∧ ∃ g, P z g} := by
    refine hDc.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 fun z ⟨hz, g, hg⟩ ↦ ?_)
      ⟨z₀, hz₀, hz₀, g₀, h0, by simpa using hρ, ContinuousLinearMap.isUnit_iff_bijective.2 hu⟩
      fun z ⟨hz, hzD⟩ ↦ ⟨hzD, ?_⟩
    · obtain ⟨φ, -, -, he⟩ := hloc hz hg
      filter_upwards [he] with w hw using ⟨hw.1, _, hw.2⟩
    obtain ⟨s, hs, hsz⟩ := mem_closure_iff_seq_limit.1 hz
    choose hsD γ hγ using hs
    have hK : 0 < max K 1 := lt_max_of_lt_right one_pos
    have hcau : CauchySeq γ := by
      refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hsz.cauchySeq (ε / max K 1) (by positivity)
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have a₁ := hN i hi j hj
      rw [dist_eq_norm, lt_div_iff₀ hK] at a₁
      rw [dist_eq_norm]
      refine (h₂ _ (hsD i) _ (hsD j) _ _ (hγ i).1 (hγ j).1 (hγ i).2.1 (hγ j).2.1).trans_lt
        (lt_of_le_of_lt ?_ a₁)
      rw [mul_comm]
      gcongr
      exact le_max_left _ _
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
    have hpair : Tendsto (fun i ↦ (s i, γ i)) atTop (𝓝 (z, g)) := hsz.prodMk_nhds hg
    have hz0 : F (z, g) = 0 := tendsto_nhds_unique ((hF.continuous.tendsto _).comp hpair)
      (tendsto_const_nhds.congr fun i ↦ (hγ i).1.symm)
    refine ⟨g, hz0, le_of_tendsto (hg.sub_const g₀).norm (.of_forall fun i ↦ (hγ i).2.1), ?_⟩
    have hA : Tendsto (fun i ↦ fderiv 𝕜 F (s i, γ i) ∘L .inr 𝕜 E B) atTop
        (𝓝 (fderiv 𝕜 F (z, g) ∘L .inr 𝕜 E B)) :=
      (((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const).tendsto _).comp hpair
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 hA (max K 1)⁻¹ (by positivity)).exists
    refine isUnit_of_norm_sub_lt (hγ i).2.2 hK (fun x ↦ ?_)
      (by rwa [dist_comm, dist_eq_norm] at hi)
    refine (h₃ _ (hsD i) _ (hγ i).1 (hγ i).2.1 x).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    gcongr
    exact le_max_left _ _
  classical
  let G : E → B := fun z ↦ if h : ∃ g, P z g then h.choose else 0
  have hG {z : E} (hz : z ∈ D) : P z (G z) := by
    have h := (hall hz).2
    simp only [G, dite_eq_left h]
    exact h.choose_spec
  refine ⟨G, fun z hz ↦ ?_, fun z hz ↦ ⟨(hG hz).1, h₁ z hz _ (hG hz).1 (hG hz).2.1⟩⟩
  obtain ⟨φ, hd, -, he⟩ := hloc hz (hG hz)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [he] with w hw
  have := h₂ w hw.1 w hw.1 _ _ (hG hw.1).1 hw.2.1 (hG hw.1).2.1 hw.2.2.1
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this

end
