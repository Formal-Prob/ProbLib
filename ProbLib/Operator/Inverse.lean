/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Architect
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Inverse of a unitary minus a symmetric operator

Let `U` be unitary and `T` symmetric with a unit eigenvector `f`, `T f = r f`, and a gap `g` on the
complement of `f`. Then `U - T` is invertible and the inverse has norm at most
`10 / (g * |1 - r ⟪f, U f⟫|)`.

## Main statements

* `ContinuousLinearMap.isUnit_unitary_sub_and_norm_inverse_le`: this bound.

## Implementation notes

This is Lemma 5.10 of the reference. There the gap is that of `|T|`, which does not make `+‖T‖` an
eigenvalue; here the eigenvector is a hypothesis. Compactness is not needed.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The scalar inequality behind the inverse bound. -/
@[blueprint "lem:unitary-inverse-scalar"
  (title := /-- Scalar inequality -/)
  (statement := /-- Let $0\le g\le1$, $0\le\theta\le2$, $a\ge0$, $a^2+b^2=1$ and $d^2\le2\theta$. If $s\ge gb^2/2$ and $s\ge a\theta-db$, then $s\ge g\theta/10$. -/)
  (proof := /-- If $b^2\ge\theta/5$ use the first bound. Otherwise $a\ge0.77$ and $db\le0.64\,\theta$, and the second bound gives $s\ge0.13\,\theta$. -/)
  (latexEnv := "lemma")]
private theorem gap_mul_le_of_regimes {g θ a b d s : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 2) (ha : 0 ≤ a) (hab : a ^ 2 + b ^ 2 = 1)
    (hd' : d ^ 2 ≤ 2 * θ) (h₁ : g * b ^ 2 / 2 ≤ s) (h₂ : a * θ - d * b ≤ s) :
    g * θ / 10 ≤ s := by
  rcases le_total (θ / 5) (b ^ 2) with h | h
  · nlinarith
  have h₃ : 0.77 ≤ a := by
    refine abs_le_of_sq_le_sq' ?_ ha |>.2
    nlinarith
  have h₄ : d * b ≤ 0.64 * θ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul hd' h (sq_nonneg b) (by positivity)
    nlinarith [sq_nonneg θ]
  nlinarith [mul_le_mul_of_nonneg_right h₃ hθ, mul_le_mul_of_nonneg_right hg' hθ]

/-- Orthogonal splitting along a unit vector. -/
@[blueprint "lem:unit-vector-splitting"
  (title := /-- Splitting along a unit vector -/)
  (statement := /-- If $\|f\|=1$, then $w-\langle f,w\rangle f\perp f$ and $|\langle f,w\rangle|^2+\|w-\langle f,w\rangle f\|^2=\|w\|^2$. -/)
  (proof := /-- Pythagoras. -/)
  (latexEnv := "lemma")]
private theorem norm_sq_add_norm_sq {f : E} (hf : ‖f‖ = 1) (w : E) :
    ⟪f, w - ⟪f, w⟫_𝕜 • f⟫_𝕜 = 0 ∧ ‖⟪f, w⟫_𝕜‖ ^ 2 + ‖w - ⟪f, w⟫_𝕜 • f‖ ^ 2 = ‖w‖ ^ 2 := by
  have h₀ : ⟪f, w - ⟪f, w⟫_𝕜 • f⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
    simp
  refine ⟨h₀, ?_⟩
  have h := norm_add_sq (𝕜 := 𝕜) (⟪f, w⟫_𝕜 • f) (w - ⟪f, w⟫_𝕜 • f)
  rw [add_sub_cancel, inner_smul_left, h₀, norm_smul, hf] at h
  simpa using h.symm

variable [CompleteSpace E] {T U : E →L[𝕜] E} {f : E} {r g : ℝ}

/-- Lower bound for `U - T` from testing with `U f`. -/
@[blueprint "lem:unitary-test-vector"
  (title := /-- Testing with the image of the eigenvector -/)
  (statement := /-- Let $U$ be unitary, $\|f\|=1$ and $Tw=arf+z$, where $a=\langle f,w\rangle$, $r\in\mathbb R$ and $z\perp f$. With $c=\langle f,Uf\rangle$, $\|(U-T)w\|\ge|a|\,|1-rc|-\|Uf-cf\|\,\|z\|$. -/)
  (proof := /-- $\langle Uf,(U-T)w\rangle=a(1-r\bar c)-\langle Uf-cf,z\rangle$, and $\|Uf\|=1$. -/)
  (latexEnv := "lemma")]
private theorem sub_le_norm_unitary_sub_apply (hU : U ∈ unitary (E →L[𝕜] E)) (hf : ‖f‖ = 1)
    {w z : E} (hz : ⟪f, z⟫_𝕜 = 0) (hw : T w = (⟪f, w⟫_𝕜 * r) • f + z) :
    ‖⟪f, w⟫_𝕜‖ * ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ - ‖U f - ⟪f, U f⟫_𝕜 • f‖ * ‖z‖ ≤ ‖(U - T) w‖ := by
  set c := ⟪f, U f⟫_𝕜 with hc
  have h₁ : ⟪U f, (U - T) w⟫_𝕜 =
      ⟪f, w⟫_𝕜 * (1 - r * starRingEnd 𝕜 c) - ⟪U f - c • f, z⟫_𝕜 := by
    have e₁ : ⟪U f, U w⟫_𝕜 = ⟪f, w⟫_𝕜 := inner_map_map_of_mem_unitary hU f w
    have e₂ : ⟪U f, z⟫_𝕜 = ⟪U f - c • f, z⟫_𝕜 := by
      rw [inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero]
    rw [sub_apply, inner_sub_right, e₁, hw, inner_add_right, inner_smul_right, e₂, hc,
      inner_conj_symm]
    ring
  have h₂ : ‖1 - (r : 𝕜) * starRingEnd 𝕜 c‖ = ‖1 - (r : 𝕜) * c‖ := by
    rw [← RCLike.norm_conj]
    simp
  have h₃ : ‖⟪U f, (U - T) w⟫_𝕜‖ ≤ ‖(U - T) w‖ := by
    simpa [norm_map_of_mem_unitary hU, hf] using norm_inner_le_norm (𝕜 := 𝕜) (U f) ((U - T) w)
  have h₄ := norm_inner_le_norm (𝕜 := 𝕜) (U f - c • f) z
  have h₅ := norm_sub_norm_le (⟪f, w⟫_𝕜 * (1 - (r : 𝕜) * starRingEnd 𝕜 c)) ⟪U f - c • f, z⟫_𝕜
  rw [h₁] at h₃
  rw [norm_mul, h₂] at h₅
  linarith

/-- The lower bound for unit vectors. -/
@[blueprint "lem:unitary-lower-bound-unit"
  (title := /-- Lower bound on unit vectors -/)
  (statement := /-- Let $U$ be unitary and $T$ bounded and symmetric on a Hilbert space, $\|f\|=1$, $Tf=rf$ with $r\in[-1,1]$, and $\|Tu\|\le(1-g)\|u\|$ for $u\perp f$ with $0\le g\le1$. Then $\|(U-T)w\|\ge\frac{g}{10}\,|1-r\langle f,Uf\rangle|$ for every unit vector $w$. -/)
  (proof := /-- Split $w=af+p$ and $Uf=cf+q$ by \cref{lem:unit-vector-splitting}. Then $\|Tw\|^2\le1-g\|p\|^2$ gives $\|(U-T)w\|\ge g\|p\|^2/2$. By \cref{lem:unitary-test-vector}, $\|(U-T)w\|\ge|a|\theta-\|q\|\|p\|$, where $\theta=|1-r\langle f,Uf\rangle|$ and $\|q\|^2=1-|c|^2\le2\theta$. Conclude by \cref{lem:unitary-inverse-scalar}. -/)
  (latexEnv := "lemma")]
private theorem le_norm_unitary_sub_apply_of_norm_eq_one (hU : U ∈ unitary (E →L[𝕜] E))
    (hT : T.IsSymmetric) (hf : ‖f‖ = 1) (hTf : T f = (r : 𝕜) • f) (hr : |r| ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ 1) (hgap : ∀ u, ⟪f, u⟫_𝕜 = 0 → ‖T u‖ ≤ (1 - g) * ‖u‖) {w : E} (hw : ‖w‖ = 1) :
    g * ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ / 10 ≤ ‖(U - T) w‖ := by
  obtain ⟨hp, hpw⟩ := norm_sq_add_norm_sq (𝕜 := 𝕜) hf w
  obtain ⟨hq, hqU⟩ := norm_sq_add_norm_sq (𝕜 := 𝕜) hf (U f)
  set a := ⟪f, w⟫_𝕜
  set p := w - a • f with hpdef
  set c := ⟪f, U f⟫_𝕜 with hc
  set q := U f - c • f with hqdef
  have hUn (x : E) : ‖U x‖ = ‖x‖ := norm_map_of_mem_unitary hU x
  have hTp : ⟪f, T p⟫_𝕜 = 0 := by
    rw [← coe_coe, ← hT f p, coe_coe, hTf, inner_smul_left, hp, mul_zero]
  have hwT : T w = (a * r) • f + T p := by
    rw [hpdef, map_sub, map_smul, hTf, smul_smul]; abel
  have hTp' := hgap p hp
  have hr' : ‖(r : 𝕜)‖ ≤ 1 := by simpa using hr
  rw [hUn, hf, one_pow] at hqU
  rw [hw, one_pow] at hpw
  have hc₁ : ‖c‖ ≤ 1 := by nlinarith [sq_nonneg ‖q‖, norm_nonneg c]
  have hrc : ‖(r : 𝕜) * c‖ ≤ ‖c‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hr'
  have hθc : 1 - ‖c‖ ≤ ‖1 - (r : 𝕜) * c‖ := by
    have := norm_sub_norm_le (1 : 𝕜) ((r : 𝕜) * c)
    rw [norm_one] at this
    linarith
  refine gap_mul_le_of_regimes (d := ‖q‖) (b := ‖p‖) hg hg' (norm_nonneg _) ?_ (norm_nonneg a) hpw
    (by nlinarith [norm_nonneg c]) ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  · have h₁ : ‖T w‖ ^ 2 ≤ 1 - g * ‖p‖ ^ 2 := by
      have h := norm_add_sq (𝕜 := 𝕜) ((a * r) • f) (T p)
      rw [inner_smul_left, hTp, mul_zero, map_zero, mul_zero, add_zero, ← hwT, norm_smul, hf,
        mul_one, norm_mul] at h
      have h₂ : ‖a‖ * ‖(r : 𝕜)‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg _) hr'
      have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
      have h₄ := pow_le_pow_left₀ (norm_nonneg _) hTp' 2
      have h₅ : (1 - g) ^ 2 ≤ 1 - g := by nlinarith
      have h₆ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg ‖p‖)
      nlinarith
    have h₂ := norm_sub_norm_le (U w) (T w)
    rw [hUn, hw, ← sub_apply] at h₂
    nlinarith [sq_nonneg (‖T w‖ - 1)]
  · refine le_trans (sub_le_sub_left ?_ _) (sub_le_norm_unitary_sub_apply hU hf hTp hwT)
    gcongr
    exact hTp'.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))

/-- Lower bound for `U - T`, where `U` is unitary and `T` is symmetric with a unit eigenvector `f`
and a gap `g` on its complement. No compactness is assumed. -/
@[blueprint "prop:unitary-lower-bound"
  (title := /-- Lower bound for a unitary minus a symmetric operator -/)
  (statement := /-- Let $U$ be unitary and $T$ bounded and symmetric on a Hilbert space, $\|f\|=1$, $Tf=rf$ with $r\in[-1,1]$, and $\|Tu\|\le(1-g)\|u\|$ for $u\perp f$ with $0\le g\le1$. Then $\|(U-T)w\|\ge\frac{g}{10}\,|1-r\langle f,Uf\rangle|\,\|w\|$ for all $w$. -/)
  (proof := /-- Scale \cref{lem:unitary-lower-bound-unit}. -/)
  (latexEnv := "proposition")]
theorem le_norm_unitary_sub_apply (hU : U ∈ unitary (E →L[𝕜] E))
    (hT : T.IsSymmetric) (hf : ‖f‖ = 1) (hTf : T f = (r : 𝕜) • f) (hr : |r| ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ 1) (hgap : ∀ u, ⟪f, u⟫_𝕜 = 0 → ‖T u‖ ≤ (1 - g) * ‖u‖) (w : E) :
    g * ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ / 10 * ‖w‖ ≤ ‖(U - T) w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := le_norm_unitary_sub_apply_of_norm_eq_one hU hT hf hTf hr hg hg' hgap
    (w := ((‖w‖⁻¹ : ℝ) : 𝕜) • w) (by simp [norm_smul, hw'.ne'])
  rwa [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hw'), inv_mul_eq_div,
    le_div_iff₀ hw'] at h

/-- A unitary operator minus a symmetric operator with a gap is invertible, with an explicit bound
for the inverse. The hypotheses imply `‖T‖ ≤ 1`. The constant `10` is not sharp. -/
@[blueprint "thm:unitary-inverse"
  (title := /-- Inverse of a unitary minus a symmetric operator -/)
  (statement := /-- Let $U$ be unitary and $T$ bounded and symmetric on a Hilbert space, $\|f\|=1$, $Tf=rf$ with $r\in[-1,1]$, and $\|Tu\|\le(1-g)\|u\|$ for $u\perp f$ with $0<g\le1$. If $r\langle f,Uf\rangle\ne1$, then $U-T$ is invertible and $\|(U-T)^{-1}\|\le\dfrac{10}{g\,|1-r\langle f,Uf\rangle|}$. -/)
  (proof := /-- By \cref{prop:unitary-lower-bound}, $U-T$ is bounded below. The same bound for the adjoint $U^*-T$ shows that the range is dense, so $U-T$ is bijective. -/)
  (latexEnv := "theorem")]
theorem isUnit_unitary_sub_and_norm_inverse_le (hU : U ∈ unitary (E →L[𝕜] E))
    (hT : T.IsSymmetric) (hf : ‖f‖ = 1) (hTf : T f = (r : 𝕜) • f) (hr : |r| ≤ 1) (hg : 0 < g)
    (hg' : g ≤ 1) (hgap : ∀ u, ⟪f, u⟫_𝕜 = 0 → ‖T u‖ ≤ (1 - g) * ‖u‖)
    (hne : (r : 𝕜) * ⟪f, U f⟫_𝕜 ≠ 1) :
    IsUnit (U - T) ∧
      ‖Ring.inverse (U - T)‖ ≤ 10 / (g * ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖) := by
  have hθ : 0 < ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hlow := le_norm_unitary_sub_apply hU hT hf hTf hr hg.le hg' hgap
  have hunit : IsUnit (U - T) := by
    rw [isUnit_iff_bijective, bijective_iff_dense_range_and_antilipschitz]
    constructor
    · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro v hv
      have hstar : ⟪f, (star U) f⟫_𝕜 = starRingEnd 𝕜 ⟪f, U f⟫_𝕜 := by
        rw [star_eq_adjoint, adjoint_inner_right, inner_conj_symm]
      have h₁ := le_norm_unitary_sub_apply (Unitary.star_mem hU) hT hf hTf hr hg.le hg' hgap v
      have h₂ : (star U - T) v = 0 := by
        refine ext_inner_left 𝕜 fun x ↦ ?_
        have h := hv ((U - T) x) ⟨x, rfl⟩
        rw [inner_zero_right, ← h, sub_apply, sub_apply, inner_sub_left, inner_sub_right,
          star_eq_adjoint, adjoint_inner_right]
        congr 1
        exact (hT x v).symm
      rw [hstar, h₂, norm_zero, show ‖1 - (r : 𝕜) * starRingEnd 𝕜 ⟪f, U f⟫_𝕜‖ =
        ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ by rw [← RCLike.norm_conj]; simp] at h₁
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h₁ (by positivity))
    · refine ⟨Real.toNNReal (g * ‖1 - (r : 𝕜) * ⟪f, U f⟫_𝕜‖ / 10)⁻¹,
        antilipschitz_of_bound _ fun x ↦ ?_⟩
      rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
        mul_comm]
      exact hlow x
  refine ⟨hunit, opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  have h := hlow (Ring.inverse (U - T) y)
  have e : (U - T) (Ring.inverse (U - T) y) = y :=
    congrArg (fun S : E →L[𝕜] E ↦ S y) (Ring.mul_inverse_cancel _ hunit)
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end ContinuousLinearMap
