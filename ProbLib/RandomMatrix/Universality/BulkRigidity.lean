/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.Regularity.BulkDensity
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Universality.CouplingPath

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.QuantileExpansion
import ProbLib.RandomMatrix.LocalLaw.Rigidity

/-!
# Eigenvalues near a point of the bulk are rigid sequences

Let `s` be a variance matrix with a point `τ` of the bulk, and let `H` be a Wigner-type matrix whose
variance matrix is a perturbation of `s` of size `t`. If `i` is the label that belongs to `τ`, then the
ordered eigenvalues of `H` are rigid near `i` in the sense of `RandomMatrix.IsRigidNear`, with
overwhelming probability. The density `ϱ` in this definition is the density for `s` at `τ`, not the
density for the variance matrix of `H`, so that it is the same for all perturbations of `s`. The error
is `C t ^ 2 + N ^ (-1 + ε)`. The matrix `H` itself is allowed as reference, with `t = 0`.

Two matrices with different densities are compared after an affine change of one of the spectra, see
`RandomMatrix.IsRigidNear.affine`.

## Main statements

* `RandomMatrix.IsRigidNear.affine`, `RandomMatrix.IsRigidNear.mono`: change of scale and of constants.
* `RandomMatrix.exists_forall_isRigidNear_sortedEigenvalues`: rigidity near a point of the bulk.
* `RandomMatrix.exists_forall_isRigidNear_sortedEigenvalues_of_sq_le`: the same for `t ^ 2 ≤ K / N`.

## Tags

random matrix, rigidity, eigenvalue, bulk, density of states, quantile
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RandomMatrix

universe u v

section Sequences

variable {N : ℕ} {V : Fin N → ℝ} {i : Fin N} {ϱ c₁ c C e : ℝ}

/-- An increasing affine map changes the density of a rigid sequence by the inverse factor. -/
@[blueprint "lem:rigid-near-affine"
  (title := /-- Rigid sequences under affine maps -/)
  (statement := /-- Let $V$ be rigid near $i$ with density $\varrho$, constants $c_1,c,C$ and error $e$, \cref{def:rigid-near}, and let $a>0$ and $b\in\mathbb R$. Then $aV+b$ is rigid near $i$ with density $\varrho/a$, constants $c_1,ac,aC$ and error $ae$. -/)
  (proof := /-- Multiply all inequalities by $a$. -/)
  (latexEnv := "lemma")]
theorem IsRigidNear.affine (h : IsRigidNear V i ϱ c₁ c C e) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsRigidNear (fun l ↦ a * V l + b) i (ϱ / a) c₁ (a * c) (a * C) (a * e) where
  le_label := h.le_label
  label_lt := h.label_lt
  le_sub k l hk hl hkl := by
    have := mul_le_mul_of_nonneg_left (h.le_sub k l hk hl hkl) ha.le
    linarith
  sub_le k l hk hl hkl := by
    have := mul_le_mul_of_nonneg_left (h.sub_le k l hk hl hkl) ha.le
    linarith
  abs_sub_le l hl := by
    have h1 := mul_le_mul_of_nonneg_left (h.abs_sub_le l hl) ha.le
    have e : a * V i + b - (a * V l + b) - ((l : ℝ) - i) / (N * (ϱ / a)) =
        a * (V i - V l - ((l : ℝ) - i) / (N * ϱ)) := by
      rw [← mul_div_assoc, div_div_eq_mul_div]
      ring
    rw [e, abs_mul, abs_of_pos ha]
    linarith
  le_sub_left l hl := by
    have := mul_le_mul_of_nonneg_left (h.le_sub_left l hl) ha.le
    linarith
  le_sub_right l hl := by
    have := mul_le_mul_of_nonneg_left (h.le_sub_right l hl) ha.le
    linarith

/-- The constants of a rigid sequence can be weakened. The range `c₁` of the near labels is fixed. -/
@[blueprint "lem:rigid-near-mono"
  (title := /-- Weaker constants for rigid sequences -/)
  (statement := /-- Let $V$ be rigid near $i$ with density $\varrho$, constants $c_1,c,C$ and error $e$, \cref{def:rigid-near}. If $c'\le c$, $C\le C'$ and $e\le e'$, then $V$ is rigid near $i$ with density $\varrho$, constants $c_1,c',C'$ and error $e'$. -/)
  (proof := /-- All inequalities are monotone in $c,C,e$. -/)
  (latexEnv := "lemma")]
theorem IsRigidNear.mono (h : IsRigidNear V i ϱ c₁ c C e) {c' C' e' : ℝ} (hc : c' ≤ c)
    (hC : C ≤ C') (he : e ≤ e') : IsRigidNear V i ϱ c₁ c' C' e' where
  le_label := h.le_label
  label_lt := h.label_lt
  le_sub k l hk hl hkl := by
    have h0 : 0 ≤ ((l : ℝ) - k) / N :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkl)) (Nat.cast_nonneg _)
    linarith [h.le_sub k l hk hl hkl, mul_le_mul_of_nonneg_right hc h0]
  sub_le k l hk hl hkl := by
    have h0 : 0 ≤ ((l : ℝ) - k) / N :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkl)) (Nat.cast_nonneg _)
    linarith [h.sub_le k l hk hl hkl, mul_le_mul_of_nonneg_right hC h0]
  abs_sub_le l hl := by
    linarith [h.abs_sub_le l hl, mul_le_mul_of_nonneg_right hC (sq_nonneg (((l : ℝ) - i) / N))]
  le_sub_left l hl := hc.trans (h.le_sub_left l hl)
  le_sub_right l hl := hc.trans (h.le_sub_right l hl)

end Sequences

/-- The numerical conditions on the dimension in the next proof. -/
@[blueprint "lem:rigid-near-dimension"
  (title := /-- Powers of a large dimension -/)
  (statement := /-- Let $0<\varepsilon_1<\varepsilon$, $\varepsilon_1<1$, $x>0$ and $K\in\mathbb R$. For all large $N$, $N\ge1$, $\frac1N\le x$, $N^{-1+\varepsilon_1}\le x$ and $KN^{-1+\varepsilon_1}\le N^{-1+\varepsilon}$. -/)
  (proof := /-- $N^{-1+\varepsilon_1}\to0$ and $N^{\varepsilon-\varepsilon_1}\to\infty$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_dimension {ε₁ ε x : ℝ} (hε₁ : ε₁ < 1) (hε : ε₁ < ε) (hx : 0 < x)
    (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧ (N : ℝ)⁻¹ ≤ x ∧ (N : ℝ) ^ (-1 + ε₁) ≤ x ∧
      K * (N : ℝ) ^ (-1 + ε₁) ≤ (N : ℝ) ^ (-1 + ε) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ (-1 + ε₁)) atTop (𝓝 0) := by
    rw [show -1 + ε₁ = -(1 - ε₁) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  have h2 := tendsto_rpow_atTop (show 0 < ε - ε₁ by linarith)
  have h3 : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ y⁻¹ ≤ x ∧ y ^ (-1 + ε₁) ≤ x ∧
      K * y ^ (-1 + ε₁) ≤ y ^ (-1 + ε) := by
    filter_upwards [eventually_ge_atTop 1, tendsto_inv_atTop_zero.eventually_le_const hx,
      h1.eventually_le_const hx, h2.eventually_ge_atTop K] with y hy h4 h5 h6
    have hy0 : 0 < y := one_pos.trans_le hy
    refine ⟨hy, h4, h5, ?_⟩
    rw [show -1 + ε = (ε - ε₁) + (-1 + ε₁) by ring, Real.rpow_add hy0 (ε - ε₁)]
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hy0.le _)
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h3)
  exact ⟨N₀, fun N hN ↦ ⟨by exact_mod_cast (h N hN).1, (h N hN).2⟩⟩

/-- **Quantiles near a point of the bulk.** The quantiles of the density of states of a perturbation of
`s` near the bulk point `τ`, in the form in which `RandomMatrix.IsRigidNear.of_antitone` uses them. The
density `ϱ` in the expansion is the density for `s` at `τ`. -/
@[blueprint "thm:bulk-quantiles"
  (title := /-- Quantiles near a point of the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta,w>0$ there are $c_0,t_0,A>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t\le t_0$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}, let $F,F'$ be the distribution functions of the densities of states of $s,s'$, \cref{def:matrix-density-of-states}, and $\varrho$ the density for $s$ at $\tau$, \cref{def:qve-density-at}. Let $N\ge\frac1{t_0}$ and let $i\in\{0,\dots,N-1\}$ be a label with $|NF(\tau)-(N-i)|\le1$. Then $c_0N\le i<N-c_0N$, and there are $\gamma_l$ such that for all labels $k\le l$ at distance at most $c_0N$ from $i$: $|\gamma_l-\tau|\le w$ and $NF'(\gamma_l)=N-l$; $\frac1A\frac{l-k}N\le\gamma_k-\gamma_l\le A\frac{l-k}N$; and $\bigl|\gamma_i-\gamma_l-\frac{l-i}{N\varrho}\bigr|\le A\bigl(\frac{l-i}N\bigr)^2+A(t^2+N^{-2})$, also for $l<i$. -/)
  (proof := /-- By \cref{thm:bulk-density-perturbation} the function $F'$ satisfies the hypotheses of \cref{thm:quantiles-lipschitz-density} with an error of size $t+\frac1N$. Here $t\ge0$ by \cref{lem:bulk-perturbation-size-nonneg}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_bulk_quantiles (C p : ℝ) (L : ℕ) {r δ w : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hw : 0 < w) :
    ∃ c₀ t₀ A : ℝ, 0 < c₀ ∧ 0 < t₀ ∧ 0 < A ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t : ℝ},
      QVE.IsBulkPerturbation s s' C p L r δ τ t → t ≤ t₀ → (Fintype.card n : ℝ)⁻¹ ≤ t₀ →
      ∀ {i : Fin (Fintype.card n)},
        |Fintype.card n * (densityOfStates s).real (Set.Iic τ) - (Fintype.card n - i)| ≤ 1 →
      c₀ * Fintype.card n ≤ i ∧ i + c₀ * Fintype.card n < Fintype.card n ∧
      ∃ γ : Fin (Fintype.card n) → ℝ,
        (∀ l : Fin (Fintype.card n), |(l : ℝ) - i| ≤ c₀ * Fintype.card n → |γ l - τ| ≤ w ∧
          Fintype.card n * (densityOfStates s').real
            (Set.Iic (γ l)) = Fintype.card n - l) ∧
        (∀ k l : Fin (Fintype.card n), |(k : ℝ) - i| ≤ c₀ * Fintype.card n →
          |(l : ℝ) - i| ≤ c₀ * Fintype.card n → k ≤ l →
          A⁻¹ * ((l - k) / Fintype.card n) ≤ γ k - γ l ∧
            γ k - γ l ≤ A * ((l - k) / Fintype.card n)) ∧
        ∀ l : Fin (Fintype.card n), |(l : ℝ) - i| ≤ c₀ * Fintype.card n →
          |γ i - γ l - (l - i) /
              (Fintype.card n * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) τ)| ≤
            A * ((l - i) / Fintype.card n) ^ 2 + A * (t ^ 2 + (Fintype.card n : ℝ)⁻¹ ^ 2) := by
  obtain ⟨w₁, K, hw₁, hK, hF⟩ := QVE.exists_forall_abs_densityOfStates_Iic_sub_le.{u} C p L hr hδ
  have hπ := Real.pi_pos
  obtain ⟨c₀, A, hc₀, hA, hq⟩ := exists_forall_quantiles (b := Real.pi⁻¹ * r) (B := K)
    (w := min w w₁) (K := K) (by positivity) hK (by positivity) hK
  set B := K + 1
  have hB : 1 ≤ B := by simp only [B]; linarith
  refine ⟨c₀, min w₁ (c₀ / (2 * B)), A + 2 * A * B ^ 2, hc₀, by positivity, by positivity, ?_⟩
  intro n _ _ _ _ s s' τ t hs ht hN i hi
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 i.pos
  have ht0 := hs.nonneg_size hr
  obtain ⟨⟨hϱ, hϱ'⟩, hτ, hsl⟩ := hF hs (ht.trans (min_le_left _ _))
  have hNinv : 0 ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  have he : B * t + (Fintype.card n : ℝ)⁻¹ ≤ c₀ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (ht.trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity)).1 (hN.trans (min_le_right _ _))
    nlinarith
  have hlev : |(densityOfStates s').real (Set.Iic τ) -
      ((Fintype.card n : ℝ) - i) / Fintype.card n| ≤ B * t + (Fintype.card n : ℝ)⁻¹ := by
    have h1 : |(densityOfStates s).real (Set.Iic τ) -
        ((Fintype.card n : ℝ) - i) / Fintype.card n| ≤ (Fintype.card n : ℝ)⁻¹ := by
      rw [← mul_le_mul_iff_right₀ hn, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,
        mul_div_cancel₀ _ hn.ne', mul_inv_cancel₀ hn.ne']
      exact hi
    refine (abs_sub_le _ _ _).trans ((add_le_add hτ h1).trans ?_)
    simp only [B]
    linarith
  obtain ⟨h1, h2, γ, h3, h4, h5⟩ := hq hϱ hϱ' (by positivity) he
    (F := fun x ↦ (densityOfStates s').real (Set.Iic x))
    (fun x ↦ by
      have : Nonempty n := Fintype.card_pos_iff.1 i.pos
      exact ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun x y hx hy hxy ↦ (hsl x y (hx.trans (min_le_right _ _)) (hy.trans (min_le_right _ _))
      hxy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        simp only [B]; nlinarith) hK.le) (sub_nonneg.2 hxy))) hlev
  have hA' : A ≤ A + 2 * A * B ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨h1, h2, γ, fun l hl ↦ ⟨(h3 l hl).1.trans (min_le_left _ _), ?_⟩,
    fun k l hk hl hkl ↦ ?_, fun l hl ↦ (h5 l hl).trans (add_le_add ?_ ?_)⟩
  · rw [(h3 l hl).2, mul_div_cancel₀ _ hn.ne']
  · have h0 : 0 ≤ ((l : ℝ) - k) / Fintype.card n :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkl)) hn.le
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hA hA') h0).trans (h4 k l hk hl hkl).1,
      (h4 k l hk hl hkl).2.trans (mul_le_mul_of_nonneg_right hA' h0)⟩
  · exact mul_le_mul_of_nonneg_right hA' (sq_nonneg _)
  · have h6 : (B * t + (Fintype.card n : ℝ)⁻¹) ^ 2 ≤
        2 * B ^ 2 * (t ^ 2 + (Fintype.card n : ℝ)⁻¹ ^ 2) := by
      nlinarith [sq_nonneg (B * t - (Fintype.card n : ℝ)⁻¹),
        mul_nonneg (by nlinarith : 0 ≤ B ^ 2 - 1) (sq_nonneg (Fintype.card n : ℝ)⁻¹)]
    have h7 : 0 ≤ t ^ 2 + (Fintype.card n : ℝ)⁻¹ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 hA.le, mul_nonneg hA.le h7]

/-- A decreasing sequence close to the quantiles of the preceding theorem is rigid, with constants in a
convenient form. Here `y` stands for the rigidity error and `x` bounds all small quantities. -/
@[blueprint "lem:rigid-of-bulk-quantiles"
  (title := /-- Sequences close to bulk quantiles -/)
  (statement := /-- Let $0<c_1\le c_0$, $A>0$, $c_0N\le i<N-c_0N$, and let $\gamma_l$ satisfy $\frac1A\frac{l-k}N\le\gamma_k-\gamma_l\le A\frac{l-k}N$ and $\bigl|\gamma_i-\gamma_l-\frac{l-i}{N\varrho}\bigr|\le A\bigl(\frac{l-i}N\bigr)^2+A(t^2+N^{-2})$ for labels $k\le l$, and $l$ in any order to $i$ in the second estimate, at distance at most $c_0N$ from $i$. Let $V$ be decreasing with $|V_l-\gamma_l|\le y$ for $|l-i|\le c_1N$. Let $0\le t\le x\le1$, $\frac1N\le y\le x$ and $x(4A+2+\frac1A)\le\frac{c_1}{2A}$. If $(3A+3)y\le Y$, then $V$ is rigid near $i$ with density $\varrho$, constants $c_1,\frac{c_1}{6A},6A$ and error $6At^2+Y$, \cref{def:rigid-near}. -/)
  (proof := /-- Apply \cref{lem:rigid-of-quantiles} with the error $A(t^2+N^{-2})+y$, and \cref{lem:rigid-near-mono}. -/)
  (latexEnv := "lemma")]
private theorem isRigidNear_of_quantiles {N : ℕ} {V γ : Fin N → ℝ} {i : Fin N}
    {ϱ c₀ c₁ A t x y Y : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₀) (hA : 0 < A) (hV : Antitone V)
    (hi : c₀ * N ≤ i) (hi' : i + c₀ * N < N)
    (hsp : ∀ k l : Fin N, |(k : ℝ) - i| ≤ c₀ * N → |(l : ℝ) - i| ≤ c₀ * N → k ≤ l →
      A⁻¹ * ((l - k) / N) ≤ γ k - γ l ∧ γ k - γ l ≤ A * ((l - k) / N))
    (hexp : ∀ l : Fin N, |(l : ℝ) - i| ≤ c₀ * N → |γ i - γ l - (l - i) / (N * ϱ)| ≤
      A * ((l - i) / N) ^ 2 + A * (t ^ 2 + (N : ℝ)⁻¹ ^ 2))
    (hVγ : ∀ l : Fin N, |(l : ℝ) - i| ≤ c₁ * N → |V l - γ l| ≤ y)
    (ht0 : 0 ≤ t) (ht : t ≤ x) (hx1 : x ≤ 1) (hNy : (N : ℝ)⁻¹ ≤ y) (hy : y ≤ x)
    (hxA : x * (4 * A + 2 + A⁻¹) ≤ A⁻¹ * c₁ / 2) (hY : (3 * A + 3) * y ≤ Y) :
    IsRigidNear V i ϱ c₁ (c₁ / (6 * A)) (6 * A) (6 * A * t ^ 2 + Y) := by
  have hN0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hsq : (N : ℝ)⁻¹ ^ 2 ≤ (N : ℝ)⁻¹ := by nlinarith
  have ht2 : t ^ 2 ≤ x := by nlinarith
  have hy0 : 0 ≤ y := hN0.trans hNy
  have hnear {l : Fin N} (hl : |(l : ℝ) - i| ≤ c₁ * N) : |(l : ℝ) - i| ≤ c₀ * N :=
    hl.trans (by gcongr)
  refine (IsRigidNear.of_antitone (γ := γ) (c := A⁻¹) (C := A)
    (e := A * (t ^ 2 + (N : ℝ)⁻¹ ^ 2) + y) hc₁ (by positivity) hV
    (le_trans (by gcongr) hi) (lt_of_le_of_lt (by gcongr) hi')
    (fun k l hk hl ↦ hsp k l (hnear hk) (hnear hl))
    (fun l hl ↦ (hVγ l hl).trans (le_add_of_nonneg_left (by positivity)))
    (fun l hl ↦ (hexp l (hnear hl)).trans ?_) ?_).mono ?_ (by linarith) ?_
  · rw [← add_assoc]
    exact le_add_of_nonneg_right hy0
  · have h3 : A * (t ^ 2 + (N : ℝ)⁻¹ ^ 2) ≤ A * (2 * x) := by gcongr; linarith
    have h4 : A⁻¹ / N ≤ A⁻¹ * x := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hNy.trans hy) (by positivity)
    linarith
  · rw [div_eq_inv_mul, mul_inv, mul_assoc]
    nlinarith [mul_pos (inv_pos.2 hA) hc₁]
  · have h3 : A * (N : ℝ)⁻¹ ^ 2 ≤ A * y := by
      gcongr; exact hsq.trans hNy
    nlinarith [mul_nonneg hA.le (sq_nonneg t)]

/-- **Rigidity near a point of the bulk.** Let `s` be a variance matrix, `τ` a point of the bulk for `s`,
and `i` the label that belongs to `τ`. Let `H` be a Wigner-type matrix whose variance matrix is a
perturbation of `s` of size `t`. With probability at least `1 - N ^ (-D)` the ordered eigenvalues of `H` are
rigid near `i`, with the density for `s` at `τ` and the error `A t ^ 2 + N ^ (-1 + ε)`. The range `c₁` of
labels is free below `c₀`, so that it can be chosen equal for two matrices. The constants depend only on
the model, and not on `N`, `s`, `H`, `τ`, `i` and `t`. -/
@[blueprint "thm:rigid-near-bulk"
  (title := /-- Rigidity near a point of the bulk -/)
  (statement := /-- For all $C,p,p',L,L'$, moment bounds $\mu$ and $r,\delta>0$ there are $c_0,A>0$ such that for all $0<c_1\le c_0$ and $\varepsilon,D>0$ there are $t_0>0$ and $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p',L',\mu$, and let its variance matrix be a perturbation of $s$ of size $t\le t_0$ at the bulk point $\tau$ with constants $C,p,L,r,\delta$, \cref{def:qve-bulk-perturbation}. If $L'\ne1$ let $|\tau|\ge\delta$. Let $F$ be the distribution function of the density of states of $s$, \cref{def:matrix-density-of-states}, and let $i\in\{0,\dots,N-1\}$ satisfy $|NF(\tau)-(N-i)|\le1$. Then, with probability at least $1-N^{-D}$, the eigenvalues $\lambda_0\ge\lambda_1\ge\dots$ of $H$, \cref{def:sorted-eigenvalues}, are rigid near $i$ with density $\rho(\tau)$ for $s$, \cref{def:qve-density-at}, constants $c_1,\frac{c_1}A,A$ and error $At^2+N^{-1+\varepsilon}$, \cref{def:rigid-near}. -/)
  (proof := /-- Take the quantiles of \cref{thm:bulk-quantiles}. The density is bounded below near $\tau$ by \cref{cor:bulk-density-lower}, so that \cref{cor:rigidity-bulk-matrix} with $K=0$ bounds the distance of the eigenvalues to the quantiles by $N^{-1+\varepsilon_1}$ with $\varepsilon_1<\varepsilon$. Now use \cref{lem:rigid-of-bulk-quantiles}, where the conditions on $N$ hold by \cref{lem:rigid-near-dimension}. Here $t\ge0$ by \cref{lem:bulk-perturbation-size-nonneg}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isRigidNear_sortedEigenvalues (C p p' : ℝ) (L L' : ℕ) (μ : ℕ → ℝ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∀ ε D : ℝ, 0 < ε → 0 < D →
      ∃ (t₀ : ℝ) (N₀ : ℕ), 0 < t₀ ∧ ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
        [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {τ t : ℝ}, IsPrimitiveWignerType H P C p' L' μ →
        QVE.IsBulkPerturbation s (varianceMatrix H P) C p L r δ τ t → (L' = 1 ∨ δ ≤ |τ|) →
        t ≤ t₀ → N₀ ≤ Fintype.card n → ∀ {i : Fin (Fintype.card n)},
        |Fintype.card n * (densityOfStates s).real
          (Set.Iic τ) - (Fintype.card n - i)| ≤ 1 →
        P {ω | IsRigidNear (H ω).sortedEigenvalues i
            (QVE.densityAt s.toKernel 0 (uniformOn Set.univ) τ) c₁ (c₁ / A) A
            (A * t ^ 2 + (Fintype.card n : ℝ) ^ (-1 + ε))}ᶜ ≤
          ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨w, hw, hdens⟩ := QVE.exists_forall_smul_volume_le_densityOfStates.{u} C p L hr hδ
  obtain ⟨c₀, t₀, A, hc₀, ht₀, hA, hq⟩ :=
    exists_forall_bulk_quantiles.{u} C p L hr hδ (w := min (w / 2) (δ / 2)) (by positivity)
  have hπ := Real.pi_pos
  refine ⟨c₀, 6 * A, hc₀, by positivity, fun c₁ hc₁ hc₁₀ ε D hε hD ↦ ?_⟩
  set ε₁ := min (ε / 2) (1 / 2)
  have hε₁ : 0 < ε₁ := by positivity
  -- The bound `x` for all small quantities.
  set x := min (min t₀ w) (min 1 (A⁻¹ * c₁ / 2 / (4 * A + 2 + A⁻¹)))
  have hx : 0 < x := by positivity
  obtain ⟨N₁, h₁⟩ := exists_forall_dimension (ε₁ := ε₁) (ε := ε)
    ((min_le_right _ _).trans_lt (by norm_num)) ((min_le_left _ _).trans_lt (by linarith)) hx
    (3 * A + 3)
  obtain ⟨N₂, h₂⟩ := exists_forall_abs_sortedEigenvalues_sub_le.{u, v} C p' L' 0
    (ρ := Real.pi⁻¹ * r / 2) (c := w / 2) (δ := δ / 2) (ε := ε₁) (D := D) (by positivity)
    (by positivity) (by positivity) hε₁ hD μ
  refine ⟨x, max N₁ N₂, hx, fun {n Ω _ _ _ _ _ P H s τ t} hH hs hL ht hN i hi ↦ ?_⟩
  obtain ⟨hN1, hNx, hNε, hNK⟩ := h₁ _ ((le_max_left _ _).trans hN)
  have hxt : x ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hxw : x ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  have hx1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hxA : x * (4 * A + 2 + A⁻¹) ≤ A⁻¹ * c₁ / 2 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hi1, hi2, γ, hγ, hsp, hexp⟩ := hq hs (ht.trans hxt) (hNx.trans hxt) hi
  have ht0 := hs.nonneg_size hr
  have hd := hdens hs (ht.trans hxw)
  refine (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
    (h₂ hH ((le_max_right _ _).trans hN) (S := {l | |(l : ℝ) - i| ≤ c₁ * Fintype.card n}) (g := γ)
      fun l hl ↦ ?_)
  · refine isRigidNear_of_quantiles hc₁ hc₁₀ hA (Matrix.sortedEigenvalues_antitone _) hi1 hi2 hsp
      hexp hω ht0 ht hx1
      (Real.inv_le_of_rpow_neg_one_add_le (by exact_mod_cast hN1) hε₁.le le_rfl) hNε hxA hNK
  · obtain ⟨h3, h4⟩ := hγ l (hl.trans (by gcongr))
    have h5 := abs_le.1 (h3.trans (min_le_left _ _))
    refine ⟨hL.imp_right fun h ↦ ?_, le_trans ?_ hd, by rw [h4, sub_self, abs_zero]⟩
    · linarith [h3.trans (min_le_right _ _), abs_sub_abs_le_abs_sub τ (γ l), abs_sub_comm τ (γ l)]
    · have hsub : Set.Icc (γ l - w / 2) (γ l + w / 2) ⊆ Set.Icc (τ - w) (τ + w) :=
        fun y hy ↦ ⟨by linarith [hy.1, h5.1], by linarith [hy.2, h5.2]⟩
      gcongr

/-- **Rigidity near a point of the bulk, for perturbations of size `O(N ^ (-1 / 2))`.** The statement of
`RandomMatrix.exists_forall_isRigidNear_sortedEigenvalues` with `t ^ 2 ≤ K / N`. Then the perturbation of
the variance matrix does not contribute to the error, which is `N ^ (-1 + ε)`. -/
@[blueprint "cor:rigid-near-bulk-small"
  (title := /-- Rigidity near a point of the bulk, small perturbations -/)
  (statement := /-- For all $C,p,p',L,L'$, moment bounds $\mu$ and $r,\delta>0$ there are $c_0,A>0$ such that for all $0<c_1\le c_0$, $\varepsilon,D>0$ and $K\ge0$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p',L',\mu$, and let its variance matrix be a perturbation of $s$ of size $t$ at the bulk point $\tau$ with constants $C,p,L,r,\delta$, \cref{def:qve-bulk-perturbation}, where $t^2\le\frac KN$. If $L'\ne1$ let $|\tau|\ge\delta$. Let $F$ be the distribution function of the density of states of $s$, \cref{def:matrix-density-of-states}, and let $i\in\{0,\dots,N-1\}$ satisfy $|NF(\tau)-(N-i)|\le1$. Then, with probability at least $1-N^{-D}$, the eigenvalues $\lambda_0\ge\lambda_1\ge\dots$ of $H$, \cref{def:sorted-eigenvalues}, are rigid near $i$ with density $\rho(\tau)$ for $s$, \cref{def:qve-density-at}, constants $c_1,\frac{c_1}A,A$ and error $N^{-1+\varepsilon}$, \cref{def:rigid-near}. -/)
  (proof := /-- Use \cref{thm:rigid-near-bulk} with $\frac\varepsilon3$. For large $N$ the error is at most $(AK+1)N^{-1+\varepsilon/3}\le N^{-1+\varepsilon}$, \cref{lem:rigid-near-dimension}, and \cref{lem:rigid-near-mono} applies. -/)
  (latexEnv := "corollary")]
theorem exists_forall_isRigidNear_sortedEigenvalues_of_sq_le (C p p' : ℝ) (L L' : ℕ) (μ : ℕ → ℝ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∀ ε D K : ℝ, 0 < ε → 0 < D → 0 ≤ K →
      ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
        [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {τ t : ℝ}, IsPrimitiveWignerType H P C p' L' μ →
        QVE.IsBulkPerturbation s (varianceMatrix H P) C p L r δ τ t → (L' = 1 ∨ δ ≤ |τ|) →
        t ^ 2 ≤ K / Fintype.card n → N₀ ≤ Fintype.card n → ∀ {i : Fin (Fintype.card n)},
        |Fintype.card n * (densityOfStates s).real
          (Set.Iic τ) - (Fintype.card n - i)| ≤ 1 →
        P {ω | IsRigidNear (H ω).sortedEigenvalues i
            (QVE.densityAt s.toKernel 0 (uniformOn Set.univ) τ) c₁ (c₁ / A) A
            ((Fintype.card n : ℝ) ^ (-1 + ε))}ᶜ ≤ ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨c₀, A, hc₀, hA, h⟩ :=
    exists_forall_isRigidNear_sortedEigenvalues.{u, v} C p p' L L' μ hr hδ
  refine ⟨c₀, A, hc₀, hA, fun c₁ hc₁ hc₁₀ ε D K hε hD hK ↦ ?_⟩
  obtain ⟨t₀, N₁, ht₀, h₁⟩ := h c₁ hc₁ hc₁₀ (min (ε / 3) (1 / 2)) D (by positivity) hD
  obtain ⟨N₂, h₂⟩ := exists_forall_dimension (ε₁ := min (ε / 3) (1 / 2)) (ε := ε)
    ((min_le_right _ _).trans_lt (by norm_num)) ((min_le_left _ _).trans_lt (by linarith))
    (show 0 < t₀ ^ 2 / (K + 1) by positivity) (A * K + 1)
  refine ⟨max N₁ N₂, fun {n Ω _ _ _ _ _ P H s τ t} hH hs hL ht hN i hi ↦ ?_⟩
  obtain ⟨hN1, hNt, -, hNK⟩ := h₂ _ ((le_max_right _ _).trans hN)
  rw [div_eq_mul_inv] at ht
  have hNinv : 0 ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  have htt : t ≤ t₀ := by
    refine le_of_sq_le_sq (ht.trans ?_) ht₀.le
    have := (le_div_iff₀ (by positivity)).1 hNt
    nlinarith
  refine (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
    (h₁ hH hs hL htt ((le_max_left _ _).trans hN) hi)
  refine IsRigidNear.mono hω le_rfl le_rfl (le_trans ?_ hNK)
  have h3 : (Fintype.card n : ℝ)⁻¹ ≤ (Fintype.card n : ℝ) ^ (-1 + min (ε / 3) (1 / 2)) :=
    Real.inv_le_of_rpow_neg_one_add_le (by exact_mod_cast hN1) (by positivity) le_rfl
  rw [add_mul, one_mul, mul_assoc]
  gcongr
  exact ht.trans (by gcongr)

end RandomMatrix

end
