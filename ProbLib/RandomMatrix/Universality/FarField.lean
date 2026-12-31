/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.Gaussian.QuadraticForm
import ProbLib.Probability.Gaussian.WignerMatrix
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Universality.DeformedExpectation

/-!
# Location of eigenvalues and the far field of a deformed Gaussian matrix

Let `H = diagonal V + √t U` with `U` a GUE or GOE matrix. We bound the distance between eigenvalues of `H`
and of `diagonal V` with the same label, and the sums `∑ a, w a |v a| ^ 2` for eigenvectors `v` of `H` with
eigenvalue near `E₀` and weights `w` that vanish quadratically at `E₀`. Up to a small error such a sum is
`t / N * ∑ a, w a / (V a - E₀) ^ 2` over the indices with `|V a - E₀| > r`. This number is the same for all
eigenvectors, so it cancels in the difference of two of them.

One threshold `r` and three norm bounds suffice: for `√t U`, for its block on the indices with
`|V a - E₀| ≤ r`, and for the quadratic form of the block between these indices and the others.

`Matrix.sortedEigenvalues` is in decreasing order with labels from `0`. So `E` is the eigenvalue of
`diagonal V` with label `k` if and only if `N ≤ k + #{a | V a ≤ E}` and `k < #{a | E ≤ V a}`.

## Main statements

* `RandomMatrix.exists_far_field`: both bounds with free scales.
* `RandomMatrix.exists_far_field_rpow`: both bounds for powers of `N`.

## Tags

random matrix, eigenvalue, eigenvector, deformed Gaussian ensemble
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {t : ℝ}

/-- The three norm bounds that control the far field. -/
@[blueprint "lem:far-field-norms"
  (title := /-- Three norm bounds -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian $N\times N$ matrix, \cref{def:gaussian-hermitian}, with $\mathbb E|X_{ab}|^2=t/N$ and $|\mathbb EX_{ab}^2|\le t/N$. Let $F=S^c$, $|\beta_a|\le B$ on $F$ and $0\le u\le N$. With probability at least $1-3e^{-u}$: $\|X\|\le30\sqrt t$, $\|X_{SS}\|\le12\big(\frac{2t}N(2|S|+u)\big)^{1/2}$, and $\|X_{FS}^*\operatorname{diag}(\beta_F)X_{FS}-\frac tN\sum_F\beta_a\|\le384B\frac tN\big(w+\sqrt{wN}\big)$ with $w=4|S|+u+2$. -/)
  (proof := /-- The first two bounds are \cref{thm:gaussian-hermitian-block-norm}. The block $X_{FS}$ has independent entries by \cref{lem:gaussian-hermitian-block}, and $\operatorname{diag}(\beta_F)$ is Hermitian by \cref{lem:real-diagonal-adjoint}, so \cref{thm:gaussian-matrix-quadratic} gives the third. -/)
  (latexEnv := "lemma")]
private theorem measureReal_not_norm_le [Nonempty n]
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 < t)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (s : Finset n) {β : n → ℝ} {B u : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ a ∉ s, |β a| ≤ B) (hu : 0 ≤ u) (huN : u ≤ Fintype.card n) :
    P.real {ω | ¬(‖X ω‖ ≤ 30 * √t ∧
      ‖(X ω).submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤
        12 * √(2 * (t / Fintype.card n) * (#s + #s + u)) ∧
      ‖((X ω).submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n))ᴴ *
        diagonal (fun a : (sᶜ : Finset n) ↦ (β a : ℂ)) *
          (X ω).submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n) -
          ((t / Fintype.card n * ∑ a ∈ sᶜ, β a : ℝ) : ℂ) • 1‖ ≤
        384 * B * (t / Fintype.card n) * ((4 * #s + u + 2) +
          √((4 * #s + u + 2) * Fintype.card n)))} ≤ 3 * Real.exp (-u) := by
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hv0 : 0 ≤ t / Fintype.card n := by positivity
  have hσ (a b : n) : |t / Fintype.card n| + ‖τ a b‖ ≤ (2 * (t / Fintype.card n)).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity), abs_of_nonneg hv0, two_mul]
    exact add_le_add le_rfl (hτ a b)
  have h₁ := hX.measureReal_lt_norm_submatrix_le hσ (r := id) (c := id) Function.injective_id
    Function.injective_id hN.le
  have h₂ := hX.measureReal_lt_norm_submatrix_le hσ (r := ((↑) : s → n)) (c := ((↑) : s → n))
    Subtype.val_injective Subtype.val_injective hu
  obtain ⟨g₁, g₂, g₃⟩ := hX.submatrix_of_disjoint (r := ((↑) : (sᶜ : Finset n) → n))
    (c := ((↑) : s → n)) Subtype.val_injective Subtype.val_injective
    fun i a h ↦ Finset.mem_compl.1 i.property (h ▸ a.property)
  have h₃ := measureReal_lt_norm_conjTranspose_mul_mul_sub_le (v := (t / Fintype.card n).toNNReal)
    (X := fun ω ↦ (X ω).submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n)) g₁ g₂
    (fun i j a b ↦ by rw [g₃, Real.coe_toNNReal _ hv0]) (K := B.toNNReal)
    (D := diagonal fun a : (sᶜ : Finset n) ↦ (β a : ℂ))
    (isHermitian_diagonal_ofReal _) (by
      rw [l2_opNorm_diagonal, Real.coe_toNNReal _ hB]
      refine (pi_norm_le_iff_of_nonneg hB).2 fun a ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hβ a (Finset.mem_compl.1 a.property)) hu rfl
  rw [Real.coe_toNNReal _ (by positivity)] at h₁ h₂
  rw [Real.coe_toNNReal _ hB, Real.coe_toNNReal _ hv0, trace_diagonal,
    Finset.sum_coe_sort sᶜ fun a ↦ (β a : ℂ)] at h₃
  simp only [Fintype.card_coe] at h₂ h₃
  have hexp : Real.exp (-(Fintype.card n : ℝ)) ≤ Real.exp (-u) := by gcongr
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (by linarith)))
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
  refine hω ⟨h.1.1.trans ?_, h.1.2, ?_⟩
  · rw [show 2 * (t / Fintype.card n) * (Fintype.card n + Fintype.card n + Fintype.card n) =
      6 * t by field_simp; ring, Real.sqrt_mul (by norm_num), ← mul_assoc]
    gcongr
    have : √6 ≤ 2.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  · refine le_trans (le_of_eq ?_) (h.2.trans (by
      gcongr
      exact_mod_cast Finset.card_le_univ sᶜ))
    push_cast; rfl

/-- The error terms, with `a = √t` and `b = √r`. -/
@[blueprint "lem:far-field-error"
  (title := /-- Sum of the error terms -/)
  (statement := /-- Let $a,b>0$, $b\le1$, $120a\le b^2$, $|y|\le a^2B$ and $\varphi=31a/b^2$. Then $B(K_1ab+30a\varphi+\Lambda)^2+BDa^2b+|y|\varphi^2+B(60a\cdot31a\varphi+(31a\varphi)^2)\le(3K_1^2+D+10^7)B(a^2b+a^3/b^2+\Lambda^2)$. -/)
  (proof := /-- All terms with $\varphi$ are at most a constant times $Ba^3/b^2$, because $a\le b^2$. -/)
  (latexEnv := "lemma")]
private theorem error_le {a b B D K₁ Λ y : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hab : 120 * a ≤ b ^ 2) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hy : |y| ≤ a ^ 2 * B) :
    B * (K₁ * (a * b) + 30 * a * (31 * a / b ^ 2) + Λ) ^ 2 + (B * D * (a ^ 2 * b) +
      |y| * (31 * a / b ^ 2) ^ 2 + B * (2 * (30 * a) * (31 * a * (31 * a / b ^ 2)) +
        (31 * a * (31 * a / b ^ 2)) ^ 2)) ≤
      (3 * K₁ ^ 2 + D + 10 ^ 7) * B * (a ^ 2 * b + a ^ 3 / b ^ 2 + Λ ^ 2) := by
  set T := a ^ 3 / b ^ 2 with hT
  have hT0 : 0 < T := by positivity
  have h₁ : (a / b ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h₂ : (a ^ 2 / b ^ 2) ^ 2 ≤ T := by
    calc (a ^ 2 / b ^ 2) ^ 2 = T * (a / b ^ 2) := by rw [hT]; field_simp
      _ ≤ T * 1 := by gcongr
      _ = T := mul_one _
  have h₃ : (K₁ * (a * b) + 30 * a * (31 * a / b ^ 2) + Λ) ^ 2 ≤
      3 * K₁ ^ 2 * (a ^ 2 * b) + 3 * 930 ^ 2 * T + 3 * Λ ^ 2 := by
    have h₄ : (a * b) ^ 2 ≤ a ^ 2 * b := by
      calc (a * b) ^ 2 = a ^ 2 * b * b := by ring
        _ ≤ a ^ 2 * b * 1 := by gcongr
        _ = _ := mul_one _
    have h₅ : 30 * a * (31 * a / b ^ 2) = 930 * (a ^ 2 / b ^ 2) := by ring
    rw [h₅]
    calc _ ≤ 3 * ((K₁ * (a * b)) ^ 2 + (930 * (a ^ 2 / b ^ 2)) ^ 2 + Λ ^ 2) := by
          nlinarith [sq_nonneg (K₁ * (a * b) - 930 * (a ^ 2 / b ^ 2)),
            sq_nonneg (K₁ * (a * b) - Λ), sq_nonneg (930 * (a ^ 2 / b ^ 2) - Λ)]
      _ = 3 * K₁ ^ 2 * (a * b) ^ 2 + 3 * 930 ^ 2 * (a ^ 2 / b ^ 2) ^ 2 + 3 * Λ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h₆ : |y| * (31 * a / b ^ 2) ^ 2 ≤ 961 * B * T := by
    calc _ ≤ a ^ 2 * B * (31 * a / b ^ 2) ^ 2 := by gcongr
      _ = 961 * B * (a ^ 2 / b ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h₇ : 2 * (30 * a) * (31 * a * (31 * a / b ^ 2)) + (31 * a * (31 * a / b ^ 2)) ^ 2 ≤
      (60 * 961 + 961 ^ 2) * T := by
    calc _ = 60 * 961 * T + 961 ^ 2 * (a ^ 2 / b ^ 2) ^ 2 := by rw [hT]; ring
      _ ≤ 60 * 961 * T + 961 ^ 2 * T := by gcongr
      _ = _ := by ring
  have h₈ := mul_le_mul_of_nonneg_left h₃ hB
  have h₉ := mul_le_mul_of_nonneg_left h₇ hB
  have p₁ : 0 ≤ B * T := by positivity
  have p₂ : 0 ≤ B * (a ^ 2 * b) := by positivity
  have p₃ : 0 ≤ B * Λ ^ 2 := by positivity
  have p₄ : 0 ≤ (3 * K₁ ^ 2 + D) * (B * T) := by positivity
  have p₅ : 0 ≤ (3 * K₁ ^ 2 + D) * (B * Λ ^ 2) := by positivity
  nlinarith

/-- The size of the near block. -/
@[blueprint "lem:far-field-near-block"
  (title := /-- Size of the near block -/)
  (statement := /-- If $m\le CrN$, then $12\big(\frac{2t}N(2m+rN)\big)^{1/2}\le12\big(2(2C+1)\big)^{1/2}(tr)^{1/2}$. -/)
  (proof := /-- Insert the bound for $m$. -/)
  (latexEnv := "lemma")]
private theorem block_le {C t r N m : ℝ} (ht : 0 < t) (hr : 0 < r) (hN : 0 < N)
    (hm : m ≤ C * (r * N)) :
    12 * √(2 * (t / N) * (m + m + r * N)) ≤ 12 * √(2 * (2 * C + 1)) * √(t * r) := by
  rw [mul_assoc (12 : ℝ), ← Real.sqrt_mul' _ (by positivity)]
  have h : 2 * (t / N) * (m + m + r * N) ≤ 2 * (2 * C + 1) * (t * r) := by
    calc _ ≤ 2 * (t / N) * (C * (r * N) + C * (r * N) + r * N) := by gcongr
      _ = _ := by field_simp; ring
  gcongr

/-- The size of the error of the quadratic form. -/
@[blueprint "lem:far-field-quadratic"
  (title := /-- Size of the error of the quadratic form -/)
  (statement := /-- If $m\le CrN$, $r\le1\le rN$ and $w=4m+rN+2$, then $384B\frac tN(w+\sqrt{wN})\le384B\big(4C+3+\sqrt{4C+3}\big)t\sqrt r$. -/)
  (proof := /-- $w\le(4C+3)rN$ and $r\le\sqrt r$. -/)
  (latexEnv := "lemma")]
private theorem quadratic_le {C t r N m B : ℝ} (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hN : 0 < N)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hrN : 1 ≤ r * N) (hm : m ≤ C * (r * N)) :
    384 * B * (t / N) * ((4 * m + r * N + 2) + √((4 * m + r * N + 2) * N)) ≤
      B * (384 * ((4 * C + 3) + √(4 * C + 3))) * (t * √r) := by
  have h₁ : 4 * m + r * N + 2 ≤ (4 * C + 3) * (r * N) := by nlinarith
  have h₂ : √((4 * m + r * N + 2) * N) ≤ √(4 * C + 3) * √r * N := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h₁ hN.le)).trans_eq ?_
    rw [show (4 * C + 3) * (r * N) * N = (4 * C + 3) * r * N ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
  have h₃ : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
  calc _ ≤ 384 * B * (t / N) * ((4 * C + 3) * (√r * N) + √(4 * C + 3) * √r * N) := by
        gcongr; exact h₁.trans (by gcongr)
    _ = _ := by field_simp

omit [DecidableEq n] in
/-- The size of the deterministic part of the sum. -/
@[blueprint "lem:far-field-mean-size"
  (title := /-- Size of the deterministic part -/)
  (statement := /-- If $|\beta_a|\le B$ for $a\in T$ and $t>0$, then $\big|\frac tN\sum_{a\in T}\beta_a\big|\le tB$. -/)
  (proof := /-- There are at most $N$ terms. -/)
  (latexEnv := "lemma")]
private theorem abs_mul_sum_le [Nonempty n] {s : Finset n} {β : n → ℝ} {B : ℝ} (ht : 0 < t)
    (hB : 0 ≤ B) (hβ : ∀ a ∈ s, |β a| ≤ B) :
    |t / Fintype.card n * ∑ a ∈ s, β a| ≤ √t ^ 2 * B := by
  rw [Real.sq_sqrt ht.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / Fintype.card n)]
  calc _ ≤ t / Fintype.card n * ∑ a ∈ s, B := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hβ)
    _ ≤ t / Fintype.card n * (Fintype.card n * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_le_univ _
    _ = t * B := by field_simp

/-- **Location and far field.** Let `H = diagonal V + √t U` with `U` a GUE or GOE matrix, and let `V` have
at most of order `r N` entries within `r` of `E₀`, where `120 √t ≤ r ≤ 1 ≤ r N`. Fix weights `w` with
`|w a| ≤ B (V a - E₀) ^ 2`. On one event of probability at least `1 - 3 exp (-r N)`, which may depend on `w`:

* if `E` is the ordered eigenvalue of `diagonal V` with label `k`, and `|E - E₀| ≤ r / 2`, then the
  ordered eigenvalue of `H` with label `k` is within `K (√(t r) + t / r)` of `E`;
* for every unit eigenvector `v` with eigenvalue within `Λ` of `E₀`, where `Λ ^ 2 ≤ t`, the sum `∑ a, w a |v a| ^ 2` is within `K B (t √r + t √t / r + Λ ^ 2)` of a number that depends only
  on `V`, `E₀`, `w`, `t` and `r`, not on the eigenvector, its eigenvalue or `U`. -/
@[blueprint "thm:far-field"
  (title := /-- Location and far field -/)
  (statement := /-- Let $C\ge0$. There is a constant $K$ such that the following holds for all $N$. Let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, and $H=\operatorname{diag}(V)+\sqrt tU$. Let $0<t$, $120\sqrt t\le r\le1\le rN$, $\#\{a:|V_a-E_0|\le r\}\le CrN$, $B\ge0$ and $|w_a|\le B(V_a-E_0)^2$ for all $a$. There is an event $A$ with $P(A^c)\le3e^{-rN}$ on which the following two bounds hold. (1) If $|E-E_0|\le r/2$, $N\le k+\#\{V\le E\}$ and $k<\#\{V\ge E\}$, then $|\lambda_k(H)-E|\le K\big(\sqrt{tr}+\frac tr\big)$, with $\lambda_k$ from \cref{def:sorted-eigenvalues}. (2) If $\|v\|=1$, $Hv=\mu v$, $|\mu-E_0|\le\Lambda$ and $\Lambda^2\le t$, then $$\Big|\sum_aw_a|v_a|^2-\frac tN\sum_{|V_a-E_0|>r}\frac{w_a}{(V_a-E_0)^2}\Big|\le KB\Big(t\sqrt r+\frac{t^{3/2}}r+\Lambda^2\Big).$$ -/)
  (proof := /-- The matrix $\sqrt tU$ is Gaussian by \cref{lem:gaussian-ensemble-sqrt-smul}. Let $A$ be the event of \cref{lem:far-field-norms,lem:measurable-good-set} for $S=\{|V-E_0|\le r\}$ and $u=rN$, with the sizes in \cref{lem:far-field-near-block,lem:far-field-quadratic}. On $A$, (1) is \cref{lem:diagonal-perturbation-location} at $E$ with threshold $r/2$, and (2) is \cref{lem:eigenvector-quadratic-weight} with $\varphi=31\sqrt t/r$ and \cref{lem:far-field-error,lem:far-field-mean-size}. -/)
  (latexEnv := "theorem")]
theorem exists_far_field.{u, v} {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {V w : n → ℝ}
      {E₀ t r B β : ℝ}, IsGaussianEnsemble U P β → 0 < t → 120 * √t ≤ r → r ≤ 1 →
      1 ≤ r * Fintype.card n → #{a | |V a - E₀| ≤ r} ≤ C * (r * Fintype.card n) → 0 ≤ B →
      (∀ a, |w a| ≤ B * (V a - E₀) ^ 2) →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ 3 * Real.exp (-(r * Fintype.card n)) ∧ ∀ ω ∈ A,
        (∀ (k : Fin (Fintype.card n)) (E : ℝ), |E - E₀| ≤ r / 2 →
          Fintype.card n ≤ k + #{a | V a ≤ E} → (k : ℕ) < #{a | E ≤ V a} →
          |(H ω).sortedEigenvalues k - E| ≤ K * (√(t * r) + t / r)) ∧
        ∀ (μ Λ : ℝ) (v : n → ℂ), H ω *ᵥ v = (μ : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
          |μ - E₀| ≤ Λ → Λ ^ 2 ≤ t →
          |∑ a, w a * ‖v a‖ ^ 2 -
            t / Fintype.card n * ∑ a with r < |V a - E₀|, w a / (V a - E₀) ^ 2| ≤
              K * B * (t * √r + t * √t / r + Λ ^ 2) := by
  set D := 4 * C + 3
  have hD : 0 ≤ D := by positivity
  set K₁ := 12 * √(2 * (2 * C + 1))
  refine ⟨K₁ + 3600 + (3 * K₁ ^ 2 + 384 * (D + √D) + 10 ^ 7), by positivity, ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ t r B _ hU ht htr hr1 hrN hs hB hw H
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hr : 0 < r := pos_of_mul_pos_left (one_pos.trans_le hrN) hN.le
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  have := hX.isProbabilityMeasure
  set s : Finset n := {a | |V a - E₀| ≤ r}
  have hsc : sᶜ = ({a | r < |V a - E₀|} : Finset n) := by
    ext a; simp [s]
  have hsr {a : n} (ha : a ∉ s) : r < |V a - E₀| := by simpa [s] using ha
  have hx {a : n} (ha : a ∉ s) : 0 < (V a - E₀) ^ 2 :=
    sq_pos_of_ne_zero (abs_pos.1 (hr.trans (hsr ha)))
  have hβ (a : n) (ha : a ∉ s) : |w a / (V a - E₀) ^ 2| ≤ B := by
    rw [abs_div, abs_of_pos (hx ha), div_le_iff₀ (hx ha)]; exact hw a
  obtain ⟨A, hA, hPA, hAn⟩ := exists_measurableSet_of_measureReal_not_le
    (measureReal_not_norm_le hX ht hτ s hB hβ (u := r * Fintype.card n) (by positivity)
      (mul_le_of_le_one_left hN.le hr1))
  refine ⟨A, hA, hPA, fun ω hω ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hAn ω hω
  have h₂' := h₂.trans (block_le ht hr hN hs)
  have h₃' := h₃.trans (quadratic_le ht hr hr1 hN hB hC hrN hs)
  have hst : √(t * r) = √t * √r := Real.sqrt_mul ht.le r
  have hR : 0 ≤ 3 * K₁ ^ 2 + 384 * (D + √D) + 10 ^ 7 := by positivity
  constructor
  · intro k E hE hk hk'
    have h₄ := IsHermitian.abs_sortedEigenvalues_diagonal_add_sub_le (E₀ := E) (r := r / 2)
      (hX.isHermitian ω) (fun a ha ↦ by
        have := abs_sub_le (V a) E E₀
        linarith [hsr ha]) (by positivity) h₁ h₂' (by linarith) hk hk'
    refine h₄.trans ?_
    have h₅ : 2 * (30 * √t) ^ 2 / (r / 2) = 3600 * (t / r) := by
      rw [mul_pow, Real.sq_sqrt ht.le]; field_simp; norm_num
    rw [h₅, hst]
    have : 0 ≤ t / r := by positivity
    have : 0 ≤ √t * √r := by positivity
    have : 0 ≤ K₁ := by positivity
    nlinarith [mul_nonneg hR ‹0 ≤ t / r›, mul_nonneg hR ‹0 ≤ √t * √r›,
      mul_nonneg ‹0 ≤ K₁› ‹0 ≤ t / r›]
  · intro μ Λ v hv hv1 hμ hΛ
    have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hμ
    have hΛt : Λ ≤ √t := Real.le_sqrt_of_sq_le hΛ
    have h₄ := abs_sum_mul_norm_sq_eigenvector_sub_le (φ := 31 * √t / r) hv hv1
      (fun a ha ↦ (hsr ha).le) hr h₁ h₂' h₃' hμ hB hw (by gcongr; linarith)
    have hy := abs_mul_sum_le ht hB (s := sᶜ) fun a ha ↦ hβ a (Finset.mem_compl.1 ha)
    have h₅ := error_le (K₁ := K₁) (Λ := Λ) (D := 384 * (D + √D)) (Real.sqrt_pos.2 ht)
      (Real.sqrt_pos.2 hr) (Real.sqrt_le_one.2 hr1) (by rwa [Real.sq_sqrt hr.le]) hB
      (by positivity) hy
    rw [Real.sq_sqrt hr.le, pow_succ √t 2, Real.sq_sqrt ht.le] at h₅
    rw [← hsc]
    refine h₄.trans (le_trans ?_ (h₅.trans ?_))
    · rw [hst, Real.sq_sqrt ht.le] at *
      have : 30 * √t + Λ ≤ 31 * √t := by linarith
      gcongr
    · have : 0 ≤ K₁ := by positivity
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
      linarith

/-- The scales `t ≈ x ^ (-1 + δ)` and `r = x ^ (-ρ)` for large `x`. -/
@[blueprint "lem:far-field-scales"
  (title := /-- The scales for powers -/)
  (statement := /-- Let $\kappa,\delta,K>0$, $0\le c<\min(\frac\rho2-\delta,\frac12-\frac32\delta-\rho)$. For large $x$ and all $t$ with $\kappa^{-1}x^{-1+\delta}\le t\le\kappa x^{-1+\delta}$ let $r=x^{-\rho}$ and $\Lambda=x^{-(1+c)/2}$. Then $120\sqrt t\le r\le1\le rx$, $\Lambda^2\le t$, $K(\sqrt{tr}+t/r)\le\frac12\Lambda$ and $t\sqrt r+t^{3/2}/r+\Lambda^2\le3x^{-1-c}$. -/)
  (proof := /-- Compare the exponents with \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_far_field_scales {κ δ ρ c K : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hcρ : c < ρ / 2 - δ) (hcρ' : c < 1 / 2 - 3 / 2 * δ - ρ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ t, 0 < t → x ^ (-1 + δ) ≤ κ * t → t ≤ κ * x ^ (-1 + δ) →
      120 * √t ≤ x ^ (-ρ) ∧ x ^ (-ρ) ≤ 1 ∧ 1 ≤ x ^ (-ρ) * x ∧ (x ^ (-(1 + c) / 2)) ^ 2 ≤ t ∧
        K * (√(t * x ^ (-ρ)) + t / x ^ (-ρ)) ≤ 1 / 2 * x ^ (-(1 + c) / 2) ∧
        t * √(x ^ (-ρ)) + t * √t / x ^ (-ρ) + (x ^ (-(1 + c) / 2)) ^ 2 ≤ 3 * x ^ (-1 - c) := by
  have key {a b : ℝ} (h : a < b) (M : ℝ) := Real.eventually_mul_rpow_le h M
  filter_upwards [eventually_ge_atTop 1,
    key (by linarith : (-1 + δ) / 2 < -ρ) (120 * √κ),
    key (by linarith : -1 - c < -1 + δ) κ,
    key (by linarith : (-1 + δ) / 2 + -ρ / 2 < -(1 + c) / 2) (4 * K * √κ),
    key (by linarith : -1 + δ + ρ < -(1 + c) / 2) (4 * K * κ),
    key (by linarith : -1 + δ + -ρ / 2 < -1 - c) κ,
    key (by linarith : -1 + δ + (-1 + δ) / 2 + ρ < -1 - c) (κ * √κ)]
    with x h1 e₁ e₂ e₃ e₄ e₅ e₆ t ht ht₁ ht₂
  have h0 : 0 < x := one_pos.trans_le h1
  have hs (a : ℝ) : √(x ^ a) = x ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le, mul_one_div]
  have hst : √t ≤ √κ * x ^ ((-1 + δ) / 2) := by
    rw [← hs, ← Real.sqrt_mul hκ.le]; exact Real.sqrt_le_sqrt ht₂
  have hd (a : ℝ) : a / x ^ (-ρ) = a * x ^ ρ := by rw [Real.rpow_neg h0.le, div_inv_eq_mul]
  have hΛ : (x ^ (-(1 + c) / 2)) ^ 2 = x ^ (-1 - c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  have g₁ : √(t * x ^ (-ρ)) ≤ √κ * x ^ ((-1 + δ) / 2 + -ρ / 2) := by
    rw [Real.sqrt_mul ht.le, hs, Real.rpow_add h0, ← mul_assoc]; gcongr
  have g₂ : t * x ^ ρ ≤ κ * x ^ (-1 + δ + ρ) := by
    rw [Real.rpow_add h0, ← mul_assoc]; gcongr
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [← Real.rpow_add_one h0.ne']; exact Real.one_le_rpow h1 (by linarith)
  · rw [hΛ]; exact le_of_mul_le_mul_left (e₂.trans ht₁) hκ
  · rw [hd]
    linarith [mul_le_mul_of_nonneg_left g₁ hK.le, mul_le_mul_of_nonneg_left g₂ hK.le]
  · rw [hd, hs, hΛ]
    have g₃ : t * x ^ (-ρ / 2) ≤ κ * x ^ (-1 + δ + -ρ / 2) := by
      rw [Real.rpow_add h0, ← mul_assoc]; gcongr
    have g₄ : t * √t * x ^ ρ ≤ κ * √κ * x ^ (-1 + δ + (-1 + δ) / 2 + ρ) := by
      calc _ ≤ κ * x ^ (-1 + δ) * (√κ * x ^ ((-1 + δ) / 2)) * x ^ ρ := by gcongr
        _ = _ := by rw [Real.rpow_add h0 _ ρ, Real.rpow_add h0 (-1 + δ) ((-1 + δ) / 2)]; ring
    linarith

/-- **Location and far field for powers of `N`.** The bounds of `RandomMatrix.exists_far_field` for `t` of
order `N ^ (-1 + δ)` and `r = N ^ (-ρ)`. The error is `K B N ^ (-1 - c)` for every `c ≥ 0` smaller than
`ρ / 2 - δ` and `1 / 2 - 3 δ / 2 - ρ`. The best choice is `ρ = (1 - δ) / 3`, which gives every
`c < (1 - 7 δ) / 6`. For `ρ = 2.1 δ` and small `δ` one gets every `c < δ / 20`. -/
@[blueprint "cor:far-field-powers"
  (title := /-- Location and far field for powers of the dimension -/)
  (statement := /-- Let $C\ge0$, $\kappa,\delta>0$ and $0\le c<\min(\frac\rho2-\delta,\frac12-\frac32\delta-\rho)$. There are constants $K$ and $N_0$ such that the following holds for $N\ge N_0$. Let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, and $H=\operatorname{diag}(V)+\sqrt tU$. Let $\kappa^{-1}N^{-1+\delta}\le t\le\kappa N^{-1+\delta}$, $r=N^{-\rho}$, $\#\{a:|V_a-E_0|\le r\}\le CrN$, $B\ge0$ and $|w_a|\le B(V_a-E_0)^2$ for all $a$. There is an event $A$ with $P(A^c)\le3e^{-N^{1-\rho}}$ on which the following two bounds hold. (1) If $|E-E_0|\le r/2$, $N\le k+\#\{V\le E\}$ and $k<\#\{V\ge E\}$, then $|\lambda_k(H)-E|\le\frac12N^{-(1+c)/2}$, with $\lambda_k$ from \cref{def:sorted-eigenvalues}. (2) If $\|v\|=1$, $Hv=\mu v$ and $|\mu-E_0|\le N^{-(1+c)/2}$, then $$\Big|\sum_aw_a|v_a|^2-\frac tN\sum_{|V_a-E_0|>r}\frac{w_a}{(V_a-E_0)^2}\Big|\le KBN^{-1-c}.$$ -/)
  (proof := /-- \cref{thm:far-field} with $\Lambda=N^{-(1+c)/2}$ and \cref{lem:far-field-scales}. -/)
  (latexEnv := "corollary")]
theorem exists_far_field_rpow.{u, v} {C κ δ ρ c : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hcρ : c < ρ / 2 - δ) (hcρ' : c < 1 / 2 - 3 / 2 * δ - ρ) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {V w : n → ℝ} {E₀ t B β : ℝ},
      let N : ℝ := Fintype.card n
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β →
      N ^ (-1 + δ) ≤ κ * t → t ≤ κ * N ^ (-1 + δ) →
      #{a | |V a - E₀| ≤ N ^ (-ρ)} ≤ C * (N ^ (-ρ) * N) → 0 ≤ B →
      (∀ a, |w a| ≤ B * (V a - E₀) ^ 2) →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ 3 * Real.exp (-(N ^ (-ρ) * N)) ∧ ∀ ω ∈ A,
        (∀ (k : Fin (Fintype.card n)) (E : ℝ), |E - E₀| ≤ N ^ (-ρ) / 2 →
          Fintype.card n ≤ k + #{a | V a ≤ E} → (k : ℕ) < #{a | E ≤ V a} →
          |(H ω).sortedEigenvalues k - E| ≤ 1 / 2 * N ^ (-(1 + c) / 2)) ∧
        ∀ (μ : ℝ) (v : n → ℂ), H ω *ᵥ v = (μ : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
          |μ - E₀| ≤ N ^ (-(1 + c) / 2) →
          |∑ a, w a * ‖v a‖ ^ 2 -
            t / N * ∑ a with N ^ (-ρ) < |V a - E₀|, w a / (V a - E₀) ^ 2| ≤
              K * B * N ^ (-1 - c) := by
  obtain ⟨K, hK, h⟩ := exists_far_field.{u, v} hC
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_far_field_scales hκ hδ hc hcρ hcρ' hK))
  refine ⟨3 * K, by positivity, N₀, ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ t B _ N hN hU ht₁ ht₂ hs hB hw H
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have ht : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hN0 _).trans_le ht₁) hκ.le
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hN₀ _ hN t ht ht₁ ht₂
  obtain ⟨A, hA, hPA, h⟩ := h hU ht g₁ g₂ g₃ hs hB hw
  refine ⟨A, hA, hPA, fun ω hω ↦ ⟨fun k E hE hk hk' ↦ ((h ω hω).1 k E hE hk hk').trans g₅,
    fun μ v hv hv1 hμ ↦ ((h ω hω).2 μ _ v hv hv1 hμ g₄).trans ?_⟩⟩
  calc _ ≤ K * B * (3 * N ^ (-1 - c)) := mul_le_mul_of_nonneg_left g₆ (by positivity)
    _ = _ := by ring

end RandomMatrix

end
