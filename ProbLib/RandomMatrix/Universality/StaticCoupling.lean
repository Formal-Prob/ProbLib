/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.CouplingPath
public import ProbLib.RandomMatrix.Universality.LabelPadding

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.EigenvaluePath
import ProbLib.LinearAlgebra.TraceNorm
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Universality.CouplingVelocity
import ProbLib.RandomMatrix.Universality.DeformedExpectation

/-!
# Static coupling of two deformed Gaussian matrices

Let `V` and `V'` be two decreasing sequences that look alike near the labels `i` and `r`. We show
that the eigenvalue gaps of `diagonal V + √t U` at `i` and of `diagonal V' + √t U'` at `r` are close
in mean for suitable GUE or GOE matrices `U` and `U'`, already for `t` of order `N ^ (-1 + δ)`.

Both sequences are padded so that the two labels agree, and joined by a path `Z ν` with velocity
`W ν`. By the Hellmann–Feynman formula the gap between the eigenvalues with labels `k` and `k'`
changes with the velocity `∑ a, W ν a (|v a| ^ 2 - |v' a| ^ 2)`, where `v` and `v'` are the
eigenvectors. The velocity `W ν` is a sum of two parts. The first is at most `N ^ (-1 + ε)`, and the
concentration of eigenvectors shows that the two sums differ by a further factor `N ^ (-b)`. The
second vanishes quadratically at `V i`, and the two sums agree with the same deterministic number up
to a smaller error. No stochastic process in time is used.

## Main statements

* `RandomMatrix.exists_static_coupling`: the coupling, with explicit exponents.

## Tags

random matrix, universality, eigenvalue gap, coupling
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Integration along the path -/

/-- The label `N` in a sequence of length `2 N` that is ordered near this label. -/
@[blueprint "lem:middle-label-count"
  (title := /-- The middle label of an ordered sequence -/)
  (statement := /-- Let $z_0,\dots,z_{2N-1}$ be real with $z_l\ge z_N$ for $l\le N$ and $z_l\le z_N$ for $l\ge N$. Then $2N\le N+\#\{z\le z_N\}$ and $N<\#\{z\ge z_N\}$. -/)
  (proof := /-- Count the labels $l\ge N$ and $l\le N$. -/)
  (latexEnv := "lemma")]
private theorem card_le_label_add {N : ℕ} {z : Fin (2 * N) → ℝ} {k : Fin (2 * N)}
    (hk : (k : ℕ) = N) (h : ∀ l, (l ≤ k → z k ≤ z l) ∧ (k ≤ l → z l ≤ z k)) :
    2 * N ≤ N + #{a | z a ≤ z k} ∧ N < #{a | z k ≤ z a} := by
  have h₁ : Ici k ⊆ ({a | z a ≤ z k} : Finset (Fin (2 * N))) := fun l hl ↦ by
    simpa using (h l).2 (mem_Ici.1 hl)
  have h₂ : Iic k ⊆ ({a | z k ≤ z a} : Finset (Fin (2 * N))) := fun l hl ↦ by
    simpa using (h l).1 (mem_Iic.1 hl)
  have c₁ := card_le_card h₁
  have c₂ := card_le_card h₂
  rw [Fin.card_Ici] at c₁
  rw [Fin.card_Iic] at c₂
  omega

/-- A polynomial bound for the velocity. -/
@[blueprint "lem:coupling-velocity-polynomial"
  (title := /-- Polynomial bound for the velocity -/)
  (statement := /-- Let $M=2N$, $\varepsilon\le1$, $K\ge0$, $1+4K\le N$, $|x|\le2N^2$ and $|y|\le M^{-1+\varepsilon}+Kx^2$. Then $|y|\le M^5$. -/)
  (proof := /-- $|y|\le1+4KN^4\le(1+4K)N^4$. -/)
  (latexEnv := "lemma")]
private theorem abs_velocity_le {N M K ε x y : ℝ} (hε1 : ε ≤ 1) (hN : 1 + 4 * K ≤ N)
    (hK : 0 ≤ K) (hM : M = 2 * N) (hx : |x| ≤ 2 * N ^ 2) (hy : |y| ≤ M ^ (-1 + ε) + K * x ^ 2) :
    |y| ≤ M ^ (5 : ℝ) := by
  have hN1 : 1 ≤ N := by linarith
  have h₁ : M ^ (-1 + ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h₂ : x ^ 2 ≤ (2 * N ^ 2) ^ 2 := by rw [← sq_abs x]; gcongr
  have h₃ : K * x ^ 2 ≤ K * (2 * N ^ 2) ^ 2 := by gcongr
  have h₄ : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  have h₅ : (1 + 4 * K) * N ^ 4 ≤ N * N ^ 4 := by gcongr
  rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, hM]
  nlinarith

/-- The coupling for the padded sequences. -/
@[blueprint "prop:padded-coupling"
  (title := /-- Coupling of the padded sequences -/)
  (statement := /-- Let $c_1,c,C,\kappa>0$, $m\in\mathbb R$, $0<\delta\le\frac18$, $0\le\varepsilon<\varepsilon^\prime$ and $\theta\ge0$ with $\theta+\varepsilon^\prime<\delta/12$. There is $N_0$ such that the following holds for $N\ge N_0$, $M=2N$ and $L=N^2$. Let $U$ be a GUE or a GOE matrix of size $M$, \cref{def:gaussian-ensemble-beta}. Let $V,V^\prime\in\mathbb R^N$ be decreasing with entries in $[-L,L]$, rigid near $i$ and $r$ with the same density, constants $c_1,c,C$ and error at most $N^{-1+\varepsilon}$, \cref{def:rigid-near}, with $V^\prime_r=V_i$ and $|V_i|+c\le L$. Let $M^{-1+\delta}\le\kappa T$, $T\le\kappa M^{-1+\delta}$ and $|N-k^\prime|\le m$. Let $\hat V,\hat V^\prime$ be the padded sequences of \cref{def:label-padding}. Then the difference of $(\lambda_N-\lambda_{k^\prime})(\operatorname{diag}\hat V^\prime+\sqrt TU)$ and $(\lambda_N-\lambda_{k^\prime})(\operatorname{diag}\hat V+\sqrt TU)$, \cref{def:sorted-eigenvalues}, has $L^1$ norm at most $M^{-1-\theta}$. -/)
  (proof := /-- Take the path $Z_\nu$ of \cref{thm:padded-coupling-path}. The bound for the velocity in \cref{prop:coupling-velocity} holds for each $\nu$ with $E_0=V_i=(Z_\nu)_N$: $Z_\nu$ is regular near $V_i$, its order near the label $N$ gives the two counts by \cref{lem:middle-label-count}, and $W_\nu$ is polynomially bounded by \cref{lem:coupling-velocity-polynomial}. Conclude with \cref{thm:eigenvalue-difference-path,lem:diagonal-path-derivative,lem:real-diagonal-form,lem:real-diagonal-adjoint,lem:gaussian-ensemble-sqrt-smul}. -/)
  (latexEnv := "proposition")]
private theorem exists_padded_gap_bound.{v} {c₁ c C κ δ ε ε' θ m : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c)
    (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hε : 0 ≤ ε) (hεε' : ε < ε')
    (hθ : 0 ≤ θ) (hθε : θ + ε' < δ / 12) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {i r : Fin N} {ϱ e T β : ℝ} {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ},
      let M : ℝ := Fintype.card (Fin (2 * N))
      let L : ℝ := N ^ 2
      N₀ ≤ N → IsGaussianEnsemble U P β → Antitone V → Antitone V' → (∀ j, |V j| ≤ L) →
      (∀ j, |V' j| ≤ L) → |V i| + c ≤ L → e ≤ (N : ℝ) ^ (-1 + ε) → IsRigidNear V i ϱ c₁ c C e →
      IsRigidNear V' r ϱ c₁ c C e → V' r = V i → M ^ (-1 + δ) ≤ κ * T → T ≤ κ * M ^ (-1 + δ) →
      ∀ k k' : Fin (Fintype.card (Fin (2 * N))), (k : ℕ) = N → |(k : ℝ) - k'| ≤ m →
      let gap := fun (z : Fin (2 * N) → ℝ) ω ↦
        (diagonal (fun a ↦ (z a : ℂ)) + √T • U ω).sortedEigenvalues k -
          (diagonal (fun a ↦ (z a : ℂ)) + √T • U ω).sortedEigenvalues k'
      Integrable (fun ω ↦ gap (labelPadding V' r L) ω - gap (labelPadding V i L) ω) P ∧
        ∫ ω, |gap (labelPadding V' r L) ω - gap (labelPadding V i L) ω| ∂P ≤ M ^ (-1 - θ) := by
  obtain ⟨K, hK, c₀, hc₀, c', hc', C', hC', N₁, hpath⟩ :=
    exists_padded_coupling_path (ε := ε) (ε' := ε') hc₁ hc hC hε (by linarith) hεε'
  obtain ⟨N₂, hvel⟩ := exists_velocity_bound.{0, v} (A := 5) (m := m) hc₀ hc' hC'.le hK.le hκ hδ
    hδ' hθ (hε.trans hεε'.le) hθε (by norm_num)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (1 + 4 * K)
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N V V' i r ϱ e T _ Ω _ P U M L hN hU hV hV' hVL hVL' hL he hR hR' hVV hT hT' k k' hk hkk gap
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃'⟩ := hN
  have hNK : 1 + 4 * K ≤ N := hN₃.trans (Nat.cast_le.2 hN₃')
  have hM : M = 2 * N := by simp [M]
  have hM' : ((2 * N : ℕ) : ℝ) = M := by simp [M]
  have hM1 : 1 ≤ M := by linarith
  have : Nonempty (Fin (2 * N)) := ⟨⟨k, by simpa using k.isLt⟩⟩
  obtain ⟨Z, W, hZ0, hZ1, hZE, hZd, hWc, hZ⟩ := hpath hN₁ he hR hR' hVV hL
  rw [hM'] at hZ
  have hT0 : 0 < T :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos (by linarith) _).trans_le hT) hκ.le
  obtain ⟨τ, hX, -, -⟩ := exists_isGaussianHermitian_sqrt_smul hU hT0.le
  have := hX.isProbabilityMeasure
  let l₀ : Fin (2 * N) := ⟨N, by simpa [hk] using k.isLt⟩
  have key := integral_abs_sub_sortedEigenvalues_path_le (P := P) (k := k) (k' := k')
    (D := fun ν ↦ diagonal fun a ↦ (Z ν a : ℂ)) (D' := fun ν ↦ diagonal fun a ↦ (W ν a : ℂ))
    (X := fun ω ↦ √T • U ω) (B := M ^ (-1 - θ))
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hX.measurable i j) hX.isHermitian
    (fun ν _ ↦ isHermitian_diagonal_ofReal _) (fun ν hν ↦ hasDerivAt_diagonal_ofReal (hZd ν hν))
    ((Continuous.matrix_diagonal (by fun_prop : Continuous fun (w : Fin (2 * N) → ℝ) a ↦
      (w a : ℂ))).comp_continuousOn hWc) (by positivity) fun ν hν ↦ ?_
  · simpa only [hZ0, hZ1] using key
  · obtain ⟨z₁, z₂, -, z₄, z₅⟩ := hZ ν (Set.Ioo_subset_Icc_self hν)
    have hz : Z ν l₀ = V i := hZE ν l₀ rfl
    obtain ⟨n₁, n₂⟩ := card_le_label_add (z := Z ν) (k := l₀) rfl fun l ↦
      z₄ hV hV' hVL hVL' l₀ l (by rw [hz, sub_self, abs_zero]; exact hc₀.le)
    rw [hz] at n₁ n₂
    obtain ⟨Ψ, hΨ, hΨB, hΨω⟩ := hvel (hN₂.trans (by simp; omega)) hU z₂ (by
        rw [mul_div_cancel₀ _ (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)) hT hT' z₁
      (fun a ↦ abs_velocity_le (by linarith) hNK hK.le hM
        (z₅ hVL hVL' a) (z₁ a)) (by rw [hk, Fintype.card_fin]; exact n₁) (by rw [hk]; exact n₂) hkk
    refine ⟨Ψ, hΨ, hΨB, .of_forall fun ω v v' hv hv1 hv' hv1' ↦ ?_⟩
    rw [re_star_dotProduct_diagonal_mulVec, re_star_dotProduct_diagonal_mulVec]
    exact hΨω ω v v' hv hv1 hv' hv1'

/-! ### Removing the padding -/

open scoped Matrix.Norms.L2Operator in
/-- A crude bound for the eigenvalues of a block. -/
@[blueprint "lem:block-eigenvalue-crude"
  (title := /-- Crude bound for the eigenvalues of a block -/)
  (statement := /-- Let $|V_j|\le R$, $t\le1$, let $u$ be a matrix of size $2N$ and $u_i$ its block on the labels of \cref{def:label-shift}. Then $|\lambda_k(\operatorname{diag}(V)+\sqrt t\sqrt2u_i)|\le R+2\big(\sum_{ab}|u_{ab}|^2\big)^{1/2}$. -/)
  (proof := /-- \cref{cor:sorted-eigenvalues-norm,lem:opnorm-le-hs,lem:label-shift-injective}. -/)
  (latexEnv := "lemma")]
private theorem abs_sortedEigenvalues_block_le {N : ℕ} {V : Fin N → ℝ} {R t : ℝ}
    (hV : ∀ j, |V j| ≤ R) (hR : 0 ≤ R) (ht1 : t ≤ 1)
    (u : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) (i : Fin N) (k : Fin (Fintype.card (Fin N))) :
    |(diagonal (fun l ↦ (V l : ℂ)) + √t • √2 •
      u.submatrix (labelShift i) (labelShift i)).sortedEigenvalues k| ≤
        R + 2 * √(∑ a, ∑ b, ‖u a b‖ ^ 2) := by
  have h₁ : ‖diagonal fun l ↦ (V l : ℂ)‖ ≤ R := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hR]
    intro l
    rw [Complex.norm_real]
    exact hV l
  have h₂ : ‖u.submatrix (labelShift i) (labelShift i)‖ ≤ √(∑ a, ∑ b, ‖u a b‖ ^ 2) := by
    refine (l2_opNorm_le_sqrt_sum_norm_sq _).trans (Real.sqrt_le_sqrt ?_)
    simp only [submatrix_apply]
    have h {g : Fin (2 * N) → ℝ} (hg : ∀ a, 0 ≤ g a) : ∑ a, g (labelShift i a) ≤ ∑ a, g a :=
      (Finset.sum_map univ ⟨_, labelShift_injective i⟩ g).symm.trans_le
        (Finset.sum_le_univ_sum_of_nonneg hg)
    exact (Finset.sum_le_sum fun a _ ↦ h fun b ↦ by positivity).trans
      (h (g := fun a ↦ ∑ b, ‖u a b‖ ^ 2) fun a ↦ by positivity)
  refine (abs_sortedEigenvalues_le_norm _ k).trans ((norm_add_le _ _).trans (add_le_add h₁ ?_))
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h₃ : √t * √2 ≤ 2 := by
    have : √t ≤ 1 := Real.sqrt_le_one.2 ht1
    have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc √t * √2 ≤ 1 * 2 := by gcongr
      _ = 2 := one_mul _
  gcongr

/-- The expected squared Hilbert–Schmidt norm of a GUE or GOE matrix. -/
@[blueprint "lem:gaussian-ensemble-hs-moment"
  (title := /-- Expected Hilbert–Schmidt norm -/)
  (statement := /-- Let $U$ be a GUE or a GOE matrix of size $N$, \cref{def:gaussian-ensemble-beta}. Then $E\sum_{ab}|U_{ab}|^2\le2N$. -/)
  (proof := /-- The variances of the entries are at most $2/N$, \cref{lem:gue-variances,lem:goe-variances}. They are finite by \cref{lem:gaussian-matrix-entries,lem:gaussian-hermitian-probability}. -/)
  (latexEnv := "lemma")]
private theorem integral_sum_norm_sq_le [DecidableEq n] [Nonempty n] {U : Ω → Matrix n n ℂ}
    {β : ℝ} (hU : IsGaussianEnsemble U P β) : Integrable (fun ω ↦ ∑ a, ∑ b, ‖U ω a b‖ ^ 2) P ∧
      ∫ ω, ∑ a, ∑ b, ‖U ω a b‖ ^ 2 ∂P ≤ 2 * Fintype.card n := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨_, hm, hv⟩ : IsProbabilityMeasure P ∧ (∀ a b, MemLp (fun ω ↦ U ω a b) 2 P) ∧
      ∀ a b, ∫ ω, ‖U ω a b‖ ^ 2 ∂P ≤ 2 / Fintype.card n := by
    rcases hU with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨h.isProbabilityMeasure, h.hasGaussianLaw.memLp_two_apply, fun a b ↦
        (h.varianceMatrix_eq a b).trans_le ?_⟩
      split_ifs
      · exact le_rfl
      · gcongr
        norm_num
    · refine ⟨h.isProbabilityMeasure, h.hasGaussianLaw.memLp_two_apply, fun a b ↦
        (h.varianceMatrix_eq a b).trans_le ?_⟩
      rw [← one_div]
      gcongr
      norm_num
  have hi (a b : n) : Integrable (fun ω ↦ ‖U ω a b‖ ^ 2) P := (hm a b).integrable_norm_pow'
  refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
  calc _ ≤ ∑ _a : n, ∑ _b : n, 2 / (Fintype.card n : ℝ) := Finset.sum_le_sum fun a _ ↦ by
        rw [integral_finsetSum _ fun b _ ↦ hi a b]
        exact Finset.sum_le_sum fun b _ ↦ hv a b
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        field_simp

/-- A small change on an event and a crude bound outside. -/
@[blueprint "lem:coupled-expectation-from-event"
  (title := /-- Expectation from an event and a crude bound -/)
  (statement := /-- Let $x$ be a random variable, $y$ and $S\ge0$ integrable, $N>0$, $q,B,C\ge0$, and $A$ an event with $P(A^c)\le p$. Let $|x|\le|y|+q$ on $A$ and $|x|\le B+C\sqrt S$ everywhere. Then $x$ is integrable and $E|x|\le E|y|+q+(B+CN)p+CN^{-1}ES$. -/)
  (proof := /-- \cref{lem:expectation-from-event} and $\sqrt S\le N^{-1}S+N$. -/)
  (latexEnv := "lemma")]
private theorem integral_abs_le_of_coupling_event {x y S : Ω → ℝ} {A : Set Ω} {q B C N p E E' : ℝ}
    [IsProbabilityMeasure P] (hA : MeasurableSet A) (hx : Measurable x) (hy : Integrable y P)
    (hS : Integrable S P) (hS0 : ∀ ω, 0 ≤ S ω) (hN : 0 < N) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hp : P.real Aᶜ ≤ p) (hE : ∫ ω, |y ω| ∂P ≤ E) (hE' : ∫ ω, S ω ∂P ≤ E')
    (h : ∀ ω ∈ A, |x ω| ≤ |y ω| + q) (h' : ∀ ω, |x ω| ≤ B + C * √(S ω)) :
    Integrable x P ∧
      ∫ ω, |x ω| ∂P ≤ E + q + (B + C * N) * p + C * N⁻¹ * E' := by
  have hsq (ω : Ω) : √(S ω) ≤ N⁻¹ * S ω + N := by
    have h₁ := Real.sq_sqrt (hS0 ω)
    rw [← sub_nonneg]
    have : N⁻¹ * S ω + N - √(S ω) = N⁻¹ * ((√(S ω) - N / 2) ^ 2 + 3 / 4 * N ^ 2) := by
      nth_rewrite 1 [← h₁]; field_simp; ring
    rw [this]
    positivity
  have hi₁ : Integrable (fun ω ↦ |y ω| + q) P := hy.abs.add (integrable_const q)
  have hi₂ : Integrable (fun ω ↦ C * N⁻¹ * S ω) P := hS.const_mul _
  have h₀ (ω : Ω) : 0 ≤ C * N⁻¹ * S ω := mul_nonneg (by positivity) (hS0 ω)
  have key := MeasureTheory.integral_abs_le_of_event (x := x) (M := B + C * N) hA (hi₁.add hi₂)
    (fun ω hω ↦ (h ω hω).trans (le_add_of_nonneg_right (h₀ ω))) fun ω ↦ by
      have := mul_le_mul_of_nonneg_left (hsq ω) hC
      change _ ≤ |y ω| + q + C * N⁻¹ * S ω + (B + C * N)
      linarith [h' ω, abs_nonneg (y ω)]
  refine ⟨key.2 hx.aestronglyMeasurable, key.1.trans ?_⟩
  change ∫ ω, |y ω| + q + C * N⁻¹ * S ω ∂P + _ ≤ _
  rw [integral_add hi₁ hi₂, integral_add hy.abs (integrable_const q), integral_const_mul,
    integral_const, probReal_univ, one_smul, add_right_comm]
  gcongr

/-- The errors from the padding are negligible. -/
@[blueprint "lem:padding-error-scales"
  (title := /-- Scales for the padding -/)
  (statement := /-- Let $\delta\le\frac18$, $0\le\theta<\theta^\prime<\frac18$ and $\kappa,c\in\mathbb R$. For all large $x$ the numbers $x+c$, $2x+170$ and $x$ are at most $x^2$, $\kappa x^{-1+\delta}\le1$, and for all $t\le\kappa x^{-1+\delta}$, $$(2x)^{-1-\theta^\prime}+\frac{4\cdot3600\,t}{x^2}+(4x+8x^4)e^{-2x}+32x^{-3}\le x^{-1-\theta}.$$ -/)
  (proof := /-- Compare exponents, \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_padding_scales {κ δ θ θ' c : ℝ} (hδ : δ ≤ 1 / 8) (hθ0 : 0 ≤ θ)
    (hθ : θ < θ') (hθ' : θ' < 1 / 8) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ x + c ≤ x ^ 2 ∧ 2 * x + 170 ≤ x ^ 2 ∧ x ≤ x ^ 2 ∧
      κ * x ^ (-1 + δ) ≤ 1 ∧ ∀ t, t ≤ κ * x ^ (-1 + δ) →
        (2 * x) ^ (-1 - θ') + 4 * (3600 * t / x ^ 2) + (4 * x + 8 * x ^ (4 : ℝ)) *
          Real.exp (-(2 * x)) + 8 * (x ^ (4 : ℝ))⁻¹ * (4 * x) ≤ x ^ (-1 - θ) := by
  have hexp : Tendsto (fun x : ℝ ↦ x ^ (7 : ℝ) * Real.exp (-2 * x)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ two_pos
  filter_upwards [eventually_ge_atTop 200, eventually_ge_atTop (1 + |c|),
    Real.eventually_mul_rpow_le (by linarith : -1 + δ < 0) κ,
    Real.eventually_mul_rpow_le (by linarith : -1 - θ' < -1 - θ) 4,
    Real.eventually_mul_rpow_le (by linarith : -2 + (-1 + δ) < -1 - θ) (4 * 4 * 3600 * κ),
    Real.eventually_mul_rpow_le (by linarith : (-3 : ℝ) < -1 - θ) (4 * 12),
    Real.eventually_mul_rpow_le (by linarith : (-3 : ℝ) < -1 - θ) (4 * 32),
    hexp.eventually_le_const one_pos] with x hx hxc h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 < x := by linarith
  have hc := le_abs_self c
  have hc' := abs_nonneg c
  rw [Real.rpow_zero] at h₁
  have hx3 : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg h0.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hx4 : x ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hx7 : x ^ (7 : ℝ) = x ^ 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hx3] at h₄ h₅
  refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith, h₁, fun t ht ↦ ?_⟩
  have g₁ : (2 * x) ^ (-1 - θ') ≤ x ^ (-1 - θ') := by
    exact Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)
  have g₂ : 4 * (3600 * t / x ^ 2) ≤ 4 * 3600 * κ * x ^ (-2 + (-1 + δ)) := by
    rw [Real.rpow_add h0, Real.rpow_neg h0.le, Real.rpow_two]
    calc _ ≤ 4 * (3600 * (κ * x ^ (-1 + δ)) / x ^ 2) := by gcongr
      _ = _ := by ring
  have g₃ : (4 * x + 8 * x ^ (4 : ℝ)) * Real.exp (-(2 * x)) ≤ 12 * (x ^ 3)⁻¹ := by
    rw [hx7, ← le_div_iff₀' (by positivity), neg_mul] at h₆
    have : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    rw [hx4]
    calc _ ≤ (12 * x ^ 4) * (1 / x ^ 7) := by gcongr; linarith
      _ = _ := by field_simp
  have g₄ : 8 * (x ^ (4 : ℝ))⁻¹ * (4 * x) = 32 * (x ^ 3)⁻¹ := by
    rw [hx4]; field_simp; ring
  linarith

/-- The scale of the time for the matrix of twice the size. -/
@[blueprint "lem:double-size-scales"
  (title := /-- The time for twice the size -/)
  (statement := /-- Let $x>0$, $0\le\delta\le1$, $\kappa,t\ge0$, $x^{-1+\delta}\le\kappa t$ and $t\le\kappa x^{-1+\delta}$. The same bounds hold for $2x$, $2t$ and $4\kappa$ in place of $x$, $t$ and $\kappa$. -/)
  (proof := /-- $\frac12\le2^{-1+\delta}\le1$. -/)
  (latexEnv := "lemma")]
private theorem two_mul_scales {x κ δ t : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) (h : x ^ (-1 + δ) ≤ κ * t) (h' : t ≤ κ * x ^ (-1 + δ)) :
    (2 * x) ^ (-1 + δ) ≤ 4 * κ * (2 * t) ∧ 2 * t ≤ 4 * κ * (2 * x) ^ (-1 + δ) := by
  have hp : 0 < x ^ (-1 + δ) := Real.rpow_pos_of_pos hx _
  have h₁ : (2 : ℝ) ^ (-1 + δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have h₂ : 1 / 2 ≤ (2 : ℝ) ^ (-1 + δ) := by
    have := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (-1 : ℝ) ≤ -1 + δ)
    rwa [Real.rpow_neg_one, ← one_div] at this
  rw [Real.mul_rpow zero_le_two hx.le]
  have h₃ : 0 ≤ κ * t := by positivity
  have h₄ : 0 ≤ κ * x ^ (-1 + δ) := by positivity
  constructor
  · calc _ ≤ 1 * x ^ (-1 + δ) := by gcongr
      _ ≤ _ := by linarith
  · calc 2 * t ≤ 4 * κ * (1 / 2 * x ^ (-1 + δ)) := by linarith
      _ ≤ _ := by gcongr

/-- Differences of ordered eigenvalues of a block are measurable. -/
@[blueprint "lem:block-gap-measurable"
  (title := /-- Measurability of a difference of eigenvalues -/)
  (statement := /-- Let $U$ be a random matrix of size $2N$ and $U_j$ its block on the labels of \cref{def:label-shift}. The differences of ordered eigenvalues of $\operatorname{diag}(z)+\sqrt t\sqrt2U_j$ are measurable. -/)
  (proof := /-- \cref{cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "lemma")]
private theorem measurable_gap_block {N : ℕ} {U : Ω → Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ}
    (hU : ∀ a b, Measurable fun ω ↦ U ω a b) {t : ℝ} (z : Fin N → ℝ) (j : Fin N)
    (a b : Fin (Fintype.card (Fin N))) :
    Measurable fun ω ↦ (diagonal (fun a ↦ (z a : ℂ)) + √t • √2 •
        (U ω).submatrix (labelShift j) (labelShift j)).sortedEigenvalues a -
      (diagonal (fun a ↦ (z a : ℂ)) + √t • √2 •
        (U ω).submatrix (labelShift j) (labelShift j)).sortedEigenvalues b := by
  have h : Measurable fun ω ↦ diagonal (fun a ↦ (z a : ℂ)) + √t • √2 •
      (U ω).submatrix (labelShift j) (labelShift j) := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    exact (((hU _ _).const_smul √2).const_smul √t).const_add _
  exact ((measurable_pi_apply a).comp (measurable_sortedEigenvalues.comp h)).sub
    ((measurable_pi_apply b).comp (measurable_sortedEigenvalues.comp h))

/-- The triangle inequality for two differences of differences. -/
@[blueprint "lem:gap-difference-triangle"
  (title := /-- Differences of differences -/)
  (statement := /-- If $|a_j-b_j|\le q$ for $j=1,\dots,4$, then $|(b_1-b_2)-(b_3-b_4)|\le|(a_3-a_4)-(a_1-a_2)|+4q$. -/)
  (proof := /-- The triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem abs_gap_sub_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q : ℝ} (h₁ : |a₁ - b₁| ≤ q)
    (h₂ : |a₂ - b₂| ≤ q) (h₃ : |a₃ - b₃| ≤ q) (h₄ : |a₄ - b₄| ≤ q) :
    |(b₁ - b₂) - (b₃ - b₄)| ≤ |(a₃ - a₄) - (a₁ - a₂)| + 4 * q := by
  rw [abs_sub_comm (a₃ - a₄)]
  have e : (b₁ - b₂) - (b₃ - b₄) = (a₁ - a₂ - (a₃ - a₄)) +
      (-(a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) - (a₄ - b₄)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_le] at *
  constructor <;> linarith

/-- **Static coupling.** Let `V` and `V'` be decreasing sequences of length `N` that look like
quantiles of the same local density `ϱ` near the labels `i` and `r`. With one Gaussian matrix `U` of
size `2 N`, the gaps of `diagonal V + √t U_i` at the label `i` and of `diagonal V' + √t U_r` at the
label `r` differ in mean by at most `N ^ (-1 - θ)`, which is smaller than the typical gap `1 / N`.
Here `U_i` and `U_r` are `√2` times two diagonal blocks of `U`; each is a GUE or GOE matrix of size
`N`. The time is `t ≍ N ^ (-1 + δ)`.

The exponents satisfy `θ + ε < δ / 12`, where `ε` is the exponent of the rigidity of `V` and `V'`.
The bound `δ / 12` comes from the concentration of eigenvectors,
`RandomMatrix.exists_abs_sum_mul_norm_sq_eigenvector_sub_le_rpow`; all other errors are smaller. The
labels are `k = i`, `l = i + j`, `k' = r` and `l' = r + j` with an integer `|j| ≤ m`. The threshold
`N₀` depends only on `c₁`, `c`, `C`, `κ`, `δ`, `ε`, `θ` and `m`. For `m < 0` there are no such
labels. -/
@[blueprint "thm:static-coupling"
  (title := /-- Static coupling -/)
  (statement := /-- Let $c_1,c,C,\kappa>0$, $m\in\mathbb R$, $0<\delta\le\frac18$ and $\varepsilon,\theta\ge0$ with $\theta+\varepsilon<\delta/12$. There is $N_0$ such that the following holds for $N\ge N_0$. Let $\hat U$ be a GUE or a GOE matrix of size $2N$, \cref{def:gaussian-ensemble-beta}. Let $V,V^\prime\in\mathbb R^N$ be decreasing with entries in $[-N,N]$, rigid near $i$ and near $r$ with the same density $\varrho$, constants $c_1,c,C$ and error $N^{-1+\varepsilon}$, \cref{def:rigid-near}, and let $V^\prime_r=V_i$. Let $N^{-1+\delta}\le\kappa t$ and $t\le\kappa N^{-1+\delta}$. Let $U_i=\sqrt2(\hat U_{e_i(a)e_i(b)})_{ab}$ with the shift $e_i$ of \cref{def:label-shift}, $H=\operatorname{diag}(V)+\sqrt tU_i$ and $H^\prime=\operatorname{diag}(V^\prime)+\sqrt tU_r$. For $|j|\le m$ and the ordered eigenvalues of \cref{def:sorted-eigenvalues}, $$E\big|\big(\lambda_i(H)-\lambda_{i+j}(H)\big)-\big(\lambda_r(H^\prime)-\lambda_{r+j}(H^\prime)\big)\big|\le N^{-1-\theta}.$$ Both $U_i$ and $U_r$ are GUE or GOE matrices of size $N$, \cref{lem:gaussian-ensemble-label-block}. -/)
  (proof := /-- Pad both sequences with $L=N^2$. By \cref{thm:label-padding} the eigenvalues of $H$ and $H^\prime$ are within $3600t/L$ of those of the padded matrices with labels $N$ and $N+j$, outside an event of probability $e^{-2N}$. \cref{prop:padded-coupling} with the time $2t$, \cref{lem:double-size-scales}, bounds the padded difference. Outside the event use \cref{lem:block-eigenvalue-crude,lem:gaussian-ensemble-hs-moment}. Combine by \cref{lem:gap-difference-triangle,lem:coupled-expectation-from-event,lem:block-gap-measurable,lem:padding-error-scales,lem:gaussian-ensemble-sqrt-smul}. -/)
  (latexEnv := "theorem")]
theorem exists_static_coupling.{v} {c₁ c C κ δ ε θ : ℝ} (m : ℝ) (hc₁ : 0 < c₁) (hc : 0 < c)
    (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hθε : θ + ε < δ / 12) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {i r : Fin N} {ϱ t β : ℝ} {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ},
      N₀ ≤ N → IsGaussianEnsemble U P β → Antitone V → Antitone V' → (∀ j, |V j| ≤ N) →
      (∀ j, |V' j| ≤ N) → IsRigidNear V i ϱ c₁ c C (N ^ (-1 + ε)) →
      IsRigidNear V' r ϱ c₁ c C (N ^ (-1 + ε)) → V' r = V i → (N : ℝ) ^ (-1 + δ) ≤ κ * t →
      t ≤ κ * (N : ℝ) ^ (-1 + δ) →
      ∀ k l k' l' : Fin (Fintype.card (Fin N)), (k : ℕ) = i → (k' : ℕ) = r →
      (l : ℕ) + r = l' + i → |(l : ℝ) - i| ≤ m →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) +
        √t • √2 • (U ω).submatrix (labelShift i) (labelShift i)
      let H' := fun ω ↦ diagonal (fun a ↦ (V' a : ℂ)) +
        √t • √2 • (U ω).submatrix (labelShift r) (labelShift r)
      Integrable (fun ω ↦ ((H ω).sortedEigenvalues k - (H ω).sortedEigenvalues l) -
        ((H' ω).sortedEigenvalues k' - (H' ω).sortedEigenvalues l')) P ∧
      ∫ ω, |((H ω).sortedEigenvalues k - (H ω).sortedEigenvalues l) -
        ((H' ω).sortedEigenvalues k' - (H' ω).sortedEigenvalues l')| ∂P ≤ (N : ℝ) ^ (-1 - θ) := by
  obtain ⟨ε', hε', hθε'⟩ := exists_between (by linarith : ε < δ / 12 - θ)
  obtain ⟨θ', hθ', hθε''⟩ := exists_between (by linarith : θ < δ / 12 - ε')
  obtain ⟨N₁, h₁⟩ := exists_padded_gap_bound.{v} (κ := 4 * κ) (m := m) hc₁ hc hC (by positivity) hδ
    hδ' hε hε' (hθ.trans hθ'.le) (by linarith : θ' + ε' < δ / 12)
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_padding_scales (κ := κ) (c := c) hδ' hθ hθ' (by linarith)))
  refine ⟨max N₁ N₂, ?_⟩
  intro N V V' i r ϱ t _ Ω _ P U hN hU hV hV' hVN hVN' hR hR' hVV ht ht' k l k' l' hk hk' hll hl H
    H'
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.1 hN
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := h₂ N hN₂
  have h0 : (0 : ℝ) < N := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos h0 _).trans_le ht) hκ.le
  have ht1 : t ≤ 1 := ht'.trans s₅
  have hi := i.isLt
  have hr := r.isLt
  have hl₂ : (l : ℕ) < N := by simpa using l.isLt
  have hl₂' : (l' : ℕ) < N := by simpa using l'.isLt
  have : Nonempty (Fin (2 * N)) := ⟨labelShift i i⟩
  obtain ⟨τ, hX, -, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht0.le
  have := hX.isProbabilityMeasure
  let kk : Fin (Fintype.card (Fin (2 * N))) := ⟨N, by simp; omega⟩
  let ll : Fin (Fintype.card (Fin (2 * N))) := ⟨N - i + l, by simp; omega⟩
  obtain ⟨T₁, T₂⟩ := two_mul_scales h0 hδ.le (by linarith) hκ.le ht0.le ht ht'
  obtain ⟨g₁, g₂⟩ := h₁ (T := 2 * t) hN₁ hU hV hV' (fun j ↦ (hVN j).trans s₄)
    (fun j ↦ (hVN' j).trans s₄) (by linarith [hVN i]) le_rfl hR hR' hVV
    (by simpa using T₁) (by simpa using T₂) kk ll rfl (by
      simp only [kk, ll]
      rw [Nat.cast_add, Nat.cast_sub hi.le, abs_sub_comm]
      convert hl using 2; ring)
  obtain ⟨A, hA, hPA, hAω⟩ := exists_abs_sortedEigenvalues_labelPadding_sub_le hU
  obtain ⟨S₁, S₂⟩ := integral_sum_norm_sq_le hU
  have hm := measurable_gap_block (U := U) (t := t) (fun a b ↦ by
    exact hU.isGaussianHermitian.measurable a b)
  have hsq : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  have hx₁ (ω : Ω) (hω : ω ∈ A) := abs_gap_sub_le
    (hAω ω hω i ht0.le hN2 hVN (by linarith) k kk (by simp only [kk]; omega))
    (hAω ω hω i ht0.le hN2 hVN (by linarith) l ll rfl)
    (hAω ω hω r ht0.le hN2 hVN' (by linarith) k' kk (by simp only [kk]; omega))
    (hAω ω hω r ht0.le hN2 hVN' (by linarith) l' ll (by simp only [ll]; omega))
  have hx₂ (ω : Ω) : |((H ω).sortedEigenvalues k - (H ω).sortedEigenvalues l) -
      ((H' ω).sortedEigenvalues k' - (H' ω).sortedEigenvalues l')| ≤
        4 * N + 8 * √(∑ a, ∑ b, ‖U ω a b‖ ^ 2) := by
    have b₁ := abs_sortedEigenvalues_block_le hVN h0.le ht1 (U ω) i k
    have b₂ := abs_sortedEigenvalues_block_le hVN h0.le ht1 (U ω) i l
    have b₃ := abs_sortedEigenvalues_block_le hVN' h0.le ht1 (U ω) r k'
    have b₄ := abs_sortedEigenvalues_block_le hVN' h0.le ht1 (U ω) r l'
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
    linarith
  obtain ⟨r₁, r₂⟩ := integral_abs_le_of_coupling_event (q := 4 * (3600 * t / N ^ 2))
    (B := 4 * N) (C := 8) (N := (N : ℝ) ^ (4 : ℝ)) (E' := 4 * N) hA
    ((hm V i k l).sub (hm V' r k' l')) g₁ S₁
    (fun ω ↦ by positivity) (by positivity) (by positivity) (by norm_num) (by positivity) hPA g₂
    (S₂.trans_eq (by simp; ring)) hx₁ hx₂
  exact ⟨r₁, r₂.trans (by simpa using s₆ t ht')⟩

end RandomMatrix

end
