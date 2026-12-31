/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.ResolventEnergy
public import ProbLib.RandomMatrix.Universality.DeformedStability

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.ResolventPair
import ProbLib.RandomMatrix.Universality.ResolventPairBound

/-!
# Weak quantum unique ergodicity for deformed Gaussian matrices

Let `H = diagonal V + √t U` with `V` regular near `E₀` and `U` a GUE or GOE matrix. For a bounded real
diagonal matrix `A` that is orthogonal to `|M|²`, the expected energy `𝔼 ⟨Im G A Im G A⟩` is at most
`K / t`, which is much smaller than the trivial bound `1 / η`.

The proof works at one height. Expand `𝔼 ⟨G A F A⟩`, `F ∈ {G, Gᴴ}`, by one integration by parts. In the
products of two averages one factor is replaced by its expectation; the error is a covariance, and the
Poincaré inequality bounds the fluctuations of the other factor by the energy itself. The expectations
are controlled by `RandomMatrix.exists_norm_integral_average_sub_le`. The result is a quadratic
inequality for the energy, with constants that do not depend on `N`.

## Main statements

* `RandomMatrix.exists_integral_resolventEnergy_le`: the bound for the energy.

## Tags

random matrix, eigenvector, quantum unique ergodicity, Green function
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {z : ℂ} {α : n → ℂ}
  {V : n → ℝ} {t : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ}

/-- The expected energy in terms of the two expected resolvent pairs. -/
@[blueprint "lem:weak-que-energy"
  (title := /-- The expected energy from two pairs -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ab}=t/N$, let $V\in\mathbb R^N$, and let $G$ be the Green function of $H=\operatorname{diag}(V)+X$ at $z$, $\eta=\operatorname{Im}z>0$. For real $\alpha$, $\mathbb E\mathcal E\le\frac12\big(|\mathbb E\frac1N\operatorname{tr}(G\alpha G^*\alpha)|+|\mathbb E\frac1N\operatorname{tr}(G\alpha G\alpha)|\big)$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- Take expectations in \cref{lem:resolvent-energy-pairs}. -/)
  (latexEnv := "lemma")]
private theorem integral_resolventEnergy_le
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (hz : 0 < z.im)
    (hα : ∀ a, conj (α a) = α a) :
    ∫ ω, resolventEnergy α z (diagonal (fun a ↦ (V a : ℂ)) + X ω) ∂P ≤
      (‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
        trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z) * diagonal α) ∂P‖ +
      ‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
        trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α) ∂P‖) / 2 := by
  have i₁ := (hX.integrable_of_hasBoundedEntryDeriv
    (hasBoundedEntryDeriv_pair (w := conj z) (isHermitian_diagonal_ofReal V) α α hz.ne'
      (by simp [hz.ne']))).1
  have i₂ := (hX.integrable_of_hasBoundedEntryDeriv
    (hasBoundedEntryDeriv_pair (w := z) (isHermitian_diagonal_ofReal V) α α hz.ne' hz.ne')).1
  have e₁ := integral_re i₁
  have e₂ := integral_re i₂
  simp only [RCLike.re_to_complex] at e₁ e₂
  refine le_of_eq_of_le ((integral_congr_ae (ae_of_all _ fun ω ↦ resolventEnergy_eq_re
    ((isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)) hz hα)).trans
      ((integral_div _ _).trans (congrArg (· / 2) (integral_sub i₁.re i₂.re)))) ?_
  simp only [e₁, e₂]
  gcongr
  linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (∫ ω, (Fintype.card n : ℂ)⁻¹ *
        trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) (conj z) * diagonal α) ∂P)),
    (neg_le_abs _).trans (Complex.abs_re_le_norm (∫ ω, (Fintype.card n : ℂ)⁻¹ *
        trace (greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α *
          greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) z * diagonal α) ∂P))]

omit [Fintype n] [DecidableEq n] in
/-- The quadratic inequality for the energy. -/
@[blueprint "lem:weak-que-quadratic"
  (title := /-- The quadratic inequality -/)
  (statement := /-- If $y\ge0$, $t>0$ and $y\le\frac at+b\sqrt{y/t}+\frac y4$, then $y\le\frac{2(a+b^2)}t$. -/)
  (proof := /-- $b\sqrt{y/t}\le\frac{b^2}t+\frac y4$. -/)
  (latexEnv := "lemma")]
private theorem le_div_of_le_sqrt {y t a b : ℝ} (hy : 0 ≤ y) (ht : 0 < t)
    (h : y ≤ a / t + b * √(y / t) + y / 4) : y ≤ 2 * (a + b ^ 2) / t := by
  have hS := Real.sq_sqrt (div_nonneg hy ht.le)
  set S := √(y / t)
  have hy' : y = t * S ^ 2 := by rw [hS]; field_simp
  rw [le_div_iff₀ ht]
  have h₁ := mul_le_mul_of_nonneg_right h ht.le
  have h₂ : (a / t + b * S + y / 4) * t = a + b * (S * t) + y * t / 4 := by field_simp
  have h₃ : y * t = (S * t) ^ 2 := by rw [hy']; ring
  nlinarith [sq_nonneg (S * t / 2 - b)]

/-- The two expectations that need the improved bound for expectations: that of the trace, and that of
`⟨G α G⟩`, which is a derivative in the spectral parameter. -/
@[blueprint "lem:weak-que-expectations"
  (title := /-- The two improved expectations -/)
  (statement := /-- For $c_0,c>0$, $C\ge0$ there are $c_1,C_1>0$ and for every $r\ge1$ constants $\kappa,K,L>0$ such that the following holds in the situation of \cref{thm:deformed-expected-law}, if moreover $4\eta_0\le\eta$, $tQ^2\le\eta$ and $Q\le1$ with $Q=\frac1{N\eta}$. For $m=m(z)$ from \cref{def:deformed-transform}, $c\le\operatorname{Im}m\le C_1$, $\mathbb E|\frac1N\sum_aB_a(M_a-G_{aa})|^2\le(\kappa Q)^2$ for all $|B_a|\le1$, $t|\mathbb E(g-m)|\le K\eta$, and $|\mathbb E\frac1N\operatorname{tr}(G\alpha G)|\le\frac Lt$ for $|\alpha_a|\le1$. -/)
  (proof := /-- \cref{lem:deformed-bounds,thm:deformed-expected-law}. The last claim is \cref{lem:expected-green-square}, with \cref{thm:deformed-expected-law} on the circle of radius $\eta/2$, whose points have height at least $2\eta_0$. -/)
  (latexEnv := "lemma")]
private theorem exists_expectation_bounds.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ r : ℕ, r ≠ 0 → ∃ κ > 0, ∃ K > 0, ∃ L > 0, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
      {U : Ω → Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t η₀ β : ℝ} {z : ℂ} {α : n → ℂ},
      IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      0 < t → t ≤ c₁ → t ^ 2 ≤ c₁ * η₀ → t ≤ Fintype.card n ^ 3 * η₀ ^ 4 →
      Fintype.card n ≤ (Fintype.card n * η₀) ^ r → 0 < η₀ → ℓ ≤ η₀ →
      4 * η₀ ≤ z.im → z.im ≤ c₁ → |z.re - E₀| ≤ c₁ →
      t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im → (Fintype.card n * z.im)⁻¹ ≤ 1 →
      (∀ a, ‖α a‖ ≤ 1) →
      let m := deformedTransform V t z
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      (c ≤ m.im ∧ m.im ≤ C₁) ∧
      (∀ B : n → ℂ, (∀ a, ‖B a‖ ≤ 1) → ∫ ω, ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, B a *
        (deformedDiag V t z m a - greenFunction (H ω) z a a)‖ ^ 2 ∂P ≤
          (κ * (Fintype.card n * z.im)⁻¹) ^ 2) ∧
      t * ‖∫ ω, (greenTrace (H ω) z - m) ∂P‖ ≤ K * z.im ∧
      ‖∫ ω, (Fintype.card n : ℂ)⁻¹ *
        trace (greenFunction (H ω) z * diagonal α * greenFunction (H ω) z) ∂P‖ ≤ L / t := by
  obtain ⟨d, hd, s, hs, C₁, hC₁, hb⟩ := exists_deformed_bounds.{u, v} hc₀ hc hC
  obtain ⟨d', hd', hE⟩ := exists_norm_integral_average_sub_le.{u, v} hc₀ hc hC
  refine ⟨min d d' / 2, by positivity, C₁, hC₁, fun r hr ↦ ?_⟩
  obtain ⟨κ, hκ, hb⟩ := hb r hr
  obtain ⟨K, hK, hE⟩ := hE r hr
  refine ⟨κ, hκ, 2 * K, by positivity, 10 * K + 1 / s, by positivity, ?_⟩
  intro n _ _ _ Ω _ P U V E₀ ℓ t η₀ _ z α hU hV ht ht₁ ht₂ htη hNr hη₀ hℓ hz hz₁ hE₀ hQ hQ1 hα m H
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hz0 : 0 < z.im := by linarith
  have hd₁ : min d d' ≤ d := min_le_left _ _
  have hd₂ : min d d' ≤ d' := min_le_right _ _
  have hd₃ : 0 < min d d' := by positivity
  obtain ⟨hm, hm'⟩ := deformedTransform_spec V ht.le hz0
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  obtain ⟨h₁, h₂, hf, hlaw⟩ := hb hX hτ hV ht.le (by linarith)
    (ht₂.trans (by gcongr; linarith)) htη hNr hη₀ hℓ z (by linarith) (by linarith) (by linarith)
    m hm hm'
  have hexp {w : ℂ} (hw : 2 * η₀ ≤ w.im) (hw₁ : w.im ≤ d') (hw₂ : |w.re - E₀| ≤ d') {β : n → ℂ}
      (hβ : ∀ a, ‖β a‖ ≤ 1) := (hE hU hV ht (by linarith) (ht₂.trans (by gcongr; linarith)) htη hNr
    hη₀ hℓ hw hw₁ hw₂ hβ).2
  set Q := (Fintype.card n * z.im)⁻¹
  have hNt : t * (Fintype.card n * t)⁻¹ = z.im * Q := by simp only [Q]; field_simp
  refine ⟨⟨h₁, h₂⟩, hlaw, ?_, ?_⟩
  · have h₃ := hexp (w := z) (by linarith) (by linarith) (by linarith) (β := 1) (by simp)
    have e (ω : Ω) : greenTrace (H ω) z - m = -((Fintype.card n : ℂ)⁻¹ * ∑ a, (1 : n → ℂ) a *
        (deformedDiag V t z m a - greenFunction (H ω) z a a)) := by
      simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib, mul_sub, m, hm', neg_sub]
      rfl
    simp only [e]
    rw [integral_neg, norm_neg]
    calc _ ≤ t * (K * (Q ^ 2 + (Fintype.card n * t)⁻¹)) := by gcongr
      _ = K * (t * Q ^ 2 + t * (Fintype.card n * t)⁻¹) := by ring
      _ ≤ K * (z.im + z.im * 1) := by rw [hNt]; gcongr
      _ = _ := by ring
  · have e (G : Matrix n n ℂ) : trace (G * diagonal α * G) = ∑ a, α a * (G * G) a a := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      simp only [trace, diag_apply, diagonal_mul]
    simp only [e]
    refine (norm_integral_average_greenFunction_sq_le hX hs ht hz0 hm hm' hf hα
      (e := K * (4 * Q ^ 2 + (Fintype.card n * t)⁻¹)) fun w hw m' hw' hw'' ↦ ?_).trans ?_
    · have hwz : ‖w - z‖ = z.im / 2 := mem_sphere_iff_norm.1 hw
      have him := (Complex.abs_im_le_norm (w - z)).trans_eq hwz
      have hre := (Complex.abs_re_le_norm (w - z)).trans_eq hwz
      rw [Complex.sub_im, abs_le] at him
      rw [Complex.sub_re] at hre
      obtain rfl := eq_deformedTransform ht.le (by linarith) hw' hw''
      refine (hexp (w := w) (by linarith) (by linarith)
        ((abs_sub_le w.re z.re E₀).trans (by linarith)) hα).trans ?_
      have hw0 : 0 < w.im := by linarith
      have hQ' : (Fintype.card n * w.im)⁻¹ ≤ 2 * Q := by
        rw [show 2 * Q = (Fintype.card n * (z.im / 2))⁻¹ by simp only [Q]; field_simp]
        gcongr
        linarith
      calc _ ≤ K * ((2 * Q) ^ 2 + (Fintype.card n * t)⁻¹) := by gcongr
        _ = _ := by ring
    · rw [le_div_iff₀ ht]
      calc _ = 2 * K * (4 * (t * Q ^ 2) + t * (Fintype.card n * t)⁻¹) / z.im + 1 / s := by
            field_simp
        _ ≤ 2 * K * (4 * z.im + z.im * 1) / z.im + 1 / s := by rw [hNt]; gcongr
        _ = _ := by field_simp; ring

/-- **A weak form of quantum unique ergodicity.** Let `H = diagonal V + √t U` with `V` regular near
`E₀` down to the scale `ℓ` and `U` a GUE or GOE matrix, let `z` be in the upper half-plane near `E₀` and
let `M` be the deterministic approximation at `z`. For real weights `|A a| ≤ 1` with
`∑ a, |M a| ^ 2 * A a = 0`, the expectation of the energy `⟨Im G A Im G A⟩` at `z`,
`RandomMatrix.resolventEnergy`, is at most `K / t`. The trivial
bound is of order `1 / η`. The theorem covers `t ≤ c₁`, energies within `c₁` of `E₀` and heights
`4 η₀ ≤ η ≤ c₁`, where `η₀` satisfies `ℓ ≤ η₀`,
`t ^ 2 ≤ c₁ η₀`, `t ≤ N ^ 2 η₀ ^ 3` and `N ≤ (N η₀) ^ r`. There is no factor `N ^ ε`. -/
@[blueprint "thm:weak-que"
  (title := /-- Weak quantum unique ergodicity -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There is $c_1>0$, and for every $r\ge1$ a constant $K$, such that the following holds for all $N$, $V$, $A$, $t$, $z$. Let $V$ be regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, and $\eta=\operatorname{Im}z$. Suppose $0<t\le c_1$, $t^2\le c_1\eta_0$, $t\le N^2\eta_0^3$, $N\le(N\eta_0)^r$, $\ell\le\eta_0$, $0<4\eta_0\le\eta\le c_1$ and $|\operatorname{Re}z-E_0|\le c_1$. Let $M=M(m(z))$ with \cref{def:deformed-diagonal} and \cref{def:deformed-transform}, and let $A$ be a real diagonal matrix with $|A_a|\le1$ and $\sum_a|M_a|^2A_a=0$. Let $G$ be the Green function of $\operatorname{diag}(V)+\sqrt tU$ at $z$, and let $\mathcal E=\frac1N\operatorname{tr}(\operatorname{Im}G\,A\operatorname{Im}G\,A)$ be the energy of $A$, \cref{def:resolvent-energy,lem:resolvent-energy-trace}. Then $\mathcal E$ is integrable and $\mathbb E\,\mathcal E\le\frac Kt$. -/)
  (proof := /-- Let $y=\mathbb E\,\mathcal E$. By \cref{lem:weak-que-energy,lem:weak-que-pair}, with \cref{lem:weak-que-product} for $F=G$ and \cref{lem:weak-que-product-adjoint} for $F=G^*$, and the constants of \cref{lem:weak-que-expectations}, $y\le\frac at+b\sqrt{y/t}+\frac y4$. Conclude with \cref{lem:weak-que-quadratic}. -/)
  (latexEnv := "theorem")]
theorem exists_integral_resolventEnergy_le.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∀ r : ℕ, r ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ}
      {V A : n → ℝ} {E₀ ℓ t η₀ β : ℝ} {z : ℂ},
      IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      0 < t → t ≤ c₁ → t ^ 2 ≤ c₁ * η₀ → t ≤ Fintype.card n ^ 2 * η₀ ^ 3 →
      Fintype.card n ≤ (Fintype.card n * η₀) ^ r → 0 < η₀ → ℓ ≤ η₀ →
      4 * η₀ ≤ z.im → z.im ≤ c₁ → |z.re - E₀| ≤ c₁ → (∀ a, |A a| ≤ 1) →
      ∑ a, ‖deformedDiag V t z (deformedTransform V t z) a‖ ^ 2 * A a = 0 →
      let Y := fun ω ↦ resolventEnergy (fun a ↦ (A a : ℂ)) z
        (diagonal (fun a ↦ (V a : ℂ)) + √t • U ω)
      Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ K / t := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hb⟩ := exists_expectation_bounds.{u, v} hc₀ hc hC
  refine ⟨c₁, hc₁, fun r hr ↦ ?_⟩
  obtain ⟨κ, hκ, K, hK, L, hL, hb⟩ := hb r hr
  set a₁ := 1 + κ / c + (L * (1 + κ / c) + κ ^ 2 / c) / 2 + 4 / c ^ 2 * (C₁ + κ)
  set a₂ := K + 6 * κ / c
  refine ⟨2 * (a₁ + a₂ ^ 2), by positivity, ?_⟩
  intro n _ _ _ Ω _ P U V A E₀ ℓ t η₀ _ z hU hV ht ht₁ ht₂ htη hNr hη₀ hℓ hz hz₁ hE₀ hA hA0 Y
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hz0 : 0 < z.im := by linarith
  have hNη : 1 ≤ Fintype.card n * η₀ := by
    by_contra! h
    exact (hN1.trans hNr).not_gt (pow_lt_one₀ (by positivity) h hr)
  have hQ1 : (Fintype.card n * z.im)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (hNη.trans (by gcongr; linarith))
  have hQ : t * (Fintype.card n * z.im)⁻¹ ^ 2 ≤ z.im := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc t ≤ Fintype.card n ^ 2 * η₀ ^ 3 := htη
      _ ≤ Fintype.card n ^ 2 * z.im ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have htη' : t ≤ Fintype.card n ^ 3 * η₀ ^ 4 := by
    calc t ≤ Fintype.card n ^ 2 * η₀ ^ 3 * 1 := by rwa [mul_one]
      _ ≤ Fintype.card n ^ 2 * η₀ ^ 3 * (Fintype.card n * η₀) := by gcongr
      _ = _ := by ring
  have hα (a : n) : ‖(A a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hA a
  have hα' (a : n) : conj (A a : ℂ) = A a := Complex.conj_ofReal _
  obtain ⟨hm, hm'⟩ := deformedTransform_spec V ht.le hz0
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  obtain ⟨⟨h₁, h₂⟩, hlaw, h₃, h₄⟩ := hb hU hV ht ht₁ ht₂ htη' hNr hη₀ hℓ hz hz₁ hE₀ hQ hQ1 hα
  have iY := integrable_resolventEnergy (isHermitian_diagonal_ofReal V) hX hz0 fun a ↦ (A a : ℂ)
  refine ⟨iY, le_div_of_le_sqrt (integral_nonneg fun ω ↦ resolventEnergy_nonneg _ _ _) ht ?_⟩
  have hp₁ := norm_integral_prod_le hX ht hz0 hc hκ.le h₁ hm' hlaw hα hτ hQ hQ1 h₄
  have hp₂ := norm_integral_prod_conj_le hX ht hz0 hc hκ.le h₁ hlaw hα hα'
    (by exact_mod_cast hA0) hQ
  have hy₁ := norm_integral_pair_self_le hX ht hz0 hc hκ.le h₁ hm' hlaw (.inl ⟨rfl, rfl⟩) hα hτ h₂
    hQ hQ1 h₃ hp₁
  have hy₂ := norm_integral_pair_self_le hX ht hz0 hc hκ.le h₁ hm' hlaw (.inr ⟨rfl, rfl⟩) hα hτ h₂
    hQ hQ1 h₃ (a₀ := κ ^ 2 / c) (b₀ := 0) (hp₂.trans_eq (by rw [zero_mul, add_zero]))
  refine (integral_resolventEnergy_le hX hz0 hα').trans
    ((div_le_div_of_nonneg_right (add_le_add hy₂ hy₁) zero_le_two).trans_eq ?_)
  simp only [a₁, a₂]
  ring

end RandomMatrix

end
