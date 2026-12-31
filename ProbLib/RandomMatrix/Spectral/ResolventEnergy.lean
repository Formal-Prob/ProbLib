/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# The energy of a diagonal weight

Let `G` be the Green function of a Hermitian matrix `H` at `z`. For a diagonal matrix `α` the energy
`⟨Im G α Im G α⟩` controls the Hilbert–Schmidt norm of `G α G`, and with it the quadratic forms
`∑ a, α a * |v a| ^ 2` of the eigenvectors `v` of `H` with eigenvalue near `z.re`.

## Main definitions

* `RandomMatrix.resolventEnergy`: the energy, as a square sum.

## Main statements

* `RandomMatrix.average_trace_imaginaryPart_eq`: the energy is `⟨Im G α Im G α⟩`.
* `RandomMatrix.resolventEnergy_eq_re`: the energy in terms of two resolvent pairs.
* `RandomMatrix.norm_sum_mul_norm_sq_eigenvector_sq_le`: the bound for eigenvectors.

## Tags

random matrix, Green function, eigenvector, quantum unique ergodicity
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexStarModule

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z w : ℂ} {α : n → ℂ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The energy `⟨Im G α Im G α⟩` of the weights `α` at the spectral parameter `z`, written as a square
sum; see `RandomMatrix.average_trace_imaginaryPart_eq` for the trace. It is `0` if the index type is
empty. -/
@[blueprint "def:resolvent-energy"
  (title := /-- Energy of a weight -/)
  (statement := /-- For $\alpha\in\mathbb C^N$, an $N\times N$ matrix $H$ with Green function $G$, \cref{def:green-function}, and $\eta=\operatorname{Im}z$, $\mathcal E=\frac{\eta^2}N\sum_{ab}|(G\operatorname{diag}(\alpha)G)_{ab}|^2$. -/)]
noncomputable def resolventEnergy (α : n → ℂ) (z : ℂ) (H : Matrix n n ℂ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * (z.im ^ 2 *
    ∑ a, ∑ b, ‖(greenFunction H z * diagonal α * greenFunction H z) a b‖ ^ 2)

/-- The energy is nonnegative. -/
-- leanbrowse: supporting = positivity
@[blueprint "lem:resolvent-energy-nonneg"
  (title := /-- Positivity of the energy -/)
  (statement := /-- $\mathcal E\ge0$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- It is a sum of squares. -/)
  (latexEnv := "lemma")]
theorem resolventEnergy_nonneg (α : n → ℂ) (z : ℂ) (H : Matrix n n ℂ) :
    0 ≤ resolventEnergy α z H := by
  unfold resolventEnergy; positivity

omit [DecidableEq n] in
/-- The square sum of the entries as a trace. -/
@[blueprint "lem:hs-norm-trace"
  (title := /-- The square sum as a trace -/)
  (statement := /-- $\operatorname{tr}(BB^*)=\sum_{ab}|B_{ab}|^2$. -/)
  (proof := /-- Expand the trace. -/)
  (latexEnv := "lemma")]
private theorem trace_mul_conjTranspose_eq (B : Matrix n n ℂ) :
    trace (B * Bᴴ) = ((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For real weights the energy is the normalized trace of `Im G α Im G α`. -/
-- leanbrowse: supporting = the energy as a trace
@[blueprint "lem:resolvent-energy-trace"
  (title := /-- The energy as a trace -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z>0$ and $\alpha$ is real, then $\mathcal E=\frac1N\operatorname{tr}(\operatorname{Im}G\,\alpha\operatorname{Im}G\,\alpha)$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- $\operatorname{Im}G=\eta GG^*=\eta G^*G$ by \cref{prop:ward-matrix,lem:green-normal}; use \cref{lem:hs-norm-trace} and the cyclicity of the trace. -/)
  (latexEnv := "lemma")]
theorem average_trace_imaginaryPart_eq (hH : H.IsHermitian) (hz : 0 < z.im)
    (hα : ∀ a, conj (α a) = α a) :
    (Fintype.card n : ℂ)⁻¹ * trace ((ℑ (greenFunction H z) : Matrix n n ℂ) * diagonal α *
      (ℑ (greenFunction H z) : Matrix n n ℂ) * diagonal α) = resolventEnergy α z H := by
  have hα' : (diagonal α)ᴴ = diagonal α := isHermitian_diagonal_of_self_adjoint α (funext hα)
  set G := greenFunction H z
  have hc : G * Gᴴ = Gᴴ * G := hH.commute_greenFunction_conjTranspose z
  have hi : (ℑ G : Matrix n n ℂ) = (z.im : ℂ) • (G * Gᴴ) := by
    rw [hH.imaginaryPart_greenFunction (hH.isUnit_sub_smul_one hz.ne'), Complex.coe_smul]
  have h := trace_mul_conjTranspose_eq (G * diagonal α * G)
  rw [conjTranspose_mul, conjTranspose_mul, hα'] at h
  have e : trace (G * Gᴴ * diagonal α * (G * Gᴴ) * diagonal α) =
      trace (G * diagonal α * G * (Gᴴ * (diagonal α * Gᴴ))) := by
    nth_rw 1 [hc]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [resolventEnergy, Complex.ofReal_mul, Complex.ofReal_mul, ← h, hi]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, e]
  push_cast
  ring

/-- The square sum of `G α F` does not depend on the choice of `F ∈ {G, Gᴴ}`. -/
-- leanbrowse: supporting = hilbert-schmidt norm of a pair
@[blueprint "lem:resolvent-pair-hs"
  (title := /-- Hilbert--Schmidt norm of a resolvent pair -/)
  (statement := /-- If $H$ is Hermitian, $\eta=\operatorname{Im}z>0$ and $F$ is the Green function at $w\in\{z,\bar z\}$, then $\sum_{ab}|(G\operatorname{diag}(\alpha)F)_{ab}|^2=N\mathcal E/\eta^2$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- For $w=\bar z$, $F=G^*$ commutes with $G$ by \cref{lem:green-normal,lem:green-adjoint}; use \cref{lem:hs-norm-trace}. -/)
  (latexEnv := "lemma")]
theorem sum_norm_sq_resolventPair [Nonempty n] (hH : H.IsHermitian) (hz : 0 < z.im)
    (hw : w = z ∨ w = conj z) (α : n → ℂ) :
    ∑ a, ∑ b, ‖(greenFunction H z * diagonal α * greenFunction H w) a b‖ ^ 2 =
      Fintype.card n * resolventEnergy α z H / z.im ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h0 : ∑ a, ∑ b, ‖(greenFunction H z * diagonal α * greenFunction H z) a b‖ ^ 2 =
      Fintype.card n * resolventEnergy α z H / z.im ^ 2 := by
    rw [resolventEnergy]; field_simp
  rcases hw with rfl | rfl
  · exact h0
  rw [← h0, ← Complex.ofReal_inj, ← trace_mul_conjTranspose_eq, ← trace_mul_conjTranspose_eq,
    ← hH.conjTranspose_greenFunction]
  set G := greenFunction H z
  have hc : G * Gᴴ = Gᴴ * G := hH.commute_greenFunction_conjTranspose z
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Gᴴ G, ← hc, Matrix.mul_assoc G Gᴴ]

/-- The energy as a combination of two resolvent pairs. -/
-- leanbrowse: supporting = polarization of the energy
@[blueprint "lem:resolvent-energy-pairs"
  (title := /-- The energy from two resolvent pairs -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z>0$ and $\alpha$ is real, then $\mathcal E=\frac1{2N}\operatorname{Re}\big(\operatorname{tr}(G\alpha G^*\alpha)-\operatorname{tr}(G\alpha G\alpha)\big)$, with $\mathcal E$ from \cref{def:resolvent-energy}. -/)
  (proof := /-- Insert $\operatorname{Im}G=\frac1{2\mathrm i}(G-G^*)$ in \cref{lem:resolvent-energy-trace}. -/)
  (latexEnv := "lemma")]
theorem resolventEnergy_eq_re (hH : H.IsHermitian) (hz : 0 < z.im) (hα : ∀ a, conj (α a) = α a) :
    resolventEnergy α z H = (((Fintype.card n : ℂ)⁻¹ * trace (greenFunction H z * diagonal α *
        greenFunction H (conj z) * diagonal α)).re -
      ((Fintype.card n : ℂ)⁻¹ * trace (greenFunction H z * diagonal α *
        greenFunction H z * diagonal α)).re) / 2 := by
  have hα' : (diagonal α)ᴴ = diagonal α := isHermitian_diagonal_of_self_adjoint α (funext hα)
  have h := average_trace_imaginaryPart_eq hH hz hα
  rw [← hH.conjTranspose_greenFunction]
  set G := greenFunction H z
  set B := diagonal α
  have e₁ : trace (Gᴴ * B * Gᴴ * B) = conj (trace (G * B * G * B)) := by
    rw [starRingEnd_apply, ← trace_conjTranspose]
    simp only [conjTranspose_mul, hα']
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e₂ : trace (Gᴴ * B * G * B) = trace (G * B * Gᴴ * B) := by
    rw [Matrix.mul_assoc (Gᴴ * B), trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e₃ : (ℑ G : Matrix n n ℂ) = (-(Complex.I / 2)) • (G - Gᴴ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  rw [e₃] at h
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, smul_eq_mul, e₁, e₂] at h
  set x := trace (G * B * G * B)
  set y := trace (G * B * Gᴴ * B)
  have h' : (resolventEnergy α z H : ℂ) =
      (Fintype.card n : ℂ)⁻¹ * y / 2 - (Fintype.card n : ℂ)⁻¹ * (x + conj x) / 4 := by
    linear_combination -h + ((Fintype.card n : ℂ)⁻¹ * (x - y - (y - conj x)) / 4) * Complex.I_mul_I
  have h₂ := congrArg Complex.re h'
  rw [Complex.add_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] at h₂
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.div_ofNat_re,
    ← Complex.ofReal_mul] at h₂ ⊢
  linarith

/-- **Quadratic forms of an eigenvector.** The bound holds for every eigenvector of a Hermitian
matrix with eigenvalue at distance at most `z.im` from `z.re`, also if the eigenvalue is multiple. -/
-- leanbrowse: supporting = energy bound for an eigenvector
@[blueprint "lem:eigenvector-energy"
  (title := /-- The energy controls eigenvectors -/)
  (statement := /-- Let $H$ be a Hermitian $N\times N$ matrix, $N\ge1$, $\eta=\operatorname{Im}z>0$, $|\mu-\operatorname{Re}z|\le\eta$, and let $Hv=\mu v$ with $\sum_a|v_a|^2=1$. Then $\big|\sum_a\alpha_a|v_a|^2\big|^2\le4N\eta^2\mathcal E$ for all $\alpha\in\mathbb C^N$, with $\mathcal E$ from \cref{def:resolvent-energy}. The eigenvalue $\mu$ may be multiple. -/)
  (proof := /-- $Gv=(\mu-z)^{-1}v$ by \cref{lem:green-left-inverse,lem:green-right-inverse}, so $\sum_a\alpha_a|v_a|^2=(\mu-z)^2\langle v,G\alpha Gv\rangle$, where $|\mu-z|^2\le2\eta^2$. Apply \cref{lem:hs-cauchy-schwarz,lem:resolvent-pair-hs}. -/)
  (latexEnv := "lemma")]
theorem norm_sum_mul_norm_sq_eigenvector_sq_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hz : 0 < z.im) {μ : ℝ} (hμ : |μ - z.re| ≤ z.im) {v : n → ℂ} (hv : H *ᵥ v = (μ : ℂ) • v)
    (hv1 : ∑ a, ‖v a‖ ^ 2 = 1) (α : n → ℂ) :
    ‖∑ a, α a * ((‖v a‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
      4 * Fintype.card n * z.im ^ 2 * resolventEnergy α z H := by
  have hunit := hH.isUnit_sub_smul_one hz.ne'
  set G := greenFunction H z
  set K := G * diagonal α * G with hK
  have e₁ : v = ((μ : ℂ) - z) • G *ᵥ v := by
    have h : (H - z • 1) *ᵥ v = ((μ : ℂ) - z) • v := by
      rw [sub_mulVec, hv, smul_mulVec, one_mulVec, ← sub_smul]
    rw [← mulVec_smul, ← h, mulVec_mulVec, greenFunction_mul_sub_smul_one hunit, one_mulVec]
  have e₂ : star v = ((μ : ℂ) - z) • star v ᵥ* G := by
    have h : star v ᵥ* (H - z • 1) = ((μ : ℂ) - z) • star v := by
      rw [vecMul_sub, vecMul_smul, vecMul_one, sub_smul, ← hH.eq, ← star_mulVec, hv, star_smul,
        Complex.star_def, Complex.conj_ofReal]
    rw [← smul_vecMul, ← h, vecMul_vecMul, sub_smul_one_mul_greenFunction hunit, vecMul_one]
  have e₃ : ∑ a, α a * ((‖v a‖ ^ 2 : ℝ) : ℂ) = ((μ : ℂ) - z) ^ 2 * (star v ⬝ᵥ K *ᵥ v) := by
    calc _ = star v ⬝ᵥ diagonal α *ᵥ v := by
          simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_left_comm, Complex.conj_mul']; push_cast; rfl
      _ = (((μ : ℂ) - z) • star v ᵥ* G) ⬝ᵥ diagonal α *ᵥ (((μ : ℂ) - z) • G *ᵥ v) := by
          rw [← e₁, ← e₂]
      _ = _ := by
          rw [hK, mulVec_smul, dotProduct_smul, smul_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec,
            dotProduct_mulVec _ G, smul_eq_mul, smul_eq_mul]
          ring
  have e₄ : ‖star v ⬝ᵥ K *ᵥ v‖ ≤ √(∑ a, ∑ b, ‖K a b‖ ^ 2) := by
    have h := sum_sum_norm_mul_norm_le K (of fun a b ↦ star (v a) * v b)
    simp only [of_apply, norm_mul, norm_star, mul_pow, ← Finset.mul_sum, hv1, mul_one,
      Real.sqrt_one] at h
    refine le_trans ?_ h
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ ?_
    rw [Pi.star_apply, norm_mul, norm_mul, norm_star]
    exact le_of_eq (by ring)
  have e₅ : ‖(μ : ℂ) - z‖ ^ 2 ≤ 2 * z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_le_sq' (abs_le.1 hμ).1 (abs_le.1 hμ).2]
  rw [e₃, norm_mul, mul_pow, norm_pow]
  calc _ ≤ (2 * z.im ^ 2) ^ 2 * √(∑ a, ∑ b, ‖K a b‖ ^ 2) ^ 2 := by gcongr
    _ = _ := by
        rw [Real.sq_sqrt (by positivity), sum_norm_sq_resolventPair hH hz (.inl rfl) α]
        field_simp; ring

/-- The energy of a random matrix is a random variable. -/
-- leanbrowse: supporting = measurability of the energy
@[blueprint "lem:resolvent-energy-measurable"
  (title := /-- Measurability of the energy -/)
  (statement := /-- If $H$ is a random matrix, then $\mathcal E$ from \cref{def:resolvent-energy} is a random variable. -/)
  (proof := /-- \cref{thm:green-measurable}. -/)
  (latexEnv := "lemma")]
theorem measurable_resolventEnergy {H : Ω → Matrix n n ℂ} (hH : Measurable H) (α : n → ℂ)
    (z : ℂ) : Measurable fun ω ↦ resolventEnergy α z (H ω) := by
  have hG (a b : n) : Measurable fun ω ↦ greenFunction (H ω) z a b :=
    (hH.greenFunction measurable_const).eval_matrix
  simp only [resolventEnergy, Matrix.mul_apply (N := greenFunction _ z), mul_diagonal]
  exact .const_mul (.const_mul (Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _
    fun b _ ↦ (Finset.measurable_fun_sum _ fun c _ ↦
      ((hG a c).mul_const _).mul (hG c b)).norm.pow_const 2) _) _

end RandomMatrix

end
