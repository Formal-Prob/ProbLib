/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.TaylorBound
public import ProbLib.RandomMatrix.DysonBrownian.Path
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import Mathlib.Analysis.Matrix.Normed

import Architect

/-!
# The radial part of the matrix Laplacian

Let `G` be a function of Hermitian matrices that is invariant under conjugation, and let `U` be a GUE
matrix (`β = 2`) or a GOE matrix (`β = 1`). The generator of the matrix-valued Brownian motion
`A + √t U` at a diagonal matrix `D = diag x` with distinct entries is

  `½ 𝔼 G''(D)(U, U) = 1 / (β N) ∑ i, ∂²G/∂x_i² + ∑ i, b_i(x) ∂G/∂x_i`,

where `b_i(x) = N⁻¹ ∑_{j ≠ i} 1 / (x_i - x_j)`. The right-hand side is the generator of Dyson Brownian
motion. This identity is the reason why the eigenvalues of a matrix-valued Brownian motion perform a
Dyson Brownian motion. The first order term comes from second order perturbation theory. In the proof
the perturbation is an exact rotation in the plane of two coordinates.

## Main statements

* `RandomMatrix.half_integral_eq_radial`: the radial part of the Laplacian.

## References

* F. J. Dyson, *A Brownian-motion model for the eigenvalues of a random matrix*,
  J. Math. Phys. 3 (1962).

## Tags

Dyson Brownian motion, radial part, Laplacian, unitary invariance
-/

public section

open Complex Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Rotations of a diagonal matrix -/

/-- The rotation with cosine `c` and sine `s` in the plane of the coordinates `i` and `j`, with a
phase `z`. -/
@[blueprint "def:plane-rotation"
  (title := /-- Rotation in a coordinate plane -/)
  (statement := /-- For $i\ne j$, $c,s\in\mathbb R$ and $z\in\mathbb C$ let $R$ be the matrix that agrees with the identity except for $R_{ii}=R_{jj}=c$, $R_{ij}=-sz$, $R_{ji}=s\bar z$. -/)]
private noncomputable def planeRotation (i j : n) (c s : ℝ) (z : ℂ) : Matrix n n ℂ :=
  of fun k l ↦
    if k = i then (if l = i then (c : ℂ) else if l = j then -(s * z) else 0)
    else if k = j then (if l = i then s * conj z else if l = j then (c : ℂ) else 0)
    else if l = k then 1 else 0

/-- The rows of a rotation in a coordinate plane. -/
@[blueprint "lem:plane-rotation-row"
  (title := /-- The rows of a rotation -/)
  (statement := /-- For the matrix $R$ of \cref{def:plane-rotation} and a vector $f$, $\sum_mR_{im}f_m=cf_i-szf_j$, $\sum_mR_{jm}f_m=s\bar zf_i+cf_j$ and $\sum_mR_{km}f_m=f_k$ for $k\ne i,j$. -/)
  (proof := /-- Clear from the definition. -/)
  (latexEnv := "lemma")]
private theorem sum_planeRotation_mul {i j : n} (hij : i ≠ j) (c s : ℝ) (z : ℂ) (f : n → ℂ)
    (k : n) :
    ∑ m, planeRotation i j c s z k m * f m =
      if k = i then c * f i - s * z * f j else
        if k = j then s * conj z * f i + c * f j else f k := by
  have hji : j ≠ i := hij.symm
  by_cases hk : k = i
  · subst hk
    have e (m : n) : planeRotation k j c s z k m * f m =
        (if m = k then c * f k else 0) + if m = j then -(s * z) * f j else 0 := by
      by_cases h₁ : m = k
      · subst h₁; simp [planeRotation, hij]
      · by_cases h₂ : m = j
        · subst h₂; simp [planeRotation, h₁]
        · simp [planeRotation, h₁, h₂]
    simp only [e, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · by_cases hk' : k = j
    · subst hk'
      have e (m : n) : planeRotation i k c s z k m * f m =
          (if m = i then s * conj z * f i else 0) + if m = k then c * f k else 0 := by
        by_cases h₁ : m = i
        · subst h₁; simp [planeRotation, hij, hji]
        · by_cases h₂ : m = k
          · subst h₂; simp [planeRotation, h₁]
          · simp [planeRotation, h₁, h₂, hji]
      simp only [e, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true, hji, ite_false]
    · simp [planeRotation, hk, hk']

/-- Conjugation of a diagonal matrix by a rotation in a coordinate plane. -/
@[blueprint "lem:rotate-diagonal"
  (title := /-- Rotating a diagonal matrix -/)
  (statement := /-- For the matrix $R$ of \cref{def:plane-rotation} with $c^2+s^2=1$, $|z|=1$, $R\operatorname{diag}(x)R^*=\operatorname{diag}(x)-(x_i-x_j)s^2(E_{ii}-E_{jj})+(x_i-x_j)sc\,(zE_{ij}+\bar zE_{ji})$. -/)
  (proof := /-- Compute the entries with \cref{lem:plane-rotation-row}. -/)
  (latexEnv := "lemma")]
private theorem planeRotation_conj {i j : n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {z : ℂ} (hz : z * conj z = 1) (x : n → ℝ) :
    planeRotation i j c s z * diagonal (fun k ↦ (x k : ℂ)) * (planeRotation i j c s z)ᴴ =
      diagonal (fun k ↦ (x k : ℂ)) + ((-((x i - x j) * s ^ 2)) • (single i i 1 - single j j 1) +
        ((x i - x j) * (s * c)) • (single i j z + single j i (conj z))) := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hji : j ≠ i := hij.symm
  have hent (k l : n) : (planeRotation i j c s z * diagonal (fun k ↦ (x k : ℂ)) *
      (planeRotation i j c s z)ᴴ) k l =
      ∑ m, planeRotation i j c s z k m * (x m * conj (planeRotation i j c s z l m)) := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_diagonal, conjTranspose_apply, RCLike.star_def, mul_assoc]
  ext k l
  rw [hent, sum_planeRotation_mul hij]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, diagonal_apply,
    planeRotation, of_apply, real_smul]
  by_cases hki : k = i
  · subst hki
    by_cases hlk : l = k
    · subst hlk
      simp [hji]
      linear_combination (x l : ℂ) * hcs' + (s : ℂ) ^ 2 * x j * hz
    · by_cases hlj : l = j
      · subst hlj
        simp [hij, hji]
        ring
      · simp [hlk, hlj, Ne.symm hlk, Ne.symm hlj, hji]
  · by_cases hkj : k = j
    · subst hkj
      by_cases hlk : l = k
      · subst hlk
        simp [hij, hji]
        linear_combination (x l : ℂ) * hcs' + (s : ℂ) ^ 2 * x i * hz
      · by_cases hli : l = i
        · subst hli
          simp [hij, hji]
          ring
        · simp [hlk, hli, Ne.symm hlk, Ne.symm hli, hij, hji]
    · by_cases hlk : l = k
      · subst hlk; simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
      · by_cases hli : l = i
        · subst hli; simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
        · by_cases hlj : l = j
          · subst hlj; simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
          · simp [hki, hkj, hli, hlj, Ne.symm hki, Ne.symm hkj, Ne.symm hlk]

/-- A rotation in a coordinate plane is unitary. -/
@[blueprint "lem:plane-rotation-unitary"
  (title := /-- Rotations are unitary -/)
  (statement := /-- The matrix of \cref{def:plane-rotation} with $c^2+s^2=1$, $|z|=1$ is unitary. -/)
  (proof := /-- \cref{lem:rotate-diagonal} with $x=(1,\dots,1)$. -/)
  (latexEnv := "lemma")]
private theorem planeRotation_mem {i j : n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {z : ℂ} (hz : z * conj z = 1) : planeRotation i j c s z ∈ unitaryGroup n ℂ := by
  have h := planeRotation_conj hij hcs hz fun _ ↦ 1
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  simpa using h

/-- A number that is bounded by a multiple of every small positive number vanishes. -/
@[blueprint "lem:zero-of-linear-bound"
  (title := /-- A number with small bounds -/)
  (statement := /-- If $|u|\le Ks$ for $0<s\le1$, then $u=0$. -/)
  (proof := /-- Let $s\to0$. -/)
  (latexEnv := "lemma")]
private theorem eq_zero_of_abs_le_mul {u K : ℝ} (h : ∀ s, 0 < s → s ≤ 1 → |u| ≤ K * s) : u = 0 := by
  have hl : Filter.Tendsto (fun s : ℝ ↦ K * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (K * 0)) :=
    ((continuous_const_mul K).tendsto 0).mono_left nhdsWithin_le_nhds
  refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg u))
  rw [← mul_zero K]
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using h s hs.1 hs.2.le

/-- **Second order perturbation theory for invariant functions.** Let `G` be invariant under rotations
of the diagonal matrix `diag x` in the plane of the coordinates `i` and `j`. Then its second derivative
in the off-diagonal direction `z E_ij + z̄ E_ji` is `2 / (x_i - x_j)` times its first derivative in the
direction `E_ii - E_jj`. -/
@[blueprint "lem:invariant-second-derivative"
  (title := /-- Off-diagonal second derivatives of invariant functions -/)
  (statement := /-- Let $G$ have a uniform Taylor expansion with derivatives $G_1,G_2$, \cref{def:taylor-bound}, let $D=\operatorname{diag}(x)$, $|z|=1$, $x_i\ne x_j$, and let $G(RDR^*)=G(D)$ for the rotations $R$ of \cref{def:plane-rotation}. Then $(x_i-x_j)\,G_2(D)(S,S)=2\,G_1(D)(E_{ii}-E_{jj})$ with $S=zE_{ij}+\bar zE_{ji}$. -/)
  (proof := /-- Put $a=x_i-x_j$, $\Delta=E_{ii}-E_{jj}$ and use \cref{lem:rotate-diagonal} for the angles $\pm\theta$, $s=\sin\theta$. Adding the two expansions gives $|-2as^2G_1\Delta+a^2s^4G_2(\Delta,\Delta)+a^2s^2(1-s^2)G_2(S,S)|\le K|s|^3$. Divide by $s^2$ and use \cref{lem:zero-of-linear-bound}. -/)
  (latexEnv := "lemma")]
private theorem sub_mul_eq_two_mul_of_rotation {G : Matrix n n ℂ → ℝ}
    {G₁ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] ℝ}
    {G₂ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ} {C : ℝ}
    (hG : HasTaylorBound G G₁ G₂ C) {x : n → ℝ} {i j : n} (hx : x i ≠ x j) {z : ℂ}
    (hz : z * conj z = 1)
    (hinv : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → G (planeRotation i j c s z *
      diagonal (fun k ↦ (x k : ℂ)) * (planeRotation i j c s z)ᴴ) = G (diagonal fun k ↦ (x k : ℂ))) :
    (x i - x j) * G₂ (diagonal fun k ↦ (x k : ℂ)) (single i j z + single j i (conj z))
      (single i j z + single j i (conj z)) =
      2 * G₁ (diagonal fun k ↦ (x k : ℂ)) (single i i 1 - single j j 1) := by
  have hij : i ≠ j := fun h ↦ hx (by rw [h])
  set D : Matrix n n ℂ := diagonal fun k ↦ (x k : ℂ)
  set S : Matrix n n ℂ := single i j z + single j i (conj z)
  set Δ : Matrix n n ℂ := single i i 1 - single j j 1
  set a := x i - x j
  have ha : a ≠ 0 := sub_ne_zero.2 hx
  set K := 2 * C * (|a| * (‖Δ‖ + ‖S‖)) ^ 3
  have hC := hG.nonneg
  have hK : 0 ≤ K := by positivity
  -- Invariance turns the Taylor polynomial for one rotation into a cubic error.
  have rotation_error (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : |s| ≤ 1) :
      |(-(a * s ^ 2)) * G₁ D Δ + (a * (s * c)) * G₁ D S + 2⁻¹ * ((-(a * s ^ 2)) ^ 2 * G₂ D Δ Δ +
        (-(a * s ^ 2)) * (a * (s * c)) * (G₂ D Δ S + G₂ D S Δ) + (a * (s * c)) ^ 2 * G₂ D S S)| ≤
        K / 2 * |s| ^ 3 := by
    have hr := hG.remainder D ((-(a * s ^ 2)) • Δ + (a * (s * c)) • S)
    rw [← planeRotation_conj hij hcs hz x, hinv c s hcs, sub_self, zero_sub] at hr
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hr
    rw [← abs_neg] at hr
    have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have hW : ‖(-(a * s ^ 2)) • Δ + (a * (s * c)) • S‖ ≤ |a| * (‖Δ‖ + ‖S‖) * |s| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_mul, abs_pow]
      have hs2 : |s| ^ 2 ≤ |s| := pow_le_of_le_one (abs_nonneg _) hs two_ne_zero
      calc _ ≤ |a| * |s| * ‖Δ‖ + |a| * (|s| * 1) * ‖S‖ := by gcongr
        _ = _ := by ring
    refine le_trans (le_of_eq ?_) (hr.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hW 3) hC).trans (le_of_eq ?_)))
    · congr 1; ring
    · simp only [K]; ring
  -- Opposite rotations cancel the odd terms, leaving s² u + s⁴ v.
  set u := a ^ 2 * G₂ D S S - 2 * a * G₁ D Δ
  set v := a ^ 2 * (G₂ D Δ Δ - G₂ D S S)
  have h₂ (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : |u| ≤ (K + |v|) * s := by
    have hsq : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hc2 := Real.sq_sqrt hsq
    have hcs : √(1 - s ^ 2) ^ 2 + s ^ 2 = 1 := by rw [hc2]; ring
    have e₁ := rotation_error _ s hcs (by rwa [abs_of_pos hs])
    have e₂ := rotation_error (√(1 - s ^ 2)) (-s) (by rw [neg_sq]; exact hcs)
      (by rwa [abs_neg, abs_of_pos hs])
    have e₃ := (abs_add_le _ _).trans (add_le_add e₁ e₂)
    rw [abs_neg, abs_of_pos hs] at e₃
    have e₄ : s ^ 2 * |u + s ^ 2 * v| ≤ s ^ 2 * (K * s) := by
      rw [← abs_of_pos (pow_pos hs 2), ← abs_mul, abs_of_pos (pow_pos hs 2)]
      refine le_trans (le_of_eq ?_) (e₃.trans (le_of_eq (by ring)))
      congr 1
      simp only [u, v]
      linear_combination (-(a ^ 2 * s ^ 2 * G₂ D S S)) * hc2
    have e₅ := le_of_mul_le_mul_left e₄ (pow_pos hs 2)
    calc |u| = |(u + s ^ 2 * v) - s ^ 2 * v| := by rw [add_sub_cancel_right]
      _ ≤ K * s + s ^ 2 * |v| := by
          refine (abs_sub _ _).trans (add_le_add e₅ ?_)
          rw [abs_mul, abs_of_pos (pow_pos hs 2)]
      _ ≤ K * s + s * |v| := by gcongr; nlinarith
      _ = _ := by ring
  have hu : u = 0 := eq_zero_of_abs_le_mul h₂
  have : a * (a * G₂ D S S - 2 * G₁ D Δ) = 0 := by simp only [u] at hu; linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha)

/-! ### Gaussian averages of bilinear forms -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ}

/-- Covariances of the real and imaginary parts of the entries. -/
@[blueprint "lem:gaussian-ensemble-covariance"
  (title := /-- Covariance of real and imaginary parts -/)
  (statement := /-- Let $U$ be as in \cref{def:gaussian-ensemble-beta}, $\delta=1_{(k,l)=(p,q)}$ and $\delta'=1_{(k,l)=(q,p)}$. Then $\mathbb E\,\Re U_{kl}\Re U_{pq}=\frac{3-\beta}{2N}(\delta+\delta')$, $\mathbb E\,\Im U_{kl}\Im U_{pq}=\frac{\beta-1}{2N}(\delta-\delta')$ and $\mathbb E\,\Re U_{kl}\Im U_{pq}=0$. -/)
  (proof := /-- Take real and imaginary parts of $\mathbb EU_{kl}U_{pq}\pm\mathbb EU_{kl}U_{qp}$ with $U_{qp}=\overline{U_{pq}}$ and the parameters of \cref{lem:gaussian-ensemble-parameters}. -/)
  (latexEnv := "lemma")]
private theorem IsGaussianEnsemble.integral_re_im {β : ℝ} (h : IsGaussianEnsemble U P β)
    (k l p q : n) :
    (∫ ω, (U ω k l).re * (U ω p q).re ∂P = (3 - β) / 2 * (Fintype.card n : ℝ)⁻¹ *
      ((if k = p ∧ l = q then 1 else 0) + if k = q ∧ l = p then 1 else 0)) ∧
    (∫ ω, (U ω k l).im * (U ω p q).im ∂P = (β - 1) / 2 * (Fintype.card n : ℝ)⁻¹ *
      ((if k = p ∧ l = q then 1 else 0) - if k = q ∧ l = p then 1 else 0)) ∧
    ∫ ω, (U ω k l).re * (U ω p q).im ∂P = 0 := by
  have hG := h.isGaussianHermitian
  have hi (a b c d : n) : Integrable (fun ω ↦ U ω a b * U ω c d) P :=
    (hG.hasGaussianLaw.memLp_two_apply a b).integrable_mul (hG.hasGaussianLaw.memLp_two_apply c d)
  have hre (a b c d : n) : Integrable (fun ω ↦ (U ω a b * U ω c d).re) P := (hi a b c d).re
  have him (a b c d : n) : Integrable (fun ω ↦ (U ω a b * U ω c d).im) P := (hi a b c d).im
  have hstar (ω : Ω) : U ω q p = conj (U ω p q) := ((hG.isHermitian ω).apply q p).symm
  have m₁ := hG.integral_mul k l p q
  have m₂ := hG.integral_mul k l q p
  simp only [of_apply] at m₁ m₂
  have r (a b c d : n) : ∫ ω, (U ω a b * U ω c d).re ∂P = (∫ ω, U ω a b * U ω c d ∂P).re :=
    integral_re (hi a b c d)
  have m (a b c d : n) : ∫ ω, (U ω a b * U ω c d).im ∂P = (∫ ω, U ω a b * U ω c d ∂P).im :=
    integral_im (hi a b c d)
  refine ⟨?_, ?_, ?_⟩
  · have e (ω : Ω) : (U ω k l).re * (U ω p q).re =
        2⁻¹ * ((U ω k l * U ω p q).re + (U ω k l * U ω q p).re) := by
      rw [hstar, mul_re, mul_re, conj_re, conj_im]; ring
    simp only [e]
    rw [integral_const_mul, integral_add (hre k l p q) (hre k l q p), r, r, m₁, m₂]
    split_ifs <;> simp <;> ring
  · have e (ω : Ω) : (U ω k l).im * (U ω p q).im =
        2⁻¹ * ((U ω k l * U ω q p).re - (U ω k l * U ω p q).re) := by
      rw [hstar, mul_re, mul_re, conj_re, conj_im]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (hre k l q p) (hre k l p q), r, r, m₁, m₂]
    split_ifs <;> simp <;> ring
  · have e (ω : Ω) : (U ω k l).re * (U ω p q).im =
        2⁻¹ * ((U ω k l * U ω p q).im - (U ω k l * U ω q p).im) := by
      rw [hstar, mul_im, mul_im, conj_re, conj_im]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (him k l p q) (him k l q p), m, m, m₁, m₂]
    split_ifs <;> simp

omit [Fintype n] [DecidableEq n] in
/-- Sums with Kronecker symbols for a pair and its transpose. -/
@[blueprint "lem:pair-kronecker-sum"
  (title := /-- Kronecker symbols for pairs -/)
  (statement := /-- For $g:I^2\to\mathbb R$, $(k,l)\in I^2$ and $\sigma\in\mathbb R$, $\sum_{p,q}(1_{(k,l)=(p,q)}+\sigma1_{(k,l)=(q,p)})g_{pq}=g_{kl}+\sigma g_{lk}$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem sum_ite_add_ite_swap [Fintype n] [DecidableEq n] (g : n × n → ℝ) (p : n × n)
    (σ : ℝ) :
    ∑ q : n × n, ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℝ) else 0) +
      σ * if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0) * g q = g p + σ * g p.swap := by
  have h₁ (q : n × n) : (p.1 = q.1 ∧ p.2 = q.2) ↔ q = p := by rw [Prod.ext_iff]; tauto
  have h₂ (q : n × n) : (p.1 = q.2 ∧ p.2 = q.1) ↔ q = p.swap := by
    rw [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]; tauto
  simp only [h₁, h₂, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum,
    sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq n] in
/-- Symmetrisation of a bilinear form over pairs. -/
@[blueprint "lem:bilinear-symmetrize"
  (title := /-- Symmetrisation over pairs -/)
  (statement := /-- Let $B$ be a real bilinear form, $f_{kl}$ vectors and $\sigma=\pm1$. Then $\sum_{k,l}B(f_{kl}+\sigma f_{lk},f_{kl}+\sigma f_{lk})=2\sum_{k,l}\big(B(f_{kl},f_{kl})+\sigma B(f_{kl},f_{lk})\big)$. -/)
  (proof := /-- Expand and exchange $k$ and $l$ in half of the terms. -/)
  (latexEnv := "lemma")]
private theorem sum_bilinear_symmetrize {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : n × n → E) {σ : ℝ} (hσ : σ * σ = 1) :
    ∑ p : n × n, B (f p + σ • f p.swap) (f p + σ • f p.swap) =
      2 * ∑ p, (B (f p) (f p) + σ * B (f p) (f p.swap)) := by
  have hsum (g : n × n → ℝ) : ∑ p : n × n, g p.swap = ∑ p, g p :=
    Equiv.sum_comp (Equiv.prodComm n n) g
  have h (p : n × n) : B (f p + σ • f p.swap) (f p + σ • f p.swap) =
      (B (f p) (f p) + σ * B (f p) (f p.swap)) +
        (B (f p.swap) (f p.swap) + σ * B (f p.swap) (f p.swap.swap)) := by
    simp only [Prod.swap_swap, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    linear_combination B (f p.swap) (f p.swap) * hσ
  simp only [h]
  rw [sum_add_distrib, hsum fun p ↦ B (f p) (f p) + σ * B (f p) (f p.swap), two_mul]

/-- A bilinear form in terms of real and imaginary parts of the entries. -/
@[blueprint "lem:bilinear-entries"
  (title := /-- Bilinear forms and entries -/)
  (statement := /-- For a real bilinear form $B$ on complex matrices, $B(M,M)$ is the sum over $(k,l),(p,q)$ of $\Re M_{kl}\Re M_{pq}B(E_{kl},E_{pq})+\Re M_{kl}\Im M_{pq}B(E_{kl},iE_{pq})+\Re M_{pq}\Im M_{kl}B(iE_{kl},E_{pq})+\Im M_{kl}\Im M_{pq}B(iE_{kl},iE_{pq})$. -/)
  (proof := /-- Expand $M=\sum_{k,l}(\Re M_{kl}\,E_{kl}+\Im M_{kl}\,iE_{kl})$. -/)
  (latexEnv := "lemma")]
private theorem bilinear_eq_sum (B : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) (M : Matrix n n ℂ) :
    B M M = ∑ p : n × n, ∑ q : n × n,
      ((M p.1 p.2).re * (M q.1 q.2).re * B (single p.1 p.2 1) (single q.1 q.2 1) +
        (M p.1 p.2).re * (M q.1 q.2).im * B (single p.1 p.2 1) (single q.1 q.2 I) +
        (M q.1 q.2).re * (M p.1 p.2).im * B (single p.1 p.2 I) (single q.1 q.2 1) +
        (M p.1 p.2).im * (M q.1 q.2).im * B (single p.1 p.2 I) (single q.1 q.2 I)) := by
  have hM : M = ∑ p : n × n, ((M p.1 p.2).re • (single p.1 p.2 1 : Matrix n n ℂ) +
      (M p.1 p.2).im • (single p.1 p.2 I : Matrix n n ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [smul_single, ← single_add, real_smul, mul_one]
    rw [re_add_im]
  conv_lhs => rw [hM]
  simp only [map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The average of a real bilinear form over a Gaussian ensemble. -/
@[blueprint "lem:gaussian-ensemble-bilinear"
  (title := /-- Averages of bilinear forms -/)
  (statement := /-- Let $B$ be a real bilinear form on complex matrices, let $U$ be as in \cref{def:gaussian-ensemble-beta} and put $S_{kl}=E_{kl}+E_{lk}$, $T_{kl}=iE_{kl}-iE_{lk}$. Then $\mathbb EB(U,U)=\frac{3-\beta}{4N}\sum_{k,l}B(S_{kl},S_{kl})+\frac{\beta-1}{4N}\sum_{k,l}B(T_{kl},T_{kl})$. -/)
  (proof := /-- Expand $B(U,U)$ by \cref{lem:bilinear-entries}. By \cref{lem:gaussian-ensemble-covariance,lem:pair-kronecker-sum} the expectation is $\frac{3-\beta}{2N}\sum_{k,l}\big(B(E_{kl},E_{kl})+B(E_{kl},E_{lk})\big)+\frac{\beta-1}{2N}\sum_{k,l}\big(B(iE_{kl},iE_{kl})-B(iE_{kl},iE_{lk})\big)$. Use \cref{lem:bilinear-symmetrize}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.integral_bilinear {β : ℝ} (h : IsGaussianEnsemble U P β)
    (B : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) :
    Integrable (fun ω ↦ B (U ω) (U ω)) P ∧ ∫ ω, B (U ω) (U ω) ∂P = (Fintype.card n : ℝ)⁻¹ *
      ((3 - β) / 4 * ∑ p : n × n, B (single p.1 p.2 1 + single p.2 p.1 1)
        (single p.1 p.2 1 + single p.2 p.1 1) +
      (β - 1) / 4 * ∑ p : n × n, B (single p.1 p.2 I + single p.2 p.1 (-I))
        (single p.1 p.2 I + single p.2 p.1 (-I))) := by
  let e (p : n × n) : Matrix n n ℂ := single p.1 p.2 1
  let f (p : n × n) : Matrix n n ℂ := single p.1 p.2 I
  have L (k l : n) := h.isGaussianHermitian.hasGaussianLaw.memLp_two_apply k l
  have i₁ (p q : n × n) : Integrable (fun ω ↦ (U ω p.1 p.2).re * (U ω q.1 q.2).re) P :=
    (L _ _).re.integrable_mul (L _ _).re
  have i₂ (p q : n × n) : Integrable (fun ω ↦ (U ω p.1 p.2).re * (U ω q.1 q.2).im) P :=
    (L _ _).re.integrable_mul (L _ _).im
  have i₃ (p q : n × n) : Integrable (fun ω ↦ (U ω p.1 p.2).im * (U ω q.1 q.2).im) P :=
    (L _ _).im.integrable_mul (L _ _).im
  have j₁ (p q : n × n) := (i₁ p q).mul_const (B (e p) (e q))
  have j₂ (p q : n × n) := (i₂ p q).mul_const (B (e p) (f q))
  have j₃ (p q : n × n) := (i₂ q p).mul_const (B (f p) (e q))
  have j₄ (p q : n × n) := (i₃ p q).mul_const (B (f p) (f q))
  have j₁₂ (p q : n × n) : Integrable (fun ω ↦ (U ω p.1 p.2).re * (U ω q.1 q.2).re * B (e p) (e q) +
      (U ω p.1 p.2).re * (U ω q.1 q.2).im * B (e p) (f q)) P := (j₁ p q).add (j₂ p q)
  have j₁₃ (p q : n × n) : Integrable (fun ω ↦ (U ω p.1 p.2).re * (U ω q.1 q.2).re * B (e p) (e q) +
      (U ω p.1 p.2).re * (U ω q.1 q.2).im * B (e p) (f q) +
      (U ω q.1 q.2).re * (U ω p.1 p.2).im * B (f p) (e q)) P := (j₁₂ p q).add (j₃ p q)
  have hint (p q : n × n) :
      Integrable (fun ω ↦ (U ω p.1 p.2).re * (U ω q.1 q.2).re * B (e p) (e q) +
        (U ω p.1 p.2).re * (U ω q.1 q.2).im * B (e p) (f q) +
        (U ω q.1 q.2).re * (U ω p.1 p.2).im * B (f p) (e q) +
        (U ω p.1 p.2).im * (U ω q.1 q.2).im * B (f p) (f q)) P := (j₁₃ p q).add (j₄ p q)
  simp only [fun ω ↦ bilinear_eq_sum B (U ω)]
  refine ⟨integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q, ?_⟩
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  have e₁ (p : n × n) : ∫ ω, ∑ q : n × n,
      ((U ω p.1 p.2).re * (U ω q.1 q.2).re * B (e p) (e q) +
        (U ω p.1 p.2).re * (U ω q.1 q.2).im * B (e p) (f q) +
        (U ω q.1 q.2).re * (U ω p.1 p.2).im * B (f p) (e q) +
        (U ω p.1 p.2).im * (U ω q.1 q.2).im * B (f p) (f q)) ∂P =
      (3 - β) / 2 * (Fintype.card n : ℝ)⁻¹ * (B (e p) (e p) + 1 * B (e p) (e p.swap)) +
        (β - 1) / 2 * (Fintype.card n : ℝ)⁻¹ * (B (f p) (f p) + -1 * B (f p) (f p.swap)) := by
    rw [integral_finsetSum _ fun q _ ↦ hint p q, ← sum_ite_add_ite_swap (fun q ↦ B (e p) (e q)),
      ← sum_ite_add_ite_swap (fun q ↦ B (f p) (f q)), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [integral_add (j₁₃ p q) (j₄ p q), integral_add (j₁₂ p q) (j₃ p q),
      integral_add (j₁ p q) (j₂ p q),
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
      (h.integral_re_im p.1 p.2 q.1 q.2).1, (h.integral_re_im p.1 p.2 q.1 q.2).2.1,
      (h.integral_re_im p.1 p.2 q.1 q.2).2.2, (h.integral_re_im q.1 q.2 p.1 p.2).2.2]
    ring
  have hf (p : n × n) : (single p.2 p.1 (-I) : Matrix n n ℂ) = (-1 : ℝ) • f p.swap := by
    ext
    simp only [f, Prod.fst_swap, Prod.snd_swap, single_apply, Matrix.smul_apply]
    split_ifs <;> simp
  have hS := sum_bilinear_symmetrize B e (σ := 1) (one_mul 1)
  have hT := sum_bilinear_symmetrize B f (σ := -1) (by norm_num)
  simp only [one_smul] at hS
  simp only [hf]
  rw [sum_congr rfl fun p _ ↦ e₁ p, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine Eq.trans ?_ (congrArg₂ (fun a b ↦ (Fintype.card n : ℝ)⁻¹ *
    ((3 - β) / 4 * a + (β - 1) / 4 * b)) hS.symm hT.symm)
  ring

/-! ### The radial part -/

omit [DecidableEq n] in
/-- The drift of Dyson Brownian motion as a sum over pairs. -/
@[blueprint "lem:dyson-drift-pairing"
  (title := /-- The drift as a sum over pairs -/)
  (statement := /-- For the drift $b$ of \cref{def:dyson-drift} and $w\in\mathbb R^N$, $\sum_ib_i(x)w_i=\frac1{2N}\sum_{i\ne j}\frac{w_i-w_j}{x_i-x_j}$. -/)
  (proof := /-- \cref{lem:antisymmetric-pairing}. -/)
  (latexEnv := "lemma")]
private theorem sum_dysonDrift_mul (x w : n → ℝ) : ∑ i, dysonDrift x i * w i =
    (Fintype.card n : ℝ)⁻¹ * (2⁻¹ * ∑ i, ∑ j, (w i - w j) * (x i - x j)⁻¹) := by
  rw [← sum_mul_sum_of_antisymm (k := fun i j ↦ (x i - x j)⁻¹)
    (fun i j ↦ by rw [← neg_sub, inv_neg]) w, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [dysonDrift]; ring

/-- **The radial part of the matrix Laplacian.** Let `G` be invariant under conjugation by unitary
matrices, or only under real orthogonal ones if `β = 1`, and let `U` be a matrix of the Gaussian
ensemble with parameter `β`. At a diagonal matrix with distinct entries the generator
`½ 𝔼 G''(U, U)` is the generator of Dyson Brownian motion. -/
@[blueprint "thm:radial-part"
  (title := /-- The radial part of the matrix Laplacian -/)
  (statement := /-- Let $U$ be a GOE matrix ($\beta=1$) or a GUE matrix ($\beta=2$), \cref{def:gaussian-ensemble-beta}, and let $G$ have a uniform Taylor expansion with derivatives $G_1,G_2$, \cref{def:taylor-bound}. Suppose that $G(VAV^*)=G(A)$ for diagonal $A$ and all unitary $V$, which only has to hold for real $V$ if $\beta=1$. Let $D=\operatorname{diag}(x)$ with distinct $x_i$, and let $b$ be the drift of \cref{def:dyson-drift}. Then $\frac12\mathbb EG_2(D)(U,U)=\frac1{\beta N}\sum_iG_2(D)(E_{ii},E_{ii})+\sum_ib_i(x)G_1(D)(E_{ii})$. -/)
  (proof := /-- Insert \cref{lem:invariant-second-derivative} with $z=1$, and with $z=i$ if $\beta=2$, into \cref{lem:gaussian-ensemble-bilinear}; the rotations are unitary by \cref{lem:plane-rotation-unitary}. The terms $k\ne l$ give $\frac1{2N}\sum_{k\ne l}\frac{G_1(D)(E_{kk}-E_{ll})}{x_k-x_l}$, which is the sum with the drift by \cref{lem:dyson-drift-pairing}. -/)
  (latexEnv := "theorem")]
theorem half_integral_eq_radial {β : ℝ} (hU : IsGaussianEnsemble U P β) {G : Matrix n n ℂ → ℝ}
    {G₁ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] ℝ}
    {G₂ : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ} {C : ℝ}
    (hG : HasTaylorBound G G₁ G₂ C)
    (hinv : ∀ V ∈ unitaryGroup n ℂ, (β = 1 → ∀ i j, (V i j).im = 0) → ∀ y : n → ℝ,
      G (V * diagonal (fun k ↦ (y k : ℂ)) * Vᴴ) = G (diagonal fun k ↦ (y k : ℂ)))
    {x : n → ℝ} (hx : Function.Injective x) :
    2⁻¹ * ∫ ω, G₂ (diagonal fun k ↦ (x k : ℂ)) (U ω) (U ω) ∂P =
      (β * Fintype.card n)⁻¹ * ∑ i, G₂ (diagonal fun k ↦ (x k : ℂ)) (single i i 1) (single i i 1) +
      ∑ i, dysonDrift x i * G₁ (diagonal fun k ↦ (x k : ℂ)) (single i i 1) := by
  set D : Matrix n n ℂ := diagonal fun k ↦ (x k : ℂ)
  set w : n → ℝ := fun i ↦ G₁ D (single i i 1)
  have hS {k l : n} (hkl : k ≠ l) :
      G₂ D (single k l 1 + single l k 1) (single k l 1 + single l k 1) =
        2 * ((w k - w l) * (x k - x l)⁻¹) := by
    have h := sub_mul_eq_two_mul_of_rotation hG (hx.ne hkl) (z := 1) (by simp) fun c s hcs ↦
      hinv _ (planeRotation_mem hkl hcs (by simp)) (fun _ a b ↦ by
        simp only [planeRotation, of_apply]; split_ifs <;> simp) x
    have h0 : x k - x l ≠ 0 := sub_ne_zero.2 (hx.ne hkl)
    rw [map_one, map_sub] at h
    simp only [w]
    field_simp
    linarith
  have hT {k l : n} (hkl : k ≠ l) (hβ : β ≠ 1) :
      G₂ D (single k l I + single l k (-I)) (single k l I + single l k (-I)) =
        2 * ((w k - w l) * (x k - x l)⁻¹) := by
    have h := sub_mul_eq_two_mul_of_rotation hG (hx.ne hkl) (z := I) (by simp) fun c s hcs ↦
      hinv _ (planeRotation_mem hkl hcs (by simp)) (fun h ↦ absurd h hβ) x
    have h0 : x k - x l ≠ 0 := sub_ne_zero.2 (hx.ne hkl)
    rw [conj_I, map_sub] at h
    simp only [w]
    field_simp
    linarith
  -- the two sums over pairs
  have hdiag (k : n) : G₂ D (single k k 1 + single k k 1) (single k k 1 + single k k 1) =
      4 * G₂ D (single k k 1) (single k k 1) := by
    simp only [map_add, LinearMap.add_apply]; ring
  have hdrift := sum_dysonDrift_mul x w
  have hS' : ∑ p : n × n, G₂ D (single p.1 p.2 1 + single p.2 p.1 1)
      (single p.1 p.2 1 + single p.2 p.1 1) = 4 * ∑ i, G₂ D (single i i 1) (single i i 1) +
        2 * ∑ i, ∑ j, (w i - w j) * (x i - x j)⁻¹ := by
    rw [Fintype.sum_prod_type, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have h (l : n) : G₂ D (single k l 1 + single l k 1) (single k l 1 + single l k 1) =
        (if l = k then 4 * G₂ D (single k k 1) (single k k 1) else 0) +
          2 * ((w k - w l) * (x k - x l)⁻¹) := by
      by_cases hl : l = k
      · subst hl; rw [hdiag, ite_eq_left rfl, sub_self, zero_mul, mul_zero, add_zero]
      · rw [ite_eq_right hl, zero_add, hS (Ne.symm hl)]
    simp only [h, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true, ← mul_sum]
  have hT' (hβ : β ≠ 1) : ∑ p : n × n, G₂ D (single p.1 p.2 I + single p.2 p.1 (-I))
      (single p.1 p.2 I + single p.2 p.1 (-I)) =
        2 * ∑ i, ∑ j, (w i - w j) * (x i - x j)⁻¹ := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = k
    · subst hl
      have : (single l l I + single l l (-I) : Matrix n n ℂ) = 0 := by
        rw [← single_add, add_neg_cancel, single_zero]
      simp only [this]
      simp
    · exact hT (Ne.symm hl) hβ
  rw [(hU.integral_bilinear (G₂ D)).2, hS', hdrift]
  rcases hU with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [one_mul]; ring
  · rw [hT' (by norm_num), mul_inv]; ring

end RandomMatrix
