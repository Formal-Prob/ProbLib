/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.RandomMatrix.LocalLaw.IsotropicDerivBound
public import ProbLib.RandomMatrix.LocalLaw.IsotropicMoment
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# Bounds at one sample point for the isotropic local law

The bounds that the integration by parts needs at one sample point follow from bounds for the forms
of the Green function between `3 * N + 2` test vectors of norm at most one.

## Main definitions

* `RandomMatrix.UnitClosedBall`: vectors of norm at most one.
* `RandomMatrix.IsIsotropicSample`: the bounds at one sample point.
* `RandomMatrix.isotropicTestVector`: the test vectors.

## Main statements

* `RandomMatrix.IsIsotropicSample.norm_remainder_add_le`: remainder and errors at a good sample
  point.
* `RandomMatrix.isIsotropicSample_of_isotropicTestVector`: good sample points from forms.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {z : ℂ} {C K : ℝ}

/-- The vectors of Euclidean norm at most one. -/
-- leanbrowse: supporting = vectors of norm at most one
@[blueprint "def:iso-unit-ball"
  (title := /-- Vectors of norm at most one -/)
  (statement := /-- The set of vectors $x\in\mathbb C^n$ with $\sum_a|x_a|^2\le1$. -/)]
abbrev UnitClosedBall (n : Type*) [Fintype n] : Type _ := {x : n → ℂ // ∑ a, ‖x a‖ ^ 2 ≤ 1}

/-- The bounds that hold with overwhelming probability. -/
-- leanbrowse: supporting = bounds at one sample point
@[blueprint "def:iso-good-sample"
  (title := /-- Bounds at one sample point -/)
  (statement := /-- Let $A$ be a matrix with Green function $G$, \cref{def:green-function}, let $s,\tau$ be matrices, $m,w,v$ vectors, $y^c_a=\bar m_as_{ac}w_a$, $\tilde y^c_a=\bar w_am_a\tau_{ac}$ and $\varphi_i=|(Gv)_i|+|(w^*G)_i|$. The bounds with constants $D,X,\psi,\Psi,t$ hold if for all indices $|G_{ij}|\le X$, $\varphi_i\le2X$, $\sum_i\varphi_i^2\le N\psi^2$, the forms $\langle y^c,Gv\rangle$, $w^*Gy^c$, $(G\tilde y^c)_c$, $w^*G\tilde y^c$, $\langle\tilde y^c,Gv\rangle$ are at most $\frac{DX}N$, $|G_{cc}-m_c|\le\Psi$ and $|A_{ac}|\le t$. -/)]
structure IsIsotropicSample (A : Matrix n n ℂ) (z : ℂ) (s : Matrix n n ℝ) (τ : Matrix n n ℂ)
    (m w v : n → ℂ) (D X ψ Ψ t : ℝ) : Prop where
  entry : ∀ i j, ‖greenFunction A z i j‖ ≤ X
  row : ∀ i, ‖(greenFunction A z *ᵥ v) i‖ + ‖(star w ᵥ* greenFunction A z) i‖ ≤ 2 * X
  ward : ∑ i, (‖(greenFunction A z *ᵥ v) i‖ + ‖(star w ᵥ* greenFunction A z) i‖) ^ 2 ≤
    Fintype.card n * ψ ^ 2
  form₁ : ∀ c, ‖star (fun a ↦ conj (m a) * s a c * w a) ⬝ᵥ greenFunction A z *ᵥ v‖ ≤
    D * X / Fintype.card n
  form₂ : ∀ c, ‖(star w ᵥ* greenFunction A z) ⬝ᵥ fun a ↦ conj (m a) * s a c * w a‖ ≤
    D * X / Fintype.card n
  form₃ : ∀ c, ‖(greenFunction A z *ᵥ fun a ↦ conj (w a) * m a * τ a c) c‖ ≤
    D * X / Fintype.card n
  form₄ : ∀ c, ‖(star w ᵥ* greenFunction A z) ⬝ᵥ fun a ↦ conj (w a) * m a * τ a c‖ ≤
    D * X / Fintype.card n
  form₅ : ∀ c, ‖star (fun a ↦ conj (w a) * m a * τ a c) ⬝ᵥ greenFunction A z *ᵥ v‖ ≤
    D * X / Fintype.card n
  diag : ∀ c, ‖greenFunction A z c c - m c‖ ≤ Ψ
  size : ∀ a c, ‖A a c‖ ≤ t

/-- The constant on the good event. -/
-- leanbrowse: supporting = the constant for a good sample point
@[blueprint "def:iso-good-constant"
  (title := /-- The constant for a good sample point -/)
  (statement := /-- Let $D_k(K,C)=KC(4k+4)+8192\cdot40(2k+1)^2K(1+2C)$. -/)]
noncomputable def isotropicConst (K C : ℝ) (k : ℕ) : ℝ :=
  K * C * (4 * k + 4) + K * (1 + 2 * C) * 8192 * (40 * (2 * k + 1) ^ 2)

/-- The constant for a good sample point is non-negative. -/
-- leanbrowse: supporting = the constant is non-negative
@[blueprint "lem:iso-good-constant-nonneg"
  (title := /-- The constant is non-negative -/)
  (statement := /-- If $K,C\ge0$, the constant of \cref{def:iso-good-constant} is non-negative. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
theorem isotropicConst_nonneg (hK0 : 0 ≤ K) (hC0 : 0 ≤ C) (k : ℕ) : 0 ≤ isotropicConst K C k := by
  unfold isotropicConst
  positivity

/-- The remainder and the errors of the integration by parts, together, at a good sample point. -/
-- leanbrowse: supporting = remainder and errors at a good sample point
@[blueprint "prop:iso-good-bound"
  (title := /-- Remainder and errors at a good sample point -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $0\le s_{ac}\le\frac CN$, $|m_a|\le K$ and $\|w\|\le1$. Suppose that the bounds of \cref{def:iso-good-sample} hold with $D=KC$, that $t\sqrt N\ge1$, $8tX\le1$, $4tX\le\psi$, $(1+X)^2\psi\le\chi$, $X\Psi\le\chi$ and $\chi>0$. Let $Q=\langle w,Gv\rangle-q$ and $R=|Q|+\chi$. Then the remainder $\mathcal R$ of \cref{def:iso-remainder} and the function $\beta$ of \cref{def:iso-deriv-bound} satisfy $|\mathcal R|+\sum_{a,c}|w_a||m_a|(|A_{ac}|^3+2s_{ac}|A_{ac}|)\,8192\,\beta_k(X,4tX,R;\varphi_a,\varphi_c)\le D_k(K,C)(t\sqrt N)^3\chi R^{2k+1}$ with \cref{def:iso-good-constant}. -/)
  (proof := /-- The remainder is bounded by \cref{prop:iso-remainder-bound}. Since $\frac1N\le t^2$, the weights are at most $(1+2C)t^3$, and the double sum is bounded by \cref{prop:iso-deriv-sum}. -/)
  (latexEnv := "proposition")]
theorem IsIsotropicSample.norm_remainder_add_le [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hz : z.im ≠ 0)
    {s : Matrix n n ℝ} {τ : Matrix n n ℂ} {m w v : n → ℂ} {q : ℂ} {X ψ Ψ χ t : ℝ} (k : ℕ)
    (hC0 : 0 ≤ C) (hs0 : ∀ a c, 0 ≤ s a c) (hC : IsFlat s C) (hK : ∀ a, ‖m a‖ ≤ K)
    (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1)
    (hX : 0 ≤ X) (hψ : 0 ≤ ψ) (htN : 1 ≤ t * √(Fintype.card n)) (htX : 8 * (t * X) ≤ 1)
    (hθψ : 4 * (t * X) ≤ ψ) (hχ0 : 0 < χ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχ' : X * Ψ ≤ χ)
    (hg : IsIsotropicSample A z s τ m w v (K * C) X ψ Ψ t) :
    ‖isotropicRemainder s τ m z w v q k A‖ + ∑ a, ∑ c, ‖w a‖ * ‖m a‖ *
        ((‖A a c‖ ^ 3 + 2 * s a c * ‖A a c‖) * (8192 * isotropicDerivBound k X (4 * (t * X))
          (‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ + χ)
          (‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖)
          (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖))) ≤
      isotropicConst K C k * ((t * √(Fintype.card n)) ^ 3 *
        (χ * (‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ + χ) ^ (2 * k + 1))) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (Classical.arbitrary n))
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hrr := Real.mul_self_sqrt hN.le
  have ht : 0 < t := by
    by_contra! h
    nlinarith [Real.sqrt_nonneg (Fintype.card n)]
  have h1 := norm_remainder_le_mul (q := q) (k := k) hz hA hX hψ (mul_nonneg hK0 hC0) hg.ward
    hg.form₁ hg.form₂ hg.form₃ hg.form₄ hg.form₅ hg.diag hχ hχ'
  have h2 := sum_sum_norm_mul_isotropicDerivBound_le hX hw (fun a ↦ by positivity) hg.row hg.ward
    (by positivity : 0 ≤ 4 * (t * X)) (by linarith) hθψ hχ
    (le_add_of_nonneg_left (norm_nonneg (star w ⬝ᵥ greenFunction A z *ᵥ v - q)))
    (by positivity) k
  set R := ‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ + χ with hR
  have hR0 : 0 < R := by positivity
  have hY (a c : n) : ‖A a c‖ ^ 3 + 2 * s a c * ‖A a c‖ ≤ (1 + 2 * C) * t ^ 3 := by
    have h3 : s a c ≤ C * t ^ 2 := by
      refine (hC a c).trans ?_
      rw [div_le_iff₀ hN, mul_assoc]
      refine le_mul_of_one_le_right hC0 ?_
      calc (1 : ℝ) ≤ (t * √(Fintype.card n)) ^ 2 := one_le_pow₀ htN
        _ = _ := by rw [mul_pow, sq √_, hrr]
    calc _ ≤ t ^ 3 + 2 * (C * t ^ 2) * t := by
          have := hg.size a c
          have := hs0 a c
          gcongr
      _ = _ := by ring
  have h4 : ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * ((‖A a c‖ ^ 3 + 2 * s a c * ‖A a c‖) *
      (8192 * isotropicDerivBound k X (4 * (t * X)) R
        (‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖)
        (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖))) ≤
      K * ((1 + 2 * C) * t ^ 3) * 8192 * ∑ a, ∑ c, ‖w a‖ * isotropicDerivBound k X (4 * (t * X)) R
        (‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖)
        (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖) := by
    simp only [mul_sum]
    refine sum_le_sum fun a _ ↦ sum_le_sum fun c _ ↦ ?_
    have hb : 0 ≤ isotropicDerivBound k X (4 * (t * X)) R
        (‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖)
        (‖(greenFunction A z *ᵥ v) c‖ + ‖(star w ᵥ* greenFunction A z) c‖) := by
      rw [isotropicDerivBound]
      positivity
    have h5 := mul_le_mul (hK a) (hY a c) (by have := hs0 a c; positivity) hK0
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (norm_nonneg (w a)) hb)
    linarith
  have h7 : t ^ 3 * (Fintype.card n * √(Fintype.card n)) = (t * √(Fintype.card n)) ^ 3 := by
    rw [mul_pow, pow_succ √_ 2, sq √_, hrr]
  have h8 : 0 ≤ χ * R ^ (2 * k + 1) := by positivity
  have h9 := le_mul_of_one_le_left h8 (one_le_pow₀ (n := 3) htN)
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ K * C * (4 * k + 4))
  have h11 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K * ((1 + 2 * C) * t ^ 3) * 8192)
  refine (add_le_add (h1.trans h10) (h4.trans h11)).trans_eq ?_
  rw [isotropicConst, ← h7]
  ring

/-- The test vectors to which the bounds for the Green function are applied: the two directions, the
basis vectors, and the two weighted versions of `w` for every index. -/
-- leanbrowse: supporting = the test vectors
@[blueprint "def:iso-test-vectors"
  (title := /-- The test vectors -/)
  (statement := /-- For $D>0$ the $3N+2$ test vectors are $w$, $v$, the basis vectors $e_i$, and $\frac NDy^c$ and $\frac ND\tilde y^c$ for every index $c$, where $y^c_a=\bar m_as_{ac}w_a$ and $\tilde y^c_a=\bar w_am_a\tau_{ac}$. -/)]
noncomputable def isotropicTestVector (s : Matrix n n ℝ) (τ : Matrix n n ℂ) (m w v : n → ℂ)
    (D : ℝ) :
    Bool ⊕ Fin 3 × n → n → ℂ
  | .inl false => w
  | .inl true => v
  | .inr (0, i) => Pi.single i 1
  | .inr (1, c) => fun a ↦ (Fintype.card n / D : ℝ) * (conj (m a) * s a c * w a)
  | .inr (2, c) => fun a ↦ (Fintype.card n / D : ℝ) * (conj (w a) * m a * τ a c)

/-- The test vectors have norm at most one. -/
-- leanbrowse: supporting = norm of the test vectors
@[blueprint "lem:iso-test-vectors-norm"
  (title := /-- Norm of the test vectors -/)
  (statement := /-- Let $C,K>0$, $0\le s_{ac}\le\frac CN$, $|\tau_{ac}|\le\frac CN$, $|m_a|\le K$ and $\|w\|,\|v\|\le1$. The vectors of \cref{def:iso-test-vectors} with $D=KC$ have norm at most one. -/)
  (proof := /-- The entries of $\frac N{KC}y^c$ are at most $|w_a|$, and likewise for $\tilde y^c$. -/)
  (latexEnv := "lemma")]
theorem sum_norm_sq_isotropicTestVector_le [Nonempty n] {s : Matrix n n ℝ} {τ : Matrix n n ℂ}
    {m w v : n → ℂ} (hC0 : 0 < C) (hK0 : 0 < K) (hs0 : ∀ a c, 0 ≤ s a c) (hC : IsFlat s C)
    (hτ : ∀ a c, ‖τ a c‖ ≤ C / Fintype.card n) (hK : ∀ a, ‖m a‖ ≤ K)
    (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1) (x : Bool ⊕ Fin 3 × n) :
    ∑ a, ‖isotropicTestVector s τ m w v (K * C) x a‖ ^ 2 ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have key {f : n → ℂ} (hf : ∀ a, ‖f a‖ ≤ K * (C / Fintype.card n) * ‖w a‖) :
      ∑ a, ‖((Fintype.card n / (K * C) : ℝ) : ℂ) * f a‖ ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum fun a _ ↦ ?_) hw
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hf a) (by positivity)).trans_eq ?_
    field_simp
  match x with
  | .inl false => exact hw
  | .inl true => exact hv
  | .inr (0, i) =>
    simp only [isotropicTestVector]
    rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hj ↦ by simp [hj]]
    simp
  | .inr (1, c) =>
    refine key fun a ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (hs0 a c)]
    have := hK a
    have := hC a c
    have := hs0 a c
    gcongr
  | .inr (2, c) =>
    refine key fun a ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj,
      show ‖w a‖ * ‖m a‖ * ‖τ a c‖ = ‖m a‖ * ‖τ a c‖ * ‖w a‖ by ring]
    have := hK a
    have := hτ a c
    gcongr

/-- The bounds for the Green function between the test vectors give all bounds that are needed. -/
-- leanbrowse: supporting = good sample points from forms
@[blueprint "lem:iso-good-sample-of-forms"
  (title := /-- Good sample points from forms -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z>0$ and $D>0$. Suppose that $|\langle x,Gy\rangle|\le X$ and $\operatorname{Im}\langle x,Gx\rangle\le Y$ for all test vectors $x,y$ of \cref{def:iso-test-vectors}, that $4Y\le N\operatorname{Im}z\,\psi^2$, $|G_{cc}-m_c|\le\Psi$ and $|A_{ac}|\le t$. Then the bounds of \cref{def:iso-good-sample} hold. -/)
  (proof := /-- Entries, rows and the five forms are forms between test vectors. The bound for $\sum_i\varphi_i^2$ is the Ward identity in the directions $v$ and $w$, \cref{prop:ward-form,lem:ward-form-left}. -/)
  (latexEnv := "lemma")]
theorem isIsotropicSample_of_isotropicTestVector [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian)
    (hz : 0 < z.im) {s : Matrix n n ℝ} {τ : Matrix n n ℂ} {m w v : n → ℂ} {D X Y ψ Ψ t : ℝ}
    (hD : 0 < D)
    (hX : ∀ x y, ‖star (isotropicTestVector s τ m w v D x) ⬝ᵥ greenFunction A z *ᵥ
      isotropicTestVector s τ m w v D y‖ ≤ X)
    (hY : ∀ x, (star (isotropicTestVector s τ m w v D x) ⬝ᵥ greenFunction A z *ᵥ
      isotropicTestVector s τ m w v D x).im ≤ Y)
    (hYψ : 4 * Y ≤ Fintype.card n * z.im * ψ ^ 2) (hΨ : ∀ c, ‖greenFunction A z c c - m c‖ ≤ Ψ)
    (ht : ∀ a c, ‖A a c‖ ≤ t) : IsIsotropicSample A z s τ m w v D X ψ Ψ t := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hu := hA.isUnit_sub_smul_one hz.ne'
  have hscale {b : ℂ} (hb : ‖((Fintype.card n / D : ℝ) : ℂ) * b‖ ≤ X) :
      ‖b‖ ≤ D * X / Fintype.card n := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)] at hb
    rw [le_div_iff₀ hN]
    have := mul_le_mul_of_nonneg_left hb hD.le
    calc _ = D * (Fintype.card n / D * ‖b‖) := by field_simp
      _ ≤ _ := this
  have e₀ (i : n) : isotropicTestVector s τ m w v D (.inr (0, i)) = Pi.single i 1 := rfl
  have e₁ (c : n) : isotropicTestVector s τ m w v D (.inr (1, c)) =
      ((Fintype.card n / D : ℝ) : ℂ) • fun a ↦ conj (m a) * s a c * w a := rfl
  have e₂ (c : n) : isotropicTestVector s τ m w v D (.inr (2, c)) =
      ((Fintype.card n / D : ℝ) : ℂ) • fun a ↦ conj (w a) * m a * τ a c := rfl
  have hstar (b : ℝ) (f : n → ℂ) : star ((b : ℂ) • f) = (b : ℂ) • star f := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hl (i : n) (x) : ‖(greenFunction A z *ᵥ isotropicTestVector s τ m w v D x) i‖ ≤ X := by
    have h := hX (.inr (0, i)) x
    rwa [e₀, ← Pi.single_star, star_one, single_one_dotProduct] at h
  have hr (i : n) (x) : ‖(star (isotropicTestVector s τ m w v D x) ᵥ* greenFunction A z) i‖ ≤
      X := by
    have h := hX x (.inr (0, i))
    rwa [e₀, dotProduct_mulVec, dotProduct_single_one] at h
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun c ↦ hscale ?_, fun c ↦ hscale ?_, fun c ↦ hscale ?_,
    fun c ↦ hscale ?_, fun c ↦ hscale ?_, hΨ, ht⟩
  · have h := hl i (.inr (0, j))
    rwa [e₀, mulVec_single_one] at h
  · have h1 := hl i (.inl true)
    have h2 := hr i (.inl false)
    simp only [isotropicTestVector] at h1 h2
    linarith
  · have h1 := hY (.inl true)
    have h2 := hY (.inl false)
    rw [hA.im_dotProduct_greenFunction_mulVec hu] at h1
    rw [hA.im_dotProduct_greenFunction_mulVec_eq_vecMul hu] at h2
    refine le_of_mul_le_mul_left ?_ hz
    calc _ ≤ z.im * ∑ i, (2 * ‖(greenFunction A z *ᵥ v) i‖ ^ 2 +
          2 * ‖(star w ᵥ* greenFunction A z) i‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hz.le
          linarith [sq_nonneg (‖(greenFunction A z *ᵥ v) i‖ - ‖(star w ᵥ* greenFunction A z) i‖)]
      _ = 2 * (z.im * ∑ i, ‖(greenFunction A z *ᵥ v) i‖ ^ 2) +
          2 * (z.im * ∑ i, ‖(star w ᵥ* greenFunction A z) i‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          ring
      _ ≤ 2 * Y + 2 * Y := add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (mul_le_mul_of_nonneg_left h2 zero_le_two)
      _ ≤ _ := by linarith
  · have h := hX (.inr (1, c)) (.inl true)
    rwa [e₁, hstar, smul_dotProduct] at h
  · have h := hX (.inl false) (.inr (1, c))
    rwa [e₁, mulVec_smul, dotProduct_smul, dotProduct_mulVec] at h
  · have h := hl c (.inr (2, c))
    rwa [e₂, mulVec_smul] at h
  · have h := hX (.inl false) (.inr (2, c))
    rwa [e₂, mulVec_smul, dotProduct_smul, dotProduct_mulVec] at h
  · have h := hX (.inr (2, c)) (.inl true)
    rwa [e₂, hstar, smul_dotProduct] at h

/-- The bound for the remainder that holds at every sample point. -/
-- leanbrowse: supporting = trivial bound for the remainder
@[blueprint "lem:iso-remainder-trivial"
  (title := /-- Trivial bound for the remainder -/)
  (statement := /-- Let $A$ be Hermitian, $C,K>0$, $0\le s_{ac}\le\frac CN$, $|\tau_{ac}|\le\frac CN$, $|m_a|\le K\le L$, $\|w\|,\|v\|\le1$, $L\ge1$, $0<(\operatorname{Im}z)^{-1}\le L$ and $|q|\le L$. Then $|\langle w,Gv\rangle-q|\le2L$, $|(Gv)_a|+|(w^*G)_a|\le2L$, and the remainder of \cref{def:iso-remainder} is at most $KC(4k+4)\cdot8L^3(10L^3)^{2k+1}$. -/)
  (proof := /-- All forms between vectors of norm at most one are at most $L$, \cref{lem:green-form-norm}. So the bounds of \cref{def:iso-good-sample} hold with $X=L$, $\psi=\Psi=2L$ by \cref{lem:iso-good-sample-of-forms,lem:iso-test-vectors-norm}. Apply \cref{prop:iso-remainder-bound} with $\chi=8L^3$. -/)
  (latexEnv := "lemma")]
theorem norm_isotropicRemainder_le_of_im [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hz : 0 < z.im)
    {s : Matrix n n ℝ} {τ : Matrix n n ℂ} {m w v : n → ℂ} {q : ℂ} {L : ℝ} (k : ℕ)
    (hC0 : 0 < C) (hK0 : 0 < K) (hs0 : ∀ a c, 0 ≤ s a c) (hC : IsFlat s C)
    (hτ : ∀ a c, ‖τ a c‖ ≤ C / Fintype.card n) (hK : ∀ a, ‖m a‖ ≤ K)
    (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1) (hL : 1 ≤ L) (hzL : z.im⁻¹ ≤ L)
    (hKL : K ≤ L) (hq : ‖q‖ ≤ L) :
    ‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ ≤ 2 * L ∧
    (∀ a, ‖(greenFunction A z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction A z) a‖ ≤ 2 * L) ∧
    ‖isotropicRemainder s τ m z w v q k A‖ ≤
      K * C * (4 * k + 4) * (8 * L ^ 3 * (10 * L ^ 3) ^ (2 * k + 1)) := by
  have hL0 : 0 < L := by linarith
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hE {x y : n → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hy : ∑ i, ‖y i‖ ^ 2 ≤ 1) :
      ‖star x ⬝ᵥ greenFunction A z *ᵥ y‖ ≤ L := by
    refine (hA.norm_dotProduct_greenFunction_mulVec_le hz.ne' x y).trans ?_
    have h1 := mul_le_mul (Real.sqrt_le_one.2 hx) (Real.sqrt_le_one.2 hy) (Real.sqrt_nonneg _)
      zero_le_one
    rw [abs_of_pos hz]
    exact (mul_le_mul hzL h1 (by positivity) hL0.le).trans_eq (by ring)
  have hT := sum_norm_sq_isotropicTestVector_le hC0 hK0 hs0 hC hτ hK hw hv
  have hg : IsIsotropicSample A z s τ m w v (K * C) L (2 * L) (2 * L) (∑ a, ∑ c, ‖A a c‖) := by
    refine isIsotropicSample_of_isotropicTestVector hA hz (by positivity) (Y := L)
      (fun x y ↦ hE (hT x) (hT y))
      (fun x ↦ ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hE (hT x) (hT x))) ?_
      (fun c ↦ ?_) fun a c ↦ ?_
    · have h1 : 1 ≤ z.im * L := by
        rwa [inv_le_iff_one_le_mul₀' hz] at hzL
      have h2 : 1 ≤ Fintype.card n * (z.im * L) := by nlinarith
      nlinarith
    · refine (norm_sub_le_of_le ?_ ((hK c).trans hKL)).trans_eq (by ring)
      have h := hE (hT (.inr (0, c))) (hT (.inr (0, c)))
      simp only [isotropicTestVector] at h
      rwa [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h
    · exact (single_le_sum (f := fun c ↦ ‖A a c‖) (fun c _ ↦ norm_nonneg _) (mem_univ c)).trans
        (single_le_sum (f := fun a ↦ ∑ c, ‖A a c‖)
          (fun a _ ↦ sum_nonneg fun c _ ↦ norm_nonneg _) (mem_univ a))
  have hQ : ‖star w ⬝ᵥ greenFunction A z *ᵥ v - q‖ ≤ 2 * L :=
    (norm_sub_le_of_le (hE hw hv) hq).trans_eq (by ring)
  refine ⟨hQ, hg.row, ?_⟩
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  refine (norm_remainder_le_mul (q := q) (k := k) (χ := 8 * L ^ 3) hz.ne' hA hL0.le
    (by positivity) (by positivity) hg.ward hg.form₁ hg.form₂ hg.form₃ hg.form₄ hg.form₅ hg.diag
    (by nlinarith) (by nlinarith)).trans ?_
  gcongr
  linarith

end RandomMatrix

end
