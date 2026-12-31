/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import ProbLib.Probability.Concentration.Freezing

/-!
# Moments of linear forms in independent variables

Let `X i` be independent centred real or complex random variables with `‖X i‖_{2p} ≤ σ i`. Then

`‖∑ i, a i * X i‖_{2p} ≤ 4 ^ p * √(∑ i, ‖a i‖ ^ 2 * σ i ^ 2)`.

The constant depends on `p` only. Nothing is assumed about the tails of `X i`, so that the
inequality applies to variables for which only bounds on moments are known. The coefficients `a i`
may be random, as long as they are independent of the variables.

The proof is by induction on the number of variables. If `U` and `V` are independent and `V` is
centred, then `‖U + V‖_{2p} ^ 2 ≤ ‖U‖_{2p} ^ 2 + 16 ^ p * ‖V‖_{2p} ^ 2`. This follows from a
pointwise inequality whose only term that is linear in `V` has mean zero.

## Main statements

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_le`: deterministic coefficients.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_le_of_indepFun`: random coefficients.

## References

* [L. Erdős, A. Knowles, H.-T. Yau, J. Yin, *The local semicircle law for a general class of random
  matrices*][erdos_knowles_yau_yin2013]
-/

public section

open ComplexConjugate Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω} {p : ℕ}

/-! ### The pointwise inequality -/

/-- The geometric bound absorbs the linear coefficient in the induction step. -/
@[blueprint "lem:linear-moment-constant"
  (title := /-- Remainder coefficient -/)
  (statement := /-- $6(p+1)+1\le 12\cdot16^{p+1}$ for natural $p$. -/)
  (proof := /-- Induct on $p$. -/)
  (latexEnv := "lemma")]
private lemma six_mul_add_one_le (p : ℕ) : 6 * ((p : ℝ) + 1) + 1 ≤ 12 * 16 ^ (p + 1) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [pow_succ _ (p + 1), Nat.cast_succ]
    linarith [show (0 : ℝ) ≤ p by positivity]

/-- Taylor's formula with an explicit remainder: here `A = |u + v| ^ 2`, `x = |u|`, `y = |v|` and
`r` is the real part of `conj u * v`. -/
@[blueprint "lem:linear-moment-expansion"
  (title := /-- Quadratic remainder -/)
  (statement := /-- For $x,y,A\ge0$, $A=x^2+2r+y^2$, $|r|\le xy$ and $m=p+1$, $A^m-x^{2m}-2mx^{2p}r\le16^m\max(x,y)^{2p}y^2$. -/)
  (proof := /-- Induct using $A\le4\max(x,y)^2$ and \cref{lem:linear-moment-constant}. -/)
  (latexEnv := "lemma")]
private lemma pow_succ_le_of_eq_add {x y r A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ A)
    (he : A = x ^ 2 + 2 * r + y ^ 2) (hr : |r| ≤ x * y) (p : ℕ) :
    A ^ (p + 1) ≤ (x ^ 2) ^ (p + 1) + 2 * (p + 1 : ℝ) * (x ^ 2) ^ p * r +
      16 ^ (p + 1) * (max x y ^ 2) ^ p * y ^ 2 := by
  set m := max x y
  have hxm : x ≤ m := le_max_left ..
  have hym : y ≤ m := le_max_right ..
  have hm : 0 ≤ m := hx.trans hxm
  have hrm : |r| ≤ m * y := hr.trans (mul_le_mul_of_nonneg_right hxm hy)
  have had : |A - x ^ 2| ≤ 3 * m * y := by
    rw [he, show x ^ 2 + 2 * r + y ^ 2 - x ^ 2 = 2 * r + y ^ 2 by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg y)]
    nlinarith
  have hau : A ≤ 4 * m ^ 2 := by nlinarith [le_abs_self (A - x ^ 2)]
  have hd : r * (A - x ^ 2) ≤ 3 * m ^ 2 * y ^ 2 := by
    calc _ ≤ |r| * |A - x ^ 2| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ m * y * (3 * m * y) := mul_le_mul hrm had (abs_nonneg _) (by positivity)
      _ = _ := by ring
  induction p with
  | zero => norm_num; nlinarith
  | succ p ih =>
    rw [Nat.cast_succ]
    have h1 := pow_le_pow_left₀ (sq_nonneg x) (pow_le_pow_left₀ hx hxm 2) p
    have h2 := pow_le_pow_left₀ (sq_nonneg x) (pow_le_pow_left₀ hx hxm 2) (p + 1)
    calc
      _ ≤ ((x ^ 2) ^ (p + 1) + 2 * (p + 1 : ℝ) * (x ^ 2) ^ p * r +
            16 ^ (p + 1) * (m ^ 2) ^ p * y ^ 2) * A := by
        rw [pow_succ A (p + 1)]
        exact mul_le_mul_of_nonneg_right ih ha
      _ = (x ^ 2) ^ (p + 1 + 1) + 2 * (p + 1 + 1 : ℝ) * (x ^ 2) ^ (p + 1) * r +
            ((x ^ 2) ^ (p + 1) * y ^ 2 + 2 * (p + 1 : ℝ) * (x ^ 2) ^ p * (r * (A - x ^ 2)) +
             16 ^ (p + 1) * (m ^ 2) ^ p * y ^ 2 * A) := by rw [he]; ring
      _ ≤ (x ^ 2) ^ (p + 1 + 1) + 2 * (p + 1 + 1 : ℝ) * (x ^ 2) ^ (p + 1) * r +
            ((m ^ 2) ^ (p + 1) * y ^ 2 + 2 * (p + 1 : ℝ) * (m ^ 2) ^ p * (3 * m ^ 2 * y ^ 2) +
             16 ^ (p + 1) * (m ^ 2) ^ p * y ^ 2 * (4 * m ^ 2)) := by
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
        have h4 := (mul_le_mul_of_nonneg_left hd
          (show 0 ≤ 2 * (p + 1 : ℝ) * (x ^ 2) ^ p by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
            (show 0 ≤ 2 * (p + 1 : ℝ) by positivity)) (by positivity))
        have h5 := mul_le_mul_of_nonneg_left hau
          (show 0 ≤ 16 ^ (p + 1) * (m ^ 2) ^ p * y ^ 2 by positivity)
        linarith
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (six_mul_add_one_le p)
          (show 0 ≤ (m ^ 2) ^ (p + 1) * y ^ 2 by positivity)
        ring_nf at h ⊢
        linarith

/-- The linear coefficient for `|u| ^ (2 * (p + 1))`, up to a constant. It vanishes at zero. -/
@[blueprint "def:linear-moment-slope"
  (title := /-- Linear coefficient -/)
  (statement := /-- Put $D_p(u)=|u|^{2p}\bar u$, zero at the origin. -/)]
private noncomputable def slope (p : ℕ) (u : 𝕜) : 𝕜 := ((‖u‖ ^ 2) ^ p : ℝ) • conj u

/-- The coefficient of the linear term is continuous. -/
@[blueprint "lem:linear-moment-continuous"
  (title := /-- Continuity -/)
  (statement := /-- The map in \cref{def:linear-moment-slope} is continuous. -/)
  (proof := /-- Take products of continuous maps. -/)
  (latexEnv := "lemma")]
private lemma continuous_slope (p : ℕ) : Continuous (slope p : 𝕜 → 𝕜) := by
  exact ((continuous_norm.pow 2).pow p).smul RCLike.continuous_conj

/-- A quadratic majorant leaves only one term linear in the new summand. -/
@[blueprint "lem:linear-moment-pointwise"
  (title := /-- Even powers of sums -/)
  (statement := /-- For real or complex $u,v$ and $m=p+1$, $|u+v|^{2m}\le (|u|^2+16^m|v|^2)^m+2m\Re(D_p(u)v)$ with \cref{def:linear-moment-slope}. -/)
  (proof := /-- Use \cref{lem:linear-moment-expansion} with $r=\Re(\bar u v)$. -/)
  (latexEnv := "lemma")]
private lemma norm_add_pow_le (u v : 𝕜) (p : ℕ) :
    ‖u + v‖ ^ (2 * (p + 1)) ≤ (‖u‖ ^ 2 + 16 ^ (p + 1) * ‖v‖ ^ 2) ^ (p + 1) +
      2 * (p + 1 : ℝ) * RCLike.re (slope p u * v) := by
  have he : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * RCLike.re (conj u * v) + ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), RCLike.inner_apply, mul_comm v]
  have hr : |RCLike.re (conj u * v)| ≤ ‖u‖ * ‖v‖ := by
    simpa using RCLike.abs_re_le_norm (conj u * v)
  have h := pow_succ_le_of_eq_add (norm_nonneg u) (norm_nonneg v) (sq_nonneg _) he hr p
  set b := ‖u‖ ^ 2 + 16 ^ (p + 1) * ‖v‖ ^ 2 with hb
  have hu : ‖u‖ ^ 2 ≤ b := le_add_of_nonneg_right (by positivity)
  have hm : max ‖u‖ ‖v‖ ^ 2 ≤ b := by
    rcases le_total ‖v‖ ‖u‖ with e | e
    · rwa [max_eq_left e]
    · rw [max_eq_right e]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ (by norm_num)))
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hu p) (sq_nonneg ‖u‖)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hm p)
    (show 0 ≤ 16 ^ (p + 1) * ‖v‖ ^ 2 by positivity)
  rw [pow_mul, slope, smul_mul_assoc, RCLike.smul_re, pow_succ b]
  rw [pow_succ (‖u‖ ^ 2)] at h
  have h3 : b ^ p * b = b ^ p * ‖u‖ ^ 2 + b ^ p * (16 ^ (p + 1) * ‖v‖ ^ 2) := by
    conv_lhs => rw [hb, mul_add, ← hb]
  linarith

/-! ### Adding one independent variable -/

variable {E : Type*} [NormedAddCommGroup E]

/-- Squaring the pointwise norm halves the integrability exponent. -/
@[blueprint "lem:linear-moment-square"
  (title := /-- Squared norm -/)
  (statement := /-- For natural $p$, $f\in L^{2p}$ gives $\|f\|^2\in L^p$. -/)
  (proof := /-- Apply the power rule. -/)
  (latexEnv := "lemma")]
private lemma memLp_norm_sq {f : Ω → E} (hf : MemLp f ↑(2 * p) P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) p P := by
  have h := hf.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top
  simpa [mul_comm (2 : ℝ≥0∞), ENNReal.mul_div_cancel_right] using h

/-- The norm of the pointwise square is the square of the higher norm. -/
@[blueprint "lem:linear-moment-square-norm"
  (title := /-- Norm of a square -/)
  (statement := /-- For integer $p>0$ and $f\in L^{2p}$, $\|\|f\|^2\|_p=\|f\|_{2p}^2$. -/)
  (proof := /-- Raise to $p$ and apply \cref{lem:linear-moment-square,lem:moment-norm}. -/)
  (latexEnv := "lemma")]
private lemma lpNorm_norm_sq {f : Ω → E} (hp : p ≠ 0) (hf : MemLp f ↑(2 * p) P) :
    lpNorm (fun ω ↦ ‖f ω‖ ^ 2) p P = lpNorm f ↑(2 * p) P ^ 2 := by
  apply (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) hp).mp
  rw [lpNorm_natCast_pow hp (memLp_norm_sq hf), ← pow_mul, lpNorm_natCast_pow (by lia) hf]
  simp [pow_mul]

/-- An independent centered summand contributes at most a multiple of its squared norm. -/
@[blueprint "lem:linear-moment-add"
  (title := /-- Adding a centered variable -/)
  (statement := /-- For independent real or complex $U,V\in L^{2p}$ on a probability space with $EV=0$ and integer $p>0$, $\|U+V\|_{2p}^2\le\|U\|_{2p}^2+16^p\|V\|_{2p}^2$. -/)
  (proof := /-- Integrate \cref{lem:linear-moment-pointwise} by \cref{lem:moment-norm,lem:linear-moment-square}. Independence and \cref{def:linear-moment-slope,lem:linear-moment-continuous} cancel the linear term. Apply Minkowski and \cref{lem:linear-moment-square-norm}. -/)
  (latexEnv := "lemma")]
private lemma lpNorm_add_sq_le [IsProbabilityMeasure P] {U V : Ω → 𝕜} (hp : p ≠ 0)
    (hu : MemLp U ↑(2 * p) P) (hv : MemLp V ↑(2 * p) P) (hi : IndepFun U V P)
    (hz : ∫ ω, V ω ∂P = 0) :
    lpNorm (U + V) ↑(2 * p) P ^ 2 ≤
      lpNorm U ↑(2 * p) P ^ 2 + 16 ^ p * lpNorm V ↑(2 * p) P ^ 2 := by
  obtain _ | p := p
  · exact absurd rfl hp
  let F := fun ω ↦ ‖U ω‖ ^ 2
  let G := fun ω ↦ ‖V ω‖ ^ 2
  let B := F + (16 ^ (p + 1) : ℝ) • G
  have hF : MemLp F ↑(p + 1) P := memLp_norm_sq hu
  have hB : MemLp B ↑(p + 1) P := hF.add ((memLp_norm_sq hv).const_smul _)
  have hs : Integrable (fun ω ↦ slope p (U ω)) P := by
    have hl : MemLp U ↑(2 * p + 1) P :=
      hu.mono_exponent (by exact_mod_cast (show 2 * p + 1 ≤ 2 * (p + 1) by lia))
    refine (integrable_norm_iff ?_).mp ?_
    · exact (continuous_slope p).comp_aestronglyMeasurable hu.aestronglyMeasurable
    · simpa [slope, norm_smul, pow_succ, pow_mul] using hl.integrable_norm_pow'
  have hI : IndepFun (fun ω ↦ slope p (U ω)) V P :=
    hi.comp (continuous_slope p).measurable measurable_id
  have iv := hv.integrable (by exact_mod_cast (show 1 ≤ 2 * (p + 1) by lia))
  have it : Integrable (fun ω ↦ slope p (U ω) * V ω) P := hI.integrable_mul hs iv
  have h0 : (∫ ω, RCLike.re (slope p (U ω) * V ω) ∂P) = 0 := by
    rw [integral_re it, hI.integral_fun_mul_eq_mul_integral
      hs.aestronglyMeasurable iv.aestronglyMeasurable, hz, mul_zero, map_zero]
  have ht : Integrable (fun ω ↦ RCLike.re (slope p (U ω) * V ω)) P := it.re
  refine le_trans (b := lpNorm B ↑(p + 1) P) ?_ ?_
  · apply (pow_le_pow_iff_left₀ (sq_nonneg _) lpNorm_nonneg hp).mp
    rw [← pow_mul, lpNorm_natCast_pow (by lia) (hu.add hv), lpNorm_natCast_pow hp hB]
    calc
      _ ≤ ∫ ω, ‖B ω‖ ^ (p + 1) + 2 * (p + 1 : ℝ) * RCLike.re (slope p (U ω) * V ω) ∂P := by
        refine integral_mono (hu.add hv).integrable_norm_pow'
          (hB.integrable_norm_pow'.add (ht.const_mul _)) fun ω ↦ ?_
        have hb : 0 ≤ B ω := by
          simp only [B, F, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hb]
        exact norm_add_pow_le _ _ _
      _ = _ := by rw [integral_add hB.integrable_norm_pow' (ht.const_mul _),
        integral_const_mul, h0, mul_zero, add_zero]
  · refine (lpNorm_add_le hF (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp)).trans ?_
    rw [lpNorm_const_smul]
    simp only [F, G, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 16 ^ (p + 1)), lpNorm_norm_sq hp hu,
      lpNorm_norm_sq hp hv, le_refl]

/-! ### Linear forms -/

/-- Minkowski's inequality for square functions. -/
-- leanbrowse: supporting = Minkowski's inequality for square functions
@[blueprint "lem:square-function-norm"
  (title := /-- Norm of a square function -/)
  (statement := /-- Let $p\ge1$ be an integer and $\|f_i\|_{2p}\le\max(\tau_i,0)$ for finitely many functions $f_i$. For real $\sigma_i$ one has $\bigl\|\bigl(\sum_i|f_i|^2\sigma_i^2\bigr)^{1/2}\bigr\|_{2p}\le\bigl(\sum_i\tau_i^2\sigma_i^2\bigr)^{1/2}$. -/)
  (proof := /-- Use \cref{lem:memlp-of-bound,lem:linear-moment-square,lem:elpnorm-pow-nat} for integrability. Apply Minkowski to the square by \cref{lem:linear-moment-square-norm}. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_sqrt_sum_norm_sq_mul_le [Fintype ι] {f : ι → Ω → E} (hp : p ≠ 0) {σ τ : ι → ℝ}
    (hτ : ∀ i, eLpNorm (f i) ↑(2 * p) P ≤ ENNReal.ofReal (τ i)) :
    eLpNorm (fun ω ↦ √(∑ i, ‖f i ω‖ ^ 2 * σ i ^ 2)) ↑(2 * p) P ≤
      ENNReal.ofReal √(∑ i, τ i ^ 2 * σ i ^ 2) := by
  have hf (i : ι) : MemLp (f i) ↑(2 * p) P := memLp_of_eLpNorm_le (by simpa using hp) (hτ i)
  let D : ι → Ω → ℝ := fun i ↦ (σ i ^ 2) • fun ω ↦ ‖f i ω‖ ^ 2
  have hD (i : ι) : MemLp (D i) p P := (memLp_norm_sq (hf i)).const_smul _
  set g : Ω → ℝ := fun ω ↦ √(∑ i, ‖f i ω‖ ^ 2 * σ i ^ 2) with hg
  have hgD : (fun ω ↦ ‖g ω‖ ^ 2) = ∑ i, D i := by
    ext ω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (sum_nonneg fun i _ ↦ by positivity)]
    simp [D, mul_comm]
  have hgm : AEStronglyMeasurable g P := by
    have h (i : ι) : AEMeasurable (fun ω ↦ ‖f i ω‖) P :=
      (hf i).aestronglyMeasurable.norm.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hgL : MemLp g ↑(2 * p) P := by
    refine (memLp_iff_eLpNorm_of_ne_zero (by simpa using hp)).2 ?_
    have h1 : eLpNorm g ↑(2 * p) P ^ (2 * p) = eLpNorm (∑ i, D i) p P ^ p := by
      rw [eLpNorm_natCast_pow_eq_lintegral (by lia) hgm, ← hgD,
        eLpNorm_natCast_pow_eq_lintegral hp (f := fun ω ↦ ‖g ω‖ ^ 2) (hgm.norm.pow 2)]
      simp [eNorm_pow, pow_mul]
    have h2 : eLpNorm g ↑(2 * p) P ^ (2 * p) < ⊤ :=
      h1.trans_lt (ENNReal.pow_lt_top (memLp_finsetSum' univ fun i _ ↦ hD i).eLpNorm_lt_top)
    exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right (by lia)
  rw [← ofReal_lpNorm hgL]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [← lpNorm_norm_sq hp hgL, hgD]
  refine (lpNorm_sum_le (fun i _ ↦ hD i)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp)).trans (sum_le_sum fun i _ ↦ ?_)
  have h1 : lpNorm (f i) ↑(2 * p) P ≤ |τ i| := ENNReal.toReal_le_of_le_ofReal (abs_nonneg _)
    ((hτ i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (sq_nonneg _), lpNorm_norm_sq hp (hf i),
    mul_comm, ← sq_abs (τ i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg h1 2) (sq_nonneg _)

/-- **Moments of linear forms, deterministic coefficients.** For independent centred variables with
`‖X i‖_{2p} ≤ σ i`, the `L²ᵖ` norm of `∑ i, a i * X i` is at most
`4 ^ p * √(∑ i, ‖a i‖ ^ 2 * σ i ^ 2)`. The bounds on the norms contain the measurability of `X i`.
-/
@[blueprint "thm:linear-moment"
  (title := /-- Moments of linear forms -/)
  (statement := /-- Let $X_i$ be independent centred real or complex random variables, $p\ge0$ an integer, and $\|X_i\|_{2p}\le\max(\sigma_i,0)$. For all scalars $a_i$ and every finite set $s$ of indices, $\bigl\|\sum_{i\in s}a_iX_i\bigr\|_{2p}\le4^p\Bigl(\sum_{i\in s}|a_i|^2\sigma_i^2\Bigr)^{1/2}$. -/)
  (proof := /-- For $p>0$ use \cref{lem:memlp-of-bound} and induct on the summands by \cref{lem:linear-moment-add}. At $p=0$ the seminorm vanishes. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_sum_mul_le {X : ι → Ω → 𝕜} (hX : iIndepFun X P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {σ : ι → ℝ}
    (hσ : ∀ i, eLpNorm (X i) ↑(2 * p) P ≤ ENNReal.ofReal (σ i)) (a : ι → 𝕜) (s : Finset ι) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) ↑(2 * p) P ≤
      ENNReal.ofReal (4 ^ p * √(∑ i ∈ s, ‖a i‖ ^ 2 * σ i ^ 2)) := by
  classical
  have := hX.isProbabilityMeasure
  have hL (i : ι) : MemLp (X i) ↑(2 * p) P :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hσ i).trans_lt ENNReal.ofReal_lt_top)
  have hsum (s : Finset ι) : MemLp (fun ω ↦ ∑ i ∈ s, a i * X i ω) ↑(2 * p) P :=
    memLp_finsetSum _ fun i _ ↦ (hL i).const_mul _
  rcases eq_or_ne p 0 with rfl | hp
  · have := (hsum s).aestronglyMeasurable
    simp [this]
  rw [← ofReal_lpNorm (hsum s)]
  refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ ↦ by positivity), ← pow_mul, mul_comm p, pow_mul,
    show (4 : ℝ) ^ 2 = 16 by norm_num]
  let Y := fun i ω ↦ a i * X i ω
  have hYi : iIndepFun Y P := hX.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop
  have hY (i : ι) : MemLp (Y i) ↑(2 * p) P := (hL i).const_mul _
  have hYσ (i : ι) : lpNorm (Y i) ↑(2 * p) P ^ 2 ≤ ‖a i‖ ^ 2 * σ i ^ 2 := by
    have h1 : lpNorm (Y i) ↑(2 * p) P = ‖a i‖ * lpNorm (X i) ↑(2 * p) P :=
      lpNorm_const_smul (a i) (X i) P
    rw [h1, mul_pow, ← sq_abs (σ i)]
    have h2 : lpNorm (X i) ↑(2 * p) P ≤ |σ i| :=
      ENNReal.toReal_le_of_le_ofReal (abs_nonneg _)
        ((hσ i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    gcongr
    exact lpNorm_nonneg
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have he : (fun ω ↦ ∑ i ∈ insert i s, a i * X i ω) = (∑ j ∈ s, Y j) + Y i := by
      ext ω
      simp [sum_insert his, Y, add_comm]
    have he' : (fun ω ↦ ∑ i ∈ s, a i * X i ω) = ∑ j ∈ s, Y j := by ext ω; simp [Y]
    rw [he, sum_insert his, mul_add, add_comm (16 ^ p * _)]
    rw [he'] at ih
    have hU : MemLp (∑ j ∈ s, Y j) ↑(2 * p) P := memLp_finsetSum' s fun j _ ↦ hY j
    have hind : IndepFun (∑ j ∈ s, Y j) (Y i) P :=
      hYi.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY j).aestronglyMeasurable.aemeasurable) his
    have hz : ∫ ω, Y i ω ∂P = 0 := by simp only [Y, integral_const_mul, h0, mul_zero]
    exact (lpNorm_add_sq_le hp hU (hY i) hind hz).trans
      (add_le_add ih (mul_le_mul_of_nonneg_left (hYσ i) (by positivity)))

/-- **Moments of linear forms, random coefficients.** The coefficients `A i` may be random, if they
are jointly independent of the variables. No bound on `A` is assumed; the right-hand side may be
infinite. -/
@[blueprint "thm:linear-moment-random"
  (title := /-- Moments of linear forms with random coefficients -/)
  (statement := /-- For an integer $p\ge1$, let $X_i$ be finitely many independent centered real or complex variables with $\|X_i\|_{2p}\le\max(\sigma_i,0)$. Let $A=(A_i)$ be random coefficients such that $A$ is independent of $X=(X_i)$. Then $\bigl\|\sum_iA_iX_i\bigr\|_{2p}\le4^p\Bigl\|\Bigl(\sum_i|A_i|^2\sigma_i^2\Bigr)^{1/2}\Bigr\|_{2p}$. -/)
  (proof := /-- \cref{thm:linear-moment} for fixed values of $A$, and \cref{lem:freeze-elpnorm} (\cref{lem:memlp-of-bound}). -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_sum_mul_le_of_indepFun [Fintype ι] {X A : ι → Ω → 𝕜}
    (hX : iIndepFun X P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hp : p ≠ 0) {σ : ι → ℝ}
    (hσ : ∀ i, eLpNorm (X i) ↑(2 * p) P ≤ ENNReal.ofReal (σ i)) (hA : ∀ i, AEMeasurable (A i) P)
    (hXA : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ A i ω) P) :
    eLpNorm (fun ω ↦ ∑ i, A i ω * X i ω) ↑(2 * p) P ≤
      ENNReal.ofReal (4 ^ p) *
        eLpNorm (fun ω ↦ √(∑ i, ‖A i ω‖ ^ 2 * σ i ^ 2)) ↑(2 * p) P := by
  have := hX.isProbabilityMeasure
  have hXm (i : ι) : AEMeasurable (X i) P := aemeasurable_of_eLpNorm_le (hσ i)
  have h := hXA.eLpNorm_comp_prodMk_le (.of_eval hXm) (.of_eval hA) (p := 2 * p)
    (F := fun x a ↦ ∑ i, a i * x i) (by unfold Function.uncurry; fun_prop)
    (G := fun a ↦ 4 ^ p * √(∑ i, ‖a i‖ ^ 2 * σ i ^ 2)) (by fun_prop) (by lia) fun a ↦ by
      rw [Real.eNorm_of_nonneg (by positivity)]
      exact hX.eLpNorm_sum_mul_le h0 hσ a univ
  refine h.trans_eq ?_
  have h1 := eLpNorm_const_smul (4 ^ p : ℝ) (fun ω ↦ √(∑ i, ‖A i ω‖ ^ 2 * σ i ^ 2)) ↑(2 * p) P
  rwa [Real.eNorm_of_nonneg (by positivity)] at h1

end ProbabilityTheory

end
