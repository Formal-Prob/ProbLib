/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect

/-!
# The error scale of a cubic equation with small coefficients

Let `b, v, s ≥ 0`. A cubic equation `Θ³ + p₂ Θ² + p₁ Θ = O(δ)` whose coefficients have the sizes
`‖p₁‖ ~ A = b + v (v + s)` and `‖p₂‖ ~ B = v + s` changes its behaviour at two values of `‖Θ‖`: at
`A / ω` and at `ω`, where `ω = √b + v + s`. Below `A / ω` the linear term dominates, above `ω` the
cubic term dominates, and between them the quadratic term dominates.

The error of the local law is `δ = (v + Θ) / x + 1 / x²`, where `x` is the product of the dimension
and the distance of the spectral parameter to the real line. This file shows that the solution `Θ`
is then at most of order `min {x ^ (-1 / 2), 1 / (ω x)}`, and at most `(v / x + 1 / x²) / A` if
`A x` is large. The last theorem is the deterministic part of a continuity argument along a fine
grid.

## Main definitions

* `CubicEquation.linearSize`: the number `A`.
* `CubicEquation.criticalSize`: the number `ω`.
* `CubicEquation.errorSize`: the number `min {x ^ (-1 / 2), 1 / (ω x)}`.

## Main statements

* `CubicEquation.sizes_le_of_close`: monotonicity of the sizes.
* `CubicEquation.mul_error_le_sum`: the three terms of the equation dominate the error.
* `CubicEquation.forall_le_of_forbidden_bands`: a sequence with small steps does not cross forbidden
  bands.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Section 4.4

## Tags

cubic equation, stability, bootstrap, local law
-/

@[expose] public section

noncomputable section

open Set

namespace CubicEquation

/-- The size `b + v (v + s)` of the linear coefficient. -/
@[blueprint "def:cubic-error-linear-size"
  (title := /-- Size of the linear coefficient in terms of three numbers -/)
  (statement := /-- For real $b,v,s$ let $A(b,v,s)=b+v(v+s)$. -/)]
def linearSize (b v s : ℝ) : ℝ := b + v * (v + s)

/-- The critical size `√b + v + s`. If `‖Θ‖` is larger, the cubic term dominates. For `b < 0` the
first term is `0`. -/
@[blueprint "def:cubic-error-critical-size"
  (title := /-- The critical size -/)
  (statement := /-- For real $b,v,s$ let $\omega(b,v,s)=\sqrt b+v+s$, with $\sqrt b=0$ for $b<0$. -/)]
def criticalSize (b v s : ℝ) : ℝ := √b + v + s

/-- The error scale `min {x ^ (-1 / 2), 1 / (w x)}`. It is `0` if `w = 0` or `x = 0`, because the
inverse of `0` is `0`; in the applications both numbers are positive. -/
@[blueprint "def:cubic-error-size"
  (title := /-- The error scale -/)
  (statement := /-- For $x,w>0$ let $e(x,w)=\min\{x^{-1/2},(wx)^{-1}\}$. If $x=0$ or $w=0$, the value is $0$. -/)]
def errorSize (x w : ℝ) : ℝ := min (√x)⁻¹ (w * x)⁻¹

/-- The size of the error where the linear term of the cubic equation dominates. With `x = N * Im z`
this is the size of the averaged error outside the spectrum. For `A = 0` it is `0`, a case that is
not used. -/
@[blueprint "def:cubic-linear-error-size"
  (title := /-- The size of the error in the linear regime -/)
  (statement := /-- For $x,v,A\ge0$ let $e'=\frac1A\big(\frac vx+\frac1{x^2}\big)$. -/)]
def linearErrorSize (x v A : ℝ) : ℝ := (v / x + (x ^ 2)⁻¹) / A

variable {b v s x P t K C : ℝ}

/-- The linear size is at most the square of the critical size. -/
@[blueprint "lem:cubic-linear-size-le"
  (title := /-- The linear size and the critical size -/)
  (statement := /-- If $b,v,s\ge0$, then $A\le\omega^2$, \cref{def:cubic-error-linear-size,def:cubic-error-critical-size}. -/)
  (proof := /-- Expand the square. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary comparison of the two sizes
theorem linearSize_le_sq (hb : 0 ≤ b) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    linearSize b v s ≤ criticalSize b v s ^ 2 := by
  have h1 := Real.sq_sqrt hb
  have h2 := Real.sqrt_nonneg b
  simp only [linearSize, criticalSize]
  nlinarith [mul_nonneg h2 hv, mul_nonneg h2 hs, mul_nonneg hv hs]

/-- The square root of the linear size bounds all small quantities at the same point. -/
private theorem exists_sq_eq_linearSize {b v s h : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hh3 : h ^ 3 ≤ b * v) :
    ∃ r, 0 ≤ r ∧ r ^ 2 = linearSize b v s ∧ v ≤ r ∧ √b ≤ r ∧ h ≤ r := by
  have hvs : 0 ≤ v * s := by positivity
  have hA : linearSize b v s = b + (v ^ 2 + v * s) := by rw [linearSize]; ring
  have hv2 : 0 < v ^ 2 := by positivity
  refine ⟨√(linearSize b v s), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith),
    Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_sqrt (by linarith), ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  by_contra! hlt
  have h1 : v < h := lt_of_pow_lt_pow_left₀ 2 hh (by linarith)
  have h2 : b < h ^ 2 := by linarith
  have h3 := mul_lt_mul'' h2 h1 hb hv.le
  have h4 : h ^ 2 * h = h ^ 3 := by ring
  linarith

private theorem linearSize_le_of_close {b v s b' v' s' h C : ℝ} (hC : 1 ≤ C) (hb' : 0 ≤ b')
    (hbb' : b ≤ b') (hv : 0 < v) (hv' : 0 < v') (hvv' : v ≤ C * v') (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hss' : s ≤ s' + C * h) (hh : v' * h ≤ linearSize b' v' s') :
    linearSize b v s ≤ 2 * C ^ 2 * linearSize b' v' s' := by
  have hC0 : 0 < C := by linarith
  have h1 : v * v ≤ (C * v') * (C * v') := by gcongr
  have h2 : v * s ≤ (C * v') * (s' + C * h) := by gcongr
  have h4 : C * (v' * s') ≤ C ^ 2 * (v' * s') := by gcongr; nlinarith
  have h5 : b' ≤ C ^ 2 * b' := le_mul_of_one_le_left hb' (one_le_pow₀ hC)
  have h6 : C ^ 2 * (v' * h) ≤ C ^ 2 * linearSize b' v' s' := by gcongr
  calc linearSize b v s = b + (v * v + v * s) := by rw [linearSize]; ring
    _ ≤ b' + ((C * v') * (C * v') + (C * v') * (s' + C * h)) := by linarith
    _ = b' + C ^ 2 * (v' * v') + C * (v' * s') + C ^ 2 * (v' * h) := by ring
    _ ≤ C ^ 2 * b' + C ^ 2 * (v' * v') + C ^ 2 * (v' * s') + C ^ 2 * linearSize b' v' s' := by
      linarith
    _ = _ := by rw [linearSize]; ring

/-- The algebra behind the bound of `A / ω`. -/
private theorem mul_le_of_close {A A' w w' r C : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) (hw : 0 < w)
    (hr : 0 ≤ r) (hrA : r ^ 2 = A') (hAw : A ≤ w ^ 2) (h : A ≤ 2 * C ^ 2 * A')
    (hw' : w' ≤ w + (2 + C) * r) : A * w' ≤ 8 * C ^ 2 * A' * w := by
  have hC0 : 0 < C := by linarith
  have hA' : 0 ≤ A' := by rw [← hrA]; positivity
  have hur : √A ≤ 2 * C * r := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
    have : 0 ≤ C ^ 2 * A' := by positivity
    rw [mul_pow, mul_pow, hrA]; linarith
  have huw : √A ≤ w := Real.sqrt_le_iff.2 ⟨hw.le, hAw⟩
  have h2 : A * r ≤ 2 * C * (w * A') := by
    calc A * r = √A * √A * r := by rw [Real.mul_self_sqrt hA]
      _ ≤ w * (2 * C * r) * r := by gcongr
      _ = _ := by rw [← hrA]; ring
  have h3 : 0 ≤ w * A' := by positivity
  have h4 : (2 + C) * (2 * C) ≤ 6 * C ^ 2 := by nlinarith
  calc A * w' ≤ A * (w + (2 + C) * r) := by gcongr
    _ = A * w + (2 + C) * (A * r) := by ring
    _ ≤ 2 * C ^ 2 * A' * w + (2 + C) * (2 * C * (w * A')) := by gcongr
    _ = 2 * C ^ 2 * (w * A') + (2 + C) * (2 * C) * (w * A') := by ring
    _ ≤ 2 * C ^ 2 * (w * A') + 6 * C ^ 2 * (w * A') := by gcongr
    _ = _ := by ring

/-- Monotonicity of the sizes. Think of two spectral parameters on a vertical line; the primes
belong to the upper one, and `h` is the cubic root of the distance. -/
@[blueprint "lem:cubic-sizes-monotone"
  (title := /-- Monotonicity of the sizes -/)
  (statement := /-- Let $0\le b\le b'$, $0<v\le Cv'$, $s,s',h\ge0$, $|s-s'|\le Ch$, $h^3\le b'v'$ and $C\ge1$. Let $A,\omega$ and $A',\omega'$ be the numbers of \cref{def:cubic-error-linear-size,def:cubic-error-critical-size} for $(b,v,s)$ and $(b',v',s')$. Then $A\le8C^2A'$, $\omega\le8C^2\omega'$ and $\frac A\omega\le8C^2\frac{A'}{\omega'}$. -/)
  (proof := /-- If $h^2>A'$, then $h^2>b'$ and $h>v'$, so that $h^3>b'v'$. Hence $h^2\le A'\le\omega'^2$, \cref{lem:cubic-linear-size-le}, and the first two bounds follow. Since $\omega'\le\omega+(2+C)\sqrt{A'}$ and $A\sqrt{A'}\le\omega\sqrt A\sqrt{A'}\le2C\omega A'$, also $A\omega'\le8C^2A'\omega$. -/)
  (latexEnv := "lemma")]
theorem sizes_le_of_close {b' v' s' h : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b) (hbb' : b ≤ b') (hv : 0 < v)
    (hvv' : v ≤ C * v') (hs : 0 ≤ s) (hs' : 0 ≤ s') (hh : 0 ≤ h) (hss' : |s - s'| ≤ C * h)
    (hh3 : h ^ 3 ≤ b' * v') :
    linearSize b v s ≤ 8 * C ^ 2 * linearSize b' v' s' ∧
      criticalSize b v s ≤ 8 * C ^ 2 * criticalSize b' v' s' ∧
      linearSize b v s / criticalSize b v s ≤
        8 * C ^ 2 * (linearSize b' v' s' / criticalSize b' v' s') := by
  have hC0 : 0 < C := by linarith
  have hv' : 0 < v' := pos_of_mul_pos_right (hv.trans_le hvv') hC0.le
  have hb' : 0 ≤ b' := hb.trans hbb'
  obtain ⟨hs1, hs2⟩ := abs_le.1 hss'
  obtain ⟨r, hr, hrA, hvr, hbr, hhr⟩ := exists_sq_eq_linearSize (s := s') hb' hv' hs' hh hh3
  have hw0 : 0 < criticalSize b v s := by rw [criticalSize]; positivity
  have hw0' : 0 < criticalSize b' v' s' := by rw [criticalSize]; positivity
  have hrw : r ≤ criticalSize b' v' s' :=
    le_of_sq_le_sq (hrA.trans_le (linearSize_le_sq hb' hv'.le hs')) hw0'.le
  have e1 := linearSize_le_of_close hC hb' hbb' hv hv' hvv' hs hs' (h := h) (by linarith)
    (by rw [← hrA, sq]; exact mul_le_mul hvr hhr hh hr)
  have hA0 : 0 ≤ linearSize b v s := by rw [linearSize]; positivity
  have hA0' : 0 ≤ linearSize b' v' s' := by rw [← hrA]; positivity
  have hCC : C ≤ C ^ 2 := by nlinarith
  refine ⟨e1.trans ?_, ?_, ?_⟩
  · gcongr; norm_num
  · have h1 : C * h ≤ C * criticalSize b' v' s' := by gcongr; exact hhr.trans hrw
    have h2 : √b' + s' ≤ C * (√b' + s') := le_mul_of_one_le_left (by positivity) hC
    have h3 : criticalSize b v s ≤ 2 * (C * criticalSize b' v' s') := by
      have := Real.sqrt_le_sqrt hbb'
      rw [criticalSize] at h1 ⊢
      rw [criticalSize]
      linarith
    have h4 : C * criticalSize b' v' s' ≤ C ^ 2 * criticalSize b' v' s' := by gcongr
    have h5 : 0 ≤ C ^ 2 * criticalSize b' v' s' := by positivity
    linarith
  · rw [mul_div_assoc', div_le_div_iff₀ hw0 hw0']
    refine mul_le_of_close hC hA0 hw0 hr hrA (linearSize_le_sq hb hv.le hs) e1 ?_
    have h1 : C * h ≤ C * r := by gcongr
    have h2 := Real.sqrt_nonneg b
    simp only [criticalSize]
    linarith

/-- Increasing the height and decreasing the critical size by a factor at most K costs at most K. -/
-- leanbrowse: supporting = comparison along vertical lines
@[blueprint "lem:cubic-error-size-comparison"
  (title := /-- Comparison of error scales -/)
  (statement := /-- For $0<x\le y$, $0<w\le K\omega$ and $K\ge1$, the scale in \cref{def:cubic-error-size} satisfies $e(y,\omega)\le Ke(x,w)$. -/)
  (proof := /-- Compare the two terms of the minimum using $x\le y$ and $wx\le K\omega y$. -/)
  (latexEnv := "lemma")]
theorem errorSize_le_of_le_mul {x y w ω K : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hw : 0 < w)
    (hK : 1 ≤ K) (h : w ≤ K * ω) : errorSize y ω ≤ K * errorSize x w := by
  have hy := hx.trans_le hxy
  have hω : 0 < ω := pos_of_mul_pos_right (hw.trans_le h) (by linarith)
  rw [errorSize, errorSize, mul_min_of_nonneg _ _ (by linarith)]
  refine min_le_min ((inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hxy)).trans
    (le_mul_of_one_le_left (by positivity) hK)) ?_
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_assoc]
  gcongr

/-- The three regimes in terms of the critical size imply the three regimes in terms of the sizes of
the two coefficients, which are known up to constants. -/
@[blueprint "lem:cubic-regime-of-critical"
  (title := /-- The dominating term in terms of the critical size -/)
  (statement := /-- Let $b,s\ge0$, $v>0$, $C,K\ge1$, and let $A,\omega$ be the numbers of \cref{def:cubic-error-linear-size,def:cubic-error-critical-size} and $B=v+s$. Let $A'\le CA$, $A\le CA'$, $B'\le CB$, $B\le CB'$ and $0\le\ell\le h$. Put $K'=4KC^2$. If $K'h\omega\le A$, then $KB'h\le A'$ and $Kh^2\le A'$. If $K'A\le\ell\omega$ and $K'h\le\omega$, then $KA'\le B'\ell$ and $Kh\le B'$. If $K'\omega\le\ell$, then $KA'\le\ell^2$ and $KB'\le\ell$. -/)
  (proof := /-- By \cref{lem:cubic-linear-size-le} the first assumption gives $K'h\le\omega$, hence $K'h^2\le h\omega$. In the second case $b\le A\le\omega^2/K'^2$, so $\sqrt b\le\omega/2$ and $B\ge\omega/2$. In the third case $A\le\omega^2$ and $B\le\omega$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = translation between two forms of the regimes
theorem regime_of_criticalSize (hb : 0 ≤ b) (hv : 0 < v) (hs : 0 ≤ s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {A' B' lo hi : ℝ} (hA : A' ≤ C * linearSize b v s) (hA' : linearSize b v s ≤ C * A')
    (hB : B' ≤ C * (v + s)) (hB' : v + s ≤ C * B') (hlo : 0 ≤ lo) (hle : lo ≤ hi)
    (h : 4 * K * C ^ 2 * (hi * criticalSize b v s) ≤ linearSize b v s ∨
      (4 * K * C ^ 2 * linearSize b v s ≤ lo * criticalSize b v s ∧
        4 * K * C ^ 2 * hi ≤ criticalSize b v s) ∨ 4 * K * C ^ 2 * criticalSize b v s ≤ lo) :
    (K * (B' * hi) ≤ A' ∧ K * hi ^ 2 ≤ A') ∨ (K * A' ≤ B' * lo ∧ K * hi ≤ B') ∨
      (K * A' ≤ lo ^ 2 ∧ K * B' ≤ lo) := by
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hsq := linearSize_le_sq hb hv.le hs
  have hhi := hlo.trans hle
  have hBω : v + s ≤ criticalSize b v s := by
    unfold criticalSize
    linarith [Real.sqrt_nonneg b]
  have hω : 0 < criticalSize b v s := lt_of_lt_of_le (by positivity) hBω
  have hCC : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hCC' : C ≤ C ^ 2 := by nlinarith
  set A := linearSize b v s
  set ω := criticalSize b v s
  have hK4 : 4 ≤ 4 * K * C ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hK hCC]
  have hBω' : B' ≤ C * ω := hB.trans (by gcongr)
  rcases h with h | ⟨hleft, hright⟩ | h
  · -- Linear regime. Both products are bounded by the same multiple of hi * ω.
    have hsmall : 4 * K * C ^ 2 * hi ≤ ω :=
      le_of_mul_le_mul_right (by nlinarith) hω
    have hhiω : hi ≤ ω := by nlinarith
    have hlinear : K * (C * ω * hi) ≤ A' := by
      apply le_of_mul_le_mul_left _ hC0
      linarith [show 0 ≤ K * C ^ 2 * (hi * ω) by positivity]
    refine .inl ⟨le_trans (by gcongr) hlinear, le_trans ?_ hlinear⟩
    rw [sq hi]
    have : hi ≤ C * ω := hhiω.trans (le_mul_of_one_le_left hω.le hC)
    gcongr
  · -- Quadratic regime. The two cutoffs force √b to be at most half of ω.
    have hbalance : ω ≤ 2 * (v + s) := by
      have hsmall : 4 * A ≤ lo * ω := le_trans (by gcongr; unfold A linearSize; positivity) hleft
      have hloω : lo ≤ ω := by nlinarith
      have hbA : b ≤ A := le_add_of_nonneg_right (by positivity : 0 ≤ v * (v + s))
      have : √b ≤ ω / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      unfold ω criticalSize at *
      linarith
    have hupper : ω ≤ 2 * (C * B') := by linarith
    refine .inr (.inl ⟨?_, ?_⟩)
    · apply le_of_mul_le_mul_left _ hC0
      have hprod := mul_le_mul_of_nonneg_left hupper hlo
      nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ K * C by positivity)]
    · apply le_of_mul_le_mul_left _ hC0
      nlinarith [mul_le_mul_of_nonneg_left hCC' (show 0 ≤ K * hi by positivity)]
  · -- Cubic regime. One factor of lo pays for the coefficients, the other for ω.
    have hlarge : K * (C * ω) ≤ lo := by
      nlinarith [mul_le_mul_of_nonneg_left hCC' (show 0 ≤ K * ω by positivity)]
    have hωlo : ω ≤ lo := by nlinarith
    refine .inr (.inr ⟨?_, le_trans (by gcongr) hlarge⟩)
    calc K * A' ≤ K * (C * ω ^ 2) := by gcongr; exact hA.trans (by gcongr)
      _ = K * (C * ω) * ω := by ring
      _ ≤ lo ^ 2 := by rw [sq]; gcongr

/-- The cubic regime of `CubicEquation.mul_error_le_sum`. -/
@[blueprint "lem:cubic-error-cubic-regime"
  (title := /-- The cubic regime -/)
  (statement := /-- If $0\le v\le y\le1$, $t\ge1$ and $P\ge ty$, then $tvy^2+tPy^2+ty^4\le3P^3$. -/)
  (proof := /-- Each term is at most $P^3$. -/)
  (latexEnv := "lemma")]
private theorem error_le_of_le {y : ℝ} (hvy : v ≤ y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht : 1 ≤ t) (hP : t * y ≤ P) :
    t * v * y ^ 2 + t * P * y ^ 2 + t * y ^ 4 ≤ 3 * P ^ 3 := by
  have hty : y ≤ t * y := le_mul_of_one_le_left hy0 ht
  have hyP : y ≤ P := hty.trans hP
  have hP0 := hy0.trans hyP
  have i1 : t * P * y ^ 2 ≤ P ^ 3 := by
    calc t * P * y ^ 2 = P * ((t * y) * y) := by ring
      _ ≤ P * (P * P) := by gcongr
      _ = _ := by ring
  have i2 : t * y ^ 3 ≤ P ^ 3 := by
    calc t * y ^ 3 = (t * y) * (y * y) := by ring
      _ ≤ P * (P * P) := by gcongr
      _ = _ := by ring
  have i3 : t * v * y ^ 2 ≤ t * y ^ 3 := by
    calc t * v * y ^ 2 ≤ t * y * y ^ 2 := by gcongr
      _ = _ := by ring
  have i4 : t * y ^ 4 ≤ t * y ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (by norm_num)) (by linarith)
  linarith

/-- The quadratic regime of `CubicEquation.mul_error_le_sum`. -/
@[blueprint "lem:cubic-error-quadratic-regime"
  (title := /-- The quadratic regime -/)
  (statement := /-- Let $v,P\ge0$, $0\le w\le2B$, $w\le C$, $t\ge1$ and $ty^2\le Pw$. Then $tvy^2+tPy^2+ty^4\le2vBP+(2+2C)BP^2$. -/)
  (proof := /-- Insert $ty^2\le2PB$ in the first two terms, and $ty^4\le(ty^2)^2\le P^2w^2$. -/)
  (latexEnv := "lemma")]
private theorem error_le_of_le_two_mul {y w B : ℝ} (hv : 0 ≤ v) (hP0 : 0 ≤ P)
    (hw0 : 0 ≤ w) (hwB : w ≤ 2 * B) (hwC : w ≤ C) (ht : 1 ≤ t) (hP : t * y ^ 2 ≤ P * w) :
    t * v * y ^ 2 + t * P * y ^ 2 + t * y ^ 4 ≤ 2 * (v * B * P) + (2 + 2 * C) * (B * P ^ 2) := by
  have hPB : t * y ^ 2 ≤ P * (2 * B) := hP.trans (mul_le_mul_of_nonneg_left hwB hP0)
  have i1 := mul_le_mul_of_nonneg_left hPB hP0
  have i3 := mul_le_mul_of_nonneg_left hPB hv
  have i2 : t * y ^ 4 ≤ P ^ 2 * (C * (2 * B)) := by
    calc t * y ^ 4 ≤ t * (t * y ^ 4) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ht) (by linarith)
      _ = (t * y ^ 2) * (t * y ^ 2) := by ring
      _ ≤ (P * w) * (P * w) :=
          mul_le_mul hP hP (mul_nonneg (by linarith) (sq_nonneg y)) (mul_nonneg hP0 hw0)
      _ = P ^ 2 * (w * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hwC hwB hw0 (hw0.trans hwC)) (sq_nonneg P)
  linarith

/-- The linear regime of `CubicEquation.mul_error_le_sum`. -/
@[blueprint "lem:cubic-error-linear-regime"
  (title := /-- The linear regime -/)
  (statement := /-- Let $P\ge0$, $0\le v\le w$, $0\le y\le1$, $y\le w$, $t\ge0$, $w^2\le4A$ and $ty^2\le Pw$. Then $tvy^2+tPy^2+ty^4\le9AP+P^3$. -/)
  (proof := /-- $AP+P^3\ge P(w^2/4+P^2)\ge P\cdot Pw\ge tPy^2$ by the inequality of the means, and $4AP\ge w\cdot Pw\ge twy^2$, which bounds the other two terms. -/)
  (latexEnv := "lemma")]
private theorem error_le_of_sq_le {y w A : ℝ} (hvw : v ≤ w) (hP0 : 0 ≤ P)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hyw : y ≤ w) (ht : 0 ≤ t) (hA : w ^ 2 ≤ 4 * A)
    (hP : t * y ^ 2 ≤ P * w) :
    t * v * y ^ 2 + t * P * y ^ 2 + t * y ^ 4 ≤ 9 * (A * P) + P ^ 3 := by
  have h1 := mul_le_mul_of_nonneg_left hP hP0
  have h2 : P * (P * w) ≤ P * (w ^ 2 / 4 + P ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w - 2 * P)]) hP0
  have h3 := mul_le_mul_of_nonneg_right hA hP0
  have h4 := mul_le_mul_of_nonneg_left hP (hy0.trans hyw)
  have h5 : t * y ^ 4 ≤ t * w * y ^ 2 := by
    calc t * y ^ 4 ≤ t * y ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (by norm_num)) ht
      _ = t * y * y ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h6 : t * v * y ^ 2 ≤ t * w * y ^ 2 := by gcongr
  linarith

/-- **The three terms of the cubic equation dominate the error**, if `P` is at least `t` times the
error scale. -/
@[blueprint "lem:cubic-error-dominated"
  (title := /-- The three terms dominate the error -/)
  (statement := /-- Let $b,v,s\ge0$, $v+s>0$, $\omega\le C$ and $x,t\ge1$, with $A,\omega,e$ from \cref{def:cubic-error-linear-size,def:cubic-error-critical-size,def:cubic-error-size}. If $P\ge t\,e(x,\omega)$, then $$t\Big(\frac{v+P}x+\frac1{x^2}\Big)\le(10+2C)\big(P^3+(v+s)P^2+AP\big).$$ -/)
  (proof := /-- By \cref{lem:cubic-error-cubic-regime,lem:cubic-error-quadratic-regime,lem:cubic-error-linear-regime}, as follows. Let $y=x^{-1/2}\le1$. If $\omega\le y$, then $P\ge ty$ and $v\le y$, and $P^3$ dominates each of $tPy^2$, $tvy^2$, $ty^4$. Otherwise $P\ge ty^2/\omega$. If $\sqrt b\le v+s$, then $\omega\le2(v+s)$; the quadratic term dominates $tPy^2$ and $ty^4$, and $AP\ge v(v+s)P$ dominates $tvy^2$. If $\sqrt b>v+s$, then $A\ge\omega^2/4$ and $AP+P^3\ge P(\omega^2/4+t^2y^4/\omega^2)\ge tPy^2$ by the inequality of the means, while $AP\ge t\omega y^2/4$ dominates the other two terms. -/)
  (latexEnv := "lemma")]
theorem mul_error_le_sum (hb : 0 ≤ b) (hv : 0 ≤ v) (hs : 0 ≤ s) (hvs : 0 < v + s)
    (hω : criticalSize b v s ≤ C) (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hP : t * errorSize x (criticalSize b v s) ≤ P) :
    t * ((v + P) / x + (x ^ 2)⁻¹) ≤
      (10 + 2 * C) * (P ^ 3 + (v + s) * P ^ 2 + linearSize b v s * P) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hy0, hy1, hxy, hyy⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ (√x)⁻¹ = y ∧ x⁻¹ = y ^ 2 :=
    ⟨(√x)⁻¹, by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hx), rfl, by
      rw [inv_pow, Real.sq_sqrt hx0.le]⟩
  have hsb := Real.sqrt_nonneg b
  have hbb := Real.sq_sqrt hb
  have hw' : criticalSize b v s = √b + v + s := rfl
  set w := criticalSize b v s
  have hw0 : 0 < w := by linarith
  have hvB : 0 ≤ v * (v + s) := mul_nonneg hv hvs.le
  have hA : b + v * (v + s) = linearSize b v s := rfl
  set A := linearSize b v s
  have hA0 : 0 ≤ A := by linarith
  have e1 : t * ((v + P) / x + (x ^ 2)⁻¹) = t * v * y ^ 2 + t * P * y ^ 2 + t * y ^ 4 := by
    rw [div_eq_mul_inv, ← inv_pow, hyy]; ring
  have hP0 : 0 ≤ P := by
    refine le_trans (mul_nonneg (by linarith) ?_) hP
    rw [errorSize]; positivity
  have h3 : 0 ≤ P ^ 3 := by positivity
  have h2 : 0 ≤ (v + s) * P ^ 2 := by positivity
  have h1 : 0 ≤ A * P := by positivity
  have hC : 0 ≤ C * (P ^ 3 + (v + s) * P ^ 2 + A * P) :=
    mul_nonneg (hw0.le.trans hω) (by linarith)
  rw [e1]
  rcases le_total w y with hwy | hwy
  · have hPy : t * y ≤ P := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hP
      rw [errorSize, hxy, mul_inv, hyy, le_min_iff]
      refine ⟨le_rfl, ?_⟩
      rw [inv_mul_eq_div, le_div_iff₀ hw0]; nlinarith
    linarith [error_le_of_le (by linarith : v ≤ y) hy0.le hy1 ht hPy]
  have hPw : t * y ^ 2 ≤ P * w := by
    rw [← div_le_iff₀ hw0]
    refine le_trans (le_of_eq_of_le (mul_div_assoc _ _ _)
      (mul_le_mul_of_nonneg_left ?_ (by linarith))) hP
    rw [errorSize, hxy, mul_inv, hyy, le_min_iff]
    refine ⟨?_, by rw [inv_mul_eq_div]⟩
    rw [div_le_iff₀ hw0]; nlinarith
  rcases le_total (√b) (v + s) with hr | hr
  · have h4 := error_le_of_le_two_mul (C := C) (B := v + s) hv hP0 hw0.le (by linarith) hω ht hPw
    have h5 : v * (v + s) * P ≤ A * P := mul_le_mul_of_nonneg_right (by linarith) hP0
    have h6 : 0 ≤ C * P ^ 3 + C * (A * P) := by
      have := hw0.le.trans hω
      positivity
    linarith
  · have hAw : w ^ 2 ≤ 4 * A := by nlinarith
    linarith [error_le_of_sq_le (by linarith : v ≤ w) hP0 hy0.le hy1 hwy (by linarith) hAw hPw]

/-- The averaged error of the local law is below the error scale. -/
@[blueprint "lem:cubic-error-self-consistent"
  (title := /-- The error scale is consistent -/)
  (statement := /-- Let $b,v,s\ge0$, $v+s>0$, $\omega\le C$, $C\ge1$ and $x\ge1$. The number $e=e(x,\omega)$, \cref{def:cubic-error-size}, satisfies $\frac{v+e}x+\frac1{x^2}\le3C^2e$. -/)
  (proof := /-- With $y=x^{-1/2}\le1$ either $e=y$ and $v\le\omega\le y$, or $e=y^2/\omega$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary property of the error scale
theorem error_le_mul_errorSize (hv : 0 ≤ v) (hs : 0 ≤ s) (hvs : 0 < v + s)
    (hω : criticalSize b v s ≤ C) (hC : 1 ≤ C) (hx : 1 ≤ x) :
    (v + errorSize x (criticalSize b v s)) / x + (x ^ 2)⁻¹ ≤
      3 * C ^ 2 * errorSize x (criticalSize b v s) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hy0, hy1, hxy, hyy⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ (√x)⁻¹ = y ∧ x⁻¹ = y ^ 2 :=
    ⟨(√x)⁻¹, by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hx), rfl, by
      rw [inv_pow, Real.sq_sqrt hx0.le]⟩
  have hsb := Real.sqrt_nonneg b
  have hw' : criticalSize b v s = √b + v + s := rfl
  set w := criticalSize b v s
  have hw0 : 0 < w := by linarith
  have hvw : v ≤ w := by linarith
  have hCC : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC2 : C ≤ C ^ 2 := by nlinarith
  rw [div_eq_mul_inv, ← inv_pow, errorSize, hxy, mul_inv, hyy, inv_mul_eq_div]
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  rcases le_total w y with hwy | hwy
  · rw [min_eq_left (by rw [le_div_iff₀ hw0]; nlinarith)]
    have h1 : (v + y) * y ^ 2 ≤ (y + y) * 1 := by gcongr; linarith
    have h2 : (y ^ 2) ^ 2 ≤ y := by nlinarith
    nlinarith
  · rw [min_eq_right (by rw [div_le_iff₀ hw0]; nlinarith)]
    set e := y ^ 2 / w
    have he : y ^ 2 = e * w := by simp only [e]; field_simp
    have he0 : 0 < e := by positivity
    have h1 : v * y ^ 2 ≤ C ^ 2 * e := by
      calc v * y ^ 2 = e * (v * w) := by rw [he]; ring
        _ ≤ e * (C * C) := by gcongr; exact hvw.trans hω
        _ = _ := by ring
    have h2 : e * y ^ 2 ≤ C ^ 2 * e := by nlinarith
    have h3 : (y ^ 2) ^ 2 ≤ C ^ 2 * e := by
      calc (y ^ 2) ^ 2 = y ^ 2 * (e * w) := by rw [← he]; ring
        _ ≤ 1 * (e * C) := by gcongr
        _ ≤ _ := by nlinarith
    linarith

/-- The linear term dominates the error at the scale of `CubicEquation.linearErrorSize`. -/
@[blueprint "lem:cubic-linear-error-dominated"
  (title := /-- The linear term dominates the error -/)
  (statement := /-- Let $v\ge0$, $A,x>0$, $t\le Ax$ and $P\ge te'$ with $P\ge0$ and $e'=\frac1A(\frac vx+\frac1{x^2})$, \cref{def:cubic-linear-error-size}. Then $t\big(\frac{v+P}x+\frac1{x^2}\big)\le2AP$. -/)
  (proof := /-- $t(\frac vx+\frac1{x^2})=Ate'\le AP$ and $\frac{tP}x\le AP$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem mul_error_le_linear {A : ℝ} (hA : 0 < A) (hx : 0 < x) (htA : t ≤ A * x) (hP0 : 0 ≤ P)
    (hP : t * linearErrorSize x v A ≤ P) :
    t * ((v + P) / x + (x ^ 2)⁻¹) ≤ 2 * (A * P) := by
  have h1 : t * P / x ≤ A * P := by
    rw [div_le_iff₀ hx]
    calc t * P ≤ A * x * P := by gcongr
      _ = _ := by ring
  have h2 : A * (t * linearErrorSize x v A) = t * (v / x + (x ^ 2)⁻¹) := by
    rw [linearErrorSize]; field_simp
  calc _ = t * (v / x + (x ^ 2)⁻¹) + t * P / x := by ring
    _ ≤ A * P + A * P := by rw [← h2]; gcongr
    _ = _ := by ring

/-- **A sequence with small steps does not cross forbidden bands.** Think of `θ j` as the size of a
random quantity on a grid. The numbers `q j ≤ w j` are the two values at which the dominating term
of the cubic equation changes, and they decrease in `j` up to a constant. In the linear, the
quadratic and the cubic regime the bands start at `P / s ^ 5`, `P / s ^ 3` and `P / s`. The regimes
occur in this order, so the forbidden bands move upwards along the grid. The bands at `j` have to be
known only if the conclusion holds before `j`. -/
@[blueprint "lem:cubic-forbidden-bands"
  (title := /-- Small steps do not cross forbidden bands -/)
  (statement := /-- Let $C,K\ge1$, $s\ge2CK^2$, $P\ge0$, $n\in\mathbb N$, and let $q,w,\theta$ be real sequences with $q_j\le Cq_i$ and $w_j\le Cw_i$ for $i\le j\le n$. Let $\theta_0\le P/s^5$ and $\theta_{j+1}\le\theta_j+P/s^5$ for $j<n$. Suppose that for every $j\le n$ with $\theta_i\le P/s$ for all $i<j$, and for all $P/s^5\le\ell\le h\le P$ such that $Kh\le q_j$, or $Kq_j\le\ell$ and $Kh\le w_j$, or $Kw_j\le\ell$, the number $\theta_j$ is not in $[\ell,h]$. Then $\theta_j\le P/s$ for all $j\le n$. -/)
  (proof := /-- Let $\ell_j=P/s^5$ if $q_i\ge KP/s^4$ for all $i\le j$; otherwise $\ell_j=P/s^3$ if $w_i\ge KP/s^2$ for all $i\le j$; otherwise $\ell_j=P/s$. Then $\ell_j$ increases in $j$, and the interval $[\ell_j,s\ell_j]$ satisfies one of the three conditions: if $q_i<KP/s^4$ for some $i\le j$, then $Kq_j\le CK^2P/s^4\le P/s^3$, and similarly for $w$. If $\theta_{j}\le\ell_{j}$, then $\theta_{j+1}\le\ell_j+P/s^5\le s\ell_{j+1}$. Since $\theta_{j+1}\notin[\ell_{j+1},s\ell_{j+1}]$, it is less than $\ell_{j+1}$. -/)
  (latexEnv := "lemma")]
theorem forall_le_of_forbidden_bands (hC : 1 ≤ C) (hK : 1 ≤ K) {u : ℝ} (hu : 2 * C * K ^ 2 ≤ u)
    (hP : 0 ≤ P) {n : ℕ} {q w θ : ℕ → ℝ} (hq : ∀ i j, i ≤ j → j ≤ n → q j ≤ C * q i)
    (hw : ∀ i j, i ≤ j → j ≤ n → w j ≤ C * w i) (h0 : θ 0 ≤ P / u ^ 5)
    (hstep : ∀ j < n, θ (j + 1) ≤ θ j + P / u ^ 5)
    (hband : ∀ j ≤ n, (∀ i < j, θ i ≤ P / u) → ∀ lo hi, P / u ^ 5 ≤ lo → lo ≤ hi → hi ≤ P →
      (K * hi ≤ q j ∨ (K * q j ≤ lo ∧ K * hi ≤ w j) ∨ K * w j ≤ lo) → θ j ∉ Icc lo hi) :
    ∀ j ≤ n, θ j ≤ P / u := by
  classical
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hu2 : 2 ≤ u := by nlinarith [one_le_mul_of_one_le_of_one_le hC hK2]
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hCK : C * K ^ 2 ≤ u := by nlinarith [mul_nonneg (by linarith : 0 ≤ C) (sq_nonneg K)]
  let lo : ℕ → ℝ := fun j ↦ if ∀ i ≤ j, K * (P / u ^ 4) ≤ q i then P / u ^ 5 else
    if ∀ i ≤ j, K * (P / u ^ 2) ≤ w i then P / u ^ 3 else P / u
  have p53 : P / u ^ 5 ≤ P / u ^ 3 := by gcongr; norm_num
  have p31 : P / u ^ 3 ≤ P / u := by
    gcongr; exact le_self_pow₀ hu1 (by norm_num)
  have hlo1 (j) : P / u ^ 5 ≤ lo j ∧ lo j ≤ P / u := by
    simp only [lo]; split_ifs
    exacts [⟨le_rfl, p53.trans p31⟩, ⟨p53, p31⟩, ⟨p53.trans p31, le_rfl⟩]
  -- Each threshold test can fail only once as the prefix grows.
  have hmono (j) : lo j ≤ lo (j + 1) := by
    by_cases hqj : ∀ i ≤ j + 1, K * (P / u ^ 4) ≤ q i
    · have hprev : ∀ i ≤ j, K * (P / u ^ 4) ≤ q i := fun i hi ↦ hqj i (by omega)
      simp only [lo, ite_eq_left hqj, ite_eq_left hprev, le_refl]
    by_cases hwj : ∀ i ≤ j + 1, K * (P / u ^ 2) ≤ w i
    · have hprev : ∀ i ≤ j, K * (P / u ^ 2) ≤ w i := fun i hi ↦ hwj i (by omega)
      simp only [lo, ite_eq_right hqj, ite_eq_left hwj, ite_eq_left hprev]
      split_ifs
      exacts [p53, le_rfl]
    · simpa only [lo, ite_eq_right hqj, ite_eq_right hwj] using (hlo1 j).2
  -- A failed test controls every later value by quasi-monotonicity.
  have after_drop {x : ℕ → ℝ} (hx : ∀ i j, i ≤ j → j ≤ n → x j ≤ C * x i)
      {j} (hj : j ≤ n) {t : ℝ} (ht : 0 ≤ t) (h : ¬ ∀ i ≤ j, K * t ≤ x i) :
      K * x j ≤ u * t := by
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    calc K * x j ≤ K * (C * (K * t)) := by gcongr; exact (hx i j hi hj).trans (by gcongr)
      _ = C * K ^ 2 * t := by ring
      _ ≤ _ := by gcongr
  have hreg (j) (hj : j ≤ n) : K * (u * lo j) ≤ q j ∨ (K * q j ≤ lo j ∧ K * (u * lo j) ≤ w j) ∨
      K * w j ≤ lo j := by
    unfold lo
    split_ifs with hqj hwj
    · exact .inl (le_of_eq_of_le (by field_simp) (hqj j le_rfl))
    · exact .inr (.inl ⟨(after_drop hq hj (by positivity) hqj).trans_eq (by field_simp),
        le_of_eq_of_le (by field_simp) (hwj j le_rfl)⟩)
    · exact .inr (.inr ((after_drop hw hj (by positivity) hwj).trans_eq (by field_simp)))
  have hlo0 (j) : 0 ≤ lo j := le_trans (by positivity) (hlo1 j).1
  -- A single step can reach the band but cannot jump over it.
  have below_band (j) (hj : j ≤ n) (hbefore : ∀ i < j, θ i ≤ P / u)
      (hup : θ j ≤ u * lo j) : θ j ≤ lo j := by
    have hhi : u * lo j ≤ P := (le_div_iff₀' hu0).mp (hlo1 j).2
    by_contra! h
    exact hband j hj hbefore (lo j) (u * lo j) (hlo1 j).1
      (le_mul_of_one_le_left (hlo0 j) hu1) hhi (hreg j hj) ⟨h.le, hup⟩
  suffices h : ∀ j ≤ n, θ j ≤ lo j from fun j hj ↦ (h j hj).trans (hlo1 j).2
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine below_band j hj (fun i hi ↦ (ih i hi (by omega)).trans (hlo1 i).2) ?_
    have h2 : 2 * lo j ≤ u * lo j := by gcongr
    rcases j with _ | j
    · linarith [(hlo1 0).1, hlo0 0]
    · linarith [hstep j (by omega), ih j (by omega) (by omega), hmono j, (hlo1 (j + 1)).1]

end CubicEquation

end

end
