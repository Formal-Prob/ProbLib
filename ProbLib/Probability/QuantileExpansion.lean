/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Architect
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantiles of a distribution function with an almost constant density

Let `F` be a function with values in `[0, 1]` whose slope near the point `τ` is
`ϱ + O(|x - τ| + ε)`, for instance the distribution function of a measure with a density that is
Lipschitz at `τ`, up to the error `ε`. Let `i` be a label with `F τ = (n - i) / n + O(ε)`. We show
that `F` has quantiles `γ l` for the levels `(n - l) / n` with labels `l` near `i`, that their
differences are comparable to the differences of the labels divided by `n`, and that
`γ i - γ l = (l - i) / (n ϱ) + O(((l - i) / n) ^ 2 + ε ^ 2)`. The labels are in decreasing order and
start from `0`, as for the decreasingly ordered eigenvalues of a matrix.

## Main statements

* `ProbabilityTheory.exists_forall_quantiles`

## Tags

quantile, distribution function, density
-/

public section

open Set

namespace ProbabilityTheory

section Window

variable {F : ℝ → ℝ} {τ ϱ ε b B v K : ℝ}

/-- The slope of `F` in a small window. -/
@[blueprint "lem:slope-in-window"
  (title := /-- Slope in a small window -/)
  (statement := /-- Let $0<b\le\varrho\le B$, $K>0$, $8Kv\le b$, $\varepsilon\le v$, and suppose that $|F(y)-F(x)-\varrho(y-x)|\le K(|x-\tau|+|y-\tau|+\varepsilon)(y-x)$ for $\tau-v\le x\le y\le\tau+v$. Then $\frac b2(y-x)\le F(y)-F(x)\le2B(y-x)$ for these $x,y$. -/)
  (proof := /-- The error is at most $3Kv(y-x)\le\frac b2(y-x)$. -/)
  (latexEnv := "lemma")]
private theorem slope_bounds (hb : 0 < b) (hϱ : b ≤ ϱ) (hϱ' : ϱ ≤ B) (hK : 0 < K)
    (hKv : 8 * K * v ≤ b) (hε : ε ≤ v)
    (hF : ∀ x y, |x - τ| ≤ v → |y - τ| ≤ v → x ≤ y →
      |F y - F x - ϱ * (y - x)| ≤ K * (|x - τ| + |y - τ| + ε) * (y - x))
    {x y : ℝ} (hx : |x - τ| ≤ v) (hy : |y - τ| ≤ v) (hxy : x ≤ y) :
    b / 2 * (y - x) ≤ F y - F x ∧ F y - F x ≤ 2 * B * (y - x) := by
  have h1 := abs_le.1 (hF x y hx hy hxy)
  have h0 : 0 ≤ y - x := sub_nonneg.2 hxy
  have h2 : K * (|x - τ| + |y - τ| + ε) ≤ b / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hε) hK.le]
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hϱ h0]
  · nlinarith [mul_le_mul_of_nonneg_right hϱ' h0, mul_le_mul_of_nonneg_right (hϱ.trans hϱ') h0]

/-- Existence of quantiles for levels close to `F τ`. -/
@[blueprint "lem:quantile-in-window"
  (title := /-- Quantiles in a small window -/)
  (statement := /-- Let $0<b\le2B$, $v\ge0$, and suppose that $\frac b2(y-x)\le F(y)-F(x)\le2B(y-x)$ for $\tau-v\le x\le y\le\tau+v$. If $|q-F(\tau)|\le\frac b2v$, there is $g$ with $|g-\tau|\le v$, $F(g)=q$ and $|g-\tau|\le\frac2b|q-F(\tau)|$. -/)
  (proof := /-- $F$ is continuous in the window and $F(\tau-v)\le q\le F(\tau+v)$. -/)
  (latexEnv := "lemma")]
private theorem exists_quantile_of_slope (hb : 0 < b) (hB : 0 < B) (hv : 0 ≤ v)
    (hF : ∀ x y, |x - τ| ≤ v → |y - τ| ≤ v → x ≤ y →
      b / 2 * (y - x) ≤ F y - F x ∧ F y - F x ≤ 2 * B * (y - x))
    {q : ℝ} (hq : |q - F τ| ≤ b / 2 * v) :
    ∃ g, |g - τ| ≤ v ∧ F g = q ∧ |g - τ| ≤ 2 / b * |q - F τ| := by
  have hmem {x : ℝ} : x ∈ Icc (τ - v) (τ + v) ↔ |x - τ| ≤ v := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hτ : |τ - τ| ≤ v := by simpa using hv
  have hc : ContinuousOn F (Icc (τ - v) (τ + v)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (2 * B).toNNReal)
      fun x hx y hy ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rcases le_total x y with h | h
    · have h1 := hF x y (hmem.1 hx) (hmem.1 hy) h
      rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (h1.1.trans'
        (mul_nonneg (by positivity) (sub_nonneg.2 h)))]
      exact h1.2
    · have h1 := hF y x (hmem.1 hy) (hmem.1 hx) h
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (h1.1.trans'
        (mul_nonneg (by positivity) (sub_nonneg.2 h)))]
      exact h1.2
  have h1 := (hF (τ - v) τ (by simp [abs_of_nonneg hv]) hτ (by linarith)).1
  have h2 := (hF τ (τ + v) hτ (by simp [abs_of_nonneg hv]) (by linarith)).1
  have hq' := abs_le.1 hq
  obtain ⟨g, hg, rfl⟩ := intermediate_value_Icc (by linarith) hc
    (show q ∈ Icc (F (τ - v)) (F (τ + v)) from ⟨by linarith, by linarith⟩)
  refine ⟨g, hmem.1 hg, rfl, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  rcases le_total g τ with h | h
  · have h3 := (hF g τ (hmem.1 hg) hτ h).1
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    linarith [neg_le_abs (F g - F τ)]
  · have h3 := (hF τ g hτ (hmem.1 hg) h).1
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith [le_abs_self (F g - F τ)]

/-- The expansion of the difference of two quantiles. -/
@[blueprint "lem:quantile-expansion"
  (title := /-- Expansion of a difference of quantiles -/)
  (statement := /-- Let $0<b\le\varrho$, $K>0$, $\varepsilon\ge0$, and let $d,u,\alpha,\beta$ be real with $|u-\varrho d|\le K(\alpha+\beta+\varepsilon)|d|$, $|d|\le\frac2b|u|$, $\alpha\le\frac2b\varepsilon$ and $\beta\le\frac2b(|u|+\varepsilon)$. Then $|d-\frac u\varrho|\le\frac{4K}{b^2}\bigl(\frac4b+1\bigr)(u^2+\varepsilon^2)$. -/)
  (proof := /-- Divide by $\varrho$ and use $|u|\varepsilon\le u^2+\varepsilon^2$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_div_le {d u α β : ℝ} (hb : 0 < b) (hϱ : b ≤ ϱ) (hK : 0 < K) (hε : 0 ≤ ε)
    (h : |u - ϱ * d| ≤ K * (α + β + ε) * |d|) (hd : |d| ≤ 2 / b * |u|) (hα : α ≤ 2 / b * ε)
    (hβ : β ≤ 2 / b * (|u| + ε)) :
    |d - u / ϱ| ≤ 4 * K / b ^ 2 * (4 / b + 1) * (u ^ 2 + ε ^ 2) := by
  have hϱ0 := hb.trans_le hϱ
  have e : d - u / ϱ = -((u - ϱ * d) / ϱ) := by field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos hϱ0, div_le_iff₀ hϱ0]
  have h0 := abs_nonneg u
  have h1 : α + β + ε ≤ (4 / b + 1) * (|u| + ε) := by
    have e1 : (4 / b + 1) * (|u| + ε) =
      2 / b * ε + 2 / b * (|u| + ε) + ε + (2 / b * |u| + |u|) := by ring
    rw [e1]
    linarith [(by positivity : 0 ≤ 2 / b * |u|)]
  have h2 : (|u| + ε) * |u| ≤ 2 * (u ^ 2 + ε ^ 2) := by
    nlinarith [sq_abs u, sq_nonneg (|u| - ε)]
  calc |u - ϱ * d| ≤ K * (α + β + ε) * |d| := h
    _ ≤ K * ((4 / b + 1) * (|u| + ε)) * |d| := by gcongr
    _ ≤ K * ((4 / b + 1) * (|u| + ε)) * (2 / b * |u|) := by gcongr
    _ = 2 * K / b * (4 / b + 1) * ((|u| + ε) * |u|) := by ring
    _ ≤ 2 * K / b * (4 / b + 1) * (2 * (u ^ 2 + ε ^ 2)) := by gcongr
    _ = 4 * K / b ^ 2 * (4 / b + 1) * (u ^ 2 + ε ^ 2) * b := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Points of the window are ordered like their levels, with comparable differences. -/
@[blueprint "lem:quantile-spacing"
  (title := /-- Spacing of quantiles -/)
  (statement := /-- Let $b>0$ and suppose that $\frac b2(y-x)\le F(y)-F(x)\le2B(y-x)$ for $\tau-v\le x\le y\le\tau+v$. If $x,y$ are in the window and $F(x)\le F(y)$, then $x\le y$. For all $x,y$ in the window $|y-x|\le\frac2b|F(y)-F(x)|$. -/)
  (proof := /-- $F$ is strictly increasing in the window. -/)
  (latexEnv := "lemma")]
private theorem le_and_abs_sub_le (hb : 0 < b)
    (hF : ∀ x y, |x - τ| ≤ v → |y - τ| ≤ v → x ≤ y →
      b / 2 * (y - x) ≤ F y - F x ∧ F y - F x ≤ 2 * B * (y - x))
    {x y : ℝ} (hx : |x - τ| ≤ v) (hy : |y - τ| ≤ v) :
    (F x ≤ F y → x ≤ y) ∧ |y - x| ≤ 2 / b * |F y - F x| := by
  constructor
  · intro h
    by_contra! hlt
    nlinarith [(hF y x hy hx hlt.le).1, mul_pos hb (sub_pos.2 hlt)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      linarith [(hF x y hx hy h).1, le_abs_self (F y - F x)]
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      linarith [(hF y x hy hx h).1, neg_abs_le (F y - F x)]

/-- The estimate for the slope, for points in any order. -/
@[blueprint "lem:slope-unordered"
  (title := /-- The slope for points in any order -/)
  (statement := /-- Suppose that $|F(y)-F(x)-\varrho(y-x)|\le K(|x-\tau|+|y-\tau|+\varepsilon)(y-x)$ for $\tau-v\le x\le y\le\tau+v$. Then $|F(y)-F(x)-\varrho(y-x)|\le K(|y-\tau|+|x-\tau|+\varepsilon)|y-x|$ for all $x,y$ in the window. -/)
  (proof := /-- Both sides are symmetric in $x$ and $y$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_window
    (hF : ∀ x y, |x - τ| ≤ v → |y - τ| ≤ v → x ≤ y →
      |F y - F x - ϱ * (y - x)| ≤ K * (|x - τ| + |y - τ| + ε) * (y - x))
    {x y : ℝ} (hx : |x - τ| ≤ v) (hy : |y - τ| ≤ v) :
    |F y - F x - ϱ * (y - x)| ≤ K * (|y - τ| + |x - τ| + ε) * |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), add_comm |y - τ|]
    exact hF x y hx hy h
  · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 h), ← abs_neg]
    exact le_of_eq_of_le (congrArg _ (by ring)) (hF y x hy hx h)

/-- Labels whose level is close to `F τ` are away from the ends. -/
@[blueprint "lem:label-in-bulk"
  (title := /-- Labels of points in the bulk -/)
  (statement := /-- Let $F$ have values in $[0,1]$, $b,v>0$, and suppose that $F(y)-F(x)\ge\frac b2(y-x)$ for $\tau-v\le x\le y\le\tau+v$. If $n>0$, $|F(\tau)-\frac{n-i}n|\le\varepsilon$ and $\varepsilon,c\le\frac{bv}8$, then $cn\le i<n-cn$. -/)
  (proof := /-- $\frac b2v\le F(\tau)\le1-\frac b2v$. -/)
  (latexEnv := "lemma")]
private theorem label_bounds (hb : 0 < b) (hv : 0 < v) (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hF : ∀ x y, |x - τ| ≤ v → |y - τ| ≤ v → x ≤ y →
      b / 2 * (y - x) ≤ F y - F x ∧ F y - F x ≤ 2 * B * (y - x))
    {n i c : ℝ} (hn : 0 < n) (hi : |F τ - (n - i) / n| ≤ ε) (hε : ε ≤ b * v / 8)
    (hc : c ≤ b * v / 8) : c * n ≤ i ∧ i + c * n < n := by
  have hbv : 0 < b * v := by positivity
  have hτ : |τ - τ| ≤ v := by simpa using hv.le
  have h1 := (hF (τ - v) τ (by simp [abs_of_pos hv]) hτ (by linarith)).1
  have h2 := (hF τ (τ + v) hτ (by simp [abs_of_pos hv]) (by linarith)).1
  have hi' := abs_le.1 hi
  rw [sub_div, div_self hn.ne'] at hi'
  have h3 : c ≤ i / n := by linarith [(hF01 (τ + v)).2]
  have h4 : i / n + c < 1 := by linarith [(hF01 (τ - v)).1]
  have h5 := mul_lt_mul_of_pos_right h4 hn
  rw [add_mul, div_mul_cancel₀ _ hn.ne', one_mul] at h5
  exact ⟨(le_div_iff₀ hn).1 h3, h5⟩

end Window

/-- **Quantiles near a point with an almost constant density.** Let `F` have values in `[0, 1]` and
slope `ϱ + O(|x - τ| + ε)` near `τ`, and let `F τ` be the level `(n - i) / n` of the label `i`, up
to `ε`. If `ε ≤ c₀`, there are quantiles `γ l` for all labels with `|l - i| ≤ c₀ n`, and these
labels exist. They are in the window, their spacings are comparable to those of the labels, and the
expansion at `γ i` is quadratic. At other labels nothing is said about `γ`. The constants do not
depend on `n`, `F` and `ε`. -/
@[blueprint "thm:quantiles-lipschitz-density"
  (title := /-- Quantiles near a point with an almost constant density -/)
  (statement := /-- For all $b,B,w,K>0$ there are $c_0,C>0$ with the following property. Let $F\colon\mathbb R\to[0,1]$, $\tau\in\mathbb R$, $b\le\varrho\le B$ and $0\le\varepsilon\le c_0$ satisfy $|F(y)-F(x)-\varrho(y-x)|\le K(|x-\tau|+|y-\tau|+\varepsilon)(y-x)$ for $\tau-w\le x\le y\le\tau+w$. Let $i\in\{0,\dots,n-1\}$ with $|F(\tau)-\frac{n-i}n|\le\varepsilon$. Then $c_0n\le i<n-c_0n$, and there are $\gamma_l$ such that for all labels $k\le l$ at distance at most $c_0n$ from $i$: $|\gamma_l-\tau|\le w$ and $F(\gamma_l)=\frac{n-l}n$; $\frac1C\frac{l-k}n\le\gamma_k-\gamma_l\le C\frac{l-k}n$; and $\bigl|\gamma_i-\gamma_l-\frac{l-i}{n\varrho}\bigr|\le C\bigl(\frac{l-i}n\bigr)^2+C\varepsilon^2$, also for $l<i$. -/)
  (proof := /-- Let $v=\min(w,\frac b{8K})$. In the window of radius $v$ the slope of $F$ is between $\frac b2$ and $2B$, \cref{lem:slope-in-window}. The bounds for $i$ are \cref{lem:label-in-bulk}. The quantiles exist by \cref{lem:quantile-in-window}, and their spacings are bounded by \cref{lem:quantile-spacing}. The expansion follows from \cref{lem:slope-unordered,lem:quantile-expansion}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_quantiles {b B w K : ℝ} (hb : 0 < b) (hB : 0 < B) (hw : 0 < w) (hK : 0 < K) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {F : ℝ → ℝ} {τ ϱ ε : ℝ}, b ≤ ϱ → ϱ ≤ B → 0 ≤ ε → ε ≤ c₀ →
      (∀ x, F x ∈ Icc (0 : ℝ) 1) →
      (∀ x y, |x - τ| ≤ w → |y - τ| ≤ w → x ≤ y →
        |F y - F x - ϱ * (y - x)| ≤ K * (|x - τ| + |y - τ| + ε) * (y - x)) →
      ∀ {n : ℕ} {i : Fin n}, |F τ - ((n : ℝ) - i) / n| ≤ ε →
      c₀ * n ≤ i ∧ i + c₀ * n < n ∧ ∃ γ : Fin n → ℝ,
        (∀ l : Fin n, |(l : ℝ) - i| ≤ c₀ * n → |γ l - τ| ≤ w ∧ F (γ l) = (n - l) / n) ∧
        (∀ k l : Fin n, |(k : ℝ) - i| ≤ c₀ * n → |(l : ℝ) - i| ≤ c₀ * n → k ≤ l →
          C⁻¹ * ((l - k) / n) ≤ γ k - γ l ∧ γ k - γ l ≤ C * ((l - k) / n)) ∧
        ∀ l : Fin n, |(l : ℝ) - i| ≤ c₀ * n →
          |γ i - γ l - (l - i) / (n * ϱ)| ≤ C * ((l - i) / n) ^ 2 + C * ε ^ 2 := by
  set v := min w (b / (8 * K))
  have hv : 0 < v := by positivity
  have hvw : v ≤ w := min_le_left _ _
  have hKv : 8 * K * v ≤ b := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * K)).1 (min_le_right w (b / (8 * K)))
    linarith
  set C := 2 / b + 2 * B + 4 * K / b ^ 2 * (4 / b + 1)
  refine ⟨min v (b * v / 8), C, by positivity, by positivity, ?_⟩
  set c₀ := min v (b * v / 8)
  have hcv : c₀ ≤ b * v / 8 := min_le_right _ _
  intro F τ ϱ ε hϱ hϱ' hε hεc hF01 hF n i hi
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hF' (x y : ℝ) (hx : |x - τ| ≤ v) (hy : |y - τ| ≤ v) (hxy : x ≤ y) :=
    slope_bounds hb hϱ hϱ' hK hKv (hεc.trans (min_le_left _ _))
      (fun x y hx hy ↦ hF x y (hx.trans hvw) (hy.trans hvw)) hx hy hxy
  have hnear {l : Fin n} (hl : |(l : ℝ) - i| ≤ c₀ * n) : |((l : ℝ) - i) / n| ≤ c₀ := by
    rwa [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hlev (l : Fin n) : |((n : ℝ) - l) / n - F τ| ≤ |((l : ℝ) - i) / n| + ε := by
    have e : ((n : ℝ) - l) / n - F τ = -(((l : ℝ) - i) / n) - (F τ - ((n : ℝ) - i) / n) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  have hex (l : Fin n) (hl : |(l : ℝ) - i| ≤ c₀ * n) := exists_quantile_of_slope hb hB hv.le hF'
    (q := ((n : ℝ) - l) / n) ((hlev l).trans (by linarith [hnear hl]))
  choose! γ hγ using hex
  have hlevel (k l : Fin n) (hk : |(k : ℝ) - i| ≤ c₀ * n) (hl : |(l : ℝ) - i| ≤ c₀ * n) :
      F (γ k) - F (γ l) = ((l : ℝ) - k) / n := by rw [(hγ k hk).2.1, (hγ l hl).2.1]; ring
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₀ * n := by
    rw [sub_self, abs_zero]; positivity
  have hC : 0 < 4 * K / b ^ 2 * (4 / b + 1) := by positivity
  have hlab := label_bounds hb hv hF01 hF' hn hi (hεc.trans hcv) hcv
  refine ⟨hlab.1, hlab.2, γ, fun l hl ↦ ⟨(hγ l hl).1.trans hvw, (hγ l hl).2.1⟩,
    fun k l hk hl hkl ↦ ?_, fun l hl ↦ ?_⟩
  · have h0 : 0 ≤ ((l : ℝ) - k) / n := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkl)) hn.le
    obtain ⟨h1, h2⟩ := le_and_abs_sub_le hb hF' (hγ l hl).1 (hγ k hk).1
    replace h1 := h1 (by linarith [hlevel k l hk hl])
    have h3 := (hF' _ _ (hγ l hl).1 (hγ k hk).1 h1).2
    rw [hlevel k l hk hl] at h2 h3
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)] at h2
    have h4 : 2 * B ≤ C := by linarith [(by positivity : 0 < 2 / b)]
    exact ⟨(inv_mul_le_iff₀ (by positivity)).2
      (h3.trans (mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h1))),
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) h0)⟩
  · have hγi := (hγ i hi0).2.2.trans (mul_le_mul_of_nonneg_left (hlev i) (by positivity))
    rw [sub_self, zero_div, abs_zero, zero_add] at hγi
    have hγl := (hγ l hl).2.2.trans (mul_le_mul_of_nonneg_left (hlev l) (by positivity))
    have h1 := abs_sub_le_of_window hF ((hγ l hl).1.trans hvw) ((hγ i hi0).1.trans hvw)
    have h2 := (le_and_abs_sub_le hb hF' (hγ l hl).1 (hγ i hi0).1).2
    rw [hlevel i l hi0 hl] at h1 h2
    have h3 := abs_sub_div_le hb hϱ hK hε h1 h2 hγi hγl
    rw [div_div] at h3
    refine h3.trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (by linarith [(by positivity : 0 < 2 / b)]) (by positivity)

end ProbabilityTheory

end
