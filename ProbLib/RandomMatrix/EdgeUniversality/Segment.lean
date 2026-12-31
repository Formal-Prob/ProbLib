/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.SaddleDerivative

import Architect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import ProbLib.Analysis.PowerScales

/-!
# Regular critical points along a segment

Write the label fraction as a cube. In this coordinate the depth is quadratic and the
counting measure has a quadratic weight. Two telescoping sums bound the first and second
inverse moments. The critical equation then localises the critical point. For the velocity
estimate the leading terms of the two quantile expansions cancel.

## Main statements

* `RandomMatrix.exists_forall_regularSaddle_segment` gives uniform bounds along a segment.
* `RandomMatrix.exists_forall_saddle_bounds` bounds the location and inverse moments for one
  rigid spectrum.

## Tags

random matrix, edge, rigidity, critical point
-/

public section

open Finset Filter

namespace RandomMatrix

variable {N : ℕ} {V V' : Fin N → ℝ} {C R e γ t ξ E : ℝ}

/-! ### Counting labels in the cube root coordinate -/

/-- Cube root of the label fraction, also defined at the final grid point, and zero if $N=0$. -/
@[blueprint "def:edge-label-root"
  (title := /-- Cube root of the label fraction -/)
  (statement := /-- Write $z_k=(k/N)^{1/3}$, with value zero if $N=0$. -/)]
private noncomputable def root (N k : ℕ) : ℝ := ((k : ℝ) / N) ^ (1 / 3 : ℝ)

/-- Cubing recovers the label fraction. -/
@[blueprint "lem:edge-root-cube"
  (title := /-- Cube of a grid point -/)
  (statement := /-- The coordinate in \cref{def:edge-label-root} satisfies $z_k^3=k/N$. -/)
  (proof := /-- Apply the power law in \cref{def:edge-label-root}. -/)
  (latexEnv := "lemma")]
private theorem root_cube (N k : ℕ) : root N k ^ 3 = (k : ℝ) / N := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Squaring gives the power in the leading quantile. -/
@[blueprint "lem:edge-root-square"
  (title := /-- Square of a grid point -/)
  (statement := /-- The coordinate of \cref{def:edge-label-root} satisfies $z_k^2=(k/N)^{2/3}$. -/)
  (proof := /-- Apply the power law in \cref{def:edge-label-root}. -/)
  (latexEnv := "lemma")]
private theorem root_sq (N k : ℕ) : root N k ^ 2 = ((k : ℝ) / N) ^ (2 / 3 : ℝ) := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The grid starts at zero and ends at one. -/
@[blueprint "lem:edge-root-sum"
  (title := /-- Telescoping on the grid -/)
  (statement := /-- For $N>0$, $\sum_{k<N}(f(z_{k+1})-f(z_k))=f(1)-f(0)$ for the grid in \cref{def:edge-label-root}. -/)
  (proof := /-- Telescope and evaluate the two endpoints by \cref{def:edge-label-root}. -/)
  (latexEnv := "lemma")]
private theorem sum_root_sub (hN : 0 < N) (f : ℝ → ℝ) :
    ∑ k : Fin N, (f (root N (k.val + 1)) - f (root N k)) = f 1 - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (root N (k + 1)) - f (root N k)),
    sum_range_sub (fun k ↦ f (root N k))]
  simp [root, hN.ne']

/-- Count the first labels, allowing a fractional last cell. -/
@[blueprint "lem:edge-root-lower"
  (title := /-- Contribution from an initial interval -/)
  (statement := /-- Let $N>0$, $0\le b\le1$ and $M>0$. If all $d_k>0$ and $d_k\le M$ whenever $z_k<b$ in \cref{def:edge-label-root}, for every natural $p$ the mean of $d_k^{-p}$ is at least $b^3/M^p$. -/)
  (proof := /-- Telescope the increments of $\min(z^3,b^3)$ by \cref{lem:edge-root-sum}. Each is at most $1/N$ by \cref{lem:edge-root-cube} and vanishes past the cutoff. -/)
  (latexEnv := "lemma")]
private theorem mean_inv_pow_lower (hN : 0 < N) {d : Fin N → ℝ} (hd : ∀ k, 0 < d k)
    {b M : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hM : 0 < M)
    (h : ∀ k : Fin N, root N k < b → d k ≤ M) (p : ℕ) :
    b ^ 3 / M ^ p ≤ (N : ℝ)⁻¹ * ∑ k, 1 / d k ^ p := by
  let f (z : ℝ) := min (z ^ 3) (b ^ 3) / M ^ p
  have heq : f 1 - f 0 = b ^ 3 / M ^ p := by
    simp [f, min_eq_right (pow_le_one₀ hb hb'), min_eq_left (pow_nonneg hb 3)]
  rw [← heq, ← sum_root_sub hN f, Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have hk : 0 ≤ root N k := by unfold root; positivity
  have hpos := hd k
  unfold f
  rw [← sub_div]
  by_cases hkb : root N k < b
  · rw [min_eq_left (pow_le_pow_left₀ hk hkb.le 3)]
    calc
      _ ≤ ((N : ℝ)⁻¹) / M ^ p := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine (sub_le_sub (min_le_left _ _) le_rfl).trans ?_
        rw [root_cube, root_cube, ← sub_div]
        simp
      _ ≤ _ := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hpos.le (h k hkb) p)) (by positivity)
  · rw [min_eq_right (pow_le_pow_left₀ hb (le_of_not_gt hkb) 3)]
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _))
      (by positivity)).trans (by positivity)

/-- Compare one cell with the increments of the coordinate and of a reciprocal. -/
@[blueprint "lem:edge-root-cell"
  (title := /-- A single grid cell -/)
  (statement := /-- If $0\le x\le y$, $q,d,K>0$ and $(q+y)^2\le Kd$, then $(y^3-x^3)/d\le3K(y-x)$ and $(y^3-x^3)/d^2\le3K^2((q+x)^{-1}-(q+y)^{-1})$. -/)
  (proof := /-- Factor the difference of cubes and bound the quadratic factor by $3(q+y)^2$. For the second inequality also use $(q+x)(q+y)\le Kd$. -/)
  (latexEnv := "lemma")]
private theorem cell_bounds {x y q d K : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 0 < q)
    (hd : 0 < d) (hK : 0 < K) (h : (q + y) ^ 2 ≤ K * d) :
    (y ^ 3 - x ^ 3) / d ≤ 3 * K * (y - x) ∧
    (y ^ 3 - x ^ 3) / d ^ 2 ≤ 3 * K ^ 2 * (1 / (q + x) - 1 / (q + y)) := by
  have hy := hx.trans hxy
  have hprod : (q + x) * (q + y) ≤ K * d := by nlinarith
  have hquad : y ^ 2 + x * y + x ^ 2 ≤ 3 * (K * d) := by nlinarith
  have hcube : y ^ 3 - x ^ 3 ≤ 3 * K * (y - x) * d := by
    linarith only [mul_le_mul_of_nonneg_right hquad (sub_nonneg.mpr hxy)]
  refine ⟨(div_le_iff₀ hd).2 hcube, ?_⟩
  have hmul := mul_le_mul hcube hprod (by positivity)
    (by have := sub_nonneg.mpr hxy; positivity)
  field_simp
  linarith only [hmul]

/-- The two cell estimates telescope over the entire spectrum. -/
@[blueprint "lem:edge-root-upper"
  (title := /-- Upper bounds for two inverse moments -/)
  (statement := /-- For $N>0$, $q,K,d_k>0$ and $(q+z_{k+1})^2\le Kd_k$ on the grid of \cref{def:edge-label-root}, the first two inverse moments are at most $3K$ and $3K^2/q$. -/)
  (proof := /-- Use \cref{lem:edge-root-cell,lem:edge-root-cube} and telescope by \cref{lem:edge-root-sum}. -/)
  (latexEnv := "lemma")]
private theorem mean_inv_upper (hN : 0 < N) {d : Fin N → ℝ} (hd : ∀ k, 0 < d k)
    {q K : ℝ} (hq : 0 < q) (hK : 0 < K)
    (h : ∀ k, (q + root N (k.val + 1)) ^ 2 ≤ K * d k) :
    (N : ℝ)⁻¹ * ∑ k, 1 / d k ≤ 3 * K ∧
    (N : ℝ)⁻¹ * ∑ k, 1 / d k ^ 2 ≤ 3 * K ^ 2 / q := by
  have cell (k : Fin N) := cell_bounds (x := root N k) (by unfold root; positivity)
    (show root N k ≤ root N (k.val + 1) by
      unfold root
      gcongr; norm_num) hq (hd k) hK (h k)
  have diff (k : ℕ) : root N (k + 1) ^ 3 - root N k ^ 3 = (N : ℝ)⁻¹ := by
    rw [root_cube, root_cube, ← sub_div]
    simp
  simp only [diff] at cell
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [mul_one_div]
  constructor
  · refine (sum_le_sum fun k _ ↦ (cell k).1).trans ?_
    rw [← Finset.mul_sum, sum_root_sub hN (fun z ↦ z)]
    simp
  · refine (sum_le_sum fun k _ ↦ (cell k).2).trans ?_
    have heq (x y : ℝ) : 1 / (q + x) - 1 / (q + y) = -(1 / (q + y)) - -(1 / (q + x)) := by
      ring
    simp_rw [heq]
    rw [← Finset.mul_sum, sum_root_sub hN (fun z ↦ -(1 / (q + z)))]
    simp only [add_zero, neg_sub_neg]
    rw [← mul_one_div (3 * K ^ 2) q]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

/-! ### Depths and distances -/

/-- In the new coordinate the main term is quadratic and the error is cubic. -/
@[blueprint "lem:edge-root-depth"
  (title := /-- Quadratic approximation of the depth -/)
  (statement := /-- For a rigid spectrum in \cref{def:edge-rigid} with $C\ge1$, write $P=(3\pi/2)^{2/3}$. In the coordinate of \cref{def:edge-label-root}, the depth plus $CR$ is at least $z_k^2/C-Cz_k^3$. The depth minus $CR$ is at most $(PC+C)z_k^2$. -/)
  (proof := /-- Factor the leading term of \cref{def:edge-rigid}, use \cref{lem:edge-root-cube,lem:edge-root-square} and $0\le z_k\le1$. -/)
  (latexEnv := "lemma")]
private theorem depth_bounds (hC : 1 ≤ C) (h : IsEdgeRigid V e γ C R) (k : Fin N) :
    root N k ^ 2 / C - C * root N k ^ 3 ≤ e - V k + C * R ∧
    e - V k - C * R ≤ ((3 * Real.pi / 2) ^ (2 / 3 : ℝ) * C + C) * root N k ^ 2 := by
  have hN : 0 < N := k.pos
  have hc : 0 < C := by linarith
  have hg := (one_div_pos.mpr hc).trans_le h.le_scale
  let P := (3 * Real.pi / 2) ^ (2 / 3 : ℝ)
  have hp : 1 ≤ P := Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
  have hscale : 1 / C ≤ P / γ ∧ P / γ ≤ P * C := by
    constructor
    · exact (one_div_le_one_div_of_le hg h.scale_le).trans (div_le_div_of_nonneg_right hp hg.le)
    · rw [div_le_iff₀ hg, mul_assoc]
      exact le_mul_of_one_le_right (by linarith) (by
        rw [mul_comm]; exact (div_le_iff₀ hc).mp h.le_scale)
  have hz : root N k ≤ 1 := Real.rpow_le_one (by positivity)
    ((div_le_one (by positivity : (0 : ℝ) < N)).2 (by exact_mod_cast k.isLt.le)) (by norm_num)
  have herror := abs_le.mp (h.abs_sub_le k)
  rw [Real.mul_rpow (by positivity) (by positivity), ← root_sq N k.val,
    ← root_cube N k.val] at herror
  change -_ ≤ _ - P * _ / γ ∧ _ - P * _ / γ ≤ _ at herror
  rw [mul_div_right_comm] at herror
  constructor
  · rw [div_eq_mul_one_div]
    linarith only [herror.1, mul_le_mul_of_nonneg_right hscale.1 (sq_nonneg (root N k))]
  · linarith only [herror.2, mul_le_mul_of_nonneg_right hscale.2 (sq_nonneg (root N k)),
      mul_le_mul_of_nonneg_left hz (mul_nonneg hc.le (sq_nonneg (root N k)))]

/-- A smaller label stays in the quadratic regime even for a distant cell. -/
@[blueprint "lem:edge-root-interior"
  (title := /-- An interior label -/)
  (statement := /-- For $0<r<1$, $q>0$ and $1/N\le q^3$, each cell of \cref{def:edge-label-root} admits $j\le k$ with $z_j\le r$ and $rz_{k+1}\le z_j+q$. -/)
  (proof := /-- Take $j=\lfloor r^3(k+1)\rfloor$ and use \cref{lem:edge-root-cube}. -/)
  (latexEnv := "lemma")]
private theorem exists_inner_label {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hr' : r < 1)
    (hmesh : (N : ℝ)⁻¹ ≤ q ^ 3) (k : Fin N) :
    ∃ j : Fin N, j ≤ k ∧ root N j ≤ r ∧ r * root N (k.val + 1) ≤ root N j + q := by
  have hN : 0 < N := k.pos
  let u := r ^ 3 * (k.val + 1 : ℝ)
  have hu : u < k.val + 1 :=
    mul_lt_of_lt_one_left (by positivity) (pow_lt_one₀ hr.le hr' (by decide))
  have hj : ⌊u⌋₊ < k.val + 1 := Nat.floor_lt (by unfold u; positivity) |>.2 (by push_cast; exact hu)
  let j : Fin N := ⟨⌊u⌋₊, hj.trans_le k.isLt⟩
  have hj₁ : (j : ℝ) ≤ u := Nat.floor_le (by unfold u; positivity)
  have hj₂ : u ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one u).le
  have hz : 0 ≤ root N j := by unfold root; positivity
  refine ⟨j, Nat.le_of_lt_succ hj, (pow_le_pow_iff_left₀ hz hr.le (n := 3) (by decide)).mp ?_,
    (pow_le_pow_iff_left₀ (by unfold root; positivity) (by positivity) (n := 3) (by decide)).mp ?_⟩
  · rw [root_cube, div_le_iff₀ (by positivity)]
    exact hj₁.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast k.isLt) (by positivity))
  · rw [mul_pow, root_cube, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
    calc
      u / N ≤ ((j : ℝ) + 1) / N := by gcongr
      _ ≤ root N j ^ 3 + q ^ 3 := by rw [root_cube, add_div, one_div]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (root N j)) hq.le,
          mul_nonneg hz (sq_nonneg q)]

/-- Monotonicity extends the small-label depth estimate to the whole grid. -/
@[blueprint "lem:edge-root-gap"
  (title := /-- Distance to the next grid point -/)
  (statement := /-- In \cref{def:edge-rigid} let $C\ge1$, $0<r<1$, $2C^2r\le1$, $q>0$, $1/N\le q^3$ and $q^2\le\xi-e-CR$. Then $(q+z_{k+1})^2\le(8+4C)(\xi-V_k)/r^2$ on \cref{def:edge-label-root}. -/)
  (proof := /-- Use the label of \cref{lem:edge-root-interior}. By \cref{lem:edge-root-depth} the cubic error there costs at most half the quadratic term. Use monotonicity in \cref{def:edge-rigid}. -/)
  (latexEnv := "lemma")]
private theorem gap_next (hC : 1 ≤ C) (h : IsEdgeRigid V e γ C R) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hr' : r < 1) (hsmall : 2 * C ^ 2 * r ≤ 1)
    (hmesh : (N : ℝ)⁻¹ ≤ q ^ 3) (hloc : q ^ 2 ≤ ξ - e - C * R) (k : Fin N) :
    (q + root N (k.val + 1)) ^ 2 ≤ (8 + 4 * C) / r ^ 2 * (ξ - V k) := by
  obtain ⟨j, hj, hz, hnext⟩ := exists_inner_label hq hr hr' hmesh k
  have hc : 0 < C := by linarith
  have hnear : C * root N j ≤ 1 / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hz (sq_nonneg C)]
  have hgap : q ^ 2 + root N j ^ 2 / (2 * C) ≤ ξ - V k := by
    have hcost := mul_le_mul_of_nonneg_right hnear (sq_nonneg (root N j))
    rw [one_div, inv_mul_eq_div] at hcost
    have hhalf : root N j ^ 2 / C = 2 * (root N j ^ 2 / (2 * C)) := by ring
    linarith only [hhalf, hcost, (depth_bounds hC h j).1, h.antitone hj, hloc]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow]
  have hsq : (q + root N (k.val + 1)) * r ≤ root N j + 2 * q := by
    nlinarith
  refine (pow_le_pow_left₀ (by unfold root; positivity) hsq 2).trans ?_
  have hq' : q ^ 2 ≤ ξ - V k := by
    exact (le_add_of_nonneg_right (by positivity)).trans hgap
  have hz' : root N j ^ 2 ≤ (ξ - V k) * (2 * C) :=
    (div_le_iff₀ (by positivity)).mp (by linarith [sq_nonneg q])
  linarith only [hq', hz', sq_nonneg (root N j - 2 * q)]

/-! ### Location and moments at general times -/

/-- The first labels alone force a lower bound on the distance above the edge. -/
@[blueprint "lem:edge-saddle-depth-lower"
  (title := /-- Lower bound on the critical point -/)
  (statement := /-- At a critical pair in \cref{def:edge-saddle}, suppose $N>0$, $0<t\le1$, $B>0$, $0<a\le1$, $a(B+3)^2<1$ and $CR\le(at)^2$. If $e-V_k\le Bz_k^2+CR$ on the grid of \cref{def:edge-label-root}, then $(at)^2\le\xi-e-CR$. -/)
  (proof := /-- Otherwise use \cref{lem:edge-root-lower} up to $at$ with distances at most $(B+3)(at)^2$. This contradicts \cref{lem:edge-saddle-second}. -/)
  (latexEnv := "lemma")]
private theorem saddle_lower (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : IsEdgeSaddle V t ξ E) {B a : ℝ} (hB : 0 < B) (ha : 0 < a) (ha' : a ≤ 1)
    (hsmall : a * (B + 3) ^ 2 < 1) (hR : C * R ≤ (a * t) ^ 2)
    (hu : ∀ k : Fin N, e - V k - C * R ≤ B * root N k ^ 2) :
    (a * t) ^ 2 ≤ ξ - e - C * R := by
  by_contra! hlow
  have bound (k : Fin N) (hk : root N k < a * t) : ξ - V k ≤ (B + 3) * (a * t) ^ 2 := by
    have hz : 0 ≤ root N k := by unfold root; positivity
    linarith only [hu k, hlow, hR, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hk.le 2) hB.le]
  have hm := mean_inv_pow_lower hN (fun k ↦ sub_pos.mpr (hs.lt k)) (by positivity)
    ((mul_le_of_le_one_left ht.le ha').trans ht') (by positivity) bound 2
  rw [hs.mean_inv_sq] at hm
  field_simp at hm
  linarith only [hm, hsmall]

/-- The upper bounds on the location and depth give an upper bound on each gap. -/
@[blueprint "lem:edge-gap-upper"
  (title := /-- Upper bound on a gap -/)
  (statement := /-- If $\xi-e\le (L+1)t^2$, $CR\le t^2$ and $e-V_k-CR\le B z_k^2$ with $L,B\ge0$, then $\xi-V_k\le(L+B+2)\max(t^2,z_k^2)$ in \cref{def:edge-label-root}. -/)
  (proof := /-- Bound each power by the maximum. -/)
  (latexEnv := "lemma")]
private theorem gap_upper {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : C * R ≤ t ^ 2)
    (high : ξ - e ≤ (L + 1) * t ^ 2)
    (hu : ∀ k : Fin N, e - V k - C * R ≤ B * root N k ^ 2) (k : Fin N) :
    ξ - V k ≤ (L + B + 2) * max (t ^ 2) (root N k ^ 2) := by
  linarith only [high, hu k, hR, mul_le_mul_of_nonneg_left
    (le_max_left (t ^ 2) (root N k ^ 2)) (show 0 ≤ L + 2 by positivity),
    mul_le_mul_of_nonneg_left (le_max_right (t ^ 2) (root N k ^ 2)) hB]

/-- Retaining the labels up to any scale above the time gives a moment lower bound. -/
@[blueprint "lem:edge-saddle-moment-lower"
  (title := /-- Lower bounds for inverse moments -/)
  (statement := /-- If $N>0$, $0<t\le b\le1$, $A>0$ and $0<d_k\le A\max(t^2,z_k^2)$ on \cref{def:edge-label-root}, then for every natural $p$ the mean of $d_k^{-p}$ is at least $b^3/(Ab^2)^p$. -/)
  (proof := /-- Apply \cref{lem:edge-root-lower} with the gap bound on $z_k<b$. -/)
  (latexEnv := "lemma")]
private theorem mean_inv_pow_lower_of_gap (hN : 0 < N) {d : Fin N → ℝ}
    (hd : ∀ k, 0 < d k) {A b : ℝ} (hA : 0 < A) (ht : 0 < t)
    (hu : ∀ k : Fin N, d k ≤ A * max (t ^ 2) (root N k ^ 2))
    (hb : t ≤ b) (hb' : b ≤ 1) (p : ℕ) :
    b ^ 3 / (A * b ^ 2) ^ p ≤ (N : ℝ)⁻¹ * ∑ k, 1 / d k ^ p := by
  have hb₀ := ht.trans_le hb
  refine mean_inv_pow_lower hN hd hb₀.le hb' (by positivity) (fun k hk ↦ ?_) p
  exact (hu k).trans (mul_le_mul_of_nonneg_left (max_le (pow_le_pow_left₀ ht.le hb 2)
    (pow_le_pow_left₀ (by unfold root; positivity) hk.le 2)) hA.le)

/-- A uniform comparison of all gaps also controls the third inverse moment. -/
@[blueprint "lem:edge-saddle-regular"
  (title := /-- From distances to regularity -/)
  (statement := /-- At a critical pair of \cref{def:edge-saddle} let $N>0$, $0<t\le1$, $A\ge F^3>0$ with $F>0$. If $t^2/A\le d_k$ and $d_k\le F\max(t^2,z_k^2)$ on the grid of \cref{def:edge-label-root}, the pair satisfies \cref{def:regular-saddle}. -/)
  (proof := /-- Keep the first $t^3$ fraction of the labels using \cref{lem:edge-saddle-moment-lower}. -/)
  (latexEnv := "lemma")]
private theorem regular_of_gap (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : IsEdgeSaddle V t ξ E) {A F : ℝ} (hF : 0 < F) (hA : F ^ 3 ≤ A)
    (hl : ∀ k, t ^ 2 / A ≤ ξ - V k)
    (hu : ∀ k : Fin N, ξ - V k ≤ F * max (t ^ 2) (root N k ^ 2)) :
    IsRegularSaddle V t ξ E A := by
  refine ⟨hs, hl, ?_⟩
  have hm := mean_inv_pow_lower_of_gap hN (fun k ↦ sub_pos.mpr (hs.lt k)) hF ht hu
    le_rfl ht' 3
  rw [div_eq_mul_inv (t ^ 3), mul_assoc]
  refine (one_div_le_one_div_of_le (by positivity) hA).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ t ^ 3))
  exact le_of_eq (by field_simp)

/-- At the actual critical point the upper moment bound controls the distance to the edge. -/
@[blueprint "lem:edge-saddle-upper"
  (title := /-- Upper bound on the critical point -/)
  (statement := /-- Assume \cref{def:edge-rigid,def:edge-saddle} with $C\ge1$, $N,t>0$, $0<a\le1$, $0<r<1$, $2C^2r\le1$, $1/N\le(at)^3$ and $CR\le(at)^2\le\xi-e-CR$. Set $K=(8+4C)/r^2$. Then $\xi-e\le(9K^4+1)t^2$, the mean inverse gap is at most $3K$ and $(at)^2+z_k^2\le K(\xi-V_k)$ on \cref{def:edge-label-root}. -/)
  (proof := /-- Put $q=\sqrt{\xi-e-CR}\ge at$. Apply \cref{lem:edge-root-gap,lem:edge-root-upper,lem:edge-saddle-second} to obtain $q\le3K^2t$ and the first moment bound. -/)
  (latexEnv := "lemma")]
private theorem saddle_upper (hC : 1 ≤ C) (hN : 0 < N) (ht : 0 < t)
    (hs : IsEdgeSaddle V t ξ E) (h : IsEdgeRigid V e γ C R) {a r : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hr : 0 < r) (hr' : r < 1) (hsmall : 2 * C ^ 2 * r ≤ 1)
    (hmesh : (N : ℝ)⁻¹ ≤ (a * t) ^ 3) (hR : C * R ≤ (a * t) ^ 2)
    (low : (a * t) ^ 2 ≤ ξ - e - C * R) :
    let K := (8 + 4 * C) / r ^ 2
    ξ - e ≤ ((3 * K ^ 2) ^ 2 + 1) * t ^ 2 ∧ (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ≤ 3 * K ∧
      ∀ k : Fin N, (a * t) ^ 2 + root N k ^ 2 ≤ K * (ξ - V k) := by
  intro K
  have hc : 0 < C := by linarith
  have hK : 0 < K := by unfold K; positivity
  let q := √(ξ - e - C * R)
  have hq : q ^ 2 = ξ - e - C * R := Real.sq_sqrt ((sq_nonneg _).trans low)
  have haq : a * t ≤ q :=
    (sq_le_sq₀ (by positivity) (by unfold q; positivity)).mp (low.trans hq.ge)
  have hq₀ := (mul_pos ha ht).trans_le haq
  have hg := gap_next hC h hq₀ hr hr' hsmall
    (hmesh.trans (pow_le_pow_left₀ (by positivity) haq 3)) hq.le
  obtain ⟨hm, hm₂⟩ := mean_inv_upper hN (fun k ↦ sub_pos.mpr (hs.lt k)) hq₀ hK hg
  rw [hs.mean_inv_sq, div_le_div_iff₀ ht hq₀, one_mul] at hm₂
  refine ⟨?_, hm, fun k ↦ ?_⟩
  · have hR' := hR.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left ht.le ha') 2)
    linarith only [hq, hR', pow_le_pow_left₀ hq₀.le hm₂ 2]
  · have hz : 0 ≤ root N k := by unfold root; positivity
    have hstep : root N k ≤ root N (k.val + 1) := by unfold root; gcongr; norm_num
    exact le_trans (by nlinarith [mul_nonneg hq₀.le (hz.trans hstep)]) (hg k)

/-- Choose constants independently of the time, tolerance and dimension. -/
@[blueprint "lem:edge-saddle-general"
  (title := /-- Critical pair at general times -/)
  (statement := /-- For $C\ge1$ there are $a>0$ and $A\ge1$ such that for $N>0$, $0<t\le1$, $1/N\le(at)^3$ and $0\le CR\le(at)^2$, a critical pair of a rigid spectrum as in \cref{def:edge-saddle,def:edge-rigid} satisfies \cref{def:regular-saddle}, $t^2/A\le\xi-e\le At^2$, mean inverse gap at most $A$, $d_k\le A\max(t^2,z_k^2)$ and $z_k^2\le A d_k$ on \cref{def:edge-label-root}. -/)
  (proof := /-- Use \cref{lem:edge-root-depth,lem:edge-saddle-depth-lower} and then \cref{lem:edge-saddle-upper}. Conclude by \cref{lem:edge-gap-upper,lem:edge-saddle-regular}. -/)
  (latexEnv := "lemma")]
private theorem exists_general_bounds (C : ℝ) (hC : 1 ≤ C) :
    ∃ a A : ℝ, 0 < a ∧ 1 ≤ A ∧ ∀ {N : ℕ} {V : Fin N → ℝ} {e γ R t ξ E : ℝ},
      0 < N → 0 < t → t ≤ 1 → (N : ℝ)⁻¹ ≤ (a * t) ^ 3 → 0 ≤ C * R → C * R ≤ (a * t) ^ 2 →
      IsEdgeRigid V e γ C R → IsEdgeSaddle V t ξ E →
      IsRegularSaddle V t ξ E A ∧ t ^ 2 / A ≤ ξ - e ∧ ξ - e ≤ A * t ^ 2 ∧
      (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ≤ A ∧
      (∀ k : Fin N, ξ - V k ≤ A * max (t ^ 2) (root N k ^ 2)) ∧
      ∀ k : Fin N, root N k ^ 2 ≤ A * (ξ - V k) := by
  let B := (3 * Real.pi / 2) ^ (2 / 3 : ℝ) * C + C
  let a := 1 / (B + 4) ^ 2
  let r := 1 / (2 * C ^ 2)
  let K := (8 + 4 * C) / r ^ 2
  let F := (3 * K ^ 2) ^ 2 + B + 2
  have hc : 0 < C := by linarith
  have hB : 0 < B := by unfold B; positivity
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < r := by unfold r; positivity
  have hK : 0 < K := by unfold K; positivity
  have hF : 1 ≤ F := by unfold F; nlinarith [sq_nonneg (3 * K ^ 2)]
  have ha' : a ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have hsmall : a * (B + 3) ^ 2 < 1 := by
    unfold a
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  let A := F ^ 3 + (K + 1) / a ^ 2 + 3 * K
  have hA : F ^ 3 ≤ A := by
    unfold A
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hFA := (le_self_pow₀ hF (by decide : 3 ≠ 0)).trans hA
  refine ⟨a, A, ha, hF.trans hFA, ?_⟩
  intro N V e γ R t ξ E hN ht ht' hmesh hR₀ hR h hs
  have hu (k : Fin N) : e - V k - C * R ≤ B * root N k ^ 2 := (depth_bounds hC h k).2
  have low := saddle_lower hN ht ht' hs hB ha ha' hsmall hR hu
  obtain ⟨high, hm, hlabel⟩ := saddle_upper hC hN ht hs h ha ha' hr
    ((div_lt_one (by positivity)).2 (by nlinarith)) (by unfold r; field_simp; exact le_rfl)
    hmesh hR low
  have hR' := hR.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left ht.le ha') 2)
  have hKA : K + 1 ≤ A * a ^ 2 := (div_le_iff₀ (by positivity)).mp (by
    unfold A; linarith [show 0 ≤ F ^ 3 by positivity])
  have hA₀ : 0 < A := lt_of_lt_of_le zero_lt_one (hF.trans hFA)
  have hd := gap_upper (sq_nonneg _) hB.le hR' high hu
  refine ⟨regular_of_gap hN ht ht' hs (by linarith : 0 < F) hA ?_ hd, ?_, high.trans ?_,
    hm.trans ?_, fun k ↦ (hd k).trans (mul_le_mul_of_nonneg_right hFA
      (le_max_of_le_left (sq_nonneg _))), fun k ↦ ?_⟩
  · intro k
    rw [div_le_iff₀ hA₀]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [hlabel k, sq_nonneg (root N k),
      mul_le_mul_of_nonneg_right hKA (sub_pos.mpr (hs.lt k)).le, hs.lt k]
  · rw [div_le_iff₀ hA₀]
    linarith only [mul_le_mul_of_nonneg_left low hA₀.le, mul_nonneg hA₀.le hR₀,
      mul_le_mul_of_nonneg_right (show 1 ≤ A * a ^ 2 by linarith) (sq_nonneg t)]
  · exact mul_le_mul_of_nonneg_right (le_trans (by unfold F; linarith : _ ≤ F) hFA) (sq_nonneg t)
  · unfold A
    linarith [show 0 ≤ F ^ 3 by positivity, show 0 ≤ (K + 1) / a ^ 2 by positivity]
  · have hK' : K ≤ A := by
      linarith only [hKA, mul_le_of_le_one_right hA₀.le (pow_le_one₀ (n := 2) ha.le ha')]
    exact (le_add_of_nonneg_left (sq_nonneg (a * t))).trans ((hlabel k).trans
      (mul_le_mul_of_nonneg_right hK' (sub_pos.mpr (hs.lt k)).le))

/-! ### The velocity of the spectrum -/

/-- Rigidity at a common centre and scale persists on the segment. -/
-- leanbrowse: supporting = convexity of rigidity
@[blueprint "lem:edge-rigid-segment"
  (title := /-- Rigidity of the segment -/)
  (statement := /-- If two spectra satisfy \cref{def:edge-rigid} with the same data, so does their convex combination. -/)
  (proof := /-- Take convex combinations in the ordering and in both bounds of \cref{def:edge-rigid}. -/)
  (latexEnv := "lemma")]
theorem IsEdgeRigid.segment (h : IsEdgeRigid V e γ C R) (h' : IsEdgeRigid V' e γ C R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsEdgeRigid (fun k ↦ (1 - s) * V k + s * V' k) e γ C R := by
  have hs' := sub_nonneg.mpr hs.2
  refine ⟨fun _ _ hij ↦ add_le_add (mul_le_mul_of_nonneg_left (h.antitone hij) hs')
    (mul_le_mul_of_nonneg_left (h'.antitone hij) hs.1), h.le_scale, h.scale_le, fun k ↦ ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (h.abs_sub_le k)
  obtain ⟨hl', hu'⟩ := abs_le.mp (h'.abs_sub_le k)
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hs', mul_le_mul_of_nonneg_left hl' hs.1]
  · linarith only [mul_le_mul_of_nonneg_left hu hs', mul_le_mul_of_nonneg_left hu' hs.1]

/-- The critical equation and minimum gap bound all higher inverse moments. -/
-- leanbrowse: supporting = higher inverse moments
@[blueprint "lem:edge-saddle-moment-upper"
  (title := /-- Higher inverse moments -/)
  (statement := /-- For a regular pair of \cref{def:regular-saddle} with $t,A>0$, the mean of $d_k^{-p-2}$ is at most $(A/t^2)^p/t$ for every natural $p$. -/)
  (proof := /-- Bound $p$ factors by the gap in \cref{def:regular-saddle} and use \cref{lem:edge-saddle-second}. -/)
  (latexEnv := "lemma")]
theorem IsRegularSaddle.mean_inv_pow_le {A : ℝ} (h : IsRegularSaddle V t ξ E A)
    (ht : 0 < t) (hA : 0 < A) (p : ℕ) :
    (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ^ (p + 2) ≤ (A / t ^ 2) ^ p / t := by
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ k, (A / t ^ 2) ^ p * (1 / (ξ - V k) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ ?_) (by positivity)
      have hd := sub_pos.mpr (h.lt k)
      have hg : 1 / (ξ - V k) ≤ A / t ^ 2 := by
        rw [div_le_div_iff₀ hd (by positivity), one_mul, mul_comm A]
        exact (div_le_iff₀ hA).mp (h.gap k)
      rw [pow_add, div_mul_eq_div_div, mul_one_div, ← one_pow p, ← div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg p) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, mul_left_comm, h.toIsEdgeSaddle.mean_inv_sq, mul_one_div]

/-- Cancellation of the common quantile bounds the squared velocity at one label. -/
@[blueprint "lem:edge-rigid-velocity"
  (title := /-- Velocity at one label -/)
  (statement := /-- For two spectra with identical data in \cref{def:edge-rigid}, if $u=k/N$, $d>0$ and $u^2\le A^3d^3$, then $(V'_k-V_k)^2/d^4\le8C^2(A^3/d+R^2/d^4)$. -/)
  (proof := /-- Subtract the expansions in \cref{def:edge-rigid} and use $(u+R)^2\le 2(u^2+R^2)$. -/)
  (latexEnv := "lemma")]
private theorem velocity_sq_le (h : IsEdgeRigid V e γ C R) (h' : IsEdgeRigid V' e γ C R)
    (k : Fin N) {d A : ℝ} (hd : 0 < d) (hk : ((k : ℝ) / N) ^ 2 ≤ A ^ 3 * d ^ 3) :
    (V' k - V k) ^ 2 / d ^ 4 ≤ 8 * C ^ 2 * (A ^ 3 * (1 / d) + R ^ 2 * (1 / d ^ 4)) := by
  have hdiff : |V' k - V k| ≤ 2 * C * ((k : ℝ) / N + R) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.abs_sub_le k), abs_le.mp (h'.abs_sub_le k)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs] at hsq
  have hu : ((k : ℝ) / N + R) ^ 2 ≤ 2 * (A ^ 3 * d ^ 3 + R ^ 2) := by
    linarith only [hk, sq_nonneg ((k : ℝ) / N - R)]
  field_simp
  linarith only [hsq, mul_le_mul_of_nonneg_left hu (sq_nonneg C)]

/-- Average the two parts of the velocity bound before specialising the scales. -/
@[blueprint "lem:edge-saddle-velocity"
  (title := /-- Weighted mean squared velocity -/)
  (statement := /-- Suppose the endpoints share all data of \cref{def:edge-rigid}, and a spectrum has a regular pair as in \cref{def:regular-saddle} with $t,A>0$, mean inverse gap at most $A$ and $(k/N)^2\le A^3d_k^3$. Then the mean of $(V'_k-V_k)^2/d_k^4$ is at most $8C^2(A^4+R^2A^2/t^5)$. -/)
  (proof := /-- Sum \cref{lem:edge-rigid-velocity} and apply \cref{lem:edge-saddle-moment-upper}. -/)
  (latexEnv := "lemma")]
private theorem mean_velocity_sq_le {W : Fin N → ℝ} {A : ℝ}
    (h : IsEdgeRigid V e γ C R) (h' : IsEdgeRigid V' e γ C R)
    (hs : IsRegularSaddle W t ξ E A) (ht : 0 < t) (hA : 0 < A)
    (hm : (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - W k) ≤ A)
    (hz : ∀ k : Fin N, ((k : ℝ) / N) ^ 2 ≤ A ^ 3 * (ξ - W k) ^ 3) :
    (N : ℝ)⁻¹ * ∑ k, (V' k - V k) ^ 2 / (ξ - W k) ^ 4 ≤
      8 * C ^ 2 * (A ^ 4 + R ^ 2 * (A ^ 2 / t ^ 5)) := by
  have hfour : (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - W k) ^ 4 ≤ A ^ 2 / t ^ 5 :=
    (hs.mean_inv_pow_le ht hA 2).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun k _ ↦
    velocity_sq_le h h' k (sub_pos.mpr (hs.lt k)) (hz k)) (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_left_comm (N : ℝ)⁻¹, mul_add (N : ℝ)⁻¹, mul_left_comm (N : ℝ)⁻¹,
    mul_left_comm (N : ℝ)⁻¹ (R ^ 2), pow_succ A 3]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left hfour (sq_nonneg R))) (by positivity)

/-! ### The edge scales -/

/-- At the chosen times both the mesh and the tolerance fit under the critical scale. -/
@[blueprint "lem:edge-saddle-scales"
  (title := /-- Mesh and tolerance at the edge -/)
  (statement := /-- For real $C$, positive $\kappa,a$ and large $N$, the times in \cref{def:edge-time} satisfy $0<t\le1$, $1/N\le(at)^3$ and $CR\le(at)^2$ with \cref{def:edge-tolerance}. -/)
  (proof := /-- Compare powers by \cref{lem:smaller-power-negligible}. The two strict margins are $1/10$ and $199/3000$. -/)
  (latexEnv := "lemma")]
private theorem eventually_saddle_scales (C : ℝ) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ t, IsEdgeTime N κ t →
      0 < t ∧ t ≤ 1 ∧ (N : ℝ)⁻¹ ≤ (a * t) ^ 3 ∧ C * edgeTolerance N ≤ (a * t) ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-3 : ℝ) / 10 < 0) κ),
    tendsto_natCast_atTop_atTop.eventually (Real.eventually_mul_rpow_le
      (by norm_num : (-1 : ℝ) < -3 / 10 * 3) ((κ / a) ^ 3)),
    tendsto_natCast_atTop_atTop.eventually (Real.eventually_mul_rpow_le
      (by norm_num : (-1999 : ℝ) / 3000 < -3 / 10 * 2) ((κ / a) ^ 2 * C))]
    with N hN ht' hmesh hR
  refine ⟨hN, fun t h ↦ ?_⟩
  have ht : 0 < t := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) h.1) hκ.le
  rw [Real.rpow_zero] at ht'
  have hbase : (N : ℝ) ^ (-3 / 10 : ℝ) ≤ κ / a * (a * t) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
    exact h.1
  refine ⟨ht, h.2.trans ht', ?_, ?_⟩
  · rw [Real.rpow_neg_one, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_mul_natCast
      (by positivity)] at hmesh
    have hm := hmesh.trans (pow_le_pow_left₀ (by positivity) hbase 3)
    rw [mul_pow (κ / a)] at hm
    exact le_of_mul_le_mul_left hm (by positivity)
  · rw [mul_assoc, show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_mul_natCast
      (by positivity)] at hR
    have hr := hR.trans (pow_le_pow_left₀ (by positivity) hbase 2)
    rw [mul_pow (κ / a)] at hr
    exact le_of_mul_le_mul_left hr (by positivity)

/-- **Location and inverse moments for one rigid spectrum.** The same constant works for
every critical pair and every admissible time. -/
@[blueprint "thm:edge-saddle-bounds"
  (title := /-- Location for a rigid spectrum -/)
  (statement := /-- For $C,\kappa\ge1$ there is $A\ge1$ such that at large $N$ every critical pair of \cref{def:edge-saddle} for \cref{def:edge-rigid,def:edge-tolerance,def:edge-time} satisfies \cref{def:regular-saddle}, $t^2/A\le\xi-e\le At^2$, mean inverse distance in $[1/A,A]$, for every natural $p$ mean inverse $p$th power at least $t^3/(At^2)^p$, $d_k\le A\max(t^2,(k/N)^{2/3})$ and $(k/N)^2\le A^3(\xi-V_k)^3$. -/)
  (proof := /-- Apply \cref{lem:edge-saddle-general,lem:edge-saddle-scales} and use \cref{lem:edge-saddle-moment-lower} at $1$ and $t$. Convert the grid coordinate by \cref{lem:edge-root-cube,lem:edge-root-square}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_saddle_bounds (C κ : ℝ) (hC : 1 ≤ C) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} {V : Fin N → ℝ} {e γ t ξ E : ℝ},
      N₀ ≤ N → IsEdgeTime N κ t → IsEdgeRigid V e γ C (edgeTolerance N) →
      IsEdgeSaddle V t ξ E → IsRegularSaddle V t ξ E A ∧
      t ^ 2 / A ≤ ξ - e ∧ ξ - e ≤ A * t ^ 2 ∧
      1 / A ≤ (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ∧ (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ≤ A ∧
      (∀ p : ℕ, t ^ 3 / (A * t ^ 2) ^ p ≤ (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ^ p) ∧
      (∀ k : Fin N, ξ - V k ≤ A * max (t ^ 2) (((k : ℝ) / N) ^ (2 / 3 : ℝ))) ∧
      ∀ k : Fin N, ((k : ℝ) / N) ^ 2 ≤ A ^ 3 * (ξ - V k) ^ 3 := by
  obtain ⟨a, A, ha, hA, bound⟩ := exists_general_bounds C hC
  have hc : 0 < C := by linarith
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (eventually_saddle_scales C (by linarith : 0 < κ) ha)
  refine ⟨A, hA, N₀, ?_⟩
  intro N V e γ t ξ E hN time h hs
  obtain ⟨ht, ht', hmesh, hR⟩ := (h₀ N hN).2 t time
  obtain ⟨reg, hl, hu, hm, hd, hz⟩ := bound (h₀ N hN).1 ht ht' hmesh
    (by unfold edgeTolerance; positivity) hR h hs
  have lower (b : ℝ) := mean_inv_pow_lower_of_gap (b := b) (h₀ N hN).1
    (fun k ↦ sub_pos.mpr (hs.lt k)) (by linarith : 0 < A) ht hd
  refine ⟨reg, hl, hu, ?_, hm, lower t le_rfl ht', fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa using lower 1 ht' le_rfl 1
  · rw [← root_sq]
    exact hd k
  rw [← root_cube N k.val, ← mul_pow, ← pow_mul, mul_comm 3 2, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (hz k) 3

/-- At the chosen scales the tolerance contributes the power in the velocity estimate. -/
@[blueprint "lem:edge-saddle-rate"
  (title := /-- Power of the velocity bound -/)
  (statement := /-- For $\kappa,t>0$, $N>0$ and \cref{def:edge-time,def:edge-tolerance}, we have $8C^2(A^4+R^2A^2/t^5)\le8C^2(A^4+\kappa^5A^2)N^{502/3000}$. -/)
  (proof := /-- Use the lower time bound in \cref{def:edge-time}. The exponent is twice the exponent of \cref{def:edge-tolerance} minus five times the time exponent. -/)
  (latexEnv := "lemma")]
private theorem velocity_rate (C A : ℝ) {κ : ℝ} (hκ : 0 < κ) (hN : 0 < N)
    (ht : 0 < t) (time : IsEdgeTime N κ t) :
    8 * C ^ 2 * (A ^ 4 + edgeTolerance N ^ 2 * (A ^ 2 / t ^ 5)) ≤
      8 * C ^ 2 * (A ^ 4 + κ ^ 5 * A ^ 2) * (N : ℝ) ^ (502 / 3000 : ℝ) := by
  have hn : (0 : ℝ) < N := by positivity
  have hpow : edgeTolerance N ^ 2 / ((N : ℝ) ^ (-3 / 10 : ℝ)) ^ 5 =
      (N : ℝ) ^ (502 / 3000 : ℝ) := by
    unfold edgeTolerance
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn]
    norm_num
  have hlarge : 1 ≤ (N : ℝ) ^ (502 / 3000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  rw [mul_assoc (8 * C ^ 2), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (le_mul_of_one_le_right (by positivity) hlarge) ?_
  rw [← hpow]
  calc
    _ = κ ^ 5 * A ^ 2 * (edgeTolerance N ^ 2 / (κ * t) ^ 5) := by field_simp
    _ ≤ _ := by
      have := time.1
      gcongr

/-- **Regularity along the segment.** The moving critical value has the prescribed
derivative, and the weighted squared velocity is bounded uniformly on the closed segment. -/
@[blueprint "thm:edge-regular-segment"
  (title := /-- Uniform estimates on a segment -/)
  (statement := /-- For $C,\kappa\ge1$, large $N$, times of \cref{def:edge-time} and endpoints with common data in \cref{def:edge-rigid,def:edge-tolerance}, the segment admits a continuous critical point with \cref{def:regular-saddle} uniformly in the parameter. The derivative of the value is \cref{def:edge-drift} and the mean squared velocity weighted by inverse fourth gaps is at most $AN^{502/3000}$ for a common constant $A\ge1$. -/)
  (proof := /-- Compose the selectors of \cref{thm:edge-saddle-lipschitz} with the line and use \cref{thm:edge-saddle-derivative}. Apply \cref{lem:edge-rigid-segment,thm:edge-saddle-bounds} and combine \cref{lem:edge-saddle-velocity,lem:edge-saddle-rate}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_regularSaddle_segment (C κ : ℝ) (hC : 1 ≤ C) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {e γ t : ℝ},
      N₀ ≤ N → IsEdgeTime N κ t → IsEdgeRigid V e γ C (edgeTolerance N) →
      IsEdgeRigid V' e γ C (edgeTolerance N) →
      let W := fun s : ℝ ↦ fun k ↦ (1 - s) * V k + s * V' k
      ∃ ξ E : ℝ → ℝ, ContinuousOn ξ (Set.Icc 0 1) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, IsRegularSaddle (W s) t (ξ s) (E s) A ∧
          HasDerivAt E (edgeDrift (W s) (V' - V) t (ξ s)) s ∧
          (N : ℝ)⁻¹ * ∑ k, (V' k - V k) ^ 2 / (ξ s - W s k) ^ 4 ≤
            A * (N : ℝ) ^ (502 / 3000 : ℝ) := by
  obtain ⟨B, hB, N₀, bound⟩ := exists_forall_saddle_bounds C κ hC hκ
  let A := max B (8 * C ^ 2 * (B ^ 4 + κ ^ 5 * B ^ 2))
  have hBA : B ≤ A := le_max_left _ _
  refine ⟨A, hB.trans hBA, max 1 N₀, ?_⟩
  intro N V V' e γ t hN time h h' W
  have hn : 0 < N := (le_max_left 1 N₀).trans hN
  have hk : 0 < κ := by linarith
  have ht : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) time.1) hk.le
  obtain ⟨ξ, E, hξ, _, hs⟩ := exists_edgeSaddle_lipschitz hn ht
  have hcont : Continuous (fun s ↦ ξ (W s)) := hξ.continuous.comp (by unfold W; fun_prop)
  have hpair (s : ℝ) : IsEdgeSaddle (W s) t (ξ (W s)) (E (W s)) := (hs (W s)).1
  have hline (s u : ℝ) (k : Fin N) : W u k - W s k = (u - s) * (V' - V) k := by
    simp only [W, Pi.sub_apply]
    ring
  refine ⟨fun s ↦ ξ (W s), fun s ↦ E (W s), hcont.continuousOn, fun s hseg ↦ ?_⟩
  obtain ⟨reg, _, _, _, hm, _, _, hz⟩ := bound ((le_max_right _ _).trans hN) time
    (h.segment h' hseg) (hpair s)
  have hB₀ : 0 < B := by linarith
  refine ⟨⟨hpair s, fun k ↦ ?_, ?_⟩, hasDerivAt_saddleValue hpair hline hcont s, ?_⟩
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) hB₀ hBA).trans (reg.gap k)
  · exact (one_div_le_one_div_of_le hB₀ hBA).trans reg.third
  · exact (mean_velocity_sq_le h h' reg ht hB₀ hm hz).trans
      ((velocity_rate C B hk hn ht time).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end RandomMatrix

end
