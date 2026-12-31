/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.MetricSpace.Holder

import Architect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The Kolmogorov–Chentsov theorem on the half-line

* `ProbabilityTheory.IsAEKolmogorovProcess.exists_continuous_modification` gives a single
  modification whose paths are locally Hölder for every positive order below $(q-1)/p$.

Mathlib is expected to receive the general theorem for index spaces with covering number
bounds. On the half-line a direct proof suffices. At level $n$ there are $T2^n$ adjacent
increments before time $T$. Markov's inequality and Borel–Cantelli bound them simultaneously
at all sufficiently fine levels. Rounding down a time at successive levels costs at most
one such increment, so the rounded paths have limits with a geometric error bound.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E] {P : Measure Ω}
  {X : ℝ≥0 → Ω → E} {p q a : ℝ} {M : ℝ≥0}

/-! ### The cost of a grid level -/

/-- The spacing of consecutive points at level `n`. -/
@[blueprint "def:dyadic-mesh"
  (title := /-- Dyadic mesh -/)
  (statement := /-- Write $d_n=2^{-n}$. -/)]
private noncomputable def mesh (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n

/-- Borel–Cantelli controls a row of at most `T * 2 ^ n` short increments at each level. -/
@[blueprint "lem:dyadic-increments"
  (title := /-- Short increments on a grid -/)
  (statement := /-- Suppose $\mathbb E d(X_s,X_t)^p\le M|s-t|^q$ with $p,q>0$ and $a<(q-1)/p$. For each $n$ take $T2^n$ pairs of times at distance at most $d_n$ from \cref{def:dyadic-mesh}. Almost surely for all sufficiently large $n$ every corresponding increment has size at most $d_n^a$. -/)
  (proof := /-- Markov's inequality and the union bound give a failure probability at most $TM2^{-n(q-ap-1)}$. Sum over $n$ and apply Borel--Cantelli. -/)
  (latexEnv := "lemma")]
private theorem ae_eventually_increments (hX : IsAEKolmogorovProcess X P p q M)
    (haq : a < (q - 1) / p) (T : ℕ) (s t : ℕ → ℕ → ℝ≥0)
    (hst : ∀ n k, edist (s n k) (t n k) ≤ mesh n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k < T * 2 ^ n,
      edist (X (s n k) ω) (X (t n k) ω) ≤ (mesh n : ℝ≥0∞) ^ a := by
  let bad (n k : ℕ) := {ω | (mesh n : ℝ≥0∞) ^ (a * p) ≤
    edist (X (s n k) ω) (X (t n k) ω) ^ p}
  have hbad (n k : ℕ) : P (bad n k) ≤ M * (mesh n : ℝ≥0∞) ^ (q - a * p) := by
    have hd : (mesh n : ℝ≥0∞) ≠ 0 := by unfold mesh; positivity
    rw [ENNReal.rpow_sub _ _ hd ENNReal.coe_ne_top, ← mul_div_assoc]
    refine (meas_ge_le_lintegral_div (hX.aemeasurable_edist.pow_const p)
      (by positivity) (by finiteness)).trans (ENNReal.div_le_div_right ?_ _)
    exact (hX.kolmogorovCondition _ _).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hst n k) hX.q_pos.le) _)
  let row n := ⋃ k ∈ Finset.range (T * 2 ^ n), bad n k
  have he : 0 < q - a * p - 1 := by linarith [(lt_div_iff₀ hX.p_pos).1 haq]
  have hrow (n : ℕ) : P (row n) ≤ T * M * ((2⁻¹ : ℝ≥0∞) ^ (q - a * p - 1)) ^ n := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hbad n k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.rpow_mul_natCast,
      mul_comm (q - a * p - 1), ENNReal.rpow_natCast_mul]
    have hd : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 :=
      pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by finiteness))
    rw [ENNReal.rpow_sub _ _ hd (by finiteness), ENNReal.rpow_one, div_eq_mul_inv]
    simp only [mesh, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.inv_pow,
      inv_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ac_rfl)
  have hsum : (∑' n, P (row n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hrow)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    finiteness [(tsub_pos_iff_lt.2 (ENNReal.rpow_lt_one
      (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num) he)).ne']
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn k hk
  by_contra! h
  apply hn
  refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
  exact (ENNReal.rpow_mul _ _ _).le.trans (ENNReal.rpow_le_rpow h.le hX.p_pos.le)

/-! ### Rounding down -/

/-- The last grid point at or before a given time. -/
@[blueprint "def:dyadic-left"
  (title := /-- Left endpoint -/)
  (statement := /-- Put $u_n(t)=d_n\lfloor t/d_n\rfloor$ with $d_n$ as in \cref{def:dyadic-mesh}. -/)]
private noncomputable def leftPoint (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ⌊t / mesh n⌋₊ * mesh n

/-- Each time lies in the half-open interval starting at its left endpoint. -/
@[blueprint "lem:dyadic-cell"
  (title := /-- The interval containing a time -/)
  (statement := /-- For \cref{def:dyadic-left}, $u_n(t)\le t<u_n(t)+d_n$. -/)
  (proof := /-- Multiply the floor inequalities by the positive spacing. -/)
  (latexEnv := "lemma")]
private theorem leftPoint_bounds (n : ℕ) (t : ℝ≥0) :
    leftPoint n t ≤ t ∧ t < leftPoint n t + mesh n := by
  have hd : 0 < mesh n := by unfold mesh; positivity
  exact ⟨(le_div_iff₀ hd).1 (Nat.floor_le zero_le),
    by simpa only [leftPoint, add_mul, one_mul] using
      (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (t / mesh n))⟩

/-- Two points on the grid less than two steps apart are equal or adjacent. -/
@[blueprint "lem:dyadic-adjacent"
  (title := /-- Adjacent grid points -/)
  (statement := /-- If successive increments before $T$ at level $n$ are bounded by $b$, the same bound holds between grid points in $[0,T)$ less than $2d_n$ apart, with notation from \cref{def:dyadic-mesh}. -/)
  (proof := /-- The integer indices differ by at most one. -/)
  (latexEnv := "lemma")]
private theorem edist_grid_le {f : ℝ≥0 → E} {n T : ℕ} {b : ℝ≥0∞}
    (h : ∀ k < T * 2 ^ n, edist (f (k * mesh n)) (f ((k + 1 : ℕ) * mesh n)) ≤ b)
    (i j : ℕ) (hi : i * mesh n < T) (hj : j * mesh n < T)
    (hij : i * mesh n < j * mesh n + 2 * mesh n)
    (hji : j * mesh n < i * mesh n + 2 * mesh n) :
    edist (f (i * mesh n)) (f (j * mesh n)) ≤ b := by
  wlog hle : i ≤ j generalizing i j
  · rw [edist_comm]
    exact this j i hj hi hji hij (le_of_not_ge hle)
  have hd : 0 < mesh n := by unfold mesh; positivity
  have hlt : j < i + 2 := by
    rw [← add_mul] at hji
    exact_mod_cast (mul_lt_mul_iff_left₀ hd).1 hji
  rcases show j = i ∨ j = i + 1 by omega with rfl | rfl
  · simp
  apply h
  rw [mesh, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hi
  exact_mod_cast hi

/-- The oscillation at one level and the change to the next level cost one increment each. -/
@[blueprint "lem:dyadic-rounding"
  (title := /-- Comparing rounded times -/)
  (statement := /-- If adjacent increments at each level $n\ge N$ up to $T$ are bounded by $r^n$, $r<1$, then for $s,t<T$ with $|s-t|\le d_n$, the values at $u_n(s),u_n(t)$ differ by at most $r^n$. So do those at $u_n(t),u_{n+1}(t)$. -/)
  (proof := /-- Use \cref{lem:dyadic-cell,lem:dyadic-adjacent}. On the finer grid the old endpoint has an even index. -/)
  (latexEnv := "lemma")]
private theorem rounded_bounds {f : ℝ≥0 → E} {N T : ℕ} {r : ℝ≥0∞} (hr : r < 1)
    (h : ∀ n ≥ N, ∀ k < T * 2 ^ n,
      edist (f (k * mesh n)) (f ((k + 1 : ℕ) * mesh n)) ≤ r ^ n)
    (n : ℕ) (hn : N ≤ n) (t : ℝ≥0) (ht : t < T) :
    edist (f (leftPoint n t)) (f (leftPoint (n + 1) t)) ≤ r ^ n ∧
    ∀ s : ℝ≥0, s < T → nnDist s t ≤ mesh n →
      edist (f (leftPoint n s)) (f (leftPoint n t)) ≤ r ^ n := by
  obtain ⟨ht₁, ht₂⟩ := leftPoint_bounds n t
  constructor
  · have hd : 2 * mesh (n + 1) = mesh n := by
      rw [mesh, mesh, pow_succ', ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    have he : leftPoint n t = ↑(⌊t / mesh n⌋₊ * 2) * mesh (n + 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, hd, leftPoint]
    obtain ⟨hu, hv⟩ := leftPoint_bounds (n + 1) t
    refine le_trans ?_ (show r ^ (n + 1) ≤ r ^ n by
      rw [pow_succ]; exact mul_le_of_le_one_right zero_le hr.le)
    rw [he] at ht₁ ht₂ ⊢
    apply edist_grid_le (h (n + 1) (by omega)) _ _ (ht₁.trans_lt ht) (hu.trans_lt ht)
    · exact ht₁.trans_lt (hv.trans_le (by rw [two_mul]; exact add_le_add le_rfl le_add_self))
    · rw [hd]
      exact hu.trans_lt ht₂
  · intro s hs hst
    obtain ⟨hs₁, hs₂⟩ := leftPoint_bounds n s
    have hdist : s ≤ t + mesh n ∧ t ≤ s + mesh n := by
      rw [← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq, abs_le] at hst
      rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe (r₁ := t), NNReal.coe_add, NNReal.coe_add]
      constructor <;> linarith
    apply edist_grid_le (h n hn) _ _ (hs₁.trans_lt hs) (ht₁.trans_lt ht)
    · rw [two_mul, ← add_assoc]
      exact (hs₁.trans hdist.1).trans_lt (add_lt_add_left ht₂ _)
    · rw [two_mul, ← add_assoc]
      exact (ht₁.trans hdist.2).trans_lt (add_lt_add_left hs₂ _)

/-! ### Limits along the grids -/

/-- An eventual geometric bound gives convergence and a bound on every sufficiently late tail. -/
@[blueprint "lem:geometric-tail"
  (title := /-- Geometric tail estimate -/)
  (statement := /-- In a complete extended metric space, if $d(x_n,x_{n+1})\le r^n$ for $n\ge N$ with $0\le r<1$, then $x_n$ converges and $d(x_n,\lim x_k)\le r^n/(1-r)$ for $n\ge N$. -/)
  (proof := /-- Start the geometric series at $n$. -/)
  (latexEnv := "lemma")]
private theorem geometric_tail [CompleteSpace E] [Nonempty E] {u : ℕ → E}
    {r : ℝ≥0∞} (hr : r < 1) {n : ℕ}
    (hu : ∀ k ≥ n, edist (u k) (u (k + 1)) ≤ r ^ k) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      edist (u n) (limUnder atTop u) ≤ r ^ n / (1 - r) := by
  have h (k : ℕ) : edist (u (k + n)) (u (k + 1 + n)) ≤ r ^ n * r ^ k := by
    rw [show k + 1 + n = k + n + 1 by omega, mul_comm, ← pow_add]
    exact hu _ (by omega)
  have hc := cauchySeq_of_edist_le_geometric r (r ^ n) hr
    (ENNReal.pow_ne_top (ne_top_of_lt hr)) (f := fun k ↦ u (k + n)) h
  have ht := tendsto_nhds_limUnder (f := atTop) (g := u)
    ⟨_, (tendsto_add_atTop_iff_nat n).1 hc.tendsto_limUnder⟩
  refine ⟨ht, ?_⟩
  simpa only [zero_add] using edist_le_of_edist_le_geometric_of_tendsto₀ r
    (r ^ n) (f := fun k ↦ u (k + n)) h ((tendsto_add_atTop_iff_nat n).2 ht)

/-- A bound at dyadic scales yields a Hölder bound on a neighbourhood of each time. -/
@[blueprint "lem:dyadic-holder"
  (title := /-- From dyadic scales to Hölder continuity -/)
  (statement := /-- Suppose $a>0$ and $d(f(s),f(t))\le C2^{-na}$ whenever $s,t<T$, $n\ge N$ and $|s-t|\le d_n$ as in \cref{def:dyadic-mesh}. Then $f$ is locally $a$-Hölder before $T$. -/)
  (proof := /-- Restrict to a neighbourhood of diameter at most $d_N$. Choose $n$ with $d_{n+1}<|s-t|\le d_n$, so $d_n<2|s-t|$. -/)
  (latexEnv := "lemma")]
private theorem holder_of_grid_bound {f : ℝ≥0 → E} {b : ℝ≥0} {N T : ℕ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : ∀ n ≥ N, ∀ s : ℝ≥0, s < T → ∀ t : ℝ≥0, t < T →
      nnDist s t ≤ mesh n → edist (f s) (f t) ≤ C * ((2⁻¹ : ℝ≥0∞) ^ (b : ℝ)) ^ n)
    (u : ℝ≥0) (hu : u < T) : ∃ K, ∃ U ∈ 𝓝 u, HolderOnWith K b f U := by
  have hd : 0 < mesh N := by unfold mesh; positivity
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1
    ((continuous_nnDist.tendsto (u, u)) (Iio_mem_nhds (by simpa using hd :
      nnDist u u < mesh N)))
  refine ⟨(C * (2 : ℝ≥0∞) ^ (b : ℝ)).toNNReal, (V ∩ W) ∩ Iio T,
    inter_mem (inter_mem hV hW) (Iio_mem_nhds hu), ?_⟩
  rintro s ⟨⟨hs, -⟩, hsT⟩ t ⟨⟨-, ht⟩, htT⟩
  by_cases he : s = t
  · simp [he]
  have hst : nnDist s t < mesh N := hVW (a := (s, t)) ⟨hs, ht⟩
  have hhalf : (2⁻¹ : ℝ≥0) < 1 := by norm_num
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
    (pos_of_ne_zero (mt nnDist_eq_zero.1 he)) (hst.le.trans (pow_le_one₀ zero_le hhalf.le))
    (by positivity : (0 : ℝ≥0) < 2⁻¹) hhalf
  have hN : N ≤ n := by
    by_contra! hlt
    exact hn.not_ge (hst.le.trans (pow_le_pow_of_le_one zero_le hhalf.le hlt))
  have hscale : mesh n ≤ 2 * nnDist s t := by
    rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀ (by norm_num), mul_comm] at hn
    exact hn.le
  refine (h n hN s hsT t htT hn').trans ?_
  rw [ENNReal.coe_toNNReal (by finiteness), mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ b.coe_nonneg, ← ENNReal.rpow_mul_natCast,
    mul_comm (b : ℝ), ENNReal.rpow_natCast_mul, eDist_nnDist]
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ b.coe_nonneg
  simpa only [mesh, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_mul, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.2 hscale

/-- Rewriting the mesh to a real power as a geometric sequence. -/
@[blueprint "lem:dyadic-power"
  (title := /-- Powers of the mesh -/)
  (statement := /-- For \cref{def:dyadic-mesh}, $d_n^a=(2^{-a})^n$. -/)
  (proof := /-- Commute the two exponents. -/)
  (latexEnv := "lemma")]
private theorem mesh_rpow (n : ℕ) (a : ℝ) :
    (mesh n : ℝ≥0∞) ^ a = ((2⁻¹ : ℝ≥0∞) ^ a) ^ n := by
  rw [mesh, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat,
    ← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast]

/-- The limits exist at every time below the horizon and satisfy a local Hölder estimate. -/
@[blueprint "lem:dyadic-path"
  (title := /-- Limits of rounded paths -/)
  (statement := /-- In a complete extended metric space, suppose the adjacent increments of $f$ before $T$ are bounded by $2^{-nb}$ for all sufficiently large $n$, with $b>0$. Then $f(u_n(t))$ converges at every $t<T$ and its limit is locally $b$-Hölder. -/)
  (proof := /-- Apply \cref{lem:geometric-tail} to \cref{lem:dyadic-rounding}. For nearby times add the two tails to the increment between the rounded times and use \cref{lem:dyadic-holder}. -/)
  (latexEnv := "lemma")]
private theorem limit_path [CompleteSpace E] [Nonempty E] (f : ℝ≥0 → E) {T : ℕ}
    (b : ℝ≥0) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, ∀ k < T * 2 ^ n,
      edist (f (k * mesh n)) (f ((k + 1 : ℕ) * mesh n)) ≤
        ((2⁻¹ : ℝ≥0∞) ^ (b : ℝ)) ^ n) (u : ℝ≥0) (hu : u < T) :
    let g := fun t ↦ limUnder atTop fun n ↦ f (leftPoint n t)
    Tendsto (fun n ↦ f (leftPoint n u)) atTop (𝓝 (g u)) ∧
      ∃ K, ∃ U ∈ 𝓝 u, HolderOnWith K b g U := by
  let r := (2⁻¹ : ℝ≥0∞) ^ (b : ℝ)
  have hr : r < 1 := ENNReal.rpow_lt_one (by norm_num) hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have htail (n : ℕ) (hn : N ≤ n) (t : ℝ≥0) (ht : t < T) :=
    geometric_tail (u := fun k ↦ f (leftPoint k t)) (n := n) hr
      fun k hk ↦ (rounded_bounds hr hN k (hn.trans hk) t ht).1
  refine ⟨(htail N le_rfl u hu).1,
    holder_of_grid_bound (N := N) (C := (1 - r)⁻¹ + 1 + (1 - r)⁻¹)
      (by finiteness [(tsub_pos_iff_lt.2 hr).ne']) ?_ u hu⟩
  intro n hn s hs t ht hst
  refine (edist_triangle4 _ (f (leftPoint n s)) (f (leftPoint n t)) _).trans ?_
  rw [edist_comm _ (f (leftPoint n s))]
  refine (add_le_add (add_le_add (htail n hn s hs).2
    ((rounded_bounds hr hN n hn t ht).2 s hs hst)) (htail n hn t ht).2).trans ?_
  rw [add_mul, add_mul, one_mul, div_eq_mul_inv, mul_comm (r ^ n)]

/-! ### Modification -/

/-- At a fixed time the rounded samples converge almost surely to the original value. -/
@[blueprint "lem:dyadic-fixed-time"
  (title := /-- Convergence at a fixed time -/)
  (statement := /-- Under the moment condition of \cref{lem:dyadic-increments} with $q>1$, for each fixed $t$ almost surely $X_{u_n(t)}\to X_t$. -/)
  (proof := /-- By \cref{lem:dyadic-cell} the time error is at most $d_n$. Apply \cref{lem:dyadic-increments} to repeated copies of this pair and use \cref{lem:dyadic-power}. -/)
  (latexEnv := "lemma")]
private theorem ae_tendsto_leftPoint (hX : IsAEKolmogorovProcess X P p q M)
    (ha : 0 < a) (haq : a < (q - 1) / p) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (leftPoint n t) ω) atTop (𝓝 (X t ω)) := by
  have hdist (n : ℕ) (_ : ℕ) : edist (leftPoint n t) t ≤ mesh n := by
    obtain ⟨hl, hu⟩ := leftPoint_bounds n t
    rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hl)), sub_le_iff_le_add',
      ← NNReal.coe_add]
    exact hu.le
  filter_upwards [ae_eventually_increments hX haq 1 (fun n _ ↦ leftPoint n t)
    (fun _ _ ↦ t) hdist] with ω hω
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.rpow_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1) ha))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hω] with n hn
  rw [← mesh_rpow]
  exact hn 0 (by positivity)

/-- Countably many grids suffice for all times and all admissible exponents. -/
@[blueprint "lem:dyadic-simultaneous"
  (title := /-- A common event for all exponents -/)
  (statement := /-- Under the hypotheses of \cref{lem:dyadic-increments}, almost surely at every time and for every $0<b<(q-1)/p$ the rounded values converge and their limit is locally $b$-Hölder. -/)
  (proof := /-- Apply \cref{lem:dyadic-increments} to adjacent pairs on every integer horizon and for every rational exponent below the threshold. Decrease the exponent to $b$ and use \cref{lem:dyadic-power,lem:dyadic-path}. -/)
  (latexEnv := "lemma")]
private theorem ae_limit_path [CompleteSpace E] [Nonempty E]
    (hX : IsAEKolmogorovProcess X P p q M) :
    ∀ᵐ ω ∂P, ∀ b : ℝ≥0, 0 < b → (b : ℝ) < (q - 1) / p → ∀ u : ℝ≥0,
      let g := fun t ↦ limUnder atTop fun n ↦ X (leftPoint n t) ω
      Tendsto (fun n ↦ X (leftPoint n u) ω) atTop (𝓝 (g u)) ∧
        ∃ K, ∃ U ∈ 𝓝 u, HolderOnWith K b g U := by
  have hdist (n k : ℕ) :
      edist (k * mesh n) ((k + 1 : ℕ) * mesh n) ≤ mesh n := by
    rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, NNReal.coe_add, sub_add_cancel_left,
      abs_neg, abs_of_nonneg (mesh n).coe_nonneg]
  have hgrid (T : ℕ) (a : {a : ℚ // (a : ℝ) < (q - 1) / p}) :=
    ae_eventually_increments hX a.property T (fun n k ↦ k * mesh n)
      (fun n k ↦ (k + 1 : ℕ) * mesh n) hdist
  filter_upwards [ae_all_iff.2 fun T ↦ ae_all_iff.2 (hgrid T)] with ω hω b hb hbq u
  obtain ⟨T, hT⟩ := exists_nat_gt u
  obtain ⟨a, ha, haq⟩ := exists_rat_btwn hbq
  refine limit_path (X · ω) b hb ?_ u hT
  filter_upwards [hω T ⟨a, haq⟩] with n hn k hk
  rw [← mesh_rpow]
  exact (hn k hk).trans (ENNReal.rpow_le_rpow_of_exponent_ge
    (ENNReal.coe_le_one_iff.2 (pow_le_one₀ zero_le (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1))) ha.le)

/-- **Kolmogorov–Chentsov on the half-line.** One measurable modification has continuous paths
everywhere, locally Hölder of every positive order strictly below `(q - 1) / p`. -/
@[blueprint "thm:kolmogorov-chentsov"
  (title := /-- Kolmogorov--Chentsov on the half-line -/)
  (statement := /-- Let $X$ on $[0,\infty)$ take values in a complete extended metric space. Suppose it has a modification with Borel measurable pairs satisfying $\mathbb E d(X_s,X_t)^p\le M|s-t|^q$ for $p>0$, $q>1$. There is a modification $Y$ with measurable coordinates whose paths are all continuous and locally Hölder of every positive order below $(q-1)/p$. -/)
  (proof := /-- Take the limits of \cref{lem:dyadic-simultaneous} outside a measurable null set and use constant paths on that set. Each coordinate is a pointwise limit of measurable maps and agrees almost surely with the original by \cref{lem:dyadic-fixed-time}. -/)
  (latexEnv := "theorem")]
theorem IsAEKolmogorovProcess.exists_continuous_modification [CompleteSpace E]
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable[_, borel E] (Y t)) ∧ (∀ t, X t =ᵐ[P] Y t) ∧
      (∀ ω, Continuous (Y · ω)) ∧ ∀ ω, ∀ b : ℝ≥0, 0 < b → (b : ℝ) < (q - 1) / p →
        ∀ t, ∃ K, ∃ U ∈ 𝓝 t, HolderOnWith K b (Y · ω) U := by
  classical
  borelize E
  obtain ⟨Z, hZ, hXZ⟩ := hX
  rcases isEmpty_or_nonempty Ω with h | hΩ
  · exact ⟨Z, hZ.measurable, hXZ, isEmptyElim, isEmptyElim⟩
  let : Nonempty E := hΩ.map (Z 0)
  obtain ⟨a, ha, haq⟩ := exists_between (div_pos (sub_pos.2 hq) hZ.p_pos)
  let b₀ : ℝ≥0 := ⟨a, ha.le⟩
  have hgood := ae_limit_path hZ.IsAEKolmogorovProcess
  obtain ⟨S, hS, hm, hnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hlim {ω : Ω} (hω : ω ∉ S) := not_not.1 fun h ↦ hω (hS h)
  let Y (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ S then Z 0 ω else limUnder atTop fun n ↦ Z (leftPoint n t) ω
  have hholder (ω : Ω) (b : ℝ≥0) (hb : 0 < b) (hbq : (b : ℝ) < (q - 1) / p) (t : ℝ≥0) :
      ∃ K, ∃ U ∈ 𝓝 t, HolderOnWith K b (Y · ω) U := by
    by_cases hω : ω ∈ S
    · exact ⟨0, univ, univ_mem, fun s _ u _ ↦ by simp [Y, hω]⟩
    simpa only [Y, hω, ite_false] using (hlim hω b hb hbq t).2
  refine ⟨Y, fun t ↦ ?_, fun t ↦ (hXZ t).trans ?_, fun ω ↦ ?_, hholder⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ S then Z 0 ω else Z (leftPoint n t) ω)
      (fun n ↦ Measurable.ite hm (hZ.measurable _) (hZ.measurable _))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · simp only [Y, hω, ite_true]
      exact tendsto_const_nhds
    simpa only [Y, hω, ite_false] using (hlim hω b₀ ha haq t).1
  · filter_upwards [compl_mem_ae_iff.2 hnull,
      ae_tendsto_leftPoint hZ.IsAEKolmogorovProcess ha haq t] with ω hω ht
    simpa only [Y, show ω ∉ S from hω, ite_false] using ht.limUnder_eq.symm
  · refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨K, U, hU, hK⟩ := hholder ω b₀ ha haq t
    exact (hK.continuousOn ha).continuousAt hU

end ProbabilityTheory
