/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.EdgeSize

import Architect

/-!
# The error of the rigidity bound up to the edges

The definitions and the inequalities between real numbers for the rigidity of the eigenvalues in
`ProbLib.RandomMatrix.LocalLaw.RigidityEdge`. Let `V` be the size of the density of states at a
point, and let `q ^ 3` be the length of a gap of the support close to it. The error is
`min {1 / (N (q + V) V), N ^ (-3 / 5)}`. Next to a gap of length `ℓ` it is smaller than the distance
to the edge, if this distance is at least
`N ^ γ * min {N ^ (-3 / 5), min {1, ℓ} ^ (-1 / 9) N ^ (-2 / 3)}`.

## Main definitions

* `RandomMatrix.rigidityErrorSize`: the error inside the support.
* `RandomMatrix.edgeMargin`: the distance to an edge from which on the error is smaller than the
  distance.

## Main statements

* `RandomMatrix.pow_mul_pow_le_mass`: an interval of the size of the error has a large mass.
* `RandomMatrix.rigidityErrorSize_le_of_edgeMargin`: the error is smaller than the distance to the
  edge.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.11

## Tags

random matrix, rigidity, spectral edge, spectral gap
-/

@[expose] public section

noncomputable section

open CubicEquation (edgeSize edgeSize_nonneg_and_pow)

namespace RandomMatrix

/-- The size of the distance of an eigenvalue to its expected position inside the support, for a
density of size `V` and a gap of length `q ^ 3`. If `(q + V) * V = 0`, it is `N ^ (-3 / 5)`. -/
@[blueprint "def:rigidity-error"
  (title := /-- The error of the rigidity bound -/)
  (statement := /-- For $N>0$ and $q,V\ge0$ let $E_N(q,V)=\min\{\frac1{N(q+V)V},N^{-3/5}\}$, where $\frac10=\infty$. -/)]
def rigidityErrorSize (N q V : ℝ) : ℝ := (max (N * ((q + V) * V)) (N ^ (3 / 5 : ℝ)))⁻¹

/-- The distance to an edge next to a gap of length `ℓ > 0` from which on the bound for the
eigenvalues inside the support applies. Gaps of length more than `1` count as gaps of length `1`. -/
@[blueprint "def:edge-margin"
  (title := /-- The distance to an edge -/)
  (statement := /-- For $N>0$, $\gamma\in\mathbb R$ and $\ell>0$ let $\varepsilon_N(\gamma,\ell)=N^\gamma\min\{N^{-3/5},\min\{1,\ell\}^{-1/9}N^{-2/3}\}$. -/)]
def edgeMargin (N γ ℓ : ℝ) : ℝ :=
  N ^ γ * min (N ^ (-(3 / 5) : ℝ)) (min 1 ℓ ^ (-9⁻¹ : ℝ) * N ^ (-(2 / 3) : ℝ))

-- leanbrowse: supporting = monotonicity of the error
/-- The error decreases in the length of the gap. -/
@[blueprint "lem:rigidity-error-antitone"
  (title := /-- The error and the length of the gap -/)
  (statement := /-- Let $N>0$, $V\ge0$ and $q\le q'$. Then $E_N(q',V)\le E_N(q,V)$, \cref{def:rigidity-error}. -/)
  (proof := /-- Monotonicity of products, the maximum and the inverse. -/)
  (latexEnv := "lemma")]
theorem rigidityErrorSize_antitone {N q q' V : ℝ} (hN : 0 < N) (hV : 0 ≤ V) (h : q ≤ q') :
    rigidityErrorSize N q' V ≤ rigidityErrorSize N q V := by
  unfold rigidityErrorSize
  gcongr

-- leanbrowse: supporting = positivity of the error
/-- The error is positive, also for a vanishing density. -/
@[blueprint "lem:rigidity-error-pos"
  (title := /-- The error is positive -/)
  (statement := /-- For $N>0$ and $q,V\in\mathbb R$, $E_N(q,V)>0$, \cref{def:rigidity-error}. -/)
  (proof := /-- The maximum in the definition is at least $N^{3/5}$. -/)
  (latexEnv := "lemma")]
theorem rigidityErrorSize_pos {N q V : ℝ} (hN : 0 < N) : 0 < rigidityErrorSize N q V :=
  inv_pos.2 (lt_max_of_lt_right (by positivity))

-- leanbrowse: supporting = upper bounds of the error
/-- The two bounds in the definition of the error. -/
@[blueprint "lem:rigidity-error-le"
  (title := /-- The two bounds of the error -/)
  (statement := /-- For $N>0$ and $q,V\in\mathbb R$, $E_N(q,V)\le N^{-3/5}$ and $E_N(q,V)N(q+V)V\le1$, \cref{def:rigidity-error}. -/)
  (proof := /-- Both numbers in the maximum in the definition are at most the maximum. -/)
  (latexEnv := "lemma")]
theorem rigidityErrorSize_le {N q V : ℝ} (hN : 0 < N) :
    rigidityErrorSize N q V ≤ N ^ (-(3 / 5) : ℝ) ∧
      rigidityErrorSize N q V * (N * ((q + V) * V)) ≤ 1 := by
  have h : 0 < N ^ (3 / 5 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_neg hN.le]
    exact inv_anti₀ h (le_max_right _ _)
  · rw [rigidityErrorSize, inv_mul_le_iff₀ (lt_max_of_lt_right h), mul_one]
    exact le_max_left _ _

-- leanbrowse: supporting = positivity of the distance
/-- The distance to the edge is positive. -/
@[blueprint "lem:edge-margin-pos"
  (title := /-- The distance to an edge is positive -/)
  (statement := /-- For $N,\ell>0$ and $\gamma\in\mathbb R$, $\varepsilon_N(\gamma,\ell)>0$, \cref{def:edge-margin}. -/)
  (proof := /-- All factors are positive. -/)
  (latexEnv := "lemma")]
theorem edgeMargin_pos {N γ ℓ : ℝ} (hN : 0 < N) (hℓ : 0 < ℓ) : 0 < edgeMargin N γ ℓ := by
  have : 0 < min 1 ℓ := lt_min one_pos hℓ
  unfold edgeMargin
  positivity

-- leanbrowse: supporting = value for a long gap
/-- The distance to the edge next to a gap of length `1`. -/
@[blueprint "lem:edge-margin-one"
  (title := /-- The distance to an edge next to a long gap -/)
  (statement := /-- For $N\ge1$ and $\gamma\in\mathbb R$, $\varepsilon_N(\gamma,1)=N^\gamma N^{-2/3}$, \cref{def:edge-margin}. -/)
  (proof := /-- $N^{-2/3}\le N^{-3/5}$. -/)
  (latexEnv := "lemma")]
theorem edgeMargin_one {N γ : ℝ} (hN : 1 ≤ N) :
    edgeMargin N γ 1 = N ^ γ * N ^ (-(2 / 3) : ℝ) := by
  rw [edgeMargin, min_self, Real.one_rpow, one_mul,
    min_eq_right (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))]

/-- The function `edgeSize` is at least a multiple of the cube root `r`, if `|σ|` is at most a
multiple of `y ≥ r`. -/
private theorem le_two_mul_edgeSize {C r y σ : ℝ} (hC : 1 ≤ C) (hr : 0 < r) (hry : r ≤ y)
    (hσ : |σ| ≤ 3 * C ^ 2 * y) : r ^ 3 ≤ (2 * C) ^ 2 * edgeSize (|σ| ^ 3) (r ^ 3) ^ 2 * y := by
  have hC0 : 0 < C := by linarith
  have hy : 0 < y := hr.trans_le hry
  have hr3 : 0 < r ^ 3 := by positivity
  obtain ⟨h0, h1⟩ := edgeSize_nonneg_and_pow (Δ := |σ| ^ 3) (by positivity) hr3.le
  set Ψ := edgeSize (|σ| ^ 3) (r ^ 3)
  have h2 : |σ| ^ 3 + r ^ 3 ≤ 28 * C ^ 6 * y ^ 3 := by
    have h3 : |σ| ^ 3 ≤ (3 * C ^ 2 * y) ^ 3 := by gcongr
    have h4 : r ^ 3 ≤ y ^ 3 := by gcongr
    have h5 : y ^ 3 ≤ C ^ 6 * y ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
    nlinarith
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  have h3 : (r ^ 3) ^ 3 = Ψ ^ 6 * (|σ| ^ 3 + r ^ 3) := by
    rw [h1, div_mul_cancel₀ _ (by positivity)]
  calc (r ^ 3) ^ 3 ≤ Ψ ^ 6 * (28 * C ^ 6 * y ^ 3) := by rw [h3]; gcongr
    _ ≤ Ψ ^ 6 * (64 * C ^ 6 * y ^ 3) := by gcongr; norm_num
    _ = _ := by ring

/-- If the second term of the maximum in the definition of the error is larger, then `r` is at least
`k x`. -/
private theorem mul_le_of_pow_mul_eq {k x y r : ℝ} (hk : 1 ≤ k) (hx : 0 < x) (hr : 0 < r)
    (hrk : r ^ 3 * max y (x ^ 2) = k ^ 5 * x ^ 5) (h : y ≤ x ^ 2) : k * x ≤ r := by
  rw [max_eq_right h] at hrk
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hr.le ?_
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < x ^ 2)
  calc (k * x) ^ 3 * x ^ 2 = k ^ 3 * x ^ 5 := by ring
    _ ≤ k ^ 5 * x ^ 5 := by gcongr; norm_num
    _ = r ^ 3 * x ^ 2 := hrk.symm

/-- The case of `pow_mul_pow_le_mass` in which the interval is longer than the gap and the density
is small. -/
private theorem pow_mul_pow_le_of_lt {C k x q V σ r M : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k) (hx : 0 < x)
    (hV : 0 ≤ V) (hr : 0 < r)
    (hrk : r ^ 3 * max ((q + V) * V) (x ^ 2) = k ^ 5 * x ^ 5) (hσ : |σ| ≤ C * (q + V))
    (h : V < 2 * C * r) (h1 : q < r) (hMx : x ≤ M) :
    k ^ 4 * x ^ 5 ≤ 2592 * C ^ 9 * (r ^ 3 * edgeSize (|σ| ^ 3) (r ^ 3) * M) := by
  have hM : 0 < M := hx.trans_le hMx
  have h2 : q + V ≤ 3 * C * r := by nlinarith
  have h5 := le_two_mul_edgeSize hC hr le_rfl (σ := σ) (hσ.trans (by nlinarith))
  have hΨ := (edgeSize_nonneg_and_pow (Δ := |σ| ^ 3) (ω := r ^ 3) (by positivity)
    (by positivity)).1
  set Ψ := edgeSize (|σ| ^ 3) (r ^ 3)
  have h6 : r ≤ 2 * C * Ψ := by
    refine le_of_sq_le_sq (h := ?_) (by positivity)
    refine le_of_mul_le_mul_right ?_ hr
    calc r ^ 2 * r = r ^ 3 := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have h7 : k * x ≤ 6 * C ^ 2 * r := by
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    rcases le_total ((q + V) * V) (x ^ 2) with h3 | h3
    · exact (mul_le_of_pow_mul_eq hk hx hr hrk h3).trans (le_mul_of_one_le_left hr.le (by linarith))
    · rw [max_eq_left h3] at hrk
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
      calc (k * x) ^ 5 = r ^ 3 * ((q + V) * V) := by rw [hrk]; ring
        _ ≤ r ^ 3 * (3 * C * r * (2 * C * r)) := by gcongr
        _ = 6 * C ^ 2 * r ^ 5 := by ring
        _ ≤ (6 * C ^ 2) ^ 5 * r ^ 5 := by
            gcongr
            exact le_self_pow₀ (by linarith) (by norm_num)
        _ = _ := by ring
  calc k ^ 4 * x ^ 5 = (k * x) ^ 4 * x := by ring
    _ ≤ (6 * C ^ 2 * r) ^ 4 * M := by gcongr
    _ = 1296 * C ^ 8 * r ^ 3 * r * M := by ring
    _ ≤ 1296 * C ^ 8 * r ^ 3 * (2 * C * Ψ) * M := by gcongr
    _ = _ := by ring

-- leanbrowse: supporting = inequality for the mass
/-- **The mass dominates the error of the counting function.** Here `x = N ^ (-1 / 5)`,
`k = N ^ (ε / 5)`, and `r ^ 3` is the size of the interval. -/
@[blueprint "lem:rigidity-mass"
  (title := /-- An interval of the size of the error has a large mass -/)
  (statement := /-- Let $C,k\ge1$, $x,r>0$ and $q,V,V'\ge0$ with $r^3\max\{(q+V)V,x^2\}=k^5x^5$, $V\le V'+Cr$ and $|\sigma|\le C(q+V)$. Then $k^4x^5\le2592C^9r^3(V+\Psi)\max\{q+V',x\}$, where $\Psi$ is the value of the function of \cref{def:edge-size} for $|\sigma|^3$ at $r^3$. -/)
  (proof := /-- Let $\Psi$ be this value and $M=\max\{q+V',x\}$. By \cref{lem:edge-size-pow}, $\Psi^6=r^9/(|\sigma|^3+r^3)$. If $V\ge2Cr$, then $V'\ge\frac V2$, and the term with $V$ is large enough. Let $V<2Cr$. If $q\ge r$, then $|\sigma|\le3C^2q$ and $\Psi$ is at least a multiple of $r(r/q)^{1/2}$. If $q<r$, then $|\sigma|\le3C^2r$ and $\Psi$ is at least a multiple of $r$. In each case the assumption on $r$ gives the bound. -/)
  (latexEnv := "lemma")]
theorem pow_mul_pow_le_mass {C k x q V V' σ r : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k) (hx : 0 < x)
    (hq : 0 ≤ q) (hV : 0 ≤ V) (hV' : 0 ≤ V') (hr : 0 < r)
    (hrk : r ^ 3 * max ((q + V) * V) (x ^ 2) = k ^ 5 * x ^ 5) (hVV : V ≤ V' + C * r)
    (hσ : |σ| ≤ C * (q + V)) :
    k ^ 4 * x ^ 5 ≤ 2592 * C ^ 9 *
      (r ^ 3 * (V + edgeSize (|σ| ^ 3) (r ^ 3)) * max (q + V') x) := by
  have hC0 : 0 < C := by linarith
  have hΨ := (edgeSize_nonneg_and_pow (Δ := |σ| ^ 3) (ω := r ^ 3) (by positivity)
    (by positivity)).1
  set Ψ := edgeSize (|σ| ^ 3) (r ^ 3) with hΨdef
  set M := max (q + V') x
  have hMx : x ≤ M := le_max_right _ _
  have hMq : q + V' ≤ M := le_max_left _ _
  have hM : 0 < M := hx.trans_le hMx
  have hk4 : k ^ 4 ≤ k ^ 5 := pow_le_pow_right₀ hk (by norm_num)
  -- the constant is large enough
  have hfin {c y : ℝ} (hc : c ≤ 2592 * C ^ 9) (hy : 0 ≤ y)
      (h : k ^ 4 * x ^ 5 ≤ c * y) (hy' : y ≤ r ^ 3 * (V + Ψ) * M) :
      k ^ 4 * x ^ 5 ≤ 2592 * C ^ 9 * (r ^ 3 * (V + Ψ) * M) :=
    h.trans (mul_le_mul hc hy' hy (by positivity))
  have hC9 : C ≤ C ^ 9 := le_self_pow₀ hC (by norm_num)
  have hrx (h : (q + V) * V ≤ x ^ 2) : k * x ≤ r := mul_le_of_pow_mul_eq hk hx hr hrk h
  -- if the first term of the maximum is larger, then a multiple of `q + V` below `M` is enough
  have hbig (h : x ^ 2 ≤ (q + V) * V) (h1 : q + V ≤ 3 * C * M) :
      k ^ 4 * x ^ 5 ≤ 2592 * C ^ 9 * (r ^ 3 * (V + Ψ) * M) := by
    rw [max_eq_left h] at hrk
    refine hfin (c := 3 * C) (y := r ^ 3 * V * M) (by linarith) (by positivity) ?_
      (by gcongr; linarith)
    calc k ^ 4 * x ^ 5 ≤ k ^ 5 * x ^ 5 := by gcongr
      _ = r ^ 3 * V * (q + V) := by rw [← hrk]; ring
      _ ≤ r ^ 3 * V * (3 * C * M) := by gcongr
      _ = _ := by ring
  rcases le_or_gt (2 * C * r) V with h | h
  · have h1 : q + V ≤ 2 * M := by linarith
    rcases le_total ((q + V) * V) (x ^ 2) with h2 | h2
    · have h3 := hrx h2
      refine hfin (c := 1) (y := r ^ 3 * V * M) (by linarith) (by positivity) ?_
        (by gcongr; linarith)
      have h4 : r ≤ V := by nlinarith
      calc k ^ 4 * x ^ 5 = (k * x) ^ 3 * (k * x) * x := by ring
        _ ≤ r ^ 3 * V * M := by gcongr; exact h3.trans h4
        _ = _ := (one_mul _).symm
    · exact hbig h2 (h1.trans (by nlinarith))
  rcases le_or_gt r q with h1 | h1
  · have h2 : q + V ≤ 3 * C * q := by nlinarith
    rcases le_total ((q + V) * V) (x ^ 2) with h3 | h3
    · have h4 := hrx h3
      have h5 := le_two_mul_edgeSize hC hr h1 (σ := σ) (hσ.trans (by nlinarith))
      rw [← hΨdef] at h5
      have h6 : r ^ 2 ≤ 2 * C * (Ψ * M) := by
        refine le_of_sq_le_sq (h := ?_) (by positivity)
        calc (r ^ 2) ^ 2 = r ^ 3 * r := by ring
          _ ≤ (2 * C) ^ 2 * Ψ ^ 2 * q * q := by gcongr
          _ ≤ (2 * C) ^ 2 * Ψ ^ 2 * M * M := by gcongr <;> linarith
          _ = _ := by ring
      refine hfin (c := 2 * C) (y := r ^ 3 * Ψ * M) (by linarith) (by positivity) ?_
        (by gcongr; linarith)
      calc k ^ 4 * x ^ 5 ≤ k ^ 5 * x ^ 5 := by gcongr
        _ = (k * x) ^ 3 * (k * x) ^ 2 := by ring
        _ ≤ r ^ 3 * r ^ 2 := by gcongr
        _ ≤ r ^ 3 * (2 * C * (Ψ * M)) := by gcongr
        _ = _ := by ring
    · exact hbig h3 (h2.trans (by gcongr; linarith))
  · exact hfin le_rfl (by positivity) (pow_mul_pow_le_of_lt hC hk hx hV hr hrk hσ h h1 hMx)
      (by gcongr; linarith)

/-- **The distance to an edge.** Here `d` is the distance to the edge, `q ^ 3` the length of the
gap, `V` the density, `t` the error of the rigidity bound, `g = N ^ ε` and `G = N ^ γ`. The
assumption `hd` says that `d` is at least the distance `ε_k` of the reference. -/
private theorem le_of_edge {C N g G q V σ d t : ℝ} (hC : 1 ≤ C) (hN : 0 < N) (hg : 1 ≤ g)
    (hG : 0 < G) (hgG : g ≤ G) (hG9 : 2 * C ^ 9 * g ^ 7 ≤ G ^ 9) (hq : 0 < q) (hV : 0 ≤ V)
    (hσ : |σ| ≤ C * q) (hdV : edgeSize (|σ| ^ 3) d ≤ C * V) (hd0 : 0 < d)
    (hd : G * N ^ (-(3 / 5) : ℝ) ≤ d ∨ N ^ (-(3 / 5) : ℝ) ≤ q ^ 3 ∧ G ^ 3 * (N ^ 2)⁻¹ ≤ d ^ 3 * q)
    (ht1 : t ≤ g * N ^ (-(3 / 5) : ℝ)) (ht2 : t * (N * ((q + V) * V)) ≤ g) : t ≤ d := by
  have hn : 0 < N ^ (-(3 / 5) : ℝ) := by positivity
  rcases hd with hd | ⟨hq3, hd⟩
  · exact ht1.trans (le_trans (by gcongr) hd)
  by_contra! htd
  obtain ⟨h0, h1⟩ := edgeSize_nonneg_and_pow (Δ := |σ| ^ 3) (by positivity) hd0.le
  set Ψ := edgeSize (|σ| ^ 3) d
  have hC0 : 0 < C := by linarith
  have h2 : |σ| ^ 3 + d ≤ 2 * C ^ 3 * g * q ^ 3 := by
    have h3 : |σ| ^ 3 ≤ (C * q) ^ 3 := by gcongr
    have h4 : d ≤ g * q ^ 3 := htd.le.trans (ht1.trans (by gcongr))
    have h5 : 1 ≤ C ^ 3 := one_le_pow₀ hC
    have h6 : (C * q) ^ 3 ≤ C ^ 3 * g * q ^ 3 := by
      rw [mul_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) hg
    have h7 : g * q ^ 3 ≤ C ^ 3 * g * q ^ 3 := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) h5
    linarith
  have h3 : d ^ 3 ≤ (C * V) ^ 6 * (2 * C ^ 3 * g * q ^ 3) := by
    calc d ^ 3 = Ψ ^ 6 * (|σ| ^ 3 + d) := by rw [h1, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by gcongr
  have hV0 : 0 < V := by
    refine hV.lt_of_ne fun h ↦ ?_
    rw [← h] at h3
    have : 0 < d ^ 3 := by positivity
    norm_num at h3
    linarith
  have ht0 : 0 ≤ t := hd0.le.trans htd.le
  have h4 : d * (N * (q * V)) < g := by
    refine lt_of_lt_of_le ?_ ht2
    have : N * (q * V) ≤ N * ((q + V) * V) := by gcongr; linarith
    calc _ < t * (N * (q * V)) := by gcongr
      _ ≤ _ := by gcongr
  have h5 : (d * (N * (q * V))) ^ 6 < g ^ 6 := pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have h6 : (G ^ 3 * (N ^ 2)⁻¹) ^ 3 ≤ (d ^ 3 * q) ^ 3 := by gcongr
  refine absurd hG9 (not_le.2 ?_)
  calc G ^ 9 = N ^ 6 * (G ^ 3 * (N ^ 2)⁻¹) ^ 3 := by field_simp
    _ ≤ N ^ 6 * (d ^ 3 * q) ^ 3 := by gcongr
    _ = N ^ 6 * d ^ 6 * q ^ 3 * d ^ 3 := by ring
    _ ≤ N ^ 6 * d ^ 6 * q ^ 3 * ((C * V) ^ 6 * (2 * C ^ 3 * g * q ^ 3)) := by gcongr
    _ = 2 * C ^ 9 * g * (d * (N * (q * V))) ^ 6 := by ring
    _ < 2 * C ^ 9 * g * g ^ 6 := by gcongr
    _ = _ := by ring

/-- The two cases of the definition of `edgeMargin`, in terms of a longer gap. -/
private theorem edgeMargin_cases {N γ ℓ ℓ' d : ℝ} (hN : 0 < N) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ ℓ')
    (h : edgeMargin N γ ℓ ≤ d) : N ^ γ * N ^ (-(3 / 5) : ℝ) ≤ d ∨
      N ^ (-(3 / 5) : ℝ) ≤ (min 1 ℓ' ^ (3⁻¹ : ℝ)) ^ 3 ∧
        (N ^ γ) ^ 3 * (N ^ 2)⁻¹ ≤ d ^ 3 * min 1 ℓ' ^ (3⁻¹ : ℝ) := by
  have hm : 0 < min 1 ℓ := lt_min one_pos hℓ
  have hmm : min 1 ℓ ≤ min 1 ℓ' := min_le_min_left _ hℓ'
  have hm' := hm.trans_le hmm
  rcases le_total (N ^ (-(3 / 5) : ℝ)) (min 1 ℓ' ^ (-9⁻¹ : ℝ) * N ^ (-(2 / 3) : ℝ)) with h1 | h1
  · left
    refine le_trans (mul_le_mul_of_nonneg_left (le_min le_rfl (h1.trans ?_)) (by positivity)) h
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hmm (by norm_num))
      (by positivity)
  right
  set m := min 1 ℓ'
  have h2 : N ^ γ * (m ^ (-9⁻¹ : ℝ) * N ^ (-(2 / 3) : ℝ)) ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_min h1 ?_) (by positivity)) h
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hmm (by norm_num))
      (by positivity)
  have hq3 : (m ^ (3⁻¹ : ℝ)) ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm'.le]
    norm_num
  constructor
  · rw [hq3]
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 9)
    rw [Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hm'.le, ← Real.rpow_mul hN.le,
      ← Real.rpow_mul hN.le] at h3
    norm_num at h3
    rw [Real.rpow_neg_one, inv_mul_le_iff₀ hm'] at h3
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < N ^ (-(27 / 5) : ℝ))
    refine le_trans (le_of_eq ?_) h3
    rw [← Real.rpow_add hN, ← Real.rpow_natCast, ← Real.rpow_neg hN.le]
    norm_num
  · have h3 : (N ^ γ * (m ^ (-9⁻¹ : ℝ) * N ^ (-(2 / 3) : ℝ))) ^ 3 * m ^ (3⁻¹ : ℝ) ≤
        d ^ 3 * m ^ (3⁻¹ : ℝ) := by gcongr
    refine le_trans (le_of_eq ?_) h3
    have e1 : (m ^ (-9⁻¹ : ℝ)) ^ 3 * m ^ (3⁻¹ : ℝ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm']
      norm_num
    have e2 : (N ^ (-(2 / 3) : ℝ)) ^ 3 = (N ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_natCast, ← Real.rpow_neg hN.le]
      norm_num
    rw [← e2]
    linear_combination -((N ^ γ) ^ 3 * (N ^ (-(2 / 3) : ℝ)) ^ 3) * e1

-- leanbrowse: supporting = the error next to an edge
/-- **The error is smaller than the distance to the edge.** Let `d` be the distance to an edge with
a gap of length `ℓ'`, and let `σ` be the coefficient of the shape at the edge. The assumption `hγ`
holds for large `N` if `ε ≤ γ` and `0 < γ`. -/
@[blueprint "lem:rigidity-error-edge"
  (title := /-- The error and the distance to an edge -/)
  (statement := /-- Let $C,N\ge1$, $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$, $0<\ell\le\ell'$, $q=\min\{1,\ell'\}^{1/3}$, $V\ge0$, $|\sigma|\le Cq$ and $d\ge\varepsilon_N(\gamma,\ell)$, \cref{def:edge-margin}. If the function of \cref{def:edge-size} for $|\sigma|^3$ is at most $CV$ at $d$, then $N^\varepsilon E_N(q,V)\le d$, \cref{def:rigidity-error}. -/)
  (proof := /-- Let $t=N^\varepsilon E_N(q,V)$, and suppose that $t>d$. By \cref{lem:rigidity-error-le}, $t\le N^{\varepsilon-3/5}$, so $d<N^{\gamma-3/5}$. By the definition of $\varepsilon_N$, $q^3\ge N^{-3/5}$ and $d^3q\ge N^{3\gamma-2}$. So $d\le N^\varepsilon q^3$, and by \cref{lem:edge-size-pow} $d^3\le(CV)^6(|\sigma|^3+d)\le2C^9N^\varepsilon q^3V^6$. Also $dNqV<tN(q+V)V\le N^\varepsilon$. Hence $N^{9\gamma}\le N^6d^9q^3\le2C^9N^\varepsilon(dNqV)^6<2C^9N^{7\varepsilon}$, a contradiction. The number $\varepsilon_N$ is positive, \cref{lem:edge-margin-pos}. -/)
  (latexEnv := "lemma")]
theorem rigidityErrorSize_le_of_edgeMargin {C N ε γ ℓ ℓ' V σ d : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * (N ^ ε) ^ 7 ≤ (N ^ γ) ^ 9) (hV : 0 ≤ V)
    (hσ : |σ| ≤ C * min 1 ℓ' ^ (3⁻¹ : ℝ)) (hdV : edgeSize (|σ| ^ 3) d ≤ C * V) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ ℓ') (hd : edgeMargin N γ ℓ ≤ d) :
    N ^ ε * rigidityErrorSize N (min 1 ℓ' ^ (3⁻¹ : ℝ)) V ≤ d := by
  have hN0 : 0 < N := by linarith
  have hq0 : 0 < min 1 ℓ' := lt_min one_pos (hℓ.trans_le hℓ')
  obtain ⟨h2, h3⟩ := rigidityErrorSize_le (q := min 1 ℓ' ^ (3⁻¹ : ℝ)) (V := V) hN0
  refine le_of_edge hC hN0 (Real.one_le_rpow hN hε) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hN hεγ) hγ (by positivity) hV hσ hdV
    ((edgeMargin_pos hN0 hℓ).trans_le hd) (edgeMargin_cases hN0 hℓ hℓ' hd) (by gcongr) ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h3

-- leanbrowse: supporting = the error next to a long gap
/-- The error next to a gap of length at least `1`. -/
@[blueprint "lem:rigidity-error-long-gap"
  (title := /-- The error next to a long gap -/)
  (statement := /-- Let $N>0$, $C\ge1$, $V\ge0$, $|\sigma|\le C$, $N^{-2/3}\le d\le1$, and suppose that the function of \cref{def:edge-size} for $|\sigma|^3$ is at most $CV$ at $d$. Then $E_N(1,V)\le2C^2N^{-2/3}$, \cref{def:rigidity-error}. -/)
  (proof := /-- By \cref{lem:edge-size-pow}, $d^3\le(CV)^6(|\sigma|^3+d)\le2C^9V^6$, so $N^{-1/3}\le2C^2V$. By \cref{lem:rigidity-error-le}, $E_N(1,V)NV\le1$. -/)
  (latexEnv := "lemma")]
theorem rigidityErrorSize_one_le_of_edgeSize_le {N C V σ d : ℝ} (hN : 0 < N) (hC : 1 ≤ C)
    (hV : 0 ≤ V) (hσ : |σ| ≤ C) (hd : N ^ (-(2 / 3) : ℝ) ≤ d) (hd1 : d ≤ 1)
    (h : edgeSize (|σ| ^ 3) d ≤ C * V) :
    rigidityErrorSize N 1 V ≤ 2 * C ^ 2 * N ^ (-(2 / 3) : ℝ) := by
  have hd0 : 0 < d := (by positivity : 0 < N ^ (-(2 / 3) : ℝ)).trans_le hd
  obtain ⟨h0, h1⟩ := edgeSize_nonneg_and_pow (Δ := |σ| ^ 3) (by positivity) hd0.le
  set Ψ := edgeSize (|σ| ^ 3) d
  have hE := rigidityErrorSize_pos (q := 1) (V := V) hN
  have h2 := (rigidityErrorSize_le (q := 1) (V := V) hN).2
  set E := rigidityErrorSize N 1 V
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have h3 : |σ| ^ 3 + d ≤ 2 * C ^ 3 := by
    have : |σ| ^ 3 ≤ C ^ 3 := by gcongr
    linarith
  have h4 : N ^ (-(1 / 3) : ℝ) ≤ 2 * C ^ 2 * V := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    calc (N ^ (-(1 / 3) : ℝ)) ^ 6 = (N ^ (-(2 / 3) : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_mul
            hN.le]
          norm_num
      _ ≤ d ^ 3 := by gcongr
      _ = Ψ ^ 6 * (|σ| ^ 3 + d) := by rw [h1, div_mul_cancel₀ _ (by positivity)]
      _ ≤ (C * V) ^ 6 * (2 * C ^ 3) := by gcongr
      _ = 2 * C ^ 9 * V ^ 6 := by ring
      _ ≤ 64 * C ^ 12 * V ^ 6 := by
          have : C ^ 9 ≤ C ^ 12 := pow_le_pow_right₀ hC (by norm_num)
          have : 0 ≤ C ^ 9 := by positivity
          gcongr
          linarith
      _ = _ := by ring
  have h5 : N * N ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) = 1 := by
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    norm_num
  calc E = E * N * N ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) := by linear_combination -E * h5
    _ ≤ E * N * (2 * C ^ 2 * V) * N ^ (-(2 / 3) : ℝ) := by gcongr
    _ = 2 * C ^ 2 * (E * (N * ((1 + 0) * V))) * N ^ (-(2 / 3) : ℝ) := by ring
    _ ≤ 2 * C ^ 2 * (E * (N * ((1 + V) * V))) * N ^ (-(2 / 3) : ℝ) := by gcongr
    _ ≤ 2 * C ^ 2 * 1 * N ^ (-(2 / 3) : ℝ) := by gcongr
    _ = _ := by ring

end RandomMatrix

end

end
