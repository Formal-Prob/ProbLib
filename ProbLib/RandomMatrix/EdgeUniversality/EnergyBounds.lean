/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.EnergyIdentity

import Architect
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# Deterministic bounds for the energy identity

A bound K on the diagonal error times the squared gap controls the weighted
columns of both resolvents. The difference of the two tested traces contains
an extra resolvent by the resolvent identity. Its factor of the height cancels
one inverse height in the Hilbert–Schmidt estimate.

## Main statements

* `RandomMatrix.EdgeEnergy.remainder_le` absorbs half the energy and leaves a
  cubic error in K, uniform in the gaps.

## Tags

random matrix, Green function, Ward identity, Cauchy–Schwarz inequality
-/

public section

open Matrix
open scoped ComplexConjugate

namespace RandomMatrix.EdgeEnergy

variable {N : ℕ} {H τ : Matrix (Fin N) (Fin N) ℂ} {z w : ℂ} {W L B : Fin N → ℂ}
  {r : Fin N → ℝ} {t K S : ℝ}

/-! ### Weighted columns -/

/-- The diagonal estimate gives a square sum bound for either choice of sign. -/
@[blueprint "lem:edge-weighted-columns"
  (title := /-- Weighted columns -/)
  (statement := /-- Let $H$ be Hermitian, $\eta=\operatorname{Im}z>0$, $G=G(z)$ and $F=G(z)$ or $G(\bar z)$. If $|G_{ii}+r_i|\le K r_i^2$ for real $r_i$, $K\ge0$, and $\sum_i|L_i|^2r_i^2\le NS$, then $\sum_{ij}|(FL)_{ji}|^2\le NKS/\eta$. -/)
  (proof := /-- Use \cref{lem:ward-column,thm:ward,lem:green-adjoint} and $\operatorname{Im}G_{ii}\le |G_{ii}+r_i|$. -/)
  (latexEnv := "lemma")]
private theorem weighted_columns_le (hH : H.IsHermitian) (hz : 0 < z.im)
    (hw : w = z ∨ w = conj z) (hK : 0 ≤ K)
    (hg : ∀ i, ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2)
    (hL : ∑ i, ‖L i‖ ^ 2 * r i ^ 2 ≤ N * S) :
    ∑ j, ∑ i, ‖(greenFunction H w * diagonal L) j i‖ ^ 2 ≤ N * K * S / z.im := by
  have col (i) : ∑ j, ‖greenFunction H w j i‖ ^ 2 = (greenFunction H z i i).im / z.im := by
    rcases hw with rfl | rfl
    · exact hH.sum_norm_sq_greenFunction_col hz.ne' i
    · rw [← hH.conjTranspose_greenFunction]
      simp only [conjTranspose_apply, norm_star]
      exact hH.sum_norm_sq_greenFunction hz.ne' i
  rw [Finset.sum_comm]
  simp only [mul_diagonal, norm_mul, mul_pow, ← Finset.sum_mul, col]
  calc
    _ ≤ ∑ i, (K * r i ^ 2 / z.im) * ‖L i‖ ^ 2 := by
      gcongr with i
      have hi := (Complex.im_le_norm (greenFunction H z i i + r i)).trans (hg i)
      simpa using hi
    _ = K * (∑ i, ‖L i‖ ^ 2 * r i ^ 2) / z.im := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by rw [mul_right_comm (N : ℝ), mul_comm _ K]; gcongr

variable [NeZero N]

/-- Cauchy–Schwarz pairs one tested resolvent with a resolvent pair. -/
@[blueprint "lem:edge-hs-product"
  (title := /-- Product of Hilbert--Schmidt norms -/)
  (statement := /-- For $N>0$ under \cref{lem:edge-weighted-columns}, for either choice of $F,F'$ and $Y$ from \cref{def:resolvent-energy}, the product of the unnormalised Hilbert--Schmidt norms of $GWF$ and $F'L$ is at most $N\sqrt{YKS/\eta}/\eta$. -/)
  (proof := /-- Multiply \cref{lem:edge-weighted-columns,lem:resolvent-pair-hs} and take square roots. -/)
  (latexEnv := "lemma")]
private theorem hs_product_le (W : Fin N → ℂ) (hH : H.IsHermitian) (hz : 0 < z.im)
    (hw : w = z ∨ w = conj z) {v : ℂ} (hv : v = z ∨ v = conj z) (hK : 0 ≤ K)
    (hg : ∀ i, ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2)
    (hL : ∑ i, ‖L i‖ ^ 2 * r i ^ 2 ≤ N * S) :
    √(∑ i, ∑ j, ‖(greenFunction H z * diagonal W * greenFunction H w) i j‖ ^ 2) *
      √(∑ i, ∑ j, ‖(greenFunction H v * diagonal L) i j‖ ^ 2) ≤
      N * √(resolventEnergy W z H * K * S / z.im) / z.im := by
  have hY := resolventEnergy_nonneg W z H
  rw [sum_norm_sq_resolventPair hH hz hw, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (weighted_columns_le hH hz hv hK hg hL)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity)]
  rw [show (N : ℝ) * resolventEnergy W z H / z.im ^ 2 * (N * K * S / z.im) =
    ((N : ℝ) / z.im) ^ 2 * (resolventEnergy W z H * K * S / z.im) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- Take the difference before bounding the trace, to recover a factor of the height. -/
@[blueprint "lem:edge-pair-difference"
  (title := /-- A difference of tested traces -/)
  (statement := /-- For $N>0$ under \cref{lem:edge-weighted-columns}, $|Q_G(L)-Q_{G^*}(L)|\le 2\sqrt{YKS/\eta}$ in \cref{def:edge-energy-pair}. -/)
  (proof := /-- Insert $G-G^*=2i\eta GG^*$ by \cref{lem:green-resolvent-identity}. Pair $GWG$ with $G^*L$ using \cref{lem:hs-trace,lem:edge-hs-product}. -/)
  (latexEnv := "lemma")]
private theorem norm_pair_sub_le (W : Fin N → ℂ) (hH : H.IsHermitian) (hz : 0 < z.im)
    (hK : 0 ≤ K) (hg : ∀ i, ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2)
    (hL : ∑ i, ‖L i‖ ^ 2 * r i ^ 2 ≤ N * S) :
    let G := greenFunction H z
    ‖pair W L G G - pair W L G (greenFunction H (conj z))‖ ≤
      2 * √(resolventEnergy W z H * K * S / z.im) := by
  intro G
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : (conj z).im ≠ 0 := by simp [hz.ne']
  unfold pair
  rw [← mul_sub, ← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
    greenFunction_sub_greenFunction (hH.isUnit_sub_smul_one hz.ne') (hH.isUnit_sub_smul_one hc),
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (greenFunction H (conj z)), norm_mul, norm_inv, Complex.norm_natCast,
    norm_mul, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_trace_mul_le _ _).trans
    (hs_product_le W hH hz (.inl rfl) (.inr rfl) hK hg hL)) (by positivity))
    (by positivity)).trans_eq ?_
  field_simp

/-- The same column bound controls both transpose contractions. -/
@[blueprint "lem:edge-transpose-bound"
  (title := /-- Bound for the transpose term -/)
  (statement := /-- For $N>0$ under \cref{lem:edge-weighted-columns} with $L=B$ and $|\tau_{ij}|\le K\eta$, the term in \cref{def:edge-energy-transpose} has modulus at most $2K\sqrt{YKS/\eta}$. -/)
  (proof := /-- Pair the entries of $GWF$ with those of $FB$ and $GB$ by \cref{lem:hs-cauchy-schwarz,lem:edge-hs-product}. -/)
  (latexEnv := "lemma")]
private theorem norm_transposeTerm_le (W : Fin N → ℂ) (hH : H.IsHermitian) (hz : 0 < z.im)
    (hw : w = z ∨ w = conj z) (hK : 0 ≤ K)
    (hg : ∀ i, ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2)
    (hB : ∑ i, ‖B i‖ ^ 2 * r i ^ 2 ≤ N * S) (hτ : ∀ i j, ‖τ i j‖ ≤ K * z.im) :
    ‖transposeTerm W B τ (greenFunction H z) (greenFunction H w)‖ ≤
      2 * K * √(resolventEnergy W z H * K * S / z.im) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let G := greenFunction H z
  let F := greenFunction H w
  let A := G * diagonal W * F
  let u := √(resolventEnergy W z H * K * S / z.im)
  have hs {v : ℂ} (hv : v = z ∨ v = conj z) :
      ∑ i, ∑ j, ‖A j i‖ * ‖(greenFunction H v * diagonal B) j i‖ ≤ N * u / z.im := by
    rw [Finset.sum_comm]
    exact (sum_sum_norm_mul_norm_le _ _).trans (hs_product_le W hH hz hw hv hK hg hB)
  rw [transposeTerm, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ i, ∑ j, K * z.im * (‖A j i‖ * ‖(F * diagonal B) j i‖ +
        ‖A j i‖ * ‖(G * diagonal B) j i‖) := by
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ ↦
        norm_sum_le_of_le _ fun j _ ↦ ?_) (by positivity)
      simp only [mul_diagonal, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hτ i j) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) (by positivity)
        (by positivity)).trans_eq ?_
      dsimp [A, G, F]; ring
    _ ≤ (N : ℝ)⁻¹ * (K * z.im * (N * u / z.im + N * u / z.im)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      gcongr
      exacts [hs hw, hs (.inl rfl)]
    _ = _ := by unfold u; field_simp; ring

/-- Cauchy–Schwarz with the critical equation controls the centred average. -/
@[blueprint "lem:edge-bias-bound"
  (title := /-- Bound for the diagonal error -/)
  (statement := /-- For any matrix $G$ of size $N>0$, real $r$, $K\ge0$, $|G_{ii}+r_i|\le Kr_i^2$, $\sum|B_i|^2r_i^2\le NS$ and $\sum r_i^2\le N/t$, the average in \cref{def:edge-energy-bias} satisfies $|b_G|\le K\sqrt{S/t}$. -/)
  (proof := /-- Pair $|B_i r_i|$ and $|r_i|$ by Cauchy--Schwarz. -/)
  (latexEnv := "lemma")]
private theorem norm_bias_le (hK : 0 ≤ K)
    (hg : ∀ i, ‖H i i + r i‖ ≤ K * r i ^ 2)
    (hB : ∑ i, ‖B i‖ ^ 2 * r i ^ 2 ≤ N * S) (hr : ∑ i, r i ^ 2 ≤ N * t⁻¹) :
    ‖bias B r H‖ ≤ K * √(S / t) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNS := le_trans (by positivity : 0 ≤ ∑ i, ‖B i‖ ^ 2 * r i ^ 2) hB
  have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖B i‖ * r i) r
  simp only [mul_pow] at hs
  rw [bias, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * (K * ∑ i, ‖B i‖ * r i * r i) := by
      rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ ↦ ?_) (by positivity)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)).trans_eq (by ring)
    _ ≤ (N : ℝ)⁻¹ * (K * (√(N * S) * √(N * t⁻¹))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs.trans ?_) hK) (by positivity)
      gcongr
    _ = _ := by
      rw [← Real.sqrt_mul hNS, show (N : ℝ) * S * (N * t⁻¹) = N ^ 2 * (S / t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
      field_simp

/-! ### Cancellation in the signed difference -/

omit [NeZero N] in
/-- The leading term cancels and the two products both contain a trace difference. -/
@[blueprint "lem:edge-real-difference"
  (title := /-- Real part of the signed difference -/)
  (statement := /-- For real $W,B,r$ and $F=G^*$, the real part of $R_G-R_F$ in \cref{def:edge-energy-remainder} is that of $h(Q_G(B)-Q_F(B))+t(Q_G(1)-Q_F(1))b_G+T_G-T_F$. -/)
  (proof := /-- The leading terms and diagonal averages are conjugate. The trace of $GWG^*$ is real, so one may conjugate the entire second product. -/)
  (latexEnv := "lemma")]
private theorem re_sub_remainder (G : Matrix (Fin N) (Fin N) ℂ)
    (hW : ∀ i, conj (W i) = W i) (hB : ∀ i, conj (B i) = B i) (h : ℂ) :
    (remainder W B r t h τ G G - remainder W B r t h τ G Gᴴ).re =
      (h * (pair W B G G - pair W B G Gᴴ) +
        t * (pair W 1 G G - pair W 1 G Gᴴ) * bias B r G +
        (transposeTerm W B τ G G - transposeTerm W B τ G Gᴴ)).re := by
  have realPair : conj (pair W 1 G Gᴴ) = pair W 1 G Gᴴ := by
    have hw : (diagonal W)ᴴ = diagonal W :=
      isHermitian_diagonal_of_self_adjoint W (funext hW)
    rw [pair, diagonal_one', Matrix.mul_one, map_mul, map_inv₀, map_natCast,
      starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hw, Matrix.mul_assoc]
  have lead : (N : ℂ)⁻¹ * ∑ i, B i * W i * Gᴴ i i =
      conj ((N : ℂ)⁻¹ * ∑ i, B i * W i * G i i) := by
    simp [map_sum, hB, hW, RCLike.star_def]
  have prod : t * pair W 1 G Gᴴ * bias B r Gᴴ =
      conj (t * pair W 1 G Gᴴ * bias B r G) := by
    simp [bias, map_sum, hB, realPair, RCLike.star_def]
  rw [remainder, remainder, lead, prod]
  simp only [mul_sub, sub_mul, Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

omit [NeZero N] in
/-- Balance the product of traces using the critical mass, then absorb half the energy. -/
@[blueprint "lem:edge-energy-absorb"
  (title := /-- Absorption of the energy -/)
  (statement := /-- For $Y,K,S\ge0$, $t,\eta>0$, the sum $6K\sqrt{YKS/\eta}+2t\sqrt{YK/(t\eta)}K\sqrt{S/t}$ divided by two is at most $Y/2+8K^3 S/\eta$. -/)
  (proof := /-- Combine the square roots and use $(\sqrt Y-4\sqrt{K^3 S/\eta})^2\ge0$. -/)
  (latexEnv := "lemma")]
private theorem absorb_energy {Y η : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (ht : 0 < t) (hη : 0 < η) :
    (K * (2 * √(Y * K * S / η)) + t * (2 * √(Y * K * t⁻¹ / η)) * (K * √(S / t)) +
      (2 * K * √(Y * K * S / η) + 2 * K * √(Y * K * S / η))) / 2 ≤
      Y / 2 + 8 * K ^ 3 * S / η := by
  have prod : t * √(Y * K * t⁻¹ / η) * √(S / t) = √(Y * K * S / η) := by
    calc
      _ = √(t ^ 2 * (Y * K * t⁻¹ / η) * (S / t)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
      _ = _ := by congr 1; field_simp
  have e : K * √(Y * K * S / η) = √Y * √(K ^ 3 * S / η) := by
    rw [← Real.sqrt_mul hY, show Y * (K ^ 3 * S / η) = K ^ 2 * (Y * K * S / η) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
  have h := sq_nonneg (√Y - 4 * √(K ^ 3 * S / η))
  rw [sub_sq, mul_pow, Real.sq_sqrt hY, Real.sq_sqrt (by positivity)] at h
  linear_combination h / 2 + K * prod + 4 * e

/-- A common diagonal error bound controls the full signed remainder. -/
@[blueprint "prop:edge-energy-remainder-bound"
  (title := /-- Deterministic energy estimate -/)
  (statement := /-- Let $H$ be Hermitian of size $N>0$, $\eta=\operatorname{Im}z>0$, $t>0$, $W,B,r$ real, $\sum r_i^2\le N/t$, $\sum |B_i|^2r_i^2\le NS$, $S\ge0$. If $|h|\le K$, $|\tau_{ij}|\le K\eta$ and $|G_{ii}+r_i|\le Kr_i^2$, then $\frac12|\operatorname{Re}(R_G-R_{G^*})|\le Y/2+8K^3S/\eta$ with \cref{def:edge-energy-remainder,def:resolvent-energy}. -/)
  (proof := /-- Apply \cref{lem:edge-real-difference,lem:green-adjoint} and bound the trace differences, diagonal average and transpose terms by \cref{lem:edge-pair-difference,lem:edge-bias-bound,lem:edge-transpose-bound}. Finish by \cref{lem:edge-energy-absorb}. -/)
  (latexEnv := "proposition")]
theorem remainder_le {h : ℂ} (hH : H.IsHermitian) (hz : 0 < z.im) (ht : 0 < t)
    (hW : ∀ i, conj (W i) = W i) (hB : ∀ i, conj (B i) = B i)
    (hr : ∑ i, r i ^ 2 ≤ N * t⁻¹) (hS : 0 ≤ S) (hs : ∑ i, ‖B i‖ ^ 2 * r i ^ 2 ≤ N * S)
    (hh : ‖h‖ ≤ K) (hg : ∀ i, ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2)
    (hτ : ∀ i j, ‖τ i j‖ ≤ K * z.im) :
    let G := greenFunction H z
    |(remainder W B r t h τ G G -
      remainder W B r t h τ G (greenFunction H (conj z))).re / 2| ≤
        resolventEnergy W z H / 2 + 8 * K ^ 3 * S / z.im := by
  intro G
  have hK := (norm_nonneg h).trans hh
  have h1 : ∑ i, ‖(1 : Fin N → ℂ) i‖ ^ 2 * r i ^ 2 ≤ N * t⁻¹ := by simpa using hr
  have htr := fun {w} (hw : w = z ∨ w = conj z) ↦
    norm_transposeTerm_le W hH hz hw hK hg hs hτ
  unfold G
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hH.conjTranspose_greenFunction,
    re_sub_remainder _ hW hB, hH.conjTranspose_greenFunction]
  refine le_trans ?_ (absorb_energy (resolventEnergy_nonneg W z H) hK hS ht hz)
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_)) (by norm_num)
  · exact norm_mul_le_of_le hh (norm_pair_sub_le W hH hz hK hg hs)
  · exact norm_mul_le_of_le (norm_mul_le_of_le
      (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le])
      (norm_pair_sub_le W hH hz hK hg h1)) (norm_bias_le hK hg hs hr)
  · exact (norm_sub_le _ _).trans (add_le_add (htr (.inl rfl)) (htr (.inr rfl)))

end RandomMatrix.EdgeEnergy

end
