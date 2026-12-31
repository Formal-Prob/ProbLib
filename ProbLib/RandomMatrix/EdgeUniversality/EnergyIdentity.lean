/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Universality.ResolventPair

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.RandomMatrix.Universality.DeformedMoment

/-!
# The energy identity at a moving edge

The outer weight in the Gaussian expansion is the full velocity D. The inner weight W
has the velocity of the critical value subtracted. Moving this scalar between the two
sides centres the second trace at the real inverse. We fix the first resolvent G and
subtract the expansions for G and its adjoint in the second slot.

## Main statements

* `RandomMatrix.EdgeEnergy.integral_energy_eq` expresses the expected energy as a
  difference of two Gaussian remainders.

## Tags

random matrix, Green function, Gaussian integration by parts, edge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

namespace RandomMatrix.EdgeEnergy

variable {N : ℕ} {V : Fin N → ℝ} {t ξ E : ℝ} {z w : ℂ}
  {τ : Matrix (Fin N) (Fin N) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Matrix (Fin N) (Fin N) ℂ}

/-! ### The weighted traces -/

/-- The tested trace with inner weight W and outer weight L, zero in dimension zero. -/
@[blueprint "def:edge-energy-pair"
  (title := /-- Tested trace -/)
  (statement := /-- Write $Q_F(L)=N^{-1}\operatorname{tr}(GWF L)$ for diagonal $W,L$. -/)]
def pair (W L : Fin N → ℂ) (G F : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (N : ℂ)⁻¹ * trace (G * diagonal W * F * diagonal L)

/-- The transpose contraction pairs entries in one column and vanishes in dimension zero. -/
@[blueprint "def:edge-energy-transpose"
  (title := /-- Transpose contraction -/)
  (statement := /-- Put $T_F=N^{-1}\sum_{ij} B_i\tau_{ij}(GWF)_{ji}(F_{ji}+G_{ji})$. -/)]
def transposeTerm (W B : Fin N → ℂ) (τ G F : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, ∑ j, B i * τ i j *
    ((G * diagonal W * F) j i * (F j i + G j i))

/-- The diagonal average with arbitrary real offsets `r`, zero in dimension zero. -/
@[blueprint "def:edge-energy-bias"
  (title := /-- Centred diagonal average -/)
  (statement := /-- Write $b_F=N^{-1}\sum_i B_i(F_{ii}+r_i)$ for real offsets $r_i$ (in applications the reciprocal gaps, zero at zero gap). -/)]
def bias (B : Fin N → ℂ) (r : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, B i * (F i i + r i)

/-- The remainder after moving the scalar drift, zero in dimension zero. -/
@[blueprint "def:edge-energy-remainder"
  (title := /-- Remainder in the pair identity -/)
  (statement := /-- With \cref{def:edge-energy-pair,def:edge-energy-bias,def:edge-energy-transpose}, let $R_F=N^{-1}\sum B_iW_i F_{ii}+hQ_F(B)+tQ_F(1)b_F+T_F$. -/)]
def remainder (W B : Fin N → ℂ) (r : Fin N → ℝ) (t : ℝ) (h : ℂ)
    (τ G F : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, B i * W i * F i i + h * pair W B G F +
    t * pair W 1 G F * bias B r F + transposeTerm W B τ G F

/-- The scalar part of the exterior weight multiplies the untested trace. -/
@[blueprint "lem:edge-energy-centre"
  (title := /-- Removing the scalar velocity -/)
  (statement := /-- For $W=D-c$, $Q_F(D)=Q_F(W)+cQ_F(1)$ in \cref{def:edge-energy-pair}. -/)
  (proof := /-- Expand the last diagonal in the trace. -/)
  (latexEnv := "lemma")]
private theorem pair_sub (D : Fin N → ℝ) (c : ℝ) (G F : Matrix (Fin N) (Fin N) ℂ) :
    let W := fun i ↦ ((D i - c : ℝ) : ℂ)
    pair W (fun i ↦ D i) G F = pair W W G F + c * pair W 1 G F := by
  intro W
  simp only [pair, trace, diag_apply, mul_diagonal, Pi.one_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [W, Complex.ofReal_sub]
  ring

/-- The drift completes the diagonal error in the product of traces. -/
@[blueprint "lem:edge-energy-drift-bias"
  (title := /-- Completing the diagonal error -/)
  (statement := /-- For $r_i=(\xi-V_i)^{-1}$ and $B_i=D_i r_i$, $tb_F=t\langle BF\rangle+c$ with \cref{def:edge-energy-bias,def:edge-drift}. -/)
  (proof := /-- Distribute the finite sum. -/)
  (latexEnv := "lemma")]
private theorem mul_bias (V D : Fin N → ℝ) (t ξ : ℝ) (F : Matrix (Fin N) (Fin N) ℂ) :
    let r := fun i ↦ (ξ - V i)⁻¹
    let B := fun i ↦ (D i : ℂ) * r i
    (t : ℂ) * bias B r F = t * ((N : ℂ)⁻¹ * ∑ i, B i * F i i) + edgeDrift V D t ξ := by
  intro r B
  simp only [bias, edgeDrift, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [B, r]
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-! ### Gaussian expansion with a real inverse -/

/-- Integrability of the Gaussian remainder for either choice of the second parameter. -/
@[blueprint "lem:edge-energy-rem-integrable"
  (title := /-- Integrability of the remainder -/)
  (statement := /-- For nonreal $z,w$ and a Gaussian Hermitian perturbation with parameters $t/N,\tau$ of a real diagonal, \cref{def:edge-energy-remainder} with $h=z+t\langle G\rangle-\xi$ is integrable. -/)
  (proof := /-- Use \cref{lem:green-bounded-derivatives,lem:green-trace-bounded-derivatives,lem:bounded-deriv-matrix-mul,lem:resolvent-pair-bounded-derivatives,lem:bounded-deriv-integrable} on the products. -/)
  (latexEnv := "lemma")]
private theorem integrable_remainder (V : Fin N → ℝ) (W B : Fin N → ℂ) (r : Fin N → ℝ)
    (ξ : ℝ) (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card (Fin N)) τ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    let H := fun ω ↦ diagonal (fun i ↦ (V i : ℂ)) + X ω
    Integrable (fun ω ↦ remainder W B r t (z + t * greenTrace (H ω) z - ξ) τ
      (greenFunction (H ω) z) (greenFunction (H ω) w)) P := by
  intro H
  have hV := isHermitian_diagonal_ofReal V
  have hG := hV.hasBoundedEntryDeriv_greenFunction hz
  have hF := hV.hasBoundedEntryDeriv_greenFunction hw
  have hK := HasBoundedEntryDeriv.matrix_mul
    (.matrix_mul (L := fun _ ↦ diagonal W) hG fun i j ↦ .const _) hF
  have hp (L : Fin N → ℂ) := hasBoundedEntryDeriv_pair hV W L hz hw
  simp only [Fintype.card_fin] at hp
  have hh := ((HasBoundedEntryDeriv.const z).add
    ((hasBoundedEntryDeriv_greenTrace hV hz).const_mul (t : ℂ))).sub (.const (ξ : ℂ))
  have hb := HasBoundedEntryDeriv.const_mul (.sum Finset.univ fun i _ ↦
    ((hF i i).add (.const (r i : ℂ))).const_mul (B i)) (N : ℂ)⁻¹
  have hl := HasBoundedEntryDeriv.const_mul (.sum Finset.univ fun i _ ↦
    (hF i i).const_mul (B i * W i)) (N : ℂ)⁻¹
  have hu := HasBoundedEntryDeriv.const_mul (.sum Finset.univ fun i _ ↦ .sum Finset.univ
    fun j _ ↦ ((hK j i).mul ((hF j i).add (hG j i))).const_mul (B i * τ i j)) (N : ℂ)⁻¹
  exact (hX.integrable_of_hasBoundedEntryDeriv (((hl.add (hh.mul (hp B))).add
    (((hp 1).const_mul (t : ℂ)).mul hb)).add hu)).1

variable [NeZero N]

/-- Use the real saddle inverse in the mixed expansion, keeping D on the outside. -/
@[blueprint "lem:edge-energy-mixed"
  (title := /-- The pair at the saddle -/)
  (statement := /-- In positive dimension at a saddle \cref{def:edge-saddle}, take $t>0$, $X$ Gaussian Hermitian with covariance parameters $t/N,\tau$, $G,F$ at any nonreal $z,w$, $h=z+t\langle G\rangle-\xi$, $r_i=(\xi-V_i)^{-1}$, $B=Dr$, $W=D-c$ with \cref{def:edge-drift}. Then $\mathbb E Q_F(W)=-\mathbb E R_F$ with \cref{def:edge-energy-remainder}. -/)
  (proof := /-- In \cref{lem:resolvent-pair-expansion} take $m=(\xi-z)/t$, so $M=-r$. Move the scalar term by \cref{lem:edge-energy-centre,lem:edge-energy-drift-bias} using \cref{lem:edge-energy-rem-integrable,lem:resolvent-pair-bounded-derivatives,lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integral_pair_saddle (D : Fin N → ℝ) (hs : IsEdgeSaddle V t ξ E)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card (Fin N)) τ)
    (ht : 0 < t) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    let r := fun i ↦ (ξ - V i)⁻¹
    let B := fun i ↦ (D i : ℂ) * r i
    let W := fun i ↦ ((D i - edgeDrift V D t ξ : ℝ) : ℂ)
    let H := fun ω ↦ diagonal (fun i ↦ (V i : ℂ)) + X ω
    let G := fun ω ↦ greenFunction (H ω) z
    let F := fun ω ↦ greenFunction (H ω) w
    ∫ ω, pair W W (G ω) (F ω) ∂P =
      -∫ ω, remainder W B r t (z + t * greenTrace (H ω) z - ξ) τ (G ω) (F ω) ∂P := by
  intro r B W H G F
  let m := ((ξ : ℂ) - z) / t
  have tm : t * m = (ξ : ℂ) - z := mul_div_cancel₀ _ (by exact_mod_cast ht.ne')
  have den (i : Fin N) : (V i : ℂ) - z - t * m = -((ξ - V i : ℝ) : ℂ) := by
    rw [tm, Complex.ofReal_sub]; ring
  have hm (i : Fin N) : (V i : ℂ) - z - t * m ≠ 0 := by
    rw [den]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hs.lt i)).ne')
  -- Use the uncentred exterior weight to avoid charging the drift to the error.
  have expn := integral_pair_eq W (fun i ↦ (D i : ℂ)) hX hz ht.le hm hw
  simp only [Fintype.card_fin] at expn
  let C := fun ω ↦ (edgeDrift V D t ξ : ℂ) * pair W 1 (G ω) (F ω)
  have hi (L : Fin N → ℂ) : Integrable (fun ω ↦ pair W L (G ω) (F ω)) P := by
    have hp := hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) W L hz hw
    simp only [Fintype.card_fin] at hp
    exact (hX.integrable_of_hasBoundedEntryDeriv hp).1
  have ic : Integrable C P := (hi 1).const_mul _
  apply add_right_cancel (b := ∫ ω, C ω ∂P)
  rw [← integral_add (hi W) ic, neg_add_eq_sub,
    ← integral_sub ic (integrable_remainder V W B r ξ hX hz hw)]
  have hc (ω) : pair W W (G ω) (F ω) + C ω =
      pair W (fun i ↦ D i) (G ω) (F ω) := (pair_sub D _ _ _).symm
  simp only [hc, C]
  refine expn.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  beta_reduce
  let M := deformedDiag V t z m
  have hd (i) : (D i : ℂ) * M i = -B i := by
    simp only [M, deformedDiag, den, inv_neg, B, r, Complex.ofReal_inv, mul_neg]
  have lead (i) : M i * W i * D i = -(B i * W i) := by
    rw [← neg_mul, ← hd]; ring
  have tr (i) : M i * D i = -B i := (mul_comm _ _).trans (hd i)
  unfold M at lead hd tr
  have hb := mul_bias V D t ξ (F ω)
  change (t : ℂ) * bias B r (F ω) = t * ((N : ℂ)⁻¹ * ∑ i, B i * F ω i i) +
    edgeDrift V D t ξ at hb
  simp only [lead, tr, hd, neg_mul, Finset.sum_neg_distrib,
    ← diagonal_neg, Matrix.mul_neg, trace_neg,
    remainder, transposeTerm, pair, diagonal_one', Matrix.mul_one]
  rw [mul_right_comm (t : ℂ) _ (bias B r (F ω)), hb]
  simp only [G, F, H]
  linear_combination ((N : ℂ)⁻¹ * trace (greenFunction (diagonal (fun i ↦ (V i : ℂ)) + X ω) z *
    diagonal W * greenFunction (diagonal (fun i ↦ (V i : ℂ)) + X ω) w * diagonal B)) * tm

/-- The mean energy is half the mean real part of the difference of the two remainders. -/
@[blueprint "prop:edge-energy-identity"
  (title := /-- Energy identity at the saddle -/)
  (statement := /-- In positive dimension in the setting of \cref{lem:edge-energy-mixed} with $\operatorname{Im}z>0$, the mean energy of $W$ from \cref{def:resolvent-energy} equals $\frac12\mathbb E\operatorname{Re}(R_G-R_{G^*})$. -/)
  (proof := /-- Subtract the two instances of \cref{lem:edge-energy-mixed} and apply \cref{lem:resolvent-energy-pairs}. Integrability follows from \cref{lem:edge-energy-rem-integrable,lem:bounded-deriv-integrable,lem:resolvent-pair-bounded-derivatives}. -/)
  (latexEnv := "proposition")]
theorem integral_energy_eq (D : Fin N → ℝ) (hs : IsEdgeSaddle V t ξ E)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card (Fin N)) τ)
    (ht : 0 < t) (hz : 0 < z.im) :
    let r := fun i ↦ (ξ - V i)⁻¹
    let B := fun i ↦ (D i : ℂ) * r i
    let W := fun i ↦ ((D i - edgeDrift V D t ξ : ℝ) : ℂ)
    let H := fun ω ↦ diagonal (fun i ↦ (V i : ℂ)) + X ω
    let R := fun ω w ↦ remainder W B r t (z + t * greenTrace (H ω) z - ξ) τ
      (greenFunction (H ω) z) (greenFunction (H ω) w)
    ∫ ω, resolventEnergy W z (H ω) ∂P = ∫ ω, (R ω z - R ω (conj z)).re / 2 ∂P := by
  intro r B W H R
  let Q := fun ω w ↦ pair W W (greenFunction (H ω) z) (greenFunction (H ω) w)
  have hc : (conj z).im ≠ 0 := by simp [hz.ne']
  have ip {w : ℂ} (hw : w.im ≠ 0) : Integrable (fun ω ↦ Q ω w) P := by
    have hp := hasBoundedEntryDeriv_pair (isHermitian_diagonal_ofReal V) W W hz.ne' hw
    simp only [Fintype.card_fin] at hp
    exact (hX.integrable_of_hasBoundedEntryDeriv hp).1
  have ir {w : ℂ} (hw : w.im ≠ 0) : Integrable (fun ω ↦ R ω w) P :=
    integrable_remainder V W B r ξ hX hz.ne' hw
  have eq {w : ℂ} (hw : w.im ≠ 0) :
      ∫ ω, Q ω w ∂P = -∫ ω, R ω w ∂P := integral_pair_saddle D hs hX ht hz.ne' hw
  have en (ω) : resolventEnergy W z (H ω) = ((Q ω (conj z)).re - (Q ω z).re) / 2 := by
    simpa only [Fintype.card_fin, Q, pair, H] using resolventEnergy_eq_re (α := W)
      ((isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)) hz (fun i ↦ by simp [W])
  simp only [en, Complex.sub_re]
  rw [integral_div, integral_div]
  congr 1
  refine (integral_sub (ip hc).re (ip hz.ne').re).trans
    (Eq.trans ?_ (integral_sub (ir hz.ne').re (ir hc).re).symm)
  rw [integral_re (ip hc), integral_re (ip hz.ne'), integral_re (ir hz.ne'),
    integral_re (ir hc), eq hc, eq hz.ne']
  simp only [RCLike.re_to_complex, Complex.neg_re, neg_sub_neg]

end RandomMatrix.EdgeEnergy

end

end
