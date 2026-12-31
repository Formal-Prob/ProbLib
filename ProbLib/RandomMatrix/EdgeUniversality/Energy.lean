/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.ResolventEnergy

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.EdgeUniversality.DiagonalLaw
import ProbLib.RandomMatrix.EdgeUniversality.EnergyBounds
import ProbLib.RandomMatrix.EdgeUniversality.Saddle
import ProbLib.RandomMatrix.Universality.DeformedExpectation

/-!
# Expected energy at the right edge

At the moving critical value the diagonal law bounds the cubic error in the
energy identity. On the exceptional set the locations of individual poles
can be unbounded. Expanding the resolvent twice produces both inverse gaps
and leaves an error controlled by moments of the Gaussian entries.

## Main statements

* `RandomMatrix.exists_forall_integral_edge_energy_le` bounds the mean energy of
  the velocity relative to the critical value.

## Tags

random matrix, Gaussian ensemble, Green function, right edge, energy
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

namespace RandomMatrix

namespace EdgeEnergy

variable {N : ℕ} {V : Fin N → ℝ} {t ξ E η : ℝ} {z : ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Matrix (Fin N) (Fin N) ℂ} {τ : Matrix (Fin N) (Fin N) ℂ}

/-! ### A bound without an upper bound on the gaps -/

/-- Expand from both sides to extract the square of the gap. -/
@[blueprint "lem:edge-inverse-expansion"
  (title := /-- Two factors of the gap -/)
  (statement := /-- If $H-z=A-\operatorname{diag}d$ is invertible and $d_i\ne0$, then $G_{ii}+1/d_i=((AGA)_{ii}-A_{ii})/d_i^2$. -/)
  (proof := /-- By \cref{lem:green-right-inverse,lem:green-left-inverse}, $AGA-A=dGA=d+dGd$. -/)
  (latexEnv := "lemma")]
private theorem diagonal_expansion {H A : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℝ}
    (hu : IsUnit (H - z • (1 : Matrix (Fin N) (Fin N) ℂ)))
    (he : H - z • (1 : Matrix (Fin N) (Fin N) ℂ) = A - diagonal fun i ↦ (d i : ℂ))
    (i : Fin N) (hi : d i ≠ 0) :
    let G := greenFunction H z
    G i i + (d i : ℂ)⁻¹ = ((A * G * A) i i - A i i) / (d i : ℂ) ^ 2 := by
  intro G
  let D := diagonal fun i ↦ (d i : ℂ)
  have hl := sub_smul_one_mul_greenFunction hu
  have hr := greenFunction_mul_sub_smul_one hu
  rw [he, Matrix.sub_mul, sub_eq_iff_eq_add] at hl
  rw [he, Matrix.mul_sub, sub_eq_iff_eq_add] at hr
  have h : A * G * A - A = D * (1 + G * D) := by
    rw [hl, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hr, add_sub_cancel_left]
  have e := congrArg (fun M ↦ M i i) h
  simp only [D, Matrix.sub_apply, diagonal_mul, Matrix.add_apply, one_apply_eq,
    mul_diagonal] at e
  rw [e]
  have hd : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
  field_simp
  ring

/-- The critical equation bounds the shift of the spectral parameter. -/
@[blueprint "lem:edge-saddle-shift"
  (title := /-- Shift from the saddle -/)
  (statement := /-- For \cref{def:edge-saddle} with $0<t\le1$, $0<\eta\le1$, one has $|\xi-(E+i\eta)|\le3$. -/)
  (proof := /-- By \cref{lem:edge-saddle-first}, $0\le E-\xi\le\sqrt t\le1$. Use the triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_shift_le (hs : IsEdgeSaddle V t ξ E) (ht : 0 < t) (ht' : t ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) : ‖(ξ : ℂ) - (E + η * Complex.I)‖ ≤ 3 := by
  have hd (i) := sub_pos.mpr (hs.lt i)
  have h : E - ξ ≤ 1 := by
    rw [hs.value, add_sub_cancel_left]
    exact hs.mul_mean_inv_le.trans (Real.sqrt_le_one.mpr ht')
  have hp : 0 ≤ E - ξ := by
    rw [hs.value, add_sub_cancel_left]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ one_div_nonneg.mpr (hd i).le)
  rw [← sub_sub, ← Complex.ofReal_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (by linarith : ξ - E ≤ 0), Real.norm_of_nonneg hη.le]
  linarith

/-- With entries of X bounded by J the same error parameter works for every gap. -/
@[blueprint "lem:edge-global-error"
  (title := /-- Global diagonal error -/)
  (statement := /-- For $N\ge1$ take $H=\operatorname{diag}V+X$ with $X$ Hermitian, $z=E+i\eta$, $N^{-1}\le\eta\le1$, $0<t\le1$ and \cref{def:edge-saddle}. If $J\ge1$ bounds all entries of $X$, then $K=20N^3J^2$ bounds both $|z+t\langle G\rangle-\xi|$ and $d_i^2|G_{ii}+1/d_i|$, $d_i=\xi-V_i$. -/)
  (proof := /-- \cref{lem:edge-saddle-shift,lem:green-entry-norm} bound the entries of $A=X+(\xi-z)I$ and $G$ by $4J$ and $N$. Apply \cref{lem:edge-inverse-expansion} entrywise. -/)
  (latexEnv := "lemma")]
private theorem global_error {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian)
    (hs : IsEdgeSaddle V t ξ E) (ht : 0 < t) (ht' : t ≤ 1)
    (hN : (1 : ℝ) ≤ N) (hη : 0 < η) (hη' : η ≤ 1) (hn : η⁻¹ ≤ N)
    {J : ℝ} (hJ : 1 ≤ J) (hy : ∀ i j, ‖Y i j‖ ≤ J) :
    let z := (E : ℂ) + η * Complex.I
    let H := diagonal (fun i ↦ (V i : ℂ)) + Y
    let K := 20 * (N : ℝ) ^ 3 * J ^ 2
    ‖z + t * greenTrace H z - ξ‖ ≤ K ∧
      ∀ i, ‖greenFunction H z i i + ((ξ - V i : ℝ) : ℂ)⁻¹‖ ≤ K * (ξ - V i)⁻¹ ^ 2 := by
  intro z H K
  have h0 : (0 : ℝ) < N := by linarith
  have hj : 0 < J := by linarith
  have hH : H.IsHermitian := (isHermitian_diagonal_ofReal V).add hY
  have hz : z.im = η := by simp [z]
  have hz' : z.im ≠ 0 := hz.symm ▸ hη.ne'
  have hg (i j) : ‖greenFunction H z i j‖ ≤ (N : ℝ) := by
    exact (hH.norm_greenFunction_apply_le hz' i j).trans (by rwa [hz, abs_of_pos hη])
  have shift : ‖(ξ : ℂ) - z‖ ≤ 3 := norm_shift_le hs ht ht' hη hη'
  have big : (N : ℝ) ≤ N ^ 3 * J ^ 2 := by
    exact (show (N : ℝ) ≤ N ^ 3 by simpa using pow_le_pow_right₀ hN (by decide : 1 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ))
  constructor
  · have tr : ‖greenTrace H z‖ ≤ (N : ℝ) := by
      rw [greenTrace, Fintype.card_fin, norm_mul, norm_inv, Complex.norm_natCast, trace]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ ↦ hg i i)
        (by positivity)).trans_eq ?_
      simp [h0.ne']
    rw [add_sub_right_comm]
    have shift' : ‖z - ξ‖ ≤ 3 := (norm_sub_rev _ _).trans_le shift
    refine (norm_add_le_of_le shift' (norm_mul_le_of_le (show ‖(t : ℂ)‖ ≤ 1 by
      rwa [Complex.norm_real, Real.norm_of_nonneg ht.le]) tr)).trans ?_
    unfold K; linarith
  let A := Y + ((ξ : ℂ) - z) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have ha (i j) : ‖A i j‖ ≤ 4 * J := by
    rw [show A i j = Y i j + (ξ - z) * (1 : Matrix (Fin N) (Fin N) ℂ) i j by rfl]
    refine (norm_add_le_of_le (hy i j) (norm_mul_le_of_le shift
      (show ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 by
        simp [Matrix.one_apply]; split <;> simp))).trans ?_
    linarith
  intro i
  have he : H - z • (1 : Matrix (Fin N) (Fin N) ℂ) =
      A - diagonal fun i ↦ ((ξ - V i : ℝ) : ℂ) := by
    ext i j
    simp only [H, A, Matrix.add_apply, Matrix.sub_apply, diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Complex.ofReal_sub]
    split <;> ring
  rw [diagonal_expansion (d := fun i ↦ ξ - V i) (hH.isUnit_sub_smul_one hz') he i
    (sub_pos.mpr (hs.lt i)).ne', norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_eq_mul_inv, inv_pow]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  have ag (j) : ‖(A * greenFunction H z) i j‖ ≤ N * (4 * J * N) := by
    rw [Matrix.mul_apply]
    simpa using norm_sum_le_of_le Finset.univ fun k _ ↦ norm_mul_le_of_le (ha i k) (hg k j)
  have aga : ‖(A * greenFunction H z * A) i i‖ ≤ N * (N * (4 * J * N) * (4 * J)) := by
    rw [Matrix.mul_apply]
    simpa using norm_sum_le_of_le Finset.univ fun k _ ↦ norm_mul_le_of_le (ag k) (ha k i)
  have small : J ≤ (N : ℝ) ^ 3 * J ^ 2 :=
    (show J ≤ J ^ 2 by nlinarith).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN))
  unfold K
  linarith [ha i i]

/-! ### Integrating the error on the exceptional set -/

/-- A twelfth moment bound controls the cube of the global diagonal error. -/
@[blueprint "lem:edge-entry-envelope"
  (title := /-- Entry bound with an integrable error -/)
  (statement := /-- For $N\ge1$ put $Z=1+\sum |X_{ij}|^{12}$. There is a bound $J\ge1$ on all entries with $(20N^3J^2)^3\le 8000(N^{26}+Z/N^8)$. -/)
  (proof := /-- Take the largest modulus or one. Then $J^{12}\le Z$ and $N^{17}J^6\le N^{34}+J^{12}$. -/)
  (latexEnv := "lemma")]
private theorem exists_entry_bound [NeZero N] (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∃ J : ℝ, 1 ≤ J ∧ (∀ i j, ‖Y i j‖ ≤ J) ∧
      (20 * (N : ℝ) ^ 3 * J ^ 2) ^ 3 ≤
        8000 * ((N : ℝ) ^ 26 + (1 + ∑ i, ∑ j, ‖Y i j‖ ^ 12) / N ^ 8) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin N × Fin N ↦ ‖Y p.1 p.2‖) Finset.univ_nonempty
  let J := max 1 ‖Y a b‖
  refine ⟨J, le_max_left _ _, fun i j ↦ (hmax (i, j) (Finset.mem_univ _)).trans
    (le_max_right _ _), ?_⟩
  have hj : J ^ 12 ≤ 1 + ∑ i, ∑ j, ‖Y i j‖ ^ 12 := by
    rcases le_total ‖Y a b‖ 1 with h | h
    · rw [show J = 1 from max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show J = ‖Y a b‖ from max_eq_right h]
      exact le_add_of_nonneg_of_le zero_le_one
        ((Finset.single_le_sum (f := fun j ↦ ‖Y a j‖ ^ 12) (fun _ _ ↦ by positivity)
          (Finset.mem_univ b)).trans (Finset.single_le_sum
            (f := fun i ↦ ∑ j, ‖Y i j‖ ^ 12) (fun _ _ ↦ by positivity) (Finset.mem_univ a)))
  have h : (N : ℝ) ^ 17 * J ^ 6 ≤ N ^ 34 + J ^ 12 := by
    nlinarith [sq_nonneg ((N : ℝ) ^ 17 - J ^ 6), sq_nonneg (J ^ 6), sq_nonneg ((N : ℝ) ^ 17)]
  field_simp
  linarith

/-- A uniform moment bound for the envelope of the entries. -/
@[blueprint "lem:edge-entry-moment"
  (title := /-- Expectation of the entry envelope -/)
  (statement := /-- For Gaussian Hermitian $X$ with covariance $t/N$, $|\tau_{ij}|\le t/N$, $t\le1$, $N\ge1$ and relative moments $\mu$, the variable $Z$ in \cref{lem:edge-entry-envelope} is integrable with expectation at most $(1+|\mu_{12}|\sqrt{2}^{12})N^2$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-variance-matrix} the variances are at most two. Sum \cref{def:relative-moment-bounds}. -/)
  (latexEnv := "lemma")]
private theorem integral_entry_moment_le {μ : ℕ → ℝ} (hm : HasRelativeMomentBounds X P μ)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card (Fin N)) τ)
    (hτ : ∀ i j, ‖τ i j‖ ≤ t / N) (ht' : t ≤ 1) (hN : (1 : ℝ) ≤ N) :
    let Z := fun ω ↦ 1 + ∑ i, ∑ j, ‖X ω i j‖ ^ 12
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ (1 + |μ 12| * √2 ^ 12) * N ^ 2 := by
  intro Z
  have := hX.isProbabilityMeasure
  have hv (i j) : varianceMatrix X P i j ≤ 2 := by
    have h : t / N ≤ 1 := (div_le_one (by linarith)).mpr (ht'.trans hN)
    rw [hX.varianceMatrix_apply, Fintype.card_fin]
    split
    · linarith [(Complex.re_le_norm _).trans (hτ i j)]
    · linarith
  have hi (i j) := (hm 12 i j).1
  have hs (i) := integrable_finsetSum Finset.univ fun j _ ↦ hi i j
  have hu := integrable_finsetSum Finset.univ fun i _ ↦ hs i
  refine ⟨(integrable_const _).add hu, ?_⟩
  unfold Z
  rw [integral_add (integrable_const _) hu, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ ↦ hs i]
  calc
    _ ≤ (N : ℝ) ^ 2 + ∑ _i : Fin N, ∑ _j : Fin N, |μ 12| * √2 ^ 12 := by
      refine add_le_add (one_le_pow₀ hN) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [integral_finsetSum _ fun j _ ↦ hi i j]
      refine Finset.sum_le_sum fun j _ ↦ (hm 12 i j).2.trans ?_
      gcongr
      · exact le_abs_self _
      · exact hv i j
    _ = _ := by simp; ring

/-- Average the two cubic bounds and absorb the remaining half of the energy. -/
@[blueprint "lem:edge-average-remainder"
  (title := /-- Averaging the signed estimate -/)
  (statement := /-- On a probability space suppose $N\ge1$, $Y,Z$ integrable with $Z\ge0$, $\int Y=\int R$ (with the zero convention for a nonintegrable $R$), $\mathbb EZ\le CN^2$. Let $b,L,C\ge0$ and $a\ge N^{-2}$. If $|R|\le Y/2+b(La)^3$ except on a measurable set of probability at most $N^{-34}$ and $|R|\le Y/2+8000b(N^{26}+Z/N^8)$ everywhere, then $\mathbb EY\le 2b(L^3+8000(C+1))a^3$. -/)
  (proof := /-- Use \cref{lem:expectation-from-event} with $8000bZ/N^8$ added on the whole space. The two extra terms cost at most $8000b(C+1)/N^6$. -/)
  (latexEnv := "lemma")]
private theorem average_remainder [IsProbabilityMeasure P] {A : Set Ω} {Y R Z : Ω → ℝ}
    {n L C a b : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L) (hC : 0 ≤ C) (ha : 1 / n ^ 2 ≤ a)
    (hb : 0 ≤ b) (hA : MeasurableSet A) (hp : P.real Aᶜ ≤ 1 / n ^ 34)
    (iY : Integrable Y P) (iZ : Integrable Z P) (hz : ∀ ω, 0 ≤ Z ω)
    (hZ : ∫ ω, Z ω ∂P ≤ C * n ^ 2) (he : ∫ ω, Y ω ∂P = ∫ ω, R ω ∂P)
    (hg : ∀ ω ∈ A, |R ω| ≤ Y ω / 2 + b * (L * a) ^ 3)
    (hu : ∀ ω, |R ω| ≤ Y ω / 2 + b * (8000 * (n ^ 26 + Z ω / n ^ 8))) :
    ∫ ω, Y ω ∂P ≤ 2 * b * (L ^ 3 + 8000 * (C + 1)) * a ^ 3 := by
  have hn0 : 0 < n := by linarith
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ 1 / n ^ 2).trans ha
  let u := fun ω ↦ Y ω / 2 + b * (L * a) ^ 3 + (8000 * b) * (Z ω / n ^ 8)
  have iu : Integrable u P :=
    ((iY.div_const _).add (integrable_const _)).add ((iZ.div_const _).const_mul _)
  have good (ω) (hω : ω ∈ A) : |R ω| ≤ u ω :=
    (hg ω hω).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (div_nonneg (hz ω) (by positivity))))
  have all (ω) : |R ω| ≤ u ω + 8000 * b * n ^ 26 := by
    unfold u
    exact (hu ω).trans (by linarith [show 0 ≤ b * (L * a) ^ 3 by positivity])
  have h := (he.trans_le (le_abs_self _)).trans (abs_integral_le_integral_abs.trans
    (integral_abs_le_of_event hA iu good all).1)
  unfold u at h
  rw [integral_add (f := fun ω ↦ Y ω / 2 + b * (L * a) ^ 3)
      ((iY.div_const _).add (integrable_const _)) ((iZ.div_const _).const_mul _),
    integral_add (iY.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_div] at h
  have err : 8000 * b * ((∫ ω, Z ω ∂P) / n ^ 8) + 8000 * b * n ^ 26 * P.real Aᶜ ≤
      8000 * b * (C + 1) * a ^ 3 := by
    calc
      _ ≤ 8000 * b * (C * n ^ 2 / n ^ 8) + 8000 * b * n ^ 26 * (1 / n ^ 34) := by gcongr
      _ = 8000 * b * (C + 1 / n ^ 2) * (1 / n ^ 2) ^ 3 := by field_simp
      _ ≤ _ := by
        have h1 : 1 / n ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hn)
        gcongr
  linarith

/-! ### From a diagonal law to energy -/

/-- Insert the saddle weights into the deterministic estimate. -/
@[blueprint "lem:edge-saddle-remainder"
  (title := /-- The weights at the saddle -/)
  (statement := /-- With \cref{def:edge-saddle,def:edge-drift}, $N,t>0$, $h=z+t\langle G\rangle-\xi$, $d_i=\xi-V_i$, $B_i=D_i/d_i$, $W_i=D_i-c$ and $S=\langle D^2/d^4\rangle$, the bound of \cref{prop:edge-energy-remainder-bound} holds if $|h|\le K$, $|G_{ii}+1/d_i|\le K/d_i^2$ and $|\tau_{ij}|\le K\eta$, for Hermitian $H$ and $\eta=\operatorname{Im}z>0$. -/)
  (proof := /-- The critical equation gives $\sum d_i^{-2}=N/t$ and $\sum |B_i|^2/d_i^2=NS$ by definition. Apply \cref{prop:edge-energy-remainder-bound}. -/)
  (latexEnv := "lemma")]
private theorem saddle_remainder_le [NeZero N] {H : Matrix (Fin N) (Fin N) ℂ} {K : ℝ}
    (D : Fin N → ℝ) (hs : IsEdgeSaddle V t ξ E) (ht : 0 < t)
    (hH : H.IsHermitian) (hz : 0 < z.im) (hh : ‖z + t * greenTrace H z - ξ‖ ≤ K)
    (hg : ∀ i, ‖greenFunction H z i i + ((ξ - V i : ℝ) : ℂ)⁻¹‖ ≤ K * (ξ - V i)⁻¹ ^ 2)
    (hτ : ∀ i j, ‖τ i j‖ ≤ K * z.im) :
    let r := fun i ↦ (ξ - V i)⁻¹
    let B := fun i ↦ (D i : ℂ) * r i
    let W := fun i ↦ ((D i - edgeDrift V D t ξ : ℝ) : ℂ)
    let R := fun w ↦ remainder W B r t (z + t * greenTrace H z - ξ) τ
      (greenFunction H z) (greenFunction H w)
    let S := (N : ℝ)⁻¹ * ∑ i, D i ^ 2 / (ξ - V i) ^ 4
    |(R z - R (conj z)).re / 2| ≤ resolventEnergy W z H / 2 + 8 * S / z.im * K ^ 3 := by
  intro r B W R S
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr : ∑ i, r i ^ 2 ≤ N * t⁻¹ := by
    have he := hs.critical
    simp only [one_div, ← inv_pow] at he
    apply le_of_eq
    apply mul_left_cancel₀ (by positivity : t / N ≠ 0)
    exact he.trans (by field_simp)
  have hS : ∑ i, ‖B i‖ ^ 2 * r i ^ 2 ≤ N * S := by
    unfold S
    rw [mul_inv_cancel_left₀ hN.ne']
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, r]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hg' (i) : ‖greenFunction H z i i + r i‖ ≤ K * r i ^ 2 := by
    rw [show (r i : ℂ) = ((ξ - V i : ℝ) : ℂ)⁻¹ from Complex.ofReal_inv _]
    exact hg i
  exact (remainder_le (W := W) hH hz ht (by simp [W]) (by simp [B]) hr
    (by unfold S; positivity) hS hh hg' hτ).trans_eq (by ring)

/-- At any admissible height the diagonal law gives a uniform energy estimate. -/
@[blueprint "lem:edge-energy-from-diagonal"
  (title := /-- From the diagonal law to the mean energy -/)
  (statement := /-- Assume \cref{def:edge-saddle}, $N>0$, $1/N\le t\le1$, $0<\eta\le1$, $1/N\le\eta^{3/2}$, $L>0$. Let $X$ be Gaussian Hermitian with parameters $t/N,\tau$, $|\tau_{ij}|\le t/N$ and relative moment bounds $\mu$. If the two diagonal error bounds of \cref{lem:edge-saddle-remainder} at $E+i\eta$ hold with $K=Lt\sqrt\eta$ except with probability at most $N^{-34}$, then $\mathbb EY\le16((L+1)^3+8000(2+|\mu_{12}|\sqrt{2}^{12}))t^3\sqrt\eta S$. -/)
  (proof := /-- Use \cref{prop:edge-energy-identity,lem:resolvent-energy-integrable,lem:measurable-good-set}. Apply \cref{lem:edge-saddle-remainder} with $K=(L+1)t\sqrt\eta$ on the good event and with \cref{lem:edge-global-error,lem:edge-entry-envelope} everywhere. Now use \cref{lem:edge-entry-moment,lem:edge-average-remainder}. -/)
  (latexEnv := "lemma")]
private theorem integral_energy_le [NeZero N] (D : Fin N → ℝ) (hs : IsEdgeSaddle V t ξ E)
    {μ : ℕ → ℝ} (hm : HasRelativeMomentBounds X P μ)
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card (Fin N)) τ)
    (hτ : ∀ i j, ‖τ i j‖ ≤ t / N) (ht : (N : ℝ)⁻¹ ≤ t) (ht' : t ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (hq : (N : ℝ)⁻¹ ≤ √η * η) {L : ℝ} (hL : 0 < L) :
    let z := (E : ℂ) + η * Complex.I
    let H := fun ω ↦ diagonal (fun i ↦ (V i : ℂ)) + X ω
    let W := fun i ↦ ((D i - edgeDrift V D t ξ : ℝ) : ℂ)
    P {ω | ‖z + t * greenTrace (H ω) z - ξ‖ ≤ L * t * √η ∧
      ∀ i, ‖greenFunction (H ω) z i i + ((ξ - V i : ℝ) : ℂ)⁻¹‖ ≤
        L * t * √η / (ξ - V i) ^ 2}ᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-34 : ℝ)) →
    ∫ ω, resolventEnergy W z (H ω) ∂P ≤
      16 * ((L + 1) ^ 3 + 8000 * (1 + |μ 12| * √2 ^ 12 + 1)) * t ^ 3 * √η *
        ((N : ℝ)⁻¹ * ∑ i, D i ^ 2 / (ξ - V i) ^ 4) := by
  intro z H W law
  have := hX.isProbabilityMeasure
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : (0 : ℝ) < N := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hz : z.im = η := by simp [z]
  have hz0 : 0 < z.im := by rwa [hz]
  have hH (ω) : (H ω).IsHermitian := (isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)
  have hnη : (N : ℝ)⁻¹ ≤ η :=
    hq.trans (mul_le_of_le_one_left hη.le (Real.sqrt_le_one.mpr hη'))
  have ha : 1 / (N : ℝ) ^ 2 ≤ t * √η := by
    rw [one_div, ← inv_pow, sq]
    exact mul_le_mul ht (hq.trans (mul_le_of_le_one_right (by positivity) hη'))
      (by positivity) ht0.le
  obtain ⟨A, hA, hp, good⟩ := exists_measurableSet_of_measureReal_not_le
    (ENNReal.toReal_le_of_le_ofReal (by positivity) law)
  rw [Real.rpow_neg hn.le, Real.rpow_ofNat, ← one_div] at hp
  obtain ⟨iZ, hZ⟩ := integral_entry_moment_le hm hX hτ ht' hN
  have iY := integrable_resolventEnergy (isHermitian_diagonal_ofReal V) hX hz0 W
  let S := (N : ℝ)⁻¹ * ∑ i, D i ^ 2 / (ξ - V i) ^ 4
  have hS : 0 ≤ S := by unfold S; positivity
  have b0 : 0 ≤ 8 * S / z.im := by positivity
  refine (average_remainder hN (by positivity : 0 ≤ L + 1) (by positivity) ha b0 hA hp iY iZ
    (fun _ ↦ by positivity) hZ (integral_energy_eq D hs hX ht0 hz0) ?_ ?_).trans_eq ?_
  · intro ω hω
    obtain ⟨hh, hg⟩ := good ω hω
    have hk : L * t * √η ≤ (L + 1) * (t * √η) := by
      rw [mul_assoc]; gcongr; linarith
    refine saddle_remainder_le D hs ht0 (hH ω) hz0 (hh.trans hk) (fun i ↦ (hg i).trans ?_)
      (fun i j ↦ (hτ i j).trans ?_)
    · rw [div_eq_mul_inv, ← inv_pow]; gcongr
    · rw [hz, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hq ht0.le).trans ?_
      rw [← mul_assoc t]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by linarith)) hη.le
  · intro ω
    obtain ⟨J, hJ, hy, hj⟩ := exists_entry_bound (X ω)
    have hv : η⁻¹ ≤ N := by simpa using one_div_le_one_div_of_le (by positivity) hnη
    obtain ⟨hh, hg⟩ := global_error (hX.isHermitian ω) hs ht0 ht' hN hη hη' hv hJ hy
    have hcov (i j) : ‖τ i j‖ ≤ 20 * (N : ℝ) ^ 3 * J ^ 2 * z.im := by
      rw [hz]
      refine (hτ i j).trans ((div_le_div_of_nonneg_right ht' hn.le).trans ?_)
      rw [one_div]
      exact hnη.trans (le_mul_of_one_le_left hη.le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
          (one_le_pow₀ hN)) (one_le_pow₀ hJ)))
    exact (saddle_remainder_le D hs ht0 (hH ω) hz0 hh hg hcov).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj b0))
  · rw [hz, mul_pow t, show √η ^ 3 = η * √η by rw [pow_succ, Real.sq_sqrt hη.le]]
    unfold S
    field_simp; ring

end EdgeEnergy

/-! ### The edge scales -/

/-- The mean resolvent energy of a diagonal velocity centred at the edge drift. -/
@[blueprint "thm:edge-energy"
  (title := /-- Mean energy at the right edge -/)
  (statement := /-- Fix $A,\kappa\ge1$. For all large $N$, take a regular saddle at an edge time as in \cref{def:regular-saddle,def:edge-time}, put $\eta=N^{-97/150}$ as in \cref{def:edge-height}, and let $H=\operatorname{diag}V+\sqrt t\,U$ with $U$ from \cref{def:gaussian-ensemble-beta}. For every real vector $D$ let $W=D-c$ with $c$ from \cref{def:edge-drift}. At $E+i\eta$ the energy of \cref{def:resolvent-energy} satisfies $\mathbb E\mathcal E(W)\le C t^3\sqrt\eta\langle D_i^2/(\xi-V_i)^4\rangle$ with $C$ and the threshold depending only on $A,\kappa$. -/)
  (proof := /-- Use \cref{lem:gaussian-ensemble-sqrt-smul,thm:gaussian-hermitian-moments} and \cref{thm:edge-diagonal-law} with failure exponent $34$. By \cref{lem:smaller-power-negligible} we have $1/N\le t\le1$ eventually. Since $\eta^{3/2}=N^{-97/100}\ge1/N$, apply \cref{lem:edge-energy-from-diagonal}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_edge_energy_le.{v} (A κ : ℝ) (hA : 1 ≤ A) (hκ : 1 ≤ κ) :
    ∃ L : ℝ, 0 < L ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} {V D : Fin N → ℝ} {t ξ E β : ℝ}
      {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin N) (Fin N) ℂ},
      N₀ ≤ N → IsEdgeTime N κ t → IsRegularSaddle V t ξ E A → IsGaussianEnsemble U P β →
      let η := edgeHeight N
      let z := (E : ℂ) + η * Complex.I
      let H := fun ω ↦ diagonal (fun k ↦ (V k : ℂ)) + √t • U ω
      let W := fun k ↦ ((D k - edgeDrift V D t ξ : ℝ) : ℂ)
      ∫ ω, resolventEnergy W z (H ω) ∂P ≤
        L * t ^ 3 * √η * ((N : ℝ)⁻¹ * ∑ k, D k ^ 2 / (ξ - V k) ^ 4) := by
  obtain ⟨L, hL, N₀, law⟩ :=
    exists_forall_measure_edge_green_le.{v} A κ 34 hA hκ (by norm_num)
  obtain ⟨μ, moments⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{0, v}
  obtain ⟨M, scale⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((Real.eventually_mul_rpow_le (by norm_num : (-1 : ℝ) < -3 / 10) κ).and
      (Real.eventually_mul_rpow_le (by norm_num : (-3 / 10 : ℝ) < 0) κ)))
  refine ⟨16 * ((L + 1) ^ 3 + 8000 * (1 + |μ 12| * √2 ^ 12 + 1)), by positivity,
    max N₀ (max 1 M), ?_⟩
  intro N V D t ξ E β Ω _ P U hN htime hs hU
  obtain ⟨h₀, h'⟩ := max_le_iff.mp hN
  obtain ⟨h₁, hM⟩ := max_le_iff.mp h'
  let : NeZero N := ⟨by omega⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have hn0 : (0 : ℝ) < N := by linarith
  obtain ⟨lo, hi⟩ := scale N hM
  rw [Real.rpow_neg_one] at lo
  rw [Real.rpow_zero] at hi
  have ht : (N : ℝ)⁻¹ ≤ t := le_of_mul_le_mul_left (lo.trans htime.1) (by linarith)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have he : 0 < edgeHeight N := by unfold edgeHeight; positivity
  have he' : edgeHeight N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hq : (N : ℝ)⁻¹ ≤ √(edgeHeight N) * edgeHeight N := by
    unfold edgeHeight
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht0
  simp only [Fintype.card_fin] at hτ
  exact EdgeEnergy.integral_energy_le D hs.toIsEdgeSaddle (moments hX) hX hτ ht
    (htime.2.trans hi) he he' hq hL (law h₀ htime hs hU)

end RandomMatrix

end
