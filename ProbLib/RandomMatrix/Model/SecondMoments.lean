/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.Probability.Independence.Integration

/-!
# Second moments of the entries of a random matrix

The covariance of a centred complex random variable `h` is determined by the variance `𝔼 |h| ^ 2` and
the pseudo-variance `𝔼 h ^ 2`. We express fullness of a random matrix in these terms, and compute
the second moments of multiples and of sums of independent matrices.

## Main statements

* `RandomMatrix.IsFull.sub_of_moments`, `RandomMatrix.IsFull.congr_moments`: fullness under a change
  of the second moments.
* `RandomMatrix.IsWignerType.varianceMatrix_add`, `RandomMatrix.IsFull.add`: independent sums.

## Tags

random matrix, covariance
-/

public section

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H H' : Ω → Matrix n n ℂ}

/-! ### Variance, pseudo-variance and fullness -/

omit [Fintype n] in
/-- Second moments of the projections of a complex random variable. -/
@[blueprint "lem:integral-re-mul-sq"
  (title := /-- Projections of a complex variable -/)
  (statement := /-- For a square integrable complex random variable $h$ and $w\in\mathbb C$, $\mathbb E(\operatorname{Re}\bar wh)^2=\frac12\big(|w|^2\mathbb E|h|^2+\operatorname{Re}(\bar w^2\,\mathbb Eh^2)\big)$. -/)
  (proof := /-- $(\operatorname{Re}z)^2=\frac12(|z|^2+\operatorname{Re}z^2)$. -/)
  (latexEnv := "lemma")]
theorem integral_re_mul_sq {h : Ω → ℂ} (hh : MemLp h 2 P) (w : ℂ) :
    ∫ ω, (star w * h ω).re ^ 2 ∂P =
      (‖w‖ ^ 2 * ∫ ω, ‖h ω‖ ^ 2 ∂P + (star w * star w * ∫ ω, h ω * h ω ∂P).re) / 2 := by
  have h1 : Integrable (fun ω ↦ ‖h ω‖ ^ 2) P := hh.integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun ω ↦ star w * star w * (h ω * h ω)) P :=
    (hh.integrable_mul hh).const_mul _
  have e (ω : Ω) : (star w * h ω).re ^ 2 =
      (‖w‖ ^ 2 * ‖h ω‖ ^ 2 + (star w * star w * (h ω * h ω)).re) / 2 := by
    have h3 : ‖star w * h ω‖ ^ 2 = ‖w‖ ^ 2 * ‖h ω‖ ^ 2 := by rw [norm_mul, norm_star, mul_pow]
    have h4 : star w * star w * (h ω * h ω) = (star w * h ω) * (star w * h ω) := by ring
    rw [← h3, h4, ← normSq_eq_norm_sq, normSq_apply, mul_re (star w * h ω) (star w * h ω)]
    ring
  have h5 : ∫ ω, (star w * star w * (h ω * h ω)).re ∂P =
      (star w * star w * ∫ ω, h ω * h ω ∂P).re := by
    rw [← integral_const_mul]; exact integral_re h2
  simp only [e]
  have h6 : Integrable (fun ω ↦ (star w * star w * (h ω * h ω)).re) P := h2.re
  rw [integral_div, integral_add (h1.const_mul _) h6, integral_const_mul]
  exact congrArg (fun x ↦ (‖w‖ ^ 2 * ∫ ω, ‖h ω‖ ^ 2 ∂P + x) / 2) h5

/-- A matrix that is `q`-full is `q'`-full for every `q' ≤ q`. -/
@[blueprint "lem:full-mono"
  (title := /-- Fullness is monotone -/)
  (statement := /-- A $q$-full matrix, \cref{def:full}, is $q'$-full for every $q'\le q$. -/)
  (proof := /-- $q'/N\le q/N$. -/)
  (latexEnv := "lemma")]
theorem IsFull.mono {q q' : ℝ} (h : IsFull H P q) (hq : q' ≤ q) : IsFull H P q' :=
  ⟨fun i ↦ (by gcongr : q' / Fintype.card n ≤ q / Fintype.card n).trans (h.1 i),
    fun i j hij w ↦ (by gcongr : q' / Fintype.card n * ‖w‖ ^ 2 ≤ q / Fintype.card n * ‖w‖ ^ 2).trans
      (h.2 i j hij w)⟩

/-- If the variances decrease by at most `c / N` and the pseudo-variances stay the same, fullness
decreases by at most `c`. -/
@[blueprint "lem:full-smaller-variance"
  (title := /-- Fullness after a decrease of the variances -/)
  (statement := /-- Let $H,Z$ be random $N\times N$ matrices with square integrable entries, $c\ge0$, $\mathbb E|z_{ij}|^2\ge\mathbb E|h_{ij}|^2-\frac cN$ for all $i,j$ and $\mathbb Eh_{ij}^2=\mathbb Ez_{ij}^2$ for $i\ne j$. If $H$ is $q$-full, \cref{def:full}, then $Z$ is $(q-c)$-full. -/)
  (proof := /-- By \cref{lem:integral-re-mul-sq}, $\mathbb E(\operatorname{Re}\bar wz_{ij})^2$ is smaller than $\mathbb E(\operatorname{Re}\bar wh_{ij})^2$ by at most $\frac{c|w|^2}{2N}$. -/)
  (latexEnv := "lemma")]
theorem IsFull.sub_of_moments {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'}
    {Z : Ω' → Matrix n n ℂ} {q c : ℝ} (h : IsFull H P q) (hc : 0 ≤ c)
    (hH : ∀ i j, MemLp (fun ω ↦ H ω i j) 2 P) (hZ : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 P')
    (hv : ∀ i j, varianceMatrix H P i j - c / Fintype.card n ≤ varianceMatrix Z P' i j)
    (ht : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P' = ∫ ω, H ω i j * H ω i j ∂P) :
    IsFull Z P' (q - c) := by
  refine ⟨fun i ↦ ?_, fun i j hij w ↦ ?_⟩
  · rw [sub_div]; linarith [h.1 i, hv i i]
  · have h1 := h.2 i j hij w
    have h2 : ∫ ω, ‖H ω i j‖ ^ 2 ∂P - c / Fintype.card n ≤ ∫ ω, ‖Z ω i j‖ ^ 2 ∂P' := hv i j
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w‖)
    have h4 : 0 ≤ ‖w‖ ^ 2 * (c / Fintype.card n) := by positivity
    rw [integral_re_mul_sq (hH i j)] at h1
    rw [integral_re_mul_sq (hZ i j), ht i j hij, sub_div]
    linarith

/-- Fullness depends only on the second moments. -/
@[blueprint "lem:full-second-moments"
  (title := /-- Fullness and second moments -/)
  (statement := /-- Let $H,Z$ be random matrices with square integrable entries, $\mathbb E|h_{ij}|^2=\mathbb E|z_{ij}|^2$ for all $i,j$ and $\mathbb Eh_{ij}^2=\mathbb Ez_{ij}^2$ for $i\ne j$. If $H$ is $q$-full, \cref{def:full}, then so is $Z$. -/)
  (proof := /-- \cref{lem:full-smaller-variance} with $c=0$. -/)
  (latexEnv := "lemma")]
theorem IsFull.congr_moments {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'}
    {Z : Ω' → Matrix n n ℂ} {q : ℝ} (h : IsFull H P q)
    (hH : ∀ i j, MemLp (fun ω ↦ H ω i j) 2 P) (hZ : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 P')
    (hv : ∀ i j, varianceMatrix Z P' i j = varianceMatrix H P i j)
    (ht : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P' = ∫ ω, H ω i j * H ω i j ∂P) :
    IsFull Z P' q := by
  simpa using h.sub_of_moments le_rfl hH hZ (fun i j ↦ by rw [hv]; simp) ht

omit [Fintype n] in
/-- The pseudo-variance is at most the variance. -/
@[blueprint "lem:pseudo-variance-le"
  (title := /-- Pseudo-variance and variance -/)
  (statement := /-- For a complex random variable $h$, $|\mathbb Eh^2|\le\mathbb E|h|^2$. -/)
  (proof := /-- The triangle inequality. -/)
  (latexEnv := "lemma")]
theorem norm_integral_mul_self_le (i j : n) :
    ‖∫ ω, H ω i j * H ω i j ∂P‖ ≤ varianceMatrix H P i j :=
  (norm_integral_le_integral_norm _).trans_eq (by simp [varianceMatrix, sq])

/-- Fullness bounds the pseudo-variance away from the variance. -/
@[blueprint "lem:full-pseudo-variance"
  (title := /-- Fullness and the pseudo-variance -/)
  (statement := /-- If $H$ is $q$-full, \cref{def:full}, with square integrable entries, then $|\mathbb Eh_{ij}^2|\le\mathbb E|h_{ij}|^2-\frac{2q}N$ for $i\ne j$. -/)
  (proof := /-- Take $|w|=1$ with $\bar w^2\,\mathbb Eh_{ij}^2=-|\mathbb Eh_{ij}^2|$ in \cref{lem:integral-re-mul-sq}. -/)
  (latexEnv := "lemma")]
theorem IsFull.norm_integral_mul_self_le {q : ℝ} (h : IsFull H P q) {i j : n} (hij : i ≠ j)
    (hH : MemLp (fun ω ↦ H ω i j) 2 P) :
    ‖∫ ω, H ω i j * H ω i j ∂P‖ ≤ varianceMatrix H P i j - 2 * (q / Fintype.card n) := by
  set b := ∫ ω, H ω i j * H ω i j ∂P
  set u : ℂ := exp ((arg b / 2 : ℝ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have huu : star u * u = 1 := by
    rw [RCLike.star_def, mul_comm, mul_conj, normSq_eq_norm_sq, hu]; simp
  have hb : (‖b‖ : ℂ) * (u * u) = b := by
    rw [← exp_add, ← add_mul]
    convert norm_mul_exp_arg_mul_I b using 4
    push_cast; ring
  have hw : star (I * u) * star (I * u) * b = -(‖b‖ : ℂ) := by
    have h1 : star (I * u) = -I * star u := by simp
    rw [h1, ← hb]
    simp only [norm_mul, norm_real, norm_norm, hu, mul_one]
    linear_combination (‖b‖ * (star u * u) * (star u * u) : ℂ) * I_mul_I -
      (‖b‖ * (star u * u + 1) : ℂ) * huu
  have h1 := h.2 i j hij (I * u)
  rw [integral_re_mul_sq hH, hw, norm_mul, norm_I, hu] at h1
  have h2 : ∫ ω, ‖H ω i j‖ ^ 2 ∂P = varianceMatrix H P i j := rfl
  rw [h2] at h1
  simp only [neg_re, ofReal_re] at h1
  linarith

omit [Fintype n] in
/-- Symmetry of the second moments of a Hermitian matrix. -/
@[blueprint "lem:second-moment-symmetry"
  (title := /-- Symmetry of the second moments -/)
  (statement := /-- For a random Hermitian matrix, $\mathbb E|h_{ji}|^2=\mathbb E|h_{ij}|^2$ and $\mathbb Eh_{ji}^2=\overline{\mathbb Eh_{ij}^2}$. -/)
  (proof := /-- \cref{lem:variance-symmetric} and $h_{ji}=\overline{h_{ij}}$. -/)
  (latexEnv := "lemma")]
theorem moments_symm (hH : ∀ ω, (H ω).IsHermitian) (i j : n) :
    varianceMatrix H P j i = varianceMatrix H P i j ∧
      ∫ ω, H ω j i * H ω j i ∂P = conj (∫ ω, H ω i j * H ω i j ∂P) := by
  have e (ω : Ω) : H ω j i = conj (H ω i j) := ((hH ω).apply j i).symm
  refine ⟨varianceMatrix_comm hH j i, ?_⟩
  rw [← integral_conj]
  simp only [e, map_mul]

omit [Fintype n] in
/-- For a real matrix the pseudo-variance is the variance. -/
@[blueprint "lem:real-pseudo-variance"
  (title := /-- Pseudo-variance of a real entry -/)
  (statement := /-- If the random matrix $H$ is real, then $\mathbb EH_{ij}^2=\mathbb E|H_{ij}|^2$. -/)
  (proof := /-- $h^2=|h|^2$ for real $h$. -/)
  (latexEnv := "lemma")]
theorem integral_mul_self_of_real (him : ∀ ω i j, (H ω i j).im = 0) (i j : n) :
    ∫ ω, H ω i j * H ω i j ∂P = varianceMatrix H P i j := by
  rw [varianceMatrix, of_apply, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change H ω i j * H ω i j = ((‖H ω i j‖ ^ 2 : ℝ) : ℂ)
  rw [← normSq_eq_norm_sq, ← mul_conj, conj_eq_iff_im.2 (him ω i j)]

/-! ### Multiples and independent sums -/

omit [Fintype n] in
/-- Variances of a real multiple. -/
@[blueprint "lem:variance-matrix-smul"
  (title := /-- Variances of a multiple -/)
  (statement := /-- For $c\in\mathbb R$ the variance matrix, \cref{def:variance-matrix}, of $cH$ is $c^2$ times that of $H$, and $\mathbb E(ch_{ij})^2=c^2\,\mathbb Eh_{ij}^2$. -/)
  (proof := /-- Linearity. -/)
  (latexEnv := "lemma")]
theorem varianceMatrix_smul (H : Ω → Matrix n n ℂ) (P : Measure Ω) (c : ℝ) (i j : n) :
    varianceMatrix (fun ω ↦ c • H ω) P i j = c ^ 2 * varianceMatrix H P i j ∧
      ∫ ω, (c • H ω) i j * (c • H ω) i j ∂P = (c : ℂ) ^ 2 * ∫ ω, H ω i j * H ω i j ∂P := by
  constructor
  · simp only [varianceMatrix, of_apply, Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    exact integral_const_mul _ _
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Matrix.smul_apply, real_smul]
    ring

/-- A real multiple of a full matrix is full. -/
@[blueprint "lem:full-smul"
  (title := /-- Fullness of a multiple -/)
  (statement := /-- If $H$ is $q$-full, \cref{def:full}, and $c\in\mathbb R$, then $cH$ is $c^2q$-full. -/)
  (proof := /-- Both sides of the defining inequalities scale with $c^2$, see \cref{lem:variance-matrix-smul}. -/)
  (latexEnv := "lemma")]
theorem IsFull.smul {q : ℝ} (h : IsFull H P q) (c : ℝ) :
    IsFull (fun ω ↦ c • H ω) P (c ^ 2 * q) := by
  refine ⟨fun i ↦ ?_, fun i j hij w ↦ ?_⟩
  · rw [(varianceMatrix_smul H P c i i).1, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.1 i) (sq_nonneg c)
  · have e (ω : Ω) : (star w * (c • H ω) i j).re ^ 2 = c ^ 2 * (star w * H ω i j).re ^ 2 := by
      rw [Matrix.smul_apply, mul_smul_comm, real_smul, re_ofReal_mul, mul_pow]
    simp only [e]
    rw [integral_const_mul, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 i j hij w) (sq_nonneg c)

omit [Fintype n] in
/-- Second moments of the sum of two independent complex variables, one of which is centred. -/
@[blueprint "lem:second-moments-independent-sum"
  (title := /-- Second moments of a sum of two variables -/)
  (statement := /-- Let $f,g$ be independent square integrable complex random variables and $\mathbb Ef=0$. Then $\mathbb E|f+g|^2=\mathbb E|f|^2+\mathbb E|g|^2$ and $\mathbb E(f+g)^2=\mathbb Ef^2+\mathbb Eg^2$. -/)
  (proof := /-- The mixed terms $\mathbb E f\bar g$ and $\mathbb Efg$ vanish. -/)
  (latexEnv := "lemma")]
private theorem integral_add_sq {f g : Ω → ℂ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (hfg : IndepFun f g P) (h0 : ∫ ω, f ω ∂P = 0) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P = ∫ ω, ‖f ω‖ ^ 2 ∂P + ∫ ω, ‖g ω‖ ^ 2 ∂P ∧
      ∫ ω, (f ω + g ω) * (f ω + g ω) ∂P = ∫ ω, f ω * f ω ∂P + ∫ ω, g ω * g ω ∂P := by
  have hg' : MemLp (fun ω ↦ conj (g ω)) 2 P := hg.star
  have hx : ∫ ω, f ω * conj (g ω) ∂P = 0 := by
    have hi : IndepFun f (fun ω ↦ conj (g ω)) P :=
      hfg.comp measurable_id (continuous_conj.measurable)
    rw [hi.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg'.aestronglyMeasurable, h0,
      zero_mul]
  have hy : ∫ ω, f ω * g ω ∂P = 0 := by
    rw [hfg.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable, h0,
      zero_mul]
  have hfg1 : Integrable (fun ω ↦ f ω * conj (g ω)) P := hf.integrable_mul hg'
  have hfg2 : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  have hff : Integrable (fun ω ↦ f ω * f ω) P := hf.integrable_mul hf
  have hgg : Integrable (fun ω ↦ g ω * g ω) P := hg.integrable_mul hg
  have hnf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have hng : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := hg.integrable_norm_pow two_ne_zero
  constructor
  · have e (ω : Ω) : ‖f ω + g ω‖ ^ 2 =
        (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) + 2 * (f ω * conj (g ω)).re := by
      rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq]
    have hre : Integrable (fun ω ↦ 2 * (f ω * conj (g ω)).re) P := hfg1.re.const_mul 2
    have hz : ∫ ω, (f ω * conj (g ω)).re ∂P = 0 := (integral_re hfg1).trans (by rw [hx]; rfl)
    have hs : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) P := hnf.add hng
    simp only [e]
    rw [integral_add hs hre, integral_const_mul, hz, mul_zero, add_zero,
      integral_add hnf hng]
  · have e (ω : Ω) : (f ω + g ω) * (f ω + g ω) = (f ω * f ω + g ω * g ω) + 2 * (f ω * g ω) := by
      ring
    have hs : Integrable (fun ω ↦ f ω * f ω + g ω * g ω) P := hff.add hgg
    simp only [e]
    rw [integral_add hs (hfg2.const_mul 2), integral_const_mul, hy, mul_zero, add_zero,
      integral_add hff hgg]

omit [Fintype n] in
/-- Variances and pseudo-variances of independent Wigner type matrices add up. -/
@[blueprint "lem:variance-matrix-add"
  (title := /-- Variances of an independent sum -/)
  (statement := /-- Let $H,H'$ be independent Wigner type matrices, \cref{def:wigner-type}. The variance matrix, \cref{def:variance-matrix}, of $H+H'$ is the sum of the variance matrices, and $\mathbb E(h_{ij}+h'_{ij})^2=\mathbb Eh_{ij}^2+\mathbb E(h'_{ij})^2$. -/)
  (proof := /-- By \cref{lem:second-moments-independent-sum}. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.varianceMatrix_add (h : IsWignerType H P) (h' : IsWignerType H' P)
    (hind : IndepFun H H' P) (i j : n) :
    varianceMatrix (fun ω ↦ H ω + H' ω) P i j = varianceMatrix H P i j + varianceMatrix H' P i j ∧
      ∫ ω, (H ω + H' ω) i j * (H ω + H' ω) i j ∂P =
        ∫ ω, H ω i j * H ω i j ∂P + ∫ ω, H' ω i j * H' ω i j ∂P := by
  have := h.iIndep.isProbabilityMeasure
  exact integral_add_sq (h.memLp_two i j) (h'.memLp_two i j)
    (hind.comp (φ := fun M : Matrix n n ℂ ↦ M i j) (ψ := fun M : Matrix n n ℂ ↦ M i j)
      Matrix.measurable_apply Matrix.measurable_apply) (h.integral_eq_zero i j)

/-- Fullness of independent Wigner type matrices adds up. -/
@[blueprint "lem:full-add"
  (title := /-- Fullness of an independent sum -/)
  (statement := /-- Let $H,H'$ be independent Wigner type matrices, \cref{def:wigner-type}. If $H$ is $q$-full and $H'$ is $q'$-full, \cref{def:full}, then $H+H'$ is $(q+q')$-full. -/)
  (proof := /-- By \cref{lem:variance-matrix-add,lem:integral-re-mul-sq} the second moments $\mathbb E(\operatorname{Re}\bar wh_{ij})^2$ add up. -/)
  (latexEnv := "lemma")]
theorem IsFull.add {q q' : ℝ} (hq : IsFull H P q) (hq' : IsFull H' P q') (h : IsWignerType H P)
    (h' : IsWignerType H' P) (hind : IndepFun H H' P) :
    IsFull (fun ω ↦ H ω + H' ω) P (q + q') := by
  refine ⟨fun i ↦ ?_, fun i j hij w ↦ ?_⟩
  · rw [(h.varianceMatrix_add h' hind i i).1, add_div]
    exact add_le_add (hq.1 i) (hq'.1 i)
  · obtain ⟨e₁, e₂⟩ := h.varianceMatrix_add h' hind i j
    have e₃ : ∫ ω, ‖(H ω + H' ω) i j‖ ^ 2 ∂P = ∫ ω, ‖H ω i j‖ ^ 2 ∂P + ∫ ω, ‖H' ω i j‖ ^ 2 ∂P := e₁
    have hL : MemLp (fun ω ↦ (H ω + H' ω) i j) 2 P := (h.memLp_two i j).add (h'.memLp_two i j)
    have h₁ := hq.2 i j hij w
    have h₂ := hq'.2 i j hij w
    rw [integral_re_mul_sq (h.memLp_two i j)] at h₁
    rw [integral_re_mul_sq (h'.memLp_two i j)] at h₂
    rw [integral_re_mul_sq hL, e₂, e₃, mul_add, mul_add, add_re, add_div]
    linarith

end RandomMatrix

end
