/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.CouplingPath

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.LargeDiagonal
import ProbLib.Probability.Gaussian.WignerMatrix
import ProbLib.RandomMatrix.Model.GaussianSubmatrix

/-!
# A common label for two spectra

To compare the eigenvalue with label `i` of `diagonal V + √t U` with the eigenvalue with label `r` of
`diagonal V' + √t U'`, both of size `N`, we embed the two matrices in matrices of size `2N` with the
same noise. The diagonal is extended by `N - i` entries `L` and `i` entries `-L`, respectively by
`N - r` and `r` of them, for a large number `L`. Then both eigenvalues have the label `N`, up to an
error of order `t / L`. The two matrices `U` and `U'` are different blocks of the common noise.

`Matrix.sortedEigenvalues` is in decreasing order with labels from `0`, so the entries `L` come
first. All results hold for the GUE and for the GOE.

## Main definitions

* `RandomMatrix.labelPadding`: the extended diagonal.
* `RandomMatrix.labelShift`: the position of the original entries.

## Main statements

* `RandomMatrix.IsGaussianEnsemble.sqrt_two_smul_submatrix_labelShift`: the law of the block.
* `RandomMatrix.exists_abs_sortedEigenvalues_labelPadding_sub_le`: the error for the eigenvalues.
* `RandomMatrix.exists_padded_coupling_path`: the path of `RandomMatrix.exists_coupling_path` between
  two extended sequences, for powers of `N`.

## Tags

random matrix, eigenvalue, label, Gaussian ensemble, coupling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped NNReal

namespace RandomMatrix

variable {N : ℕ} {V V' : Fin N → ℝ} {i r : Fin N} {L R ϱ c₁ c C e : ℝ}

/-! ### The extended sequence -/

/-- The sequence `V` of length `N`, extended to length `2N` by `N - i` entries `L` before it and `i`
entries `-L` after it. The entry `V i` gets the label `N`. If `V` is decreasing and `|V| ≤ L`, the
extended sequence is decreasing. -/
@[blueprint "def:label-padding"
  (title := /-- Extended sequence -/)
  (statement := /-- For $V\in\mathbb R^N$, a label $0\le i<N$ and $L\in\mathbb R$, let $\hat V\in\mathbb R^{2N}$ consist of $N-i$ entries $L$, then $V_0,\dots,V_{N-1}$, then $i$ entries $-L$. So $\hat V_{N-i+j}=V_j$, and $\hat V_N=V_i$. -/)]
def labelPadding (V : Fin N → ℝ) (i : Fin N) (L : ℝ) (l : Fin (2 * N)) : ℝ :=
  if (l : ℕ) + i < N then L else if h : (l : ℕ) + i - N < N then V ⟨l + i - N, h⟩ else -L

/-- The label in `labelPadding V i L` of the entry with label `j` of `V`, which is `N - i + j`. -/
@[blueprint "def:label-shift"
  (title := /-- Shifted label -/)
  (statement := /-- For labels $0\le i,j<N$ let $e_i(j)=N-i+j$. This is the label of $V_j$ in the sequence extended to $2N$ labels. -/)]
def labelShift (i j : Fin N) : Fin (2 * N) := ⟨N - i + j, by omega⟩

/-- The shift of labels is injective. -/
-- leanbrowse: supporting = routine facts on labels
@[blueprint "lem:label-shift-injective"
  (title := /-- The shift is injective -/)
  (statement := /-- The map $e_i$ of \cref{def:label-shift} is injective. -/)
  (proof := /-- It is a translation. -/)
  (latexEnv := "lemma")]
theorem labelShift_injective (i : Fin N) : Function.Injective (labelShift i) := by
  intro j k h
  have := congrArg Fin.val h
  simp only [labelShift] at this
  exact Fin.ext (by omega)

/-- The label `i` is shifted to `N`. -/
-- leanbrowse: supporting = routine facts on labels
@[blueprint "lem:label-shift-self"
  (title := /-- The common label -/)
  (statement := /-- For the map of \cref{def:label-shift}, $e_i(i)=N$. -/)
  (proof := /-- $N-i+i=N$. -/)
  (latexEnv := "lemma")]
theorem val_labelShift_self (i : Fin N) : (labelShift i i : ℕ) = N := by
  simp only [labelShift]; omega

/-- The entries of `V` in the extended sequence. -/
-- leanbrowse: supporting = routine facts on labels
@[blueprint "lem:label-padding-shift"
  (title := /-- The original entries -/)
  (statement := /-- With \cref{def:label-padding,def:label-shift}, $\hat V_{e_i(j)}=V_j$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
theorem labelPadding_labelShift (V : Fin N → ℝ) (i : Fin N) (L : ℝ) (j : Fin N) :
    labelPadding V i L (labelShift i j) = V j := by
  have h₁ : ¬N - (i : ℕ) + j + i < N := by omega
  have h₂ : N - (i : ℕ) + j + i - N = j := by omega
  simp [labelPadding, labelShift, h₁, h₂]

/-- The other entries. -/
@[blueprint "lem:label-padding-other"
  (title := /-- The new entries -/)
  (statement := /-- Let $l$ be a label that is not in the range of the map $e_i$ of \cref{def:label-shift}. If $l<N-i$, then $\hat V_l=L$ in \cref{def:label-padding}. Otherwise $l\ge2N-i$ and $\hat V_l=-L$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
private theorem labelPadding_of_notMem_range (V : Fin N → ℝ) (i : Fin N) (L : ℝ) {l : Fin (2 * N)}
    (hl : l ∉ Set.range (labelShift i)) : (l : ℕ) + i < N ∧ labelPadding V i L l = L ∨
      2 * N ≤ (l : ℕ) + i ∧ labelPadding V i L l = -L := by
  by_cases h₁ : (l : ℕ) + i < N
  · exact .inl ⟨h₁, by simp [labelPadding, h₁]⟩
  by_cases h₂ : (l : ℕ) + i - N < N
  · exact absurd ⟨⟨l + i - N, h₂⟩, Fin.ext (by simp only [labelShift]; omega)⟩ hl
  · exact .inr ⟨by omega, by simp [labelPadding, h₁, h₂]⟩

/-- The extended sequence has the bound `L`. -/
-- leanbrowse: supporting = routine facts on labels
@[blueprint "lem:label-padding-bound"
  (title := /-- Bound for the extended sequence -/)
  (statement := /-- If $|V_j|\le L$ for all $j$, then $|\hat V_l|\le L$ for all $l$ in \cref{def:label-padding}. -/)
  (proof := /-- The new entries are $\pm L$. -/)
  (latexEnv := "lemma")]
theorem abs_labelPadding_le (hL : ∀ j, |V j| ≤ L) (l : Fin (2 * N)) :
    |labelPadding V i L l| ≤ L := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i)
  unfold labelPadding
  split_ifs
  · exact (abs_of_nonneg hL0).le
  · exact hL _
  · rw [abs_neg, abs_of_nonneg hL0]

/-- The extended sequence of a decreasing sequence is decreasing. -/
@[blueprint "lem:label-padding-antitone"
  (title := /-- The extended sequence is decreasing -/)
  (statement := /-- If $V$ is decreasing and $|V_j|\le L$ for all $j$, then the sequence of \cref{def:label-padding} is decreasing. -/)
  (proof := /-- Compare the three parts. -/)
  (latexEnv := "lemma")]
theorem antitone_labelPadding (hV : Antitone V) (hL : ∀ j, |V j| ≤ L) :
    Antitone (labelPadding V i L) := by
  intro k l hkl
  have hkl : (k : ℕ) ≤ l := hkl
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i)
  have h (j : Fin N) := abs_le.1 (hL j)
  unfold labelPadding
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals first
    | exact le_rfl
    | omega
    | exact (h _).1
    | exact (h _).2
    | linarith
    | exact hV (Fin.le_def.2 (by change (k : ℕ) + i - N ≤ l + i - N; omega))

/-! ### The noise and the eigenvalues -/

section Noise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {U : Ω → Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ}

/-- The quotient of the dimensions. -/
@[blueprint "lem:label-dimension-quotient"
  (title := /-- Quotient of the dimensions -/)
  (statement := /-- If there is a label $0\le i<N$, then $\sqrt{2N/N}=\sqrt2$. -/)
  (proof := /-- $N\ne0$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_card_div (i : Fin N) :
    √(Fintype.card (Fin (2 * N)) / Fintype.card (Fin N)) = √2 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rw [Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_div_cancel_right₀ _ this]

/-- The block of a GOE or GUE matrix of size `2N` on the shifted labels, multiplied by `√2`, is a matrix of
size `N` from the same ensemble. -/
@[blueprint "lem:gaussian-ensemble-label-block"
  (title := /-- The block of a matrix from a Gaussian ensemble -/)
  (statement := /-- Let $\hat U$ be a matrix of size $2N$ from the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, and $e_i$ the map of \cref{def:label-shift}. Then $\sqrt2\,(\hat U_{e_i(j)e_i(k)})_{jk}$ is a matrix of size $N$ from this ensemble. -/)
  (proof := /-- By \cref{lem:gaussian-ensemble-submatrix,lem:label-shift-injective,lem:label-dimension-quotient}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.sqrt_two_smul_submatrix_labelShift {β : ℝ}
    (hU : IsGaussianEnsemble U P β) (i : Fin N) :
    IsGaussianEnsemble (fun ω ↦ √2 • (U ω).submatrix (labelShift i) (labelShift i)) P β := by
  have h := hU.sqrt_smul_submatrix (labelShift_injective i)
  rwa [sqrt_card_div i] at h

open scoped Matrix.Norms.L2Operator in
/-- The deterministic part: the error for a given noise matrix. -/
@[blueprint "lem:label-padding-deterministic"
  (title := /-- Eigenvalues of the extended matrix, deterministic bound -/)
  (statement := /-- Let $u$ be a Hermitian $2N\times2N$ matrix with $\|u\|\le30$, $t\ge0$, $|V_j|\le R$, $0<L$ and $2R+170\sqrt t\le L$. With \cref{def:label-padding,def:label-shift}, $\big|\lambda_{N-i+j}(\operatorname{diag}\hat V+\sqrt{2t}\,u)-\lambda_j(\operatorname{diag}V+\sqrt t\sqrt2\,u_{e_ie_i})\big|\le\frac{3600t}L$. -/)
  (proof := /-- \cref{thm:large-diagonal-entries} with $P=\{l<N-i\}$ and $y=30\sqrt{2t}$, by \cref{lem:label-padding-shift,lem:label-padding-other,lem:label-shift-injective}. -/)
  (latexEnv := "lemma")]
private theorem abs_sortedEigenvalues_labelPadding_sub_le {u : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ}
    (hu : u.IsHermitian) (hu30 : ‖u‖ ≤ 30) {t : ℝ} (ht : 0 ≤ t) (hR : ∀ j, |V j| ≤ R) (hL : 0 < L)
    (hRL : 2 * R + 170 * √t ≤ L) {j : Fin (Fintype.card (Fin N))}
    {k : Fin (Fintype.card (Fin (2 * N)))} (hk : (k : ℕ) = N - i + j) :
    |(diagonal (fun l ↦ (labelPadding V i L l : ℂ)) + √(2 * t) • u).sortedEigenvalues k -
      (diagonal (fun l ↦ (V l : ℂ)) +
        √t • √2 • u.submatrix (labelShift i) (labelShift i)).sortedEigenvalues j| ≤
          3600 * t / L := by
  have hs : √2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hY : ‖√(2 * t) • u‖ ≤ 30 * √(2 * t) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    gcongr
  have hB : (diagonal (fun l ↦ (labelPadding V i L l : ℂ)) + √(2 * t) • u).submatrix
      (labelShift i) (labelShift i) = diagonal (fun l ↦ (V l : ℂ)) +
        √t • √2 • u.submatrix (labelShift i) (labelShift i) := by
    ext a b
    simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
      (labelShift_injective i).eq_iff, labelPadding_labelShift, smul_smul,
      Real.sqrt_mul zero_le_two, mul_comm √t]
  have hcard : #{l : Fin (2 * N) | (l : ℕ) < N - i} = N - i := by
    rw [Fin.card_filter_val_lt]; omega
  rw [← hB]
  refine (abs_sortedEigenvalues_sub_submatrix_le (𝕜 := ℂ) (D := labelPadding V i L)
    (P := {l | (l : ℕ) < N - i}) (labelShift_injective i) (hu.smul (star_trivial _))
      hY hL (R := R) (fun j ↦ ?_) ?_ (fun a ha ↦ ?_) (fun a ha ha' ↦ ?_)
      (by rw [hcard]; exact hk)).trans_eq ?_
  · rw [labelPadding_labelShift]; exact hR j
  · rw [Real.sqrt_mul zero_le_two]
    nlinarith [Real.sqrt_nonneg t]
  · have ha := (mem_filter.1 ha).2
    have hr : a ∉ Set.range (labelShift i) := by
      rintro ⟨b, rfl⟩
      simp only [labelShift] at ha
      omega
    refine ⟨hr, ?_⟩
    rcases labelPadding_of_notMem_range V i L hr with h | h
    · exact h.2.ge
    · omega
  · have ha : ¬(a : ℕ) < N - i := by simpa using ha
    rcases labelPadding_of_notMem_range V i L ha' with h | h
    · omega
    · exact h.2.le
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

open scoped Matrix.Norms.L2Operator in
/-- **A common label.** Let `U` be a GUE or GOE matrix of size `2N`. On an event `A` of probability at
least `1 - exp (-2N)`, which depends only on `U`, the following holds for all labels `i`, all `V`
with `|V| ≤ R`, all `t ≥ 0` and all `L ≥ 2 R + 170 √t`: the eigenvalue with label `N - i + j` of the
extended matrix `diagonal (labelPadding V i L) + √(2t) U` differs by at most `3600 t / L` from the
eigenvalue with label `j` of `diagonal V + √t U_i`, where `U_i` is `√2` times the block of `U` on the
labels `labelShift i`. For `R = N`, `L = N ^ 3`, `t ≤ 1` and
`N ≥ 6` the error is at most `3600 / N ^ 3`. -/
@[blueprint "thm:label-padding"
  (title := /-- A common label -/)
  (statement := /-- Let $\hat U$ be a GUE or a GOE matrix of size $2N$, \cref{def:gaussian-ensemble-beta}. There is an event $A$ with $P(A^c)\le e^{-2N}$ on which the following holds for all $V\in\mathbb R^N$, labels $0\le i,j<N$ and real $t,L,R$ with $t\ge0$, $L>0$, $|V|\le R$ and $2R+170\sqrt t\le L$. With $\hat V$ and $e_i$ from \cref{def:label-padding,def:label-shift}, $U_i=\sqrt2\,(\hat U_{e_i(k)e_i(l)})_{kl}$ and the ordered eigenvalues of \cref{def:sorted-eigenvalues}, $$\big|\lambda_{N-i+j}\big(\operatorname{diag}\hat V+\sqrt{2t}\,\hat U\big)-\lambda_j\big(\operatorname{diag}V+\sqrt t\,U_i\big)\big|\le\frac{3600\,t}L.$$ -/)
  (proof := /-- By \cref{thm:gaussian-hermitian-block-norm} with $u=2N$, $\|\hat U\|\le30$ outside an event of probability $e^{-2N}$. Then apply \cref{lem:label-padding-deterministic}. -/)
  (latexEnv := "theorem")]
theorem exists_abs_sortedEigenvalues_labelPadding_sub_le {β : ℝ} (hU : IsGaussianEnsemble U P β) :
    ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ Real.exp (-(2 * N)) ∧ ∀ ω ∈ A,
      ∀ {V : Fin N → ℝ} {t L R : ℝ} (i : Fin N), 0 ≤ t → 0 < L → (∀ j, |V j| ≤ R) →
        2 * R + 170 * √t ≤ L → ∀ (j : Fin (Fintype.card (Fin N)))
          (k : Fin (Fintype.card (Fin (2 * N)))), (k : ℕ) = N - i + j →
          |(diagonal (fun l ↦ (labelPadding V i L l : ℂ)) + √(2 * t) • U ω).sortedEigenvalues k -
            (diagonal (fun l ↦ (V l : ℂ)) + √t • √2 •
              (U ω).submatrix (labelShift i) (labelShift i)).sortedEigenvalues j| ≤
                3600 * t / L := by
  obtain ⟨s, τ, hG, hσ⟩ : ∃ s τ, IsGaussianHermitian U P s τ ∧
      ∀ a b, |s a b| + ‖τ a b‖ ≤ ((2 / (2 * N : ℕ) : ℝ≥0) : ℝ) := by
    rcases hU with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨_, _, h.toIsGaussianHermitian, fun a b ↦ ?_⟩
      simp only [of_apply, Fintype.card_fin, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      apply le_of_eq
      ring
    · refine ⟨_, _, h.toIsGaussianHermitian, fun a b ↦ ?_⟩
      simp only [of_apply, Matrix.zero_apply, norm_zero, add_zero, Fintype.card_fin]
      rw [abs_of_nonneg (by positivity), ← one_div]
      push_cast
      gcongr
      norm_num
  have h := hG.measureReal_lt_norm_submatrix_le hσ (r := id) (c := id) Function.injective_id
    Function.injective_id (u := 2 * N) (by positivity)
  obtain ⟨B, hB, hBω⟩ : ∃ B, P.real B ≤ Real.exp (-(2 * N)) ∧ ∀ ω ∉ B, 0 < N → ‖U ω‖ ≤ 30 := by
    refine ⟨_, h, fun ω hω hN ↦ ?_⟩
    rw [Set.mem_ofPred_eq, not_lt, submatrix_id_id] at hω
    refine hω.trans ?_
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have e₁ : ((2 / (2 * N : ℕ) : ℝ≥0) : ℝ) * (Fintype.card (Fin (2 * N)) +
        Fintype.card (Fin (2 * N)) + 2 * N) = 6 := by
      rw [Fintype.card_fin]
      push_cast
      field_simp
      norm_num
    rw [e₁]
    have : √6 ≤ 2.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  refine ⟨(toMeasurable P B)ᶜ, (measurableSet_toMeasurable P B).compl, ?_,
    fun ω hω V t L R i ht hL hR hRL j k hk ↦ abs_sortedEigenvalues_labelPadding_sub_le
      (hG.isHermitian ω) (hBω ω (fun h ↦ hω (subset_toMeasurable P B h)) i.pos) ht hR hL hRL hk⟩
  rwa [compl_compl, measureReal_def, measure_toMeasurable]

end Noise

/-! ### The path between two extended sequences -/

/-- The shifted label as a real number. -/
@[blueprint "lem:label-shift-cast"
  (title := /-- The shifted label as a real number -/)
  (statement := /-- For the map of \cref{def:label-shift}, $e_i(j)=N-i+j$ in $\mathbb R$. -/)
  (proof := /-- $i\le N$. -/)
  (latexEnv := "lemma")]
private theorem cast_labelShift (i j : Fin N) : ((labelShift i j : ℕ) : ℝ) = N - i + j := by
  simp only [labelShift]; push_cast [Nat.cast_sub i.isLt.le]; ring

/-- Labels near `N` are shifts of labels near `i`. -/
@[blueprint "lem:label-shift-near"
  (title := /-- Near labels are shifts -/)
  (statement := /-- Let $c_1N\le i<N-c_1N$ and $0\le l<2N$ with $|l-N|\le c_1N$. Then $l=e_i(j)$ for the map of \cref{def:label-shift} and a label $j$ with $|j-i|\le c_1N$. -/)
  (proof := /-- Otherwise $l<N-i$ or $l\ge2N-i$, \cref{lem:label-padding-other}. If $l=e_i(j)$, then $j-i=l-N$ by \cref{lem:label-shift-cast}. -/)
  (latexEnv := "lemma")]
private theorem exists_labelShift_eq (h₁ : c₁ * N ≤ i) (h₂ : i + c₁ * N < N) {l : Fin (2 * N)}
    (hl : |(l : ℝ) - N| ≤ c₁ * N) : ∃ j : Fin N, |(j : ℝ) - i| ≤ c₁ * N ∧ labelShift i j = l := by
  have hl' := abs_le.1 hl
  by_cases h : l ∈ Set.range (labelShift i)
  · obtain ⟨j, rfl⟩ := h
    rw [cast_labelShift] at hl
    exact ⟨j, by convert hl using 2; ring, rfl⟩
  · rcases labelPadding_of_notMem_range (0 : Fin N → ℝ) i 0 h with h | h
    · have : ((l : ℕ) : ℝ) + i < N := by exact_mod_cast h.1
      linarith
    · have : 2 * (N : ℝ) ≤ (l : ℕ) + i := by exact_mod_cast h.1
      linarith

/-- The conditions on near labels for the extended sequence. -/
@[blueprint "lem:label-padding-near"
  (title := /-- The extended sequence at near labels -/)
  (statement := /-- Let $c,C\ge0$ and let $V\in\mathbb R^N$ be rigid near the label $i$ with density $\varrho$, error $e$ and constants $c_1,c,C$, \cref{def:rigid-near}. Then the sequence $\hat V$ of \cref{def:label-padding} satisfies, for labels $k,l$ with $|k-N|,|l-N|\le c_1N$, the bounds $c\frac{l-k}{2N}-e\le\hat V_k-\hat V_l\le4C\frac{l-k}{2N}+e$ if $k\le l$, and $\big|V_i-\hat V_l-\frac{l-N}{N\varrho}\big|\le4C\big(\frac{l-N}{2N}\big)^2+e$. -/)
  (proof := /-- Such labels are shifts, \cref{def:label-shift}, of near labels of $V$ by \cref{lem:label-shift-near,lem:label-shift-cast}, and $\hat V$ has there the entries of $V$, \cref{lem:label-padding-shift}. -/)
  (latexEnv := "lemma")]
private theorem IsRigidNear.labelPadding_near (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hV : IsRigidNear V i ϱ c₁ c C e) {l : Fin (2 * N)} (hl : |(l : ℝ) - N| ≤ c₁ * N) :
    (∀ k : Fin (2 * N), |(k : ℝ) - N| ≤ c₁ * N → k ≤ l →
      c * ((l - k) / (2 * N : ℕ)) - e ≤ labelPadding V i L k - labelPadding V i L l ∧
      labelPadding V i L k - labelPadding V i L l ≤ 4 * C * ((l - k) / (2 * N : ℕ)) + e) ∧
    |V i - labelPadding V i L l - (l - N) / ((2 * N : ℕ) * (ϱ / 2))| ≤
      4 * C * ((l - N) / (2 * N : ℕ)) ^ 2 + e := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 i.pos
  have hcast := cast_labelShift i
  obtain ⟨m, hm, rfl⟩ := exists_labelShift_eq hV.le_label hV.label_lt hl
  rw [labelPadding_labelShift, hcast]
  refine ⟨fun k hk hkl ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := exists_labelShift_eq hV.le_label hV.label_lt hk
    have hjm : j ≤ m := by
      have : N - (i : ℕ) + j ≤ N - i + m := hkl
      exact Fin.le_def.2 (by omega)
    have h0 : 0 ≤ ((m : ℝ) - j) / N := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hjm)) hN.le
    have e₁ : ((N : ℝ) - i + m - (N - i + j)) / (2 * N : ℕ) = (m - j) / N / 2 := by
      push_cast; field_simp; ring
    rw [labelPadding_labelShift, hcast, e₁]
    exact ⟨by linarith [hV.le_sub j m hj hm hjm, mul_nonneg hc h0],
      by linarith [hV.sub_le j m hj hm hjm, mul_nonneg hC h0]⟩
  · refine le_of_eq_of_le ?_ ((hV.abs_sub_le m hm).trans_eq ?_)
    · congr 2
      push_cast
      rw [show 2 * (N : ℝ) * (ϱ / 2) = N * ϱ by ring]
      congr 1; ring
    · push_cast; field_simp; ring

/-- If `V` is rigid near the label `i`, then the extended sequence is rigid near the label `N`. As its
length is `2N`, the density and the window are halved. -/
@[blueprint "lem:label-padding-rigid"
  (title := /-- The extended sequence is rigid -/)
  (statement := /-- Let $c_1,c,C\ge0$, let $V\in\mathbb R^N$ be rigid near the label $i$ with density $\varrho$, error $e$ and constants $c_1,c,C$, \cref{def:rigid-near}, and let $|V_i|+c\le L$. Then the sequence of \cref{def:label-padding} is rigid near the label $N$ with density $\varrho/2$, error $e$ and constants $c_1/2,c,4C$. -/)
  (proof := /-- The label of $V_i$ in $\hat V$ is $N$, \cref{lem:label-shift-self}. Conditions (2) and (3) are \cref{lem:label-padding-near}. For (4), the shifted entries, \cref{def:label-shift,lem:label-shift-cast,lem:label-padding-shift}, satisfy it by (4) for $V$, and the other entries are $\pm L$ on the correct side, \cref{lem:label-padding-other}. -/)
  (latexEnv := "lemma")]
theorem IsRigidNear.labelPadding (hc₁ : 0 ≤ c₁) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hV : IsRigidNear V i ϱ c₁ c C e) (hL : |V i| + c ≤ L) :
    IsRigidNear (labelPadding V i L) (labelShift i i) (ϱ / 2) (c₁ / 2) c (4 * C) e := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 i.pos
  have hiN : ((i : ℕ) : ℝ) < N := Nat.cast_lt.2 i.isLt
  have h₀ : 0 ≤ c₁ * N := by positivity
  have h₁ := hV.le_label
  have h₂ := hV.label_lt
  have hw : c₁ / 2 * ((2 * N : ℕ) : ℝ) = c₁ * N := by push_cast; ring
  have hself : ((labelShift i i : ℕ) : ℝ) = N := by rw [val_labelShift_self]
  have hcast := cast_labelShift i
  have hVi := abs_le.1 (le_sub_iff_add_le.2 hL)
  refine ⟨?_, ?_, fun k l hk hl hkl ↦ ?_, fun k l hk hl hkl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_,
    fun l hl ↦ ?_⟩
  · rw [hw, hself]; linarith
  · rw [hw, hself]; push_cast; linarith
  · rw [hw, hself] at hk hl
    exact ((hV.labelPadding_near hc hC hl).1 k hk hkl).1
  · rw [hw, hself] at hk hl
    exact ((hV.labelPadding_near hc hC hl).1 k hk hkl).2
  · rw [hw, hself] at hl
    rw [labelPadding_labelShift, hself]
    exact (hV.labelPadding_near hc hC hl).2
  · rw [hw, hself] at hl
    rw [labelPadding_labelShift]
    by_cases h : l ∈ Set.range (labelShift i)
    · obtain ⟨j, rfl⟩ := h
      rw [hcast] at hl
      rw [labelPadding_labelShift]
      exact hV.le_sub_left j (by linarith)
    · rcases labelPadding_of_notMem_range V i L h with h | h
      · rw [h.2]; linarith
      · have : 2 * (N : ℝ) ≤ (l : ℕ) + i := by exact_mod_cast h.1
        linarith
  · rw [hw, hself] at hl
    rw [labelPadding_labelShift]
    by_cases h : l ∈ Set.range (labelShift i)
    · obtain ⟨j, rfl⟩ := h
      rw [hcast] at hl
      rw [labelPadding_labelShift]
      exact hV.le_sub_right j (by linarith)
    · rcases labelPadding_of_notMem_range V i L h with h | h
      · have : ((l : ℕ) : ℝ) + i < N := by exact_mod_cast h.1
        linarith
      · rw [h.2]; linarith

/-- The scales for large `N`. -/
@[blueprint "lem:coupling-path-scales"
  (title := /-- Scales for the path -/)
  (statement := /-- Let $0\le\varepsilon<\varepsilon^\prime$, $\varepsilon\le1$ and $K>0$. For large $N$, $N^{-1+\varepsilon}\le1$ and $K\big(N^{-1+\varepsilon}+\frac1{2N}\big)\le\frac14(2N)^{-1+\varepsilon^\prime}$. -/)
  (proof := /-- $\frac1{2N}\le(2N)^{-1+\varepsilon}$, and $N^{-1+\varepsilon}\le2(2N)^{-1+\varepsilon}$. Use \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_path_scales {ε ε' K : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεε' : ε < ε')
    (hK : 0 < K) : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-1 + ε) ≤ 1 ∧
      K * ((N : ℝ) ^ (-1 + ε) + ((2 * N : ℕ) : ℝ)⁻¹) ≤ ((2 * N : ℕ) : ℝ) ^ (-1 + ε') / 4 := by
  have h := (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)).eventually
    (Real.eventually_mul_rpow_le (by linarith : -1 + ε < -1 + ε') (12 * K))
  filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN1
  have h0 : (0 : ℝ) < N := by linarith
  have e₀ : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  set x : ℝ := 2 * N with hx
  have hx0 : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have h₁ : (N : ℝ) ^ (-1 + ε) ≤ 2 * x ^ (-1 + ε) := by
    rw [hx, Real.mul_rpow zero_le_two h0.le, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    have : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have h₂ : x⁻¹ ≤ x ^ (-1 + ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h₃ : 12 * K * x ^ (-1 + ε) ≤ x ^ (-1 + ε') := by
    have h₃ : 12 * K * ((2 * N : ℕ) : ℝ) ^ (-1 + ε) ≤ ((2 * N : ℕ) : ℝ) ^ (-1 + ε') := hN
    rwa [e₀] at h₃
  refine ⟨Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), ?_⟩
  rw [e₀]
  calc _ ≤ K * (2 * x ^ (-1 + ε) + x ^ (-1 + ε)) := by gcongr
    _ = 12 * K * x ^ (-1 + ε) / 4 := by ring
    _ ≤ _ := by gcongr

/-- **The path between two spectra with a common label.** Let `V` be rigid near the label `i` and `V'`
near the label `r`, with the same density, errors at most `N ^ (-1 + ε)`, and `V' r = V i`. For
`ε < ε'` and all large `N` there is a continuously differentiable path `Z` of sequences of length
`2N` between the extended sequences, with velocity at most
`(2N) ^ (-1 + ε') + K (Z ν l - V i) ^ 2`, such that `Z ν` is regular near `V i` down to the scale
`ℓ = (2N) ^ (-1 + ε') / 4`, uniformly in `ν`. This is the scale that
`RandomMatrix.exists_abs_sum_mul_norm_sq_eigenvector_sub_le_rpow` admits if `ε' ≤ a * δ`. The value at
the common label `N` is constant. If `V` and `V'` are decreasing and bounded by `L`, then the labels
of the numbers in the window are correct. All numbers have distance at most `2 L` from `V i`. The constants do not depend on `i`, `r`, `ϱ` and `L`. -/
@[blueprint "thm:padded-coupling-path"
  (title := /-- The path between two spectra with a common label -/)
  (statement := /-- Let $c_1,c,C>0$, $0\le\varepsilon\le1$ and $\varepsilon<\varepsilon^\prime$. There are $K,c_0,c^\prime,C^\prime>0$ and $N_0$ such that the following holds for $N\ge N_0$, all labels $i,r$ and all $\varrho$, $L$ and $e\le N^{-1+\varepsilon}$. Let $V,V^\prime\in\mathbb R^N$ be rigid with density $\varrho$, error $e$ and constants $c_1,c,C$, \cref{def:rigid-near}, near the label $i$ and near the label $r$, respectively. Let $V^\prime_r=V_i=E_0$ and $|E_0|+c\le L$. There is a path $Z^\nu\in\mathbb R^{2N}$ from $\hat V$ to $\hat V^\prime$, \cref{def:label-padding}, with $Z^\nu_N=E_0$ and a continuous derivative $w^\nu$ for $0\le\nu\le1$, and for these $\nu$: (1) $|w^\nu_l|\le(2N)^{-1+\varepsilon^\prime}+K(Z^\nu_l-E_0)^2$ for all $l$; (2) $Z^\nu$ is regular near $E_0$ on the window of size $c_0$ with constants $c^\prime,C^\prime$ down to the scale $\frac14(2N)^{-1+\varepsilon^\prime}$, \cref{def:regular-near}; (3) $|Z^\nu_l-E_0|\le4C\frac{|l-N|}{2N}+e$ for $|l-N|\le c_1N$; (4) if $V,V^\prime$ are decreasing, $|V|,|V^\prime|\le L$ and $|Z^\nu_k-E_0|\le c_0$, then $Z^\nu_l\ge Z^\nu_k$ for $l\le k$ and $Z^\nu_l\le Z^\nu_k$ for $l\ge k$; (5) if $|V|,|V^\prime|\le L$, then $|Z^\nu_l-E_0|\le2L$ for all $l$. -/)
  (proof := /-- The extended sequences are rigid near the same label by \cref{lem:label-padding-rigid,lem:label-shift-self}. Apply \cref{thm:coupling-path} in dimension $2N$, with \cref{lem:coupling-path-scales}. For (4) use \cref{lem:label-padding-antitone}, and for (5) \cref{lem:label-padding-bound}. See also \cref{def:label-shift,lem:label-padding-shift}. -/)
  (latexEnv := "theorem")]
theorem exists_padded_coupling_path {ε ε' : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεε' : ε < ε') :
    ∃ K > 0, ∃ c₀ > 0, ∃ c' > 0, ∃ C' > 0, ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {i r : Fin N}
      {ϱ e L : ℝ}, N₀ ≤ N → e ≤ (N : ℝ) ^ (-1 + ε) → IsRigidNear V i ϱ c₁ c C e →
      IsRigidNear V' r ϱ c₁ c C e → V' r = V i → |V i| + c ≤ L →
      ∃ Z W : ℝ → Fin (2 * N) → ℝ, Z 0 = labelPadding V i L ∧ Z 1 = labelPadding V' r L ∧
        (∀ ν (l : Fin (2 * N)), (l : ℕ) = N → Z ν l = V i) ∧
        (∀ ν ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (W ν) ν) ∧ ContinuousOn W (Set.Icc 0 1) ∧
        ∀ ν ∈ Set.Icc (0 : ℝ) 1,
          (∀ l, |W ν l| ≤ ((2 * N : ℕ) : ℝ) ^ (-1 + ε') + K * (Z ν l - V i) ^ 2) ∧
          IsRegularNear (Z ν) (V i) c₀ c' C' (((2 * N : ℕ) : ℝ) ^ (-1 + ε') / 4) ∧
          (∀ l : Fin (2 * N), |(l : ℝ) - N| ≤ c₁ * N →
            |Z ν l - V i| ≤ 4 * C * (|(l : ℝ) - N| / (2 * N : ℕ)) + e) ∧
          (Antitone V → Antitone V' → (∀ j, |V j| ≤ L) → (∀ j, |V' j| ≤ L) →
            ∀ k l, |Z ν k - V i| ≤ c₀ → (l ≤ k → Z ν k ≤ Z ν l) ∧ (k ≤ l → Z ν l ≤ Z ν k)) ∧
          ((∀ j, |V j| ≤ L) → (∀ j, |V' j| ≤ L) → ∀ l, |Z ν l - V i| ≤ 2 * L) := by
  obtain ⟨K, hK, c₀, hc₀, c', hc', C', hC', h⟩ :=
    exists_coupling_path (half_pos hc₁) hc (by positivity : 0 < 4 * C)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_path_scales hε hε1 hεε' hK)
  refine ⟨K, hK, c₀, hc₀, c', hc', C', hC', N₀, ?_⟩
  intro N V V' i r ϱ e L hN he hV hV' hVV' hL
  obtain ⟨h₁, h₂⟩ := hN₀ N hN
  have hri : labelShift r r = labelShift i i :=
    Fin.ext ((val_labelShift_self r).trans (val_labelShift_self i).symm)
  have hP := hV.labelPadding hc₁.le hc.le hC.le hL
  have hP' := hV'.labelPadding hc₁.le hc.le hC.le (L := L) (by rwa [hVV'])
  rw [hri] at hP'
  have hval : labelPadding V' r L (labelShift i i) = labelPadding V i L (labelShift i i) := by
    rw [← hri, labelPadding_labelShift, hri, labelPadding_labelShift, hVV']
  obtain ⟨Z, W, hZ0, hZ1, hZi, hd, hWc, hZ⟩ := h (he.trans h₁) hP hP' hval
  rw [labelPadding_labelShift] at hZi hZ
  refine ⟨Z, W, hZ0, hZ1, fun ν l hl ↦ ?_, hd, hWc, fun ν hν ↦ ?_⟩
  · rw [← hZi ν, Fin.ext (hl.trans (val_labelShift_self i).symm)]
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hZ ν hν
  have hKe : K * e ≤ ((2 * N : ℕ) : ℝ) ^ (-1 + ε') / 4 := by
    refine le_trans ?_ h₂
    gcongr
    have : 0 ≤ ((2 * N : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have h0 : 0 ≤ ((2 * N : ℕ) : ℝ) ^ (-1 + ε') := by positivity
  have h2 {x y : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) : |x - y| ≤ 2 * L := by
    rw [abs_le] at *
    constructor <;> linarith
  refine ⟨fun l ↦ (g₁ l).trans (by linarith), g₂ _ (le_trans (by gcongr) h₂), fun l hl ↦ ?_,
    fun hVa hVa' hVL hVL' ↦ g₄ (antitone_labelPadding hVa hVL) (antitone_labelPadding hVa' hVL'),
    fun hVL hVL' l ↦ (g₅ l).trans (max_le (h2 (abs_labelPadding_le hVL l) (hVL i))
      (h2 (abs_labelPadding_le hVL' l) (hVL i)))⟩
  have := g₃ l (by
    rw [val_labelShift_self]; push_cast
    rwa [show c₁ / 2 * (2 * (N : ℝ)) = c₁ * N by ring])
  rwa [val_labelShift_self] at this

end RandomMatrix

end
