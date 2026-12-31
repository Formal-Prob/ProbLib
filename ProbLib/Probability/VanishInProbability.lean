/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Convergence to zero in probability on varying probability spaces

Mathlib's `MeasureTheory.TendstoInMeasure` is a statement about functions on one measure space. In
random matrix theory the matrices of different sizes need not live on the same space, and their
coupling is irrelevant for convergence in probability to a deterministic limit. For a family of
functions `f i` on measure spaces `(Ω i, P i)` and a filter `l` on the index set,
`ProbabilityTheory.VanishInProb P l f` says that `P i {ω | ε ≤ ‖f i ω‖}` tends to `0` along `l` for
every `ε > 0`.

## Main definitions

* `ProbabilityTheory.VanishInProb`: convergence to zero in probability.

## Main statements

* `ProbabilityTheory.VanishInProb.add`, `ProbabilityTheory.VanishInProb.mono`,
  `ProbabilityTheory.VanishInProb.of_approx`: the rules of calculation.
* `ProbabilityTheory.VanishInProb.of_eLpNorm`: convergence in `L^p` is sufficient.
* `ProbabilityTheory.vanishInProb_const_iff`: the deterministic case.
* `ProbabilityTheory.forall_tendsto_zero_iff_forall_eventually`: a statement for all sequences of
  parameters is a uniform statement.

## Tags

convergence in probability, convergence in measure
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f g : ∀ i, Ω i → E}

/-- The functions `f i`, each on its own measure space `(Ω i, P i)`, tend to zero in probability
along the filter `l`. No measurability is assumed: the measure of a set that is not measurable is
its outer measure. The `P i` are meant to be probability measures. -/
@[blueprint "def:vanish-in-prob"
  (title := /-- Convergence to zero in probability -/)
  (statement := /-- Let $f_i$ be functions with values in a normed group on probability spaces $(\Omega_i,\mathbb P_i)$, and let $i$ run along a filter. Then $f_i\to0$ in probability if $\mathbb P_i(\|f_i\|\ge\varepsilon)\to0$ for every $\varepsilon>0$. -/)]
def VanishInProb (P : ∀ i, Measure (Ω i)) (l : Filter ι) (f : ∀ i, Ω i → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε ≤ ‖f i ω‖}) l (𝓝 0)

namespace VanishInProb

/-- Comparison. The bound is needed only eventually and almost surely. -/
@[blueprint "lem:vanish-mono"
  (title := /-- Comparison -/)
  (statement := /-- If $g_i\to0$ in probability, \cref{def:vanish-in-prob}, and eventually $\|f_i\|\le\|g_i\|$ almost surely, then $f_i\to0$ in probability. -/)
  (proof := /-- The events for $f_i$ are contained in those for $g_i$. -/)
  (latexEnv := "lemma")]
theorem mono {g : ∀ i, Ω i → F} (hg : VanishInProb P l g)
    (h : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖f i ω‖ ≤ ‖g i ω‖) : VanishInProb P l f := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (.of_forall fun _ ↦ zero_le)
    (h.mono fun _ hi ↦ measure_mono_ae (hi.mono fun _ h hω ↦ hω.trans h))

/-- Functions that can be approximated uniformly by functions that vanish in probability vanish in
probability. -/
@[blueprint "lem:vanish-approx"
  (title := /-- Approximation by functions that vanish in probability -/)
  (statement := /-- If for every $\eta>0$ there are $g_i\to0$ in probability, \cref{def:vanish-in-prob}, with $\|f_i\|\le\|g_i\|+\eta$ almost surely, eventually, then $f_i\to0$ in probability. -/)
  (proof := /-- Take $\eta=\varepsilon/2$. If $\|f_i\|\ge\varepsilon$, then $\|g_i\|\ge\varepsilon/2$. -/)
  (latexEnv := "lemma")]
theorem of_approx (h : ∀ η : ℝ, 0 < η → ∃ g : ∀ i, Ω i → F, VanishInProb P l g ∧
    ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖f i ω‖ ≤ ‖g i ω‖ + η) : VanishInProb P l f := fun ε hε ↦ by
  obtain ⟨g, hg, h⟩ := h (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg (ε / 2) (half_pos hε))
    (.of_forall fun _ ↦ zero_le) (h.mono fun i hi ↦ measure_mono_ae (hi.mono fun ω h hω ↦ ?_))
  change ε ≤ ‖f i ω‖ at hω
  change ε / 2 ≤ ‖g i ω‖
  linarith

/-- A sum of two families that vanish in probability vanishes in probability. -/
@[blueprint "lem:vanish-add"
  (title := /-- Sums that vanish in probability -/)
  (statement := /-- If $f_i\to0$ and $g_i\to0$ in probability, \cref{def:vanish-in-prob}, then $f_i+g_i\to0$ in probability. -/)
  (proof := /-- If $\|f_i+g_i\|\ge\varepsilon$, then $\|f_i\|\ge\varepsilon/2$ or $\|g_i\|\ge\varepsilon/2$. -/)
  (latexEnv := "lemma")]
theorem add (hf : VanishInProb P l f) (hg : VanishInProb P l g) :
    VanishInProb P l fun i ω ↦ f i ω + g i ω := fun ε hε ↦ by
  have h := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
  linarith [norm_add_le (f i ω) (g i ω)]

/-- The negative of a family that vanishes in probability. -/
-- leanbrowse: supporting = negation preserves convergence to zero
@[blueprint "lem:vanish-neg"
  (title := /-- Negation preserves convergence to zero -/)
  (statement := /-- If $f$ vanishes in probability as in \cref{def:vanish-in-prob}, so does $-f$. -/)
  (proof := /-- Use \cref{lem:vanish-mono} and $\|-x\|=\|x\|$. -/)
  (latexEnv := "lemma")]
theorem neg (hf : VanishInProb P l f) : VanishInProb P l fun i ω ↦ -f i ω :=
  hf.mono (.of_forall fun _ ↦ .of_forall fun _ ↦ (norm_neg _).le)

/-- Differences. -/
-- leanbrowse: supporting = differences of vanishing families
@[blueprint "lem:vanish-sub"
  (title := /-- Differences of vanishing families -/)
  (statement := /-- If $f,g$ vanish in probability as in \cref{def:vanish-in-prob}, so does $f-g$. -/)
  (proof := /-- Add $-g$ to $f$ by \cref{lem:vanish-add,lem:vanish-neg}. -/)
  (latexEnv := "lemma")]
theorem sub (hf : VanishInProb P l f) (hg : VanishInProb P l g) :
    VanishInProb P l fun i ω ↦ f i ω - g i ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The zero family. -/
-- leanbrowse: supporting = the zero family
@[blueprint "lem:vanish-zero"
  (title := /-- The zero family -/)
  (statement := /-- The zero family vanishes in probability as in \cref{def:vanish-in-prob}. -/)
  (proof := /-- Every positive threshold gives the empty event. -/)
  (latexEnv := "lemma")]
theorem zero : VanishInProb P l fun i (_ : Ω i) ↦ (0 : E) := fun ε hε ↦ by
  simpa [hε.not_ge] using tendsto_const_nhds

/-- Multiplication by a bounded factor. -/
@[blueprint "lem:vanish-bounded-factor"
  (title := /-- Bounded factors -/)
  (statement := /-- If $g_i\to0$ in probability, \cref{def:vanish-in-prob}, and eventually $\|f_i\|\le K\|g_i\|$ almost surely with a constant $K$, then $f_i\to0$ in probability. -/)
  (proof := /-- We may take $K>0$. If $\|f_i\|\ge\varepsilon$, then $\|g_i\|\ge\varepsilon/K$. -/)
  (latexEnv := "lemma")]
theorem of_le_mul {g : ∀ i, Ω i → F} (hg : VanishInProb P l g) (K : ℝ)
    (h : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ‖f i ω‖ ≤ K * ‖g i ω‖) : VanishInProb P l f := fun ε hε ↦ by
  have hK : 0 < max K 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg (ε / max K 1) (div_pos hε hK)) (.of_forall fun _ ↦ zero_le)
    (h.mono fun i hi ↦ measure_mono_ae (hi.mono fun ω h hω ↦ (div_le_iff₀' hK).2 ?_))
  exact (LE.le.trans hω h).trans (by gcongr; exact le_max_left _ _)

/-- Multiplication by a constant. -/
-- leanbrowse: supporting = constant factors
@[blueprint "lem:vanish-const-mul"
  (title := /-- Constant factors -/)
  (statement := /-- If $f$ takes values in a seminormed ring and vanishes in probability as in \cref{def:vanish-in-prob}, so does $cf$ for fixed $c$. -/)
  (proof := /-- Use \cref{lem:vanish-bounded-factor} with $\|cf\|\le\|c\|\|f\|$. -/)
  (latexEnv := "lemma")]
theorem const_mul {R : Type*} [SeminormedRing R] {f : ∀ i, Ω i → R} (hf : VanishInProb P l f)
    (c : R) : VanishInProb P l fun i ω ↦ c * f i ω :=
  hf.of_le_mul ‖c‖ (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_mul_le _ _)

/-- Products. -/
@[blueprint "lem:vanish-mul"
  (title := /-- Products that vanish in probability -/)
  (statement := /-- If the scalar functions $f_i\to0$ and $g_i\to0$ in probability, \cref{def:vanish-in-prob}, then $f_ig_i\to0$ in probability. -/)
  (proof := /-- If $|f_ig_i|\ge\varepsilon$, then $|f_i|\ge\varepsilon$ or $|g_i|\ge1$. -/)
  (latexEnv := "lemma")]
theorem mul {R : Type*} [SeminormedRing R] {f g : ∀ i, Ω i → R} (hf : VanishInProb P l f)
    (hg : VanishInProb P l g) : VanishInProb P l fun i ω ↦ f i ω * g i ω := fun ε hε ↦ by
  have h := (hf ε hε).add (hg 1 one_pos)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
  have h1 := mul_le_mul_of_nonneg_left hc.2.le (norm_nonneg (f i ω))
  linarith [norm_mul_le (f i ω) (g i ω), hc.1]

/-- Convergence to zero in `L^p` implies convergence in probability. -/
@[blueprint "lem:vanish-lp"
  (title := /-- Convergence in the mean is sufficient -/)
  (statement := /-- Let $0<p<\infty$. If $\|f_i\|_{L^p}\to0$, then $f_i\to0$ in probability, \cref{def:vanish-in-prob}. -/)
  (proof := /-- Markov's inequality. -/)
  (latexEnv := "lemma")]
theorem of_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (h : Tendsto (fun i ↦ eLpNorm (f i) p (P i)) l (𝓝 0)) : VanishInProb P l f := fun ε hε ↦ by
  have h1 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal ε)⁻¹ ^ p.toReal)
    (h.ennrpow_const p.toReal) (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (by simpa))))
  rw [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp hp'), mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (meas_ge_le_mul_pow_eLpNorm_eNorm (P i) hp hp'
      (f := f i) (ε := ENNReal.ofReal ε) (by simpa) (by simp))
  exact (ENNReal.ofReal_le_ofReal hω).trans (ofReal_norm _).le

end VanishInProb

/-- A statement for all choices of parameters `t i` is a uniform statement. -/
@[blueprint "lem:uniform-from-choices"
  (title := /-- Uniformity from arbitrary choices -/)
  (statement := /-- For every $i$ let $S_i$ be a non-empty set and $\varphi_i\colon S_i\to[0,\infty]$. Then $\varphi_i(t_i)\to0$ for all choices $t_i\in S_i$ if and only if $\sup_{S_i}\varphi_i\to0$. -/)
  (proof := /-- If $\sup_{S_i}\varphi_i>\delta$, choose $t_i$ with $\varphi_i(t_i)>\delta$. For the resulting choice this happens only for a negligible set of indices. -/)
  (latexEnv := "lemma")]
theorem forall_tendsto_zero_iff_forall_eventually {T : ι → Type*} {S : ∀ i, Set (T i)}
    (hS : ∀ i, (S i).Nonempty) {φ : ∀ i, T i → ℝ≥0∞} :
    (∀ t : ∀ i, T i, (∀ i, t i ∈ S i) → Tendsto (fun i ↦ φ i (t i)) l (𝓝 0)) ↔
      ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ i in l, ∀ t ∈ S i, φ i t ≤ δ := by
  classical
  refine ⟨fun h δ hδ ↦ ?_, fun h t ht ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦
    (h δ hδ).mono fun i hi ↦ hi _ (ht i)⟩
  let t (i : ι) : T i := if h : ∃ t ∈ S i, δ < φ i t then h.choose else (hS i).some
  have ht (i : ι) : t i ∈ S i := by
    by_cases hi : ∃ t ∈ S i, δ < φ i t
    · simpa only [t, dite_eq_left hi] using hi.choose_spec.1
    · simpa only [t, dite_eq_right hi] using (hS i).some_mem
  filter_upwards [(h t ht).eventually (ge_mem_nhds hδ)] with i hi t' ht'
  by_contra! hc
  have hex : ∃ t ∈ S i, δ < φ i t := ⟨t', ht', hc⟩
  simp only [t, dite_eq_left hex] at hi
  exact hex.choose_spec.2.not_ge hi

/-- Deterministic families vanish in probability if and only if they tend to zero. -/
@[blueprint "lem:vanish-deterministic"
  (title := /-- Deterministic families -/)
  (statement := /-- For deterministic $x_i$ and probability measures $\mathbb P_i$, $x_i\to0$ in probability, \cref{def:vanish-in-prob}, if and only if $\|x_i\|\to0$. -/)
  (proof := /-- The probabilities are $0$ or $1$. -/)
  (latexEnv := "lemma")]
theorem vanishInProb_const_iff [∀ i, IsProbabilityMeasure (P i)] {x : ι → E} :
    (VanishInProb P l fun i (_ : Ω i) ↦ x i) ↔ Tendsto (fun i ↦ ‖x i‖) l (𝓝 0) := by
  have h (ε : ℝ) (i : ι) : P i {_ω | ε ≤ ‖x i‖} = if ε ≤ ‖x i‖ then 1 else 0 := by
    split_ifs with h <;> simp [h]
  simp only [VanishInProb, h]
  refine ⟨fun hx ↦ ?_, fun hx ε hε ↦ ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(hx ε hε).eventually (gt_mem_nhds one_pos)] with i hi
    by_contra hc
    rw [dist_zero_right, norm_norm, not_lt] at hc
    simp [hc] at hi
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx.eventually (gt_mem_nhds hε)] with i hi
    simp [hi.not_ge]

end ProbabilityTheory

end
