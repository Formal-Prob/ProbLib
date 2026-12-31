/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import ProbLib.Probability.StochasticDomination.Basic

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegrableOn
import ProbLib.Probability.Concentration.Freezing

/-!
# Stochastic domination and moments

A family of random variables is stochastically dominated by a deterministic control parameter as
soon as its `Lᵖ` norms are, up to constants, for arbitrarily large `p`. The converse holds for
families whose moments grow at most polynomially in the size. The file also contains the passage
from deterministic to random coefficients.

Bounds on moments are stated for `eLpNorm`. This norm is infinite for functions that are not almost
everywhere strongly measurable, so that a finite bound contains both measurability and
integrability. `MeasureTheory.eLpNorm_natCast_le_of_integral_norm_pow_le` converts bounds
on `∫ ‖X‖ ^ p`.

## Main statements

* `ProbabilityTheory.StochDominated.of_eLpNorm_le`: from moments to stochastic domination.
* `ProbabilityTheory.StochDominated.eLpNorm_le`, `ProbabilityTheory.StochDominated.integral_le`:
  from stochastic domination to moments and expectations.
* `ProbabilityTheory.StochDominated.of_indepFun`: a bound that is uniform in a deterministic
  parameter holds for an independent random parameter.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}

/-- **Markov's inequality** for the `Lᵖ` norm, at the scale given by a bound on that norm. If the
scale vanishes, so does the function. -/
private lemma measure_lt_norm_le_of_eLpNorm_le {f : Ω → E} {p : ℕ} (hp : p ≠ 0) {C s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) (h : eLpNorm f p P ≤ ENNReal.ofReal (C * s)) :
    P {ω | t * s < ‖f ω‖} ≤ ENNReal.ofReal ((|C| / t) ^ p) := by
  have hf : AEStronglyMeasurable f P := by
    by_contra hf
    simp [eLpNorm_of_not_aestronglyMeasurable hf] at h
  have hp' : (p : ℝ≥0∞) ≠ 0 := by simpa using hp
  rcases hs.eq_or_lt with rfl | hs
  · have h0 : f =ᵐ[P] 0 := (eLpNorm_eq_zero_iff hp').1 (by simpa using h)
    refine (measure_mono_null ?_ (ae_iff.1 h0)).trans_le zero_le
    exact fun ω hω h0 ↦ by simp [show f ω = 0 from h0] at hω
  have hts : 0 < t * s := by positivity
  calc P {ω | t * s < ‖f ω‖} ≤ P {ω | ENNReal.ofReal (t * s) ≤ ‖f ω‖ₑ} := by
        refine measure_mono fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (ENNReal.ofReal (t * s))⁻¹ ^ p * eLpNorm f p P ^ p := by
        simpa using meas_ge_le_mul_pow_eLpNorm_eNorm P hp' (ENNReal.natCast_ne_top p)
          (ENNReal.ofReal_pos.2 hts).ne' (fun h ↦ absurd h ENNReal.ofReal_ne_top) (f := f)
    _ ≤ (ENNReal.ofReal (t * s))⁻¹ ^ p * ENNReal.ofReal (|C| * s) ^ p := by
        gcongr
        exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self C))
    _ = ENNReal.ofReal ((|C| / t) ^ p) := by
        rw [← mul_pow, ← ENNReal.ofReal_inv_of_pos hts, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity)]
        congr 2
        field_simp

/-- On a set of small measure, the `Lᵖ` norm is small compared with the `L²ᵖ` norm. -/
private lemma eLpNorm_restrict_le_mul_rpow {f : Ω → E} (hf : AEStronglyMeasurable f P) {p : ℕ}
    (hp : p ≠ 0) (T : Set Ω) :
    eLpNorm f p (P.restrict T) ≤ eLpNorm f ↑(2 * p) P * P T ^ (1 / (2 * p : ℝ)) := by
  have hpq : (p : ℝ≥0∞) ≤ ↑(2 * p) := by exact_mod_cast (by lia : p ≤ 2 * p)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict).trans ?_
  have he : 1 / (p : ℝ≥0∞).toReal - 1 / (↑(2 * p) : ℝ≥0∞).toReal = 1 / (2 * p : ℝ) := by
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    simp only [ENNReal.toReal_natCast]
    push_cast
    field_simp
    norm_num
  rw [Measure.restrict_apply_univ, he]
  gcongr
  exact Measure.restrict_le_self

end MeasureTheory

namespace ProbabilityTheory.StochDominated

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {size : ι → ℕ} {E : Type*} [NormedAddCommGroup E] {X : ∀ i, Ω i → E} {Y : ι → ℝ}

/-- **From moments to stochastic domination.** If for arbitrarily large `p` the `Lᵖ` norm of `X i`
is at most a constant multiple of `Y i`, the constant depending on `p` only, then `‖X‖ ≺ Y`. -/
@[blueprint "lem:stoch-dominated-of-moments"
  (title := /-- From moments to stochastic domination -/)
  (statement := /-- Let $Y_i\ge0$ be deterministic. Suppose that for arbitrarily large integers $p$ there is $C_p$ with $\|X_i\|_p\le C_pY_i$ for all indices of large size. Then $|X|\prec Y$. -/)
  (proof := /-- For given $\varepsilon,D$ choose $p\ge(D+1)/\varepsilon$. By Markov's inequality $\mathbb P(|X|>N^\varepsilon Y)\le C_p^pN^{-\varepsilon p}\le C_p^pN^{-D-1}$, which is at most $N^{-D}$ by \cref{lem:size-absorb-const}. -/)
  (latexEnv := "lemma")]
theorem of_eLpNorm_le (hY : ∀ i, 0 ≤ Y i)
    (h : ∃ᶠ p : ℕ in atTop, ∃ C : ℝ, ∀ᶠ i in comap size atTop,
      eLpNorm (X i) p (P i) ≤ ENNReal.ofReal (C * Y i)) :
    StochDominated P size (fun i ω ↦ ‖X i ω‖) fun i _ ↦ Y i := by
  intro ε hε
  rw [overwhelminglyLikely_iff_eventually]
  intro D hD
  obtain ⟨p, ⟨C, hC⟩, hp⟩ := (h.and_eventually (eventually_ge_atTop ⌈(D + 1) / ε⌉₊)).exists
  have hpD : D + 1 ≤ ε * p := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, mul_zero] at hpD
    linarith
  filter_upwards [hC, eventually_le_size size 1,
    eventually_const_mul_rpow_le size (|C| ^ p) (show -(D + 1) < -D by linarith)] with i hi h1 h2
  have h0 : (0 : ℝ) < size i := by linarith
  have hc : {ω | ‖X i ω‖ ≤ (size i : ℝ) ^ ε * Y i}ᶜ = {ω | (size i : ℝ) ^ ε * Y i < ‖X i ω‖} := by
    ext; simp
  rw [hc]
  refine (measure_lt_norm_le_of_eLpNorm_le hp0 (hY i) (by positivity) hi).trans
    (ENNReal.ofReal_le_ofReal (le_trans ?_ h2))
  rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((size i : ℝ) ^ ε), ← Real.rpow_mul h0.le,
    ← Real.rpow_neg h0.le]
  gcongr

/-- **From stochastic domination to moments.** If `‖X‖ ≺ Y` for a deterministic `Y` that is not
smaller than a power of the size, and the `L²ᵖ` norm of `X` grows at most polynomially in the
size, then the `Lᵖ` norm of `X` is at most `N ^ ε * Y` for large sizes. -/
@[blueprint "lem:moments-of-stoch-dominated"
  (title := /-- From stochastic domination to moments -/)
  (statement := /-- Let $|X|\prec Y$ with $Y$ deterministic and $Y_i\ge N_i^{-c}$ for all indices of large size. Suppose that $\|X_i\|_{2p}\le N_i^C$ for all indices of large size. Then for every $\varepsilon>0$ one has $\|X_i\|_p\le N_i^\varepsilon Y_i$ for all indices of large size. -/)
  (proof := /-- Split $X$ according to whether $|X|\le N^{\varepsilon/2}Y$. The complement $T$ of this event has probability at most $N^{-D}$ with $D=2p(|C|+|c|+1)$. By Hölder's inequality the contribution of $T$ is at most $N^CN^{-D/2p}\le N^{-1}Y$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_le [∀ i, IsProbabilityMeasure (P i)]
    (h : StochDominated P size (fun i ω ↦ ‖X i ω‖) fun i _ ↦ Y i) {c C : ℝ}
    (hY : ∀ᶠ i in comap size atTop, (size i : ℝ) ^ (-c) ≤ Y i) {p : ℕ} (hp : 1 ≤ p)
    (hX : ∀ᶠ i in comap size atTop,
      eLpNorm (X i) ↑(2 * p) (P i) ≤ ENNReal.ofReal ((size i : ℝ) ^ C)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in comap size atTop, eLpNorm (X i) p (P i) ≤ ENNReal.ofReal ((size i : ℝ) ^ ε * Y i) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hD := overwhelminglyLikely_iff_eventually.1 (h _ (half_pos hε))
    (2 * p * (|C| + |c| + 1)) (by positivity)
  filter_upwards [hY, hX, hD, eventually_le_size size 1,
    eventually_const_mul_rpow_le size 2 (half_lt_self hε)] with i hYi hXi hDi h1 h2
  have h0 : (0 : ℝ) < size i := by linarith
  have hY0 : 0 < Y i := (by positivity : (0 : ℝ) < (size i : ℝ) ^ (-c)).trans_le hYi
  have hm : AEStronglyMeasurable (X i) (P i) := by
    by_contra hf
    simp [eLpNorm_of_not_aestronglyMeasurable hf] at hXi
  set B := {ω | ‖X i ω‖ ≤ (size i : ℝ) ^ (ε / 2) * Y i}ᶜ with hB
  set T := toMeasurable (P i) B
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hgood : eLpNorm (Tᶜ.indicator (X i)) p (P i) ≤
      ENNReal.ofReal ((size i : ℝ) ^ (ε / 2) * Y i) := by
    refine (eLpNorm_le_of_ae_bound (hm.indicator hT.compl) (.of_forall fun ω ↦ ?_)).trans_eq
      (by rw [measure_univ, ENNReal.one_rpow, one_mul])
    by_cases hω : ω ∈ T
    · simpa [hω] using by positivity
    · have : ω ∉ B := fun h ↦ hω (subset_toMeasurable _ _ h)
      simpa [hω, hB] using this
  have hbad : eLpNorm (T.indicator (X i)) p (P i) ≤
      ENNReal.ofReal ((size i : ℝ) ^ (ε / 2) * Y i) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet]
    refine (eLpNorm_restrict_le_mul_rpow hm (by lia) T).trans ?_
    rw [measure_toMeasurable]
    calc _ ≤ ENNReal.ofReal ((size i : ℝ) ^ C) *
          ENNReal.ofReal ((size i : ℝ) ^ (-(2 * p * (|C| + |c| + 1)))) ^ (1 / (2 * p : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal ((size i : ℝ) ^ (C - (|C| + |c| + 1))) := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul h0.le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0]
          congr 2
          field_simp
          ring
      _ ≤ ENNReal.ofReal ((size i : ℝ) ^ (ε / 2) * Y i) := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left hYi
            (by positivity)))
          rw [← Real.rpow_add h0]
          exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self C, le_abs_self c])
  have hs : X i = Tᶜ.indicator (X i) + T.indicator (X i) :=
    (Set.indicator_compl_add_self T (X i)).symm
  rw [hs]
  refine (eLpNorm_add_le (by exact_mod_cast hp)).trans ((add_le_add hgood hbad).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- **From stochastic domination to moments, bounded case.** If `‖X‖ ≺ Y` for a deterministic `Y`
that is not smaller than a power of the size, and `X` is almost surely bounded by a power of the
size, then `E ‖X‖ ^ p ≤ N ^ ε * Y ^ p` for large sizes. -/
@[blueprint "lem:moments-of-stoch-dominated-bounded"
  (title := /-- From stochastic domination to moments, bounded case -/)
  (statement := /-- Let $|X|\prec Y$ with $Y$ deterministic and $Y_i\ge N_i^{-c}$. Suppose that $X_i$ is measurable and $|X_i|\le N_i^C$ almost surely. Then for every integer $p\ge0$ and $\varepsilon>0$ one has $\mathbb E|X_i|^p\le N_i^\varepsilon Y_i^p$ for all indices of large size. -/)
  (proof := /-- \cref{lem:moments-of-stoch-dominated} with $\varepsilon/p$. -/)
  (latexEnv := "lemma")]
theorem integral_norm_pow_le [∀ i, IsProbabilityMeasure (P i)]
    (h : StochDominated P size (fun i ω ↦ ‖X i ω‖) fun i _ ↦ Y i) {c C : ℝ}
    (hY : ∀ᶠ i in comap size atTop, (size i : ℝ) ^ (-c) ≤ Y i)
    (hm : ∀ i, AEStronglyMeasurable (X i) (P i))
    (hX : ∀ᶠ i in comap size atTop, ∀ᵐ ω ∂P i, ‖X i ω‖ ≤ (size i : ℝ) ^ C) (p : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in comap size atTop, ∫ ω, ‖X i ω‖ ^ p ∂P i ≤ (size i : ℝ) ^ ε * Y i ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · filter_upwards [eventually_le_size size 1] with i hi
    simpa using Real.one_le_rpow hi hε.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hX' : ∀ᶠ i in comap size atTop,
      eLpNorm (X i) ↑(2 * p) (P i) ≤ ENNReal.ofReal ((size i : ℝ) ^ C) :=
    hX.mono fun i hi ↦ (eLpNorm_le_of_ae_bound (hm i) hi).trans_eq
      (by rw [measure_univ, ENNReal.one_rpow, one_mul])
  filter_upwards [h.eLpNorm_le hY hp hX' (div_pos hε hp0), hY, eventually_le_size size 1]
    with i hi hYi h1
  have h0 : (0 : ℝ) < size i := by linarith
  have hY0 : 0 < Y i := (by positivity : (0 : ℝ) < (size i : ℝ) ^ (-c)).trans_le hYi
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    ((hm i).norm.aemeasurable.pow_const p).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ p) ∂P i = eLpNorm (X i) p (P i) ^ p := by
        rw [eLpNorm_natCast_pow_eq_lintegral hp.ne' (hm i)]
        exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal ((size i : ℝ) ^ (ε / p) * Y i) ^ p := by gcongr
    _ = ENNReal.ofReal ((size i : ℝ) ^ ε * Y i ^ p) := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_mul_natCast h0.le,
          div_mul_cancel₀ _ hp0.ne']

/-- **Expectations.** If `X ≺ y` for real random variables `X` and a deterministic `y` that is not
smaller than a power of the size, and `X` is at most a power of the size, then
`E X ≤ N ^ ε * y` for large sizes. No sign is assumed; a non-integrable `X` has integral `0`. -/
@[blueprint "lem:stoch-dominated-integral"
  (title := /-- Expectations of dominated variables -/)
  (statement := /-- Let $X\prec y$ with $y$ deterministic and $y_i\ge N_i^{-c}$. Suppose that $X_i$ is measurable and $X_i\le N_i^C$ almost surely. Then for every $\varepsilon>0$ one has $\mathbb EX_i\le N_i^\varepsilon y_i$ for all indices of large size. -/)
  (proof := /-- Apply \cref{lem:moments-of-stoch-dominated-bounded} with $p=1$ to $\max(X,0)$. -/)
  (latexEnv := "lemma")]
theorem integral_le [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → ℝ}
    (h : StochDominated P size X fun i _ ↦ Y i) {c C : ℝ}
    (hY : ∀ᶠ i in comap size atTop, (size i : ℝ) ^ (-c) ≤ Y i)
    (hm : ∀ i, AEStronglyMeasurable (X i) (P i))
    (hX : ∀ᶠ i in comap size atTop, ∀ᵐ ω ∂P i, X i ω ≤ (size i : ℝ) ^ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in comap size atTop, ∫ ω, X i ω ∂P i ≤ (size i : ℝ) ^ ε * Y i := by
  have hn (i : ι) (ω : Ω i) : ‖X i ω ⊔ 0‖ = X i ω ⊔ 0 := Real.norm_of_nonneg (le_max_right _ _)
  have h1 : StochDominated P size (fun i ω ↦ ‖X i ω ⊔ 0‖) fun i _ ↦ Y i := by
    refine fun δ hδ ↦ (h δ hδ).mono_eventually ?_
    filter_upwards [hY] with i hi ω hω
    have hY0 : 0 ≤ Y i := (by positivity : (0 : ℝ) ≤ (size i : ℝ) ^ (-c)).trans hi
    simp only [Set.mem_ofPred_eq, hn] at hω ⊢
    exact max_le hω (by positivity)
  have hm' (i : ι) : AEStronglyMeasurable (fun ω ↦ X i ω ⊔ 0) (P i) :=
    (hm i).sup aestronglyMeasurable_const
  have hX' : ∀ᶠ i in comap size atTop, ∀ᵐ ω ∂P i, ‖X i ω ⊔ 0‖ ≤ (size i : ℝ) ^ C :=
    hX.mono fun i hi ↦ hi.mono fun ω hω ↦ (hn i ω).trans_le (max_le hω (by positivity))
  filter_upwards [h1.integral_norm_pow_le hY hm' hX' 1 hε, hX', hY] with i hi hbi hYi
  have hY0 : 0 ≤ Y i := (by positivity : (0 : ℝ) ≤ (size i : ℝ) ^ (-c)).trans hYi
  simp only [pow_one, hn] at hi
  by_cases hint : Integrable (X i) (P i)
  · exact (integral_mono hint (Integrable.of_bound (hm' i) _ hbi) fun ω ↦ le_max_left _ _).trans hi
  · rw [integral_undef hint]
    positivity

/-- **Freezing.** A stochastic domination that is uniform in a deterministic parameter `v` remains
true if the parameter is replaced by a random variable `V` that is independent of the remaining
randomness `U`. The hypothesis is stated over the enlarged index type `Σ i, β i`. -/
@[blueprint "lem:stoch-dominated-freeze"
  (title := /-- Independent random parameters -/)
  (statement := /-- For every index $i$ let $U_i$ and $V_i$ be independent random variables with values in $A_i$ and $B_i$, and let $F_i,G_i\colon A_i\times B_i\to\mathbb R$ be measurable. If $F_i(U_i,v)\prec G_i(U_i,v)$ uniformly in $i$ and $v\in B_i$, then $F_i(U_i,V_i)\prec G_i(U_i,V_i)$. -/)
  (proof := /-- \cref{lem:freeze-measure}, applied to the exceptional events. -/)
  (latexEnv := "lemma")]
theorem of_indepFun [∀ i, IsProbabilityMeasure (P i)] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] {U : ∀ i, Ω i → α i}
    {V : ∀ i, Ω i → β i} (hU : ∀ i, AEMeasurable (U i) (P i)) (hV : ∀ i, AEMeasurable (V i) (P i))
    (hUV : ∀ i, IndepFun (U i) (V i) (P i)) {F G : ∀ i, α i → β i → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) (hG : ∀ i, Measurable (Function.uncurry (G i)))
    (h : StochDominated (fun q : Σ i, β i ↦ P q.1) (fun q ↦ size q.1)
      (fun q ω ↦ F q.1 (U q.1 ω) q.2) fun q ω ↦ G q.1 (U q.1 ω) q.2) :
    StochDominated P size (fun i ω ↦ F i (U i ω) (V i ω)) fun i ω ↦ G i (U i ω) (V i ω) := by
  intro ε hε D hD
  obtain ⟨N₀, hN₀⟩ := h ε hε D hD
  refine ⟨N₀, fun i hi ↦ ?_⟩
  exact (hUV i).measure_prodMk_mem_le (hU i) (hV i)
    (S := {q | Function.uncurry (F i) q ≤ (size i : ℝ) ^ ε * Function.uncurry (G i) q}ᶜ)
    (measurableSet_le (hF i) ((hG i).const_mul _)).compl fun v ↦ hN₀ ⟨i, v⟩ hi

end ProbabilityTheory.StochDominated

end
