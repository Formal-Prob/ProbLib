/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Kolmogorov

import Architect
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.HasLawExists
import ProbLib.Probability.Diffusion.KolmogorovChentsov

/-!
# Existence of real Brownian motions

* `ProbabilityTheory.exists_isBrownianReal` constructs a real Brownian motion on a probability
  space by extending the finite-dimensional Gaussian laws and taking a continuous modification.
* `ProbabilityTheory.exists_iIndepFun_isBrownianReal` gives independent copies for any index type.
* `ProbabilityTheory.IsPreBrownianReal.isAEKolmogorovProcess` gives the increment estimate
  for every positive moment order.

The coordinate process on the product space has the required finite-dimensional laws.
Continuity is a property of the modification constructed by Kolmogorov–Chentsov.
-/

public section

open Filter MeasureTheory ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Gaussian increments -/

/-- The absolute moment of order `2 * q` scales as the variance to the power `q`. -/
@[blueprint "lem:gaussian-absolute-moment-scaling"
  (title := /-- Scaling of Gaussian absolute moments -/)
  (statement := /-- For $q>0$, $v\ge0$ and $Z$ standard normal, $\mathbb E|\sqrt v Z|^{2q}=v^q\mathbb E|Z|^{2q}$. The scaled variable has law $N(0,v)$. -/)
  (proof := /-- Change variables by Gaussian scaling and take the constant out of the integral. -/)
  (latexEnv := "lemma")]
private theorem lintegral_gaussianReal_eNorm {q : ℝ} (hq : 0 < q) (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ (2 * q) ∂gaussianReal 0 v =
      (∫⁻ x, ‖x‖ₑ ^ (2 * q) ∂gaussianReal 0 1) * (v : ℝ≥0∞) ^ q := by
  have hscale : HasLaw (√(v : ℝ) * ·) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt v.coe_nonneg
  have hs : ‖√(v : ℝ)‖ₑ ^ (2 * q) = (v : ℝ≥0∞) ^ q := by
    rw [ENNReal.rpow_mul, ENNReal.rpow_two, Real.eNorm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt v.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [← hscale.lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ (2 * q)) (by fun_prop), mul_comm _ (_ ^ q)]
  simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 * q), hs]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- **The Kolmogorov condition for pre-Brownian motion.** Time increments of length `h` have
absolute moments of order `2 * q` bounded by a constant times `h ^ q`. -/
@[blueprint "prop:pre-brownian-kolmogorov"
  (title := /-- Moments of pre-Brownian increments -/)
  (statement := /-- For $q>0$ a real pre-Brownian motion satisfies the Kolmogorov condition with exponents $2q,q$, up to modification. -/)
  (proof := /-- Choose measurable versions at each time. The increments still have law $N(0,|s-t|)$. Apply \cref{lem:gaussian-absolute-moment-scaling} and finiteness of standard normal moments. -/)
  (latexEnv := "proposition")]
theorem IsPreBrownianReal.isAEKolmogorovProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {q : ℝ} (hq : 0 < q) :
    ∃ M, IsAEKolmogorovProcess B P (2 * q) q M := by
  let M := ∫⁻ x, ‖x‖ₑ ^ (2 * q) ∂gaussianReal 0 1
  have hM : M < ⊤ := by
    let p : ℝ≥0 := ⟨2 * q, by positivity⟩
    have hp : 0 < p := by change (0 : ℝ) < 2 * q; positivity
    exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.coe_ne_zero.2 hp.ne') ENNReal.coe_ne_top
      (memLp_id_gaussianReal (μ := 0) (v := 1) p).eLpNorm_lt_top
  let X t := (hB.aemeasurable t).mk (B t)
  have hBX (t) : B t =ᵐ[P] X t := (hB.aemeasurable t).ae_eq_mk
  refine ⟨M.toNNReal, X, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ (hB.aemeasurable t).measurable_mk) ?_ (by positivity) hq, hBX⟩
  intro s t
  have h := (hB.congr hBX).hasLaw_sub s t
  simp_rw [eDist_eq_eNorm_sub (X s _) (X t _)]
  change ∫⁻ ω, ‖(X s - X t) ω‖ₑ ^ (2 * q) ∂P ≤ _
  rw [h.lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ (2 * q)) (by fun_prop),
    lintegral_gaussianReal_eNorm hq, ENNReal.coe_toNNReal hM.ne, eDist_nnDist]
  exact le_rfl

/-! ### Existence -/

/-- **Existence of real Brownian motion** with measurable coordinates and continuous paths
everywhere. -/
@[blueprint "thm:real-brownian-exists"
  (title := /-- Existence of real Brownian motion -/)
  (statement := /-- There is a probability space carrying a real Brownian motion with measurable coordinates and continuous paths everywhere. -/)
  (proof := /-- Apply Kolmogorov's extension theorem to the projective family of centred Gaussian laws with covariance $\min(s,t)$. Use \cref{prop:pre-brownian-kolmogorov} with $q=2$ and \cref{thm:kolmogorov-chentsov}. Modification preserves the finite-dimensional laws. -/)
  (latexEnv := "theorem")]
theorem exists_isBrownianReal :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧
        ∀ ω, Continuous (B · ω) := by
  let P := projectiveLimit (α := fun _ : ℝ≥0 ↦ ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily
  have hX : IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) P :=
    ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable,
      isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩⟩
  obtain ⟨M, hM⟩ := hX.isAEKolmogorovProcess (by norm_num : (0 : ℝ) < 2)
  obtain ⟨B, hm, he, hc, -⟩ := hM.exists_continuous_modification (by norm_num)
  rw [← BorelSpace.measurable_eq (α := ℝ)] at hm
  exact ⟨_, _, P, inferInstance, B, ⟨hX.congr he, ae_of_all _ hc⟩, hm, hc⟩

/-- **Independent Brownian motions** indexed by an arbitrary type, with continuous paths
everywhere. Independence refers to the entire paths with the product sigma-algebra. -/
@[blueprint "thm:independent-real-brownian-exists"
  (title := /-- Existence of independent Brownian motions -/)
  (statement := /-- For any index set $I$ there is a probability space carrying independent real Brownian motions $B^i$ with measurable coordinates and continuous paths everywhere. -/)
  (proof := /-- Take independent copies of the sample point of \cref{thm:real-brownian-exists} and compose each with the same measurable path map. -/)
  (latexEnv := "theorem")]
theorem exists_iIndepFun_isBrownianReal.{u} (ι : Type u) :
    ∃ Ω : Type u, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ B : ι → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) ∧
        iIndepFun (fun i ω t ↦ B i t ω) P ∧ (∀ i t, Measurable (B i t)) ∧
        ∀ i ω, Continuous (B i · ω) := by
  obtain ⟨Ω, m, P, hP, B, hB, hm, hc⟩ := exists_isBrownianReal
  obtain ⟨Ω', m', P', F, hF, hlaw, hind, hP'⟩ := exists_iid ι P
  refine ⟨Ω', m', P', hP', fun i t ω ↦ B t (F i ω), fun i ↦ ?_,
    hind.comp (fun _ ω t ↦ B t ω) (fun _ ↦ measurable_pi_iff.2 hm),
    fun i t ↦ (hm t).comp (hF i), fun i ω ↦ hc (F i ω)⟩
  exact ⟨⟨fun I ↦ (hB.toIsPreBrownianReal.hasLaw I).comp (hlaw i)⟩,
    ae_of_all _ fun ω ↦ hc (F i ω)⟩

end ProbabilityTheory
