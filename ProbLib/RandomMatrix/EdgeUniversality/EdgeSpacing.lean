/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Rigidity

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.IntervalGrid
import ProbLib.QVE.RightEdge.Estimates
import ProbLib.QVE.RightEdge.Quantiles
import ProbLib.RandomMatrix.EdgeUniversality.ExteriorLaw
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.CountingUniform
import ProbLib.RandomMatrix.LocalLaw.SpectrumCounting
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Spacing and rigidity from a bound at the edge

The vertical law counts eigenvalues near the edge. The mass between two depths bounds
both their separation and their separation times the square root of the larger depth.
We invert the counts up to the endpoint and use exterior exclusion for overshoots.
The quantile expansion then gives rigidity for every label.

## Main statements

* `RandomMatrix.exists_forall_measure_edgeRigid_le` controls all labels.
* `RandomMatrix.exists_forall_measure_edge_spacing_le` gives both spacing estimates.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

universe u v

/-! ### Counting on bounded vertical lines -/

/-- A positive critical scale on the bounded part of a vertical line gives order-one count error. -/
@[blueprint "lem:edge-line-count"
  (title := /-- Counting on one vertical line -/)
  (statement := /-- Fix $C,p,M$, $A\ge1$, $\epsilon,D>0$ and moments. Under \cref{def:primitive-wigner-type} with length one take $|x|\le2\sqrt C+1$ with \cref{def:matrix-solution-bounded-on} above $x$ and \cref{def:matrix-critical-scale} at least $1/A$ there for $|z|\le2\sqrt C+2$. For large $N$ the count error at $x$ is at most $AN^\epsilon$ except with probability $N^{-D}$. -/)
  (proof := /-- The averaged line law with \cref{def:cubic-error-size} gives error scale $A/(Ny)$. Use \cref{lem:vertical-law-extension,thm:counting-of-average}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_measure_count_le_of_line (C p M A ε D : ℝ)
    (hA : 1 ≤ A) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {x : ℝ} (hH : IsPrimitiveWignerType H P C p 1 μ), N₀ ≤ Fintype.card n →
      |x| ≤ 2 * √C + 1 → SolutionBoundedOn (varianceMatrix H P) {x} M →
      (∀ z : ℂ, z.re = x → 0 < z.im → ‖z‖ ≤ 2 * √C + 2 →
        1 / A ≤ criticalScale (varianceMatrix H P) z) →
      P {ω | |((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic x) : ℝ) -
        Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic x)| ≤
          (Fintype.card n : ℝ) ^ ε * A}ᶜ ≤ ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u,v} C p 1 μ, {x : ℝ // Nonempty d.n ∧
    |x| ≤ 2 * √C + 1 ∧ SolutionBoundedOn (varianceMatrix d.H d.P) {x} M ∧
    ∀ z : ℂ, z.re = x → 0 < z.im → ‖z‖ ≤ 2 * √C + 2 →
      1 / A ≤ criticalScale (varianceMatrix d.H d.P) z}
  have hne (i : I) := i.2.property.1
  have count : StochDominated (fun i : I ↦ i.1.P) (fun i ↦ Fintype.card i.1.n)
      (fun i ω ↦ |((i.1.prop.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic i.2.val) : ℝ) -
        Fintype.card i.1.n *
          (densityOfStates (varianceMatrix i.1.H i.1.P)).real (Set.Iic i.2.val)|)
      (fun _ _ ↦ A) := by
    refine stochDominated_abs_eigenvalueCount_sub_of_average (P := fun i : I ↦ i.1.P)
      (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H) (E := fun i ↦ i.2.val) (K := fun _ ↦ A)
      (Φ := M) (B := 2 * √C + 1) (fun i ↦ i.1.prop.isWignerType) (fun i ↦ i.1.prop.isFlat)
      (fun i ↦ i.1.prop.moments) hne (fun _ ↦ hA) (fun γ hγ ↦ ?_)
      (fun i y hy ↦ i.2.property.2.2.1 _ (by simp) (by simpa using hy.1))
      (fun i ↦ i.2.property.2.1)
    refine stochDominated_average_vertical (P := fun i : I ↦ i.1.P) (n := fun i ↦ i.1.n)
      (H := fun i ↦ i.1.H) (E := fun i ↦ i.2.val) (M := fun _ ↦ A)
      (fun i ↦ i.1.prop) (fun _ ↦ hA) ?_
    intro δ hδ B hB
    obtain ⟨N₀, law⟩ := exists_forall_localLaw.{u,v} C p M (2 * √C + 2) 1 hγ hδ hB μ
    refine ⟨N₀, fun i hi z hz hy hR ↦ ?_⟩
    have bound : SolutionBoundedOn (varianceMatrix i.1.H i.1.P) {z.re} M := by
      rw [hz]
      exact i.2.property.2.2.1
    refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
      (law i.1.prop hi bound hy hR (y := fun _ ↦ 1) (by simp))
    intro ω hω
    have h := hω.2
    simp only [one_mul] at h
    have hpos : 0 < z.im := (Real.rpow_pos_of_pos (by positivity) _).trans_le hy
    have hc := i.2.property.2.2.2 z hz hpos hR
    refine h.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity))
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_right (by simpa using inv_anti₀ (by positivity) hc) (by positivity)
  obtain ⟨N₀, h₀⟩ := count ε hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H x} hH hN hx hb hc ↦ h₀
    ⟨⟨n, Ω, P, H, hH⟩, x, Fintype.card_pos_iff.mp (le_sup_right.trans hN), hx, hb, hc⟩
    (le_sup_left.trans hN)⟩

/-- Between successful grid tests the reference count grows by at most one. -/
@[blueprint "lem:edge-uniform-count"
  (title := /-- Simultaneous edge counts -/)
  (statement := /-- Fix $C,\Phi$, $p>0$. There are $r>0,A\ge1$ such that under \cref{def:primitive-wigner-type,def:edge-bound} with length one, for all $\epsilon,D>0$, moment bounds and large $N$ the count error on $[b-r,b]$ is at most $AN^\epsilon+1$ except with probability $N^{-D}$. -/)
  (proof := /-- Apply the edge estimates using \cref{lem:primitive-wigner-variance-profile,lem:certified-edge-location}. Combine \cref{lem:edge-line-count,lem:interval-grid-tests,lem:eigenvalue-count-mono,lem:counting-short-interval,lem:matrix-average-im-integral} with monotonicity. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_measure_edge_count_le (C p Φ : ℝ) (hp : 0 < p) :
    ∃ r A : ℝ, 0 < r ∧ 1 ≤ A ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {b : ℝ} (hH : IsPrimitiveWignerType H P C p 1 μ), EdgeBound (varianceMatrix H P) b Φ →
      N₀ ≤ Fintype.card n →
      let N : ℝ := Fintype.card n
      P {ω | ∀ x ∈ Set.Icc (b - r) b, |((hH.isWignerType.isHermitian ω).eigenvalueCount
        (Set.Iic x) : ℝ) - N * (densityOfStates (varianceMatrix H P)).real (Set.Iic x)| ≤
          N ^ ε * A + 1}ᶜ ≤ ENNReal.ofReal (N ^ (-D)) := by
  obtain ⟨A, d, hA, hd, edge⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  let r := min d 1
  have hr : 0 < r := lt_min hd one_pos
  have hr' : r ≤ 1 := min_le_right _ _
  refine ⟨r, A, hr, hA, ?_⟩
  intro ε D hε hD μ
  obtain ⟨N₁, count⟩ := exists_forall_measure_count_le_of_line.{u,v} C p (Φ + 1) A ε
    (D + 4) hA hε (by positivity) μ
  obtain ⟨N₂, large⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * (Φ + 1))))
  refine ⟨N₁ ⊔ N₂ ⊔ 2, ?_⟩
  intro n Ω _ _ _ _ _ P H b hH hb hN N
  simp only [sup_le_iff] at hN
  have hn : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hlarge : 2 * (Φ + 1) ≤ N := large _ hN.1.2
  have h2 : 2 ≤ N := by unfold N; exact_mod_cast hN.2
  have h0 : 0 < N := by linarith
  let s := varianceMatrix H P
  obtain ⟨bound, -, -, scales⟩ := edge hH.isVarianceProfile hb
  obtain ⟨hl, hu⟩ := abs_le.mp (hb.abs_le hH.isVarianceProfile)
  have left {x : ℝ} (h : x ∈ Set.Icc (b - r) b) : b - d ≤ x :=
    (sub_le_sub_left (min_le_left d 1) b).trans h.1
  let F (x : ℝ) := (densityOfStates s).real (Set.Iic x)
  let G (ω : Ω) (x : ℝ) := ((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic x) : ℝ)
  let T (x : ℝ) := {ω | |G ω x - N * F x| ≤ N ^ ε * A}
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_bracket_le (T := T) h2 (by linarith : b - r ≤ b) (by linarith) ?_)
  · intro ω hω x hx
    obtain ⟨y, hy, w, -, hyx, hxw, hw, h₁, h₂⟩ := hω x hx
    let t := (N ^ 2)⁻¹
    have ht : 0 < t := by unfold t; positivity
    let z : ℂ := y + t * Complex.I
    have hz : 0 < z.im := by simpa [z] using ht
    have hv : averageIm s z ≤ Φ + 1 := by
      rw [averageIm_eq_integral _ hz]
      exact (integral_mono (μ := uniformOn (Set.univ : Set n)) .of_finite
        (integrable_const (Φ + 1)) fun i ↦ (Complex.im_le_norm _).trans
          (bound z (by simpa [z] using left hy) hz i)).trans_eq (by simp)
    have hmass : N * F w ≤ N * F y + 1 := by
      have hh := measureReal_Iic_le_add_of_averageIm_le hv ht (E' := w) (by linarith)
      have he : N * (2 * t * (Φ + 1)) ≤ 1 := by
        unfold t
        field_simp
        linarith
      exact (mul_le_mul_of_nonneg_left hh h0.le).trans (by
        rw [mul_add]
        exact add_le_add_right he _)
    have mf : Monotone F := fun _ _ h ↦ measureReal_mono (Set.Iic_subset_Iic.mpr h)
    have mg : Monotone (G ω) := fun _ _ h ↦ Nat.cast_le.mpr
      ((hH.isWignerType.isHermitian ω).eigenvalueCount_mono (Set.Iic_subset_Iic.mpr h))
    change |G ω x - N * F x| ≤ _
    change |G ω y - N * F y| ≤ _ at h₁
    change |G ω w - N * F w| ≤ _ at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [mg hyx, mg hxw, mul_le_mul_of_nonneg_left (mf hyx) h0.le,
      mul_le_mul_of_nonneg_left (mf hxw) h0.le]
  intro x h
  have hx : |x| ≤ 2 * √C + 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  refine count hH hN.1.1 hx (fun z hz ↦ bound z ?_) (fun z hz hpos _ ↦
    (scales z (hz.symm ▸ left h) hpos).1)
  exact (Set.mem_singleton_iff.mp hz).symm ▸ left h

/-! ### Inversion at the endpoint -/

/-- The ceiling rule and two ordered counts control how far a label can move in depth. -/
@[blueprint "lem:edge-depth-inversion"
  (title := /-- Inverting counts in depth coordinates -/)
  (statement := /-- Let $N,K,s>0$, $2s<d$, $0\le x\le d/2$, $v\ge-s$. Suppose $N\sqrt y(y-z)\le K(F(z)-F(y))$ for $0\le z\le y\le d$. On $[0,d]$ assume $|G-F|\le R$ and $y\le v$ iff $m\le G(y)$. If $F(x)\le m<F(x)+1$ and $K(R+1)<Ns\sqrt s$, then $|v-x|\le2s$ and $N\sqrt x|v-x|\le2Ns\sqrt s$. -/)
  (proof := /-- Test a downward move at its endpoint clipped to $d$. Test an upward move halfway or at zero depth, whichever comes first. In the latter case use $v\ge-s$. -/)
  (latexEnv := "lemma")]
private theorem depth_error_le {N K s d x v m R : ℝ} {F G : ℝ → ℝ}
    (hn : 0 < N) (hk : 0 < K) (hs : 0 < s) (hd : 2 * s < d)
    (hx : 0 ≤ x) (hx' : x ≤ d / 2) (hv : -s ≤ v)
    (mass : ∀ z y, 0 ≤ z → z ≤ y → y ≤ d → N * √y * (y - z) ≤ K * (F z - F y))
    (count : ∀ y ∈ Set.Icc 0 d, |G y - F y| ≤ R)
    (label : ∀ y, y ≤ v ↔ m ≤ G y)
    (hm : F x ≤ m) (hm' : m < F x + 1) (hscale : K * (R + 1) < N * √s * s) :
    |v - x| ≤ 2 * s ∧ N * √x * |v - x| ≤ 2 * (N * √s * s) := by
  have step {z y} (hz : 0 ≤ z) (hzy : z ≤ y) (hy : y ≤ d) (h : F z - F y ≤ R + 1) :
      y - z < s ∧ N * √y * (y - z) ≤ N * √s * s := by
    have hlt := (mass z y hz hzy hy).trans_lt
      ((mul_le_mul_of_nonneg_left h hk.le).trans_lt hscale)
    refine ⟨?_, hlt.le⟩
    by_contra! hf
    exact hlt.not_ge (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : s ≤ y)) hn.le) hf hs.le (by positivity))
  rcases le_or_gt x v with h | h
  · let y := min d v
    have hxy : x ≤ y := le_min (by linarith) h
    have hy : y ≤ d := min_le_left _ _
    have htest := (label y).mp (min_le_right _ _)
    obtain ⟨hl, hw⟩ := step hx hxy hy
      (by linarith [(abs_le.mp (count y ⟨hx.trans hxy, hy⟩)).2])
    have he : y = v := min_eq_right (le_of_not_gt fun h' ↦ by
      rw [show y = d from min_eq_left h'.le] at hl
      linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h), ← he]
    exact ⟨by linarith, (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hn.le)
        (sub_nonneg.mpr hxy)).trans (hw.trans (by linarith [show 0 ≤ N * √s * s by positivity]))⟩
  let z := max 0 ((v + x) / 2)
  have hz : 0 ≤ z := le_max_left _ _
  have hzx : z ≤ x := max_le hx (by linarith)
  have htest := not_le.mp (mt (label z).mpr (not_le.mpr
    (lt_of_lt_of_le (by linarith : v < (v + x) / 2) (le_max_right _ _))))
  obtain ⟨hl, hw⟩ := step hz hzx (by linarith)
    (by linarith [(abs_le.mp (count z ⟨hz, by linarith⟩)).1])
  rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
  rcases le_total 0 ((v + x) / 2) with hmid | hmid
  · rw [show z = (v + x) / 2 from max_eq_right hmid] at hl hw
    constructor <;> linarith
  rw [show z = 0 from max_eq_left hmid] at hl
  have he : -(v - x) ≤ 2 * s := by linarith
  refine ⟨he, (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith : x ≤ s)) hn.le) he (by linarith) (by positivity)).trans_eq ?_⟩
  ring

/-- A count error of order $N^\delta$ fits strictly inside the mass of the extreme spacing. -/
@[blueprint "lem:edge-spacing-powers"
  (title := /-- Choice of the spacing scale -/)
  (statement := /-- For $\epsilon,d,K>0$ and real $A$ some $\delta>0$ gives $s=N^{\delta-2/3}$ with $2s<d$, $K(AN^\delta+2)<N\sqrt s\,s$, $2s\le N^{\epsilon-2/3}$ and $2N\sqrt s\,s\le N^\epsilon$ for large $N$. -/)
  (proof := /-- Use $N\sqrt s\,s=N^{3\delta/2}$ and \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem spacing_powers {ε d K A : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, let s := N ^ (δ - 2 / 3)
      2 * s < d ∧ K * (N ^ δ * A + 1 + 1) < N * √s * s ∧
      2 * s ≤ N ^ (ε - 2 / 3) ∧ 2 * (N * √s * s) ≤ N ^ ε := by
  let δ := min ε 1 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 / 2 := by unfold δ; linarith [min_le_right ε 1]
  have hδε : δ ≤ ε / 2 := by unfold δ; linarith [min_le_left ε 1]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_mul_rpow_le (by linarith : δ - 2 / 3 < 0) (4 / d),
    Real.eventually_mul_rpow_le (by linarith : δ < 3 * δ / 2) (K * (A + 3)),
    Real.eventually_mul_rpow_le (by linarith : δ - 2 / 3 < ε - 2 / 3) 2,
    Real.eventually_mul_rpow_le (by linarith : 3 * δ / 2 < ε) 2] with N hN h₁ h₂ h₃ h₄
  have hn : 0 < N := by linarith
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hd] at h₁
  dsimp only
  have he : N * √(N ^ (δ - 2 / 3)) * N ^ (δ - 2 / 3) = N ^ (3 * δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_one_add' hn.le (by linarith),
      ← Real.rpow_add hn]
    congr 1
    ring
  rw [he]
  refine ⟨by linarith, lt_of_lt_of_le ?_ h₂, h₃, h₄⟩
  nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow hN hδ.le) hK.le]

/-! ### Simultaneous estimates -/

/-- **Edge spacing.** The extreme estimate remains valid at the endpoint. -/
@[blueprint "thm:edge-spacing-local"
  (title := /-- Spacing from the edge bound -/)
  (statement := /-- Fix $C,\Phi$ and $p>0$. Some $\rho>0$ works for all $\epsilon,D>0$, moment bounds and large $N$ under \cref{def:primitive-wigner-type,def:edge-bound} with length one. Except with probability $N^{-D}$ all $\tau\in[b-\rho,b]$ and $N-k=\lceil NF(\tau)\rceil$ satisfy $|\lambda_k-\tau|\le N^{\epsilon-2/3}$ and $N\sqrt{b-\tau}|\lambda_k-\tau|\le N^\epsilon$. -/)
  (proof := /-- Use the edge expansion with \cref{lem:primitive-wigner-variance-profile,lem:variance-profile-finite-bound,lem:right-edge-local-tail}. Combine \cref{lem:edge-uniform-count,lem:certified-edge-exclusion,lem:two-power-exceptions} at the scales of \cref{lem:edge-spacing-powers}. Apply \cref{lem:edge-depth-inversion,lem:sorted-eigenvalues-hermitian,lem:ordered-eigenvalue-le}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_edge_spacing_le (C p Φ : ℝ) (hp : 0 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {b : ℝ}, IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) b Φ →
      N₀ ≤ Fintype.card n →
      let N := Fintype.card n
      let σ := densityOfStates (varianceMatrix H P)
      P {ω | ∀ τ ∈ Set.Icc (b - ρ) b, ∀ k : Fin N,
        (N : ℤ) - k = ⌈N * σ.real (Set.Iic τ)⌉ →
        |(H ω).sortedEigenvalues k - τ| ≤ (N : ℝ) ^ (ε - 2 / 3) ∧
        N * √(b - τ) * |(H ω).sortedEigenvalues k - τ| ≤ (N : ℝ) ^ ε}ᶜ ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  obtain ⟨r, A, hr, -, count⟩ := exists_forall_measure_edge_count_le.{u,v} C p Φ hp
  obtain ⟨B, a, hB, ha, edge⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  obtain ⟨c, d, hc, hd, -, tail⟩ := exists_forall_rightEdge_tail_of_expansion.{u} hB ha
  let w := min r d
  have hw : 0 < w := lt_min hr hd
  let K := 3 * Real.pi / 2 / c
  have hK : 0 < K := by unfold K; positivity
  refine ⟨w / 2, half_pos hw, ?_⟩
  intro ε D hε hD μ
  obtain ⟨δ, hδ, powers⟩ := spacing_powers (A := A) hε hw hK
  obtain ⟨N₁, counts⟩ := count hδ (by positivity : 0 < D + 1) μ
  obtain ⟨N₂, top⟩ := exists_forall_measure_sortedEigenvalues_le_of_edgeBound.{u,v}
    C p Φ δ (D + 1) hp hδ (by positivity) μ
  obtain ⟨N₃, large⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually powers)
  refine ⟨(N₁ ⊔ N₂) ⊔ (N₃ ⊔ 2), ?_⟩
  intro n Ω _ _ _ _ _ P H b hH hb hN N σ
  simp only [sup_le_iff] at hN
  have h2 : 2 ≤ (N : ℝ) := by unfold N; exact_mod_cast hN.2.2
  have hn : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < (N : ℝ) := by linarith
  obtain ⟨hsmall, hscale, he, hi⟩ := large _ hN.2.1
  obtain ⟨g, hg, hlow, -, hexp⟩ := (edge hH.isVarianceProfile hb).2.1
  obtain ⟨-, -, mass, -⟩ :=
    tail hH.isVarianceProfile.isVarianceProfileWithBoundedSolution hg hlow hexp
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_inter_le_rpow h2 (counts hH hb hN.1.1) (top hH hb hN.1.2))
  rintro ω ⟨hcω, ht⟩ τ ⟨hl, hu⟩ k hk
  let F (x : ℝ) := (N : ℝ) * σ.real (Set.Iic (b - x))
  let G (x : ℝ) := ((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic (b - x)) : ℝ)
  have hm : (N : ℝ) - k.val = (⌈F (b - τ)⌉ : ℝ) := by
    simp only [F, sub_sub_cancel]
    exact_mod_cast hk
  have hinv := depth_error_le (F := F) (G := G) (v := b - (H ω).sortedEigenvalues k)
    (m := (N : ℝ) - k.val) (R := (N : ℝ) ^ δ * A + 1)
    hpos hK (by positivity : 0 < (N : ℝ) ^ (δ - 2 / 3)) hsmall
    (sub_nonneg.mpr hu) (by linarith) (by linarith [ht k])
  have bounds := hinv (by
      intro z y hz hzy hy
      have h := mass z y hz hzy (hy.trans (min_le_right _ _))
      unfold F K
      calc
        _ = (N : ℝ) / c * (c * √y * (y - z)) := by field_simp
        _ ≤ (N : ℝ) / c * _ := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by unfold σ; ring)
    (fun y hy ↦ hcω (b - y) ⟨by linarith [hy.2, show w ≤ r from min_le_left _ _],
      by linarith [hy.1]⟩)
    (by
      intro y
      rw [show y ≤ b - (H ω).sortedEigenvalues k ↔ (H ω).sortedEigenvalues k ≤ b - y by
        constructor <;> intro h <;> linarith, (hH.isWignerType.isHermitian ω).sortedEigenvalues_eq,
        (hH.isWignerType.isHermitian ω).eigenvalues₀_le_iff, sub_le_iff_le_add']
      unfold G N
      exact_mod_cast Iff.rfl)
    (hm.symm ▸ Int.le_ceil _) (hm.symm ▸ Int.ceil_lt_add_one _) hscale
  rw [show b - (H ω).sortedEigenvalues k - (b - τ) = τ - (H ω).sortedEigenvalues k by ring,
    abs_sub_comm τ] at bounds
  exact ⟨bounds.1.trans he, bounds.2.trans hi⟩

/-- **Rigidity from the edge bound.** The same constant works for every positive loss. -/
@[blueprint "thm:measure-edge-rigid"
  (title := /-- All labels from one edge bound -/)
  (statement := /-- Fix $C,\Phi$ and $p>0$. There is $A\ge1$ such that under \cref{def:primitive-wigner-type,def:edge-bound,def:right-edge} with length one, for every $\epsilon,D>0$, moment bounds and large $N$ the spectrum satisfies \cref{def:edge-rigid} with tolerance $N^{\epsilon-2/3}$ except with probability $N^{-D}$. -/)
  (proof := /-- Identify the scale in the edge estimates by \cref{prop:right-edge-unique,lem:primitive-wigner-variance-profile}. Apply \cref{lem:edge-rigid-of-spacing,thm:edge-spacing-local,thm:norm-constant,lem:two-power-exceptions}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_edgeRigid_le (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {b g : ℝ}, IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) b Φ →
      IsRightEdge (varianceMatrix H P) b g → N₀ ≤ Fintype.card n →
      P {ω | IsEdgeRigid (H ω).sortedEigenvalues b g A
        ((Fintype.card n : ℝ) ^ (ε - 2 / 3))}ᶜ ≤ ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨ρ, hρ, spacing⟩ := exists_forall_measure_edge_spacing_le.{u,v} C p Φ hp
  obtain ⟨K, d, hK, hd, edge⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  obtain ⟨A, hA, rigid⟩ := exists_forall_isEdgeRigid_of_spacing.{u} C hK hd hρ
  refine ⟨A, hA, ?_⟩
  intro ε D hε hD μ
  obtain ⟨N₁, h₁⟩ := spacing hε (by positivity : 0 < D + 1) μ
  let I := PrimitiveWignerIndex.{u,v} C p 1 μ
  obtain ⟨N₂, h₂⟩ := overwhelminglyLikely_norm_le_two_mul_sqrt_add
    (P := fun i : I ↦ i.P) (n := fun i ↦ i.n) (H := fun i ↦ i.H)
    (fun i ↦ i.prop.isWignerType) (fun i ↦ i.prop.isFlat) (fun i ↦ i.prop.moments) one_pos
    (D + 1) (by positivity)
  refine ⟨N₁ ⊔ N₂ ⊔ 2, ?_⟩
  intro n Ω _ _ _ _ _ P H b g hH hb he hN
  simp only [sup_le_iff] at hN
  have h2 : 2 ≤ (Fintype.card n : ℝ) := by exact_mod_cast hN.2
  have hn : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨g', he', hg, hg', hexp⟩ := (edge hH.isVarianceProfile hb).2.1
  obtain ⟨-, rfl⟩ := he.unique he'
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_inter_le_rpow h2 (h₁ hH hb hN.1.1) (h₂ ⟨n, Ω, P, H, hH⟩ hN.1.2))
  rintro ω ⟨hr, hm⟩
  exact rigid hH.isVarianceProfile he hg hg' hexp (by positivity) hm
    fun τ hτ k hk ↦ (hr τ hτ k hk).1

end RandomMatrix

end
