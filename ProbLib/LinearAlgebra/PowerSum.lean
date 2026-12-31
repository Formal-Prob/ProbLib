/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic

import Architect
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Fin

/-!
# Power sums of a vector

A decreasing vector of real numbers is determined by its power sums.

## Main statements

* `Antitone.eq_of_forall_sum_pow_eq`

## Tags

power sum
-/

public section

/-- **Power sums determine a decreasing vector.** -/
@[blueprint "lem:power-sums-determine"
  (title := /-- Power sums determine a decreasing vector -/)
  (statement := /-- Let $v,w\in\mathbb R^N$ be decreasing vectors with $\sum_iv_i^k=\sum_iw_i^k$ for $k\le2N$. Then $v=w$. -/)
  (proof := /-- For $a\in\mathbb R$ let $p$ be the monic polynomial whose simple roots are the entries of $v$ and $w$ different from $a$. Its degree is at most $2N$, so $\sum_ip(v_i)=\sum_ip(w_i)$. Hence $a$ occurs in $v$ as often as in $w$. -/)
  (latexEnv := "lemma")]
theorem Antitone.eq_of_forall_sum_pow_eq {N : ℕ} {v w : Fin N → ℝ} (hv : Antitone v)
    (hw : Antitone w) (h : ∀ k ≤ 2 * N, ∑ i, v i ^ k = ∑ i, w i ^ k) : v = w := by
  classical
  -- sums of polynomials of degree at most `2 N`
  have hpoly (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * N) :
      ∑ i, p.eval (v i) = ∑ i, p.eval (w i) := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, h k]
    have := Finset.mem_range.1 hk
    omega
  have hcount (a : ℝ) : (Finset.univ.filter fun i ↦ a = v i).card =
      (Finset.univ.filter fun i ↦ a = w i).card := by
    set T := (Finset.univ.image v ∪ Finset.univ.image w).erase a
    set p : Polynomial ℝ := ∏ b ∈ T, (Polynomial.X - Polynomial.C b)
    have hT : T.card ≤ 2 * N := by
      refine (Finset.card_erase_le).trans ((Finset.card_union_le _ _).trans ?_)
      have h₁ := Finset.card_image_le (s := Finset.univ) (f := v)
      have h₂ := Finset.card_image_le (s := Finset.univ) (f := w)
      rw [Finset.card_univ, Fintype.card_fin] at h₁ h₂
      omega
    have hdeg : p.natDegree ≤ 2 * N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C b]
      simpa using hT
    have hpa : p.eval a ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro b hb
      simpa using sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm
    have hval {u : Fin N → ℝ} (hu : ∀ i, u i ∈ Finset.univ.image v ∪ Finset.univ.image w) :
        ∑ i, p.eval (u i) = (Finset.univ.filter fun i ↦ a = u i).card * p.eval a := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [← hi]
      · rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h ↦ hi h.symm, hu i⟩) (by simp)
    have h₁ := hpoly p hdeg
    rw [hval fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hval fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))] at h₁
    exact_mod_cast mul_right_cancel₀ hpa h₁
  refine List.ofFn_injective ((List.perm_iff_count.2 fun a ↦ ?_).eq_of_pairwise'
    hv.sortedGE_ofFn.pairwise hw.sortedGE_ofFn.pairwise)
  rw [List.count_ofFn, List.count_ofFn]
  simpa only [eq_comm] using hcount a

end
