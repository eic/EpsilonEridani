/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Inverse partial sums over all orderings

For finitely many elements `a k` of a field, list the indices in some order and multiply the
inverses of the partial sums, each running from one index to the end of the list. Summed over all
orderings the products collapse to the product of the inverses: for two elements,

  `1 / (a₁ (a₁ + a₂)) + 1 / (a₂ (a₁ + a₂)) = 1 / (a₁ a₂)`.

In quantum electrodynamics this is the eikonal identity. The partial sums are the denominators of
the propagators between successive soft-photon emissions from one external leg, and the identity
makes the emissions independent of each other.

## Main statements

* `sum_equiv_fin_prod_inv_sum`: the identity, with the orderings of a finite type `α` given by the
  bijections `α ≃ Fin (Fintype.card α)`.

## References

* S. Weinberg, *Infrared photons and gravitons*, Phys. Rev. **140** (1965) B516.
-/

public section

namespace EpsilonEridani

open Finset Equiv

/-- The identity for the permutations of `Fin n`. -/
private theorem sum_perm_prod_inv_sum_Ici {K : Type*} [Field K] {n : ℕ} (a : Fin n → K)
    (ha : ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, a i ≠ 0) :
    ∑ σ : Perm (Fin n), ∏ k, (∑ j ∈ Ici k, a (σ j))⁻¹ = ∏ i, (a i)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' (p : Fin (n + 1)) : a p ≠ 0 := by simpa using ha {p} (singleton_nonempty p)
    -- Split off the first factor, the inverse of the full sum, and the element `p` in first place.
    have hstep (p : Fin (n + 1)) (e : Perm (Fin n)) :
        ∏ k, (∑ j ∈ Ici k, a (Perm.decomposeFin.symm (p, e) j))⁻¹ =
          (∑ i, a i)⁻¹ * ∏ k, (∑ j ∈ Ici k, a (swap 0 p (e j).succ))⁻¹ := by
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [← Equiv.sum_comp (Perm.decomposeFin.symm (p, e))]
        congr
        ext j
        simp
      · simp [← Fin.map_succEmb_Ici]
    have hrest (p : Fin (n + 1)) : ∏ x : Fin n, (a (swap 0 p x.succ))⁻¹ = a p * ∏ i, (a i)⁻¹ := by
      rw [← Equiv.prod_comp (swap 0 p) fun i => (a i)⁻¹, Fin.prod_univ_succ, swap_apply_left,
        mul_inv_cancel_left₀ (ha' p)]
    rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hstep, ← mul_sum]
    have hih (p : Fin (n + 1)) :
        ∑ e : Perm (Fin n), ∏ k, (∑ j ∈ Ici k, a (swap 0 p (e j).succ))⁻¹ =
          a p * ∏ i, (a i)⁻¹ := by
      rw [← hrest, ih fun x => a (swap 0 p x.succ)]
      intro s hs
      simpa using ha (s.map ((Fin.succEmb n).trans (swap 0 p).toEmbedding)) (hs.map)
    simp only [hih, ← sum_mul]
    exact inv_mul_cancel_left₀ (ha univ univ_nonempty) _

/-- **The eikonal identity.** If no nonempty partial sum of `a` vanishes, then the products of the
inverses of the partial sums `∑ j with e k ≤ e j, a j`, summed over all orderings `e` of the
indices, give the product of the inverses of the `a k`. -/
theorem sum_equiv_fin_prod_inv_sum {K α : Type*} [Field K] [Fintype α] [DecidableEq α] (a : α → K)
    (ha : ∀ s : Finset α, s.Nonempty → ∑ i ∈ s, a i ≠ 0) :
    ∑ e : α ≃ Fin (Fintype.card α), ∏ k, (∑ j with e k ≤ e j, a j)⁻¹ = ∏ k, (a k)⁻¹ := by
  let e₀ := Fintype.equivFin α
  have h := sum_perm_prod_inv_sum_Ici (fun i => a (e₀.symm i)) fun s hs => by
    simpa using ha (s.map e₀.symm.toEmbedding) hs.map
  rw [e₀.symm.prod_comp fun k => (a k)⁻¹] at h
  rw [← h]
  refine Fintype.sum_equiv ⟨fun e => e.symm.trans e₀, fun σ => (σ.trans e₀.symm).symm,
    fun e => by ext; simp, fun σ => by ext; simp⟩ _ _ fun e => ?_
  rw [← e.symm.prod_comp]
  refine prod_congr rfl fun k _ => congrArg _ ?_
  rw [sum_filter, ← e.symm.sum_comp, ← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => by simp

end EpsilonEridani
