/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.PrefixSet
public import Mathlib.Combinatorics.Matroid.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Combinatorics.Matroid.MaxWeightBase

/-!
# Bases of ordered matroid ground sets

A finite bijective enumeration of a matroid ground set determines a unique base that meets
every prefix in a basis of that prefix. Thus one base simultaneously attains the rank of
every prefix. For cycle matroids, this gives the ordered spanning forest that spans every
edge prefix in `EpsilonEridani.Mathematics.Graph.OrderedEdges`.

The proof uses TauCeti's `Matroid.exists_isMaxWeightBase`,
`Matroid.isMaxWeightBase_sum_indicator_iff_isBasis'`, `IsChain.sum_indicator_apply_le_iff`,
and `Matroid.IsMaxWeightBase.eq_of_injOn` with the sum of the prefix indicators as weights.
-/

public section

open Set

namespace EpsilonEridani.Matroid

/-- A finite bijective enumeration of the ground set has a unique base that meets every prefix
in a basis of that prefix. -/
theorem existsUnique_isBase_prefixSet {β : Type*} {M : Matroid β} {S : Set β} {n : ℕ}
    (hS : M.E = S) (σ : Fin n ≃ S) :
    ∃! B, M.IsBase B ∧ ∀ j, M.IsBasis' (B ∩ prefixSet σ j) (prefixSet σ j) := by
  classical
  let : M.Finite := ⟨by
    rw [hS]
    let : Finite S := Finite.of_equiv (Fin n) σ
    exact S.toFinite⟩
  let prefixes := Finset.univ.image (prefixSet σ)
  have hmem (j : Fin n) : prefixSet σ j ∈ prefixes :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hchain : IsChain (· ⊆ ·) (prefixes : Set (Set β)) := by
    simpa only [prefixes, Fintype.coe_image_univ] using (prefixSet_mono σ).isChain_range
  have hpositive : ∀ F ∈ prefixes, 0 < (fun _ : Set β => (1 : ℕ)) F :=
    fun _ _ => Nat.one_pos
  let w : β → ℕ := ∑ F ∈ prefixes, F.indicator fun _ => 1
  have hmax {B : Set β} : M.IsMaxWeightBase w B ↔
      M.IsBase B ∧ ∀ j, M.IsBasis' (B ∩ prefixSet σ j) (prefixSet σ j) := by
    rw [_root_.Matroid.isMaxWeightBase_sum_indicator_iff_isBasis' hchain hpositive]
    simp only [prefixes, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  have hinj : InjOn w M.E := by
    rw [hS]
    intro e he f hf hef
    obtain ⟨i, hi⟩ := σ.surjective ⟨e, he⟩
    obtain ⟨j, hj⟩ := σ.surjective ⟨f, hf⟩
    have hei : (σ i : β) = e := congrArg Subtype.val hi
    have hfj : (σ j : β) = f := congrArg Subtype.val hj
    rw [← hei, ← hfj] at hef ⊢
    have index_le {k l : Fin n} (hkl : w (σ k) ≤ w (σ l)) : l ≤ k := by
      have hw := (IsChain.sum_indicator_apply_le_iff hchain hpositive).mp hkl _ (hmem k)
      exact (apply_mem_prefixSet_iff σ l k).mp (hw ((apply_mem_prefixSet_iff σ k k).mpr le_rfl))
    exact congrArg (fun k => (σ k : β)) (le_antisymm (index_le hef.ge) (index_le hef.le))
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  exact ⟨B, hmax.mp hB, fun B' hB' => (hmax.mpr hB').eq_of_injOn hB hinj⟩

end EpsilonEridani.Matroid
