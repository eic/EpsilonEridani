/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Order.Partition.Finpartition

/-!
# Finite partitions from multiset families

A family of nonempty multisets whose bind has no repeated elements gives a finite partition
of the underlying finite set.
-/

public section

namespace EpsilonEridani.Multiset

variable {α β : Type*}

open Classical in
/-- A multiset-indexed family of nonempty multisets whose bind is the multiset of a finite
set induces a partition of that set. There is one block per index occurrence, and each
member of the family is nodup. -/
theorem exists_finpartition_of_bind {I : Finset α}
    {J : Multiset β} {f : β → Multiset α} (hI : J.bind f = I.val)
    (hf : ∀ x ∈ J, f x ≠ 0) :
    ∃ P : Finpartition I, P.parts.val = J.map (fun x => (f x).toFinset) ∧
      ∀ x ∈ J, (f x).Nodup := by
  classical
  have hnodup : (J.bind f).Nodup := hI ▸ I.nodup
  obtain ⟨hfamily, L, hL, hpair⟩ := Multiset.nodup_bind.1 hnodup
  let block (x : β) : Finset α := (f x).toFinset
  have hblocks : (L.map block).Pairwise Disjoint := by
    apply hpair.map
    intro A B h
    apply Finset.disjoint_left.2
    intro i hiA hiB
    exact Multiset.disjoint_left.1 h (Multiset.mem_toFinset.1 hiA) (Multiset.mem_toFinset.1 hiB)
  have hne : ∀ x ∈ J, block x ≠ ∅ := fun x hx h =>
    hf x hx (Multiset.toFinset_eq_empty.1 h)
  have hN : (J.map block).Nodup := by
    rw [hL, Multiset.map_coe, Multiset.coe_nodup]
    apply List.Pairwise.imp_of_mem (R := Disjoint) _ hblocks
    intro A B hA _ hAB heq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
    exact hne x (by simpa [hL] using hx) (disjoint_self.1 (heq ▸ hAB))
  let parts := (J.map block).toFinset
  have hval : parts.val = J.map block := Multiset.dedup_eq_self.2 hN
  have hp : (parts : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    have hmem {B : Finset α} (hb : B ∈ parts) : B ∈ L.map block := by
      simpa [parts, hL] using hb
    exact hblocks.forall (hmem hA) (hmem hB) hAB
  have hsup : parts.sup id = I := by
    ext i
    rw [Finset.mem_sup]
    have hi : i ∈ I ↔ ∃ x ∈ J, i ∈ f x := by
      rw [← Finset.mem_val, ← hI, Multiset.mem_bind]
    rw [hi]
    simp [parts, block]
  have hbot : ∅ ∉ parts := by
    intro h
    obtain ⟨x, hx, hB⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
    exact hne x hx hB
  let P := Finpartition.ofErase parts hp.supIndep hsup
  have hparts : P.parts = parts := by
    simp [P, Finset.erase_eq_of_notMem hbot]
  exact ⟨P, by rw [hparts, hval], hfamily⟩

end EpsilonEridani.Multiset
