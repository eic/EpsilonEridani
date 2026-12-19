/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Multiset.AddSub

/-!
# Leaves of free additive magma trees

`EpsilonEridani.FreeAddMagma.treeConstituents` collects the labels of the leaves of a binary tree,
including their multiplicities.
-/

public section

namespace EpsilonEridani.FreeAddMagma

variable {α : Type*}

/-- The leaf labels of a free additive magma tree, counted with their multiplicities. -/
def treeConstituents (T : FreeAddMagma α) : Multiset α :=
  FreeAddMagma.lift (fun i => ({i} : Multiset α)) T

@[simp]
theorem treeConstituents_of (i : α) : treeConstituents (.of i) = {i} := (rfl)

@[simp]
theorem treeConstituents_add (A B : FreeAddMagma α) :
    treeConstituents (A + B) = treeConstituents A + treeConstituents B :=
  map_add (FreeAddMagma.lift (fun i => ({i} : Multiset α))) A B

/-- A free additive magma tree has at least one leaf. -/
@[simp]
theorem treeConstituents_ne_zero (T : FreeAddMagma α) : treeConstituents T ≠ 0 := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA _ =>
    intro h
    rw [treeConstituents_add] at h
    exact hA (Multiset.le_zero.1 (h ▸ Multiset.le_add_right _ _))

end EpsilonEridani.FreeAddMagma
