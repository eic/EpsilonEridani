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

`FreeAddMagma.treeConstituents` collects the labels of the leaves of a binary tree,
including their multiplicities.
-/

public section

namespace EpsilonEridani

variable {α : Type*}

/-- The leaf labels of a free additive magma tree, counted with their multiplicities. -/
def _root_.FreeAddMagma.treeConstituents (T : FreeAddMagma α) : Multiset α :=
  FreeAddMagma.lift (fun i => ({i} : Multiset α)) T

@[simp]
theorem _root_.FreeAddMagma.treeConstituents_of (i : α) :
    (FreeAddMagma.of i).treeConstituents = {i} := (rfl)

@[simp]
theorem _root_.FreeAddMagma.treeConstituents_add (A B : FreeAddMagma α) :
    (A + B).treeConstituents = A.treeConstituents + B.treeConstituents :=
  map_add (FreeAddMagma.lift (fun i => ({i} : Multiset α))) A B

/-- A free additive magma tree has at least one leaf. -/
@[simp]
theorem _root_.FreeAddMagma.treeConstituents_ne_zero (T : FreeAddMagma α) :
    T.treeConstituents ≠ 0 := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA _ =>
    intro h
    rw [FreeAddMagma.treeConstituents_add] at h
    exact hA (Multiset.le_zero.1 (h ▸ Multiset.le_add_right _ _))

end EpsilonEridani
