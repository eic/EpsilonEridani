/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Intertwiners from semisimple representations

A nonzero intertwiner from a semisimple representation is injective on some irreducible
subrepresentation of its source.
-/

public section

namespace EpsilonEridani

open Representation

/-- A nonzero intertwiner from a semisimple representation restricts to an injection on some
irreducible subrepresentation. -/
theorem exists_isAtom_injective_comp_subtype {k G V W : Type*}
    [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} [ρ.IsSemisimpleRepresentation]
    {f : ρ.IntertwiningMap σ} (hf : f ≠ 0) :
    ∃ U : Subrepresentation ρ, IsAtom U ∧ Function.Injective (f.comp U.subtype) := by
  classical
  have hspan := (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).mp inferInstance
  by_contra! h
  have hker : (⊤ : Submodule k V) ≤ LinearMap.ker f.toLinearMap := by
    rw [← hspan]
    refine iSup_le fun U v hv => ?_
    have := isIrreducible_toRepresentation_of_isAtom U.property
    have hz := (IsIrreducible.injective_or_eq_zero (f.comp U.val.subtype)).resolve_left
      (h U.val U.property)
    exact LinearMap.mem_ker.mpr (by simpa using DFunLike.congr_fun hz ⟨v, hv⟩)
  apply hf
  ext v
  simpa using hker (Submodule.mem_top (R := k) (x := v))

end EpsilonEridani
