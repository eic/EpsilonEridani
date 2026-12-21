/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel structure on Lorentz vectors

The measurable sets of real Lorentz vectors are the Borel sets of their Euclidean topology.
This allows laws of four-momenta, including measures concentrated on a mass shell, to be
expressed using the same vector type as the kinematics.
-/

public section

namespace EpsilonEridani

/-- The Borel measurable structure on real Lorentz vectors. -/
noncomputable instance instMeasurableSpaceLorentzVector (d : ℕ) :
    MeasurableSpace (Lorentz.Vector d) :=
  borel _

instance (d : ℕ) : BorelSpace (Lorentz.Vector d) := ⟨rfl⟩

end EpsilonEridani
