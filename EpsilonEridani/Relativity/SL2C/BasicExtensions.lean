/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.SL2C.Basic

/-!
# Restricted Lorentz matrices of spin transformations
-/

public section

open MatrixGroups

namespace EpsilonEridani

/-- Forgetting restriction recovers the Lorentz matrix of a spin transformation. -/
@[simp]
theorem toRestrictedLorentzGroup_val (s : SL(2, ℂ)) :
    (Lorentz.SL2C.toRestrictedLorentzGroup s).val = Lorentz.SL2C.toLorentzGroup s := by
  rfl

end EpsilonEridani
