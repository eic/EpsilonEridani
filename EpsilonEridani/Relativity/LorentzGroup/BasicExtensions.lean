/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.LorentzGroup.Basic

/-!
# Complex entries of Lorentz matrices

The complex Lorentz matrix is obtained by mapping the entries of the real matrix into ℂ.
-/

public section

namespace EpsilonEridani

/-- The complex Lorentz matrix is the entrywise image of the real Lorentz matrix. -/
theorem lorentzToComplex_apply {d : ℕ} (s : LorentzGroup d) :
    LorentzGroup.toComplex s = s.val.map Complex.ofRealHom := rfl

end EpsilonEridani
