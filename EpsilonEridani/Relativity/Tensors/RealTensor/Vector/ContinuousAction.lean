/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial

/-!
# Continuity of the Lorentz action on Lorentz vectors

Each Lorentz transformation acts continuously on `Lorentz.Vector d`: its action is Physlib's
continuous linear map `Lorentz.Vector.actionCLM`.
-/

public section

namespace Lorentz
namespace Vector

/-- Each Lorentz transformation acts continuously on Lorentz vectors. -/
instance {d : ℕ} : ContinuousConstSMul (LorentzGroup d) (Vector d) where
  continuous_const_smul Λ := by
    rw [← funext (actionCLM_apply Λ)]
    exact (actionCLM Λ).continuous

end Vector
end Lorentz
