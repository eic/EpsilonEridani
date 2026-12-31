/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

import EpsilonEridani.Particles.Meson.Basic
import EpsilonEridani.QFT.Scattering.DIS.Kinematics.MassiveTarget

/-!
# Inclusive pion and kaon DIS kinematics

The charged pion and kaon give different inclusive domains at the same beam invariant.
The examples use the masses in MeV from `Particles.Meson.Basic`. At `S = 10⁶ MeV²` and
`x = 1/2`, `Q² = 450000 MeV²` is attainable for the pion. The smaller hard scale
`Q² = 400000 MeV²` is attainable for the kaon, and `450000 MeV²` exceeds its upper bound.
-/

namespace EpsilonEridani.Particles.Meson

open QFT.Scattering.DIS.Kinematics

example : (1 / 2, 450000) ∈ massiveTargetKinematicDomain 1000000 piPlus.mass := by
  norm_num [piPlus_mass]

example : (1 / 2, 400000) ∈ massiveTargetKinematicDomain 1000000 kPlus.mass := by
  norm_num [kPlus_mass]

example : (1 / 2, 450000) ∉ massiveTargetKinematicDomain 1000000 kPlus.mass := by
  norm_num [kPlus_mass]

end EpsilonEridani.Particles.Meson
