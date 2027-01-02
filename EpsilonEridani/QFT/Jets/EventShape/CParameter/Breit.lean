/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.EventShape.CParameter.Basic
public import EpsilonEridani.QFT.Jets.Frame.Breit

/-!
# The `C` parameter in Breit frames

The `C` parameter only depends on the frame vector up to rescaling. For a symmetric form and a
momentum transfer `q` with `g q q ≠ 0`, the vectors of any two Breit frames of a deep-inelastic
configuration are proportional, so the `C` parameter of a final state is the same in all of them.

## Main statements

* `Frame.IsBreit.cParameter_eq`: for a symmetric form and `g q q ≠ 0`, any two Breit frames of a
  configuration give the same `C`.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} {F : Frame g}

/-- For a symmetric form and a momentum transfer `q` of nonzero self-pairing, any two Breit frames
of a configuration give the same `C` parameter. -/
theorem IsBreit.cParameter_eq {K : DisKinematics V} {F' : Frame g} (hF : F.IsBreit K)
    (hF' : F'.IsBreit K) (hg : g.IsSymm) (hq : g K.q K.q ≠ 0) :
    F'.cParameter = F.cParameter := by
  obtain ⟨c, -, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.cParameter_eq_of_n_eq_smul F' hn

end Frame

end Jets
end QFT
end EpsilonEridani
