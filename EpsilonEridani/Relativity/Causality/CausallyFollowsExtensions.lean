/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.CausallyFollows
public import PhyslibAlpha.Relativity.Poincare.Causality

/-!
# Extensions of the causal future of the origin

* A vector in the causal future of the origin with positive Minkowski square has positive time
  component (`timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos`):
  `causallyFollows_zero_iff` gives `0 ≤ y⁰`, and a time-like vector has `y⁰ ≠ 0`
  (`time_component_ne_zero_of_timelike`). It is what keeps the energy of an on-shell momentum of
  positive mass positive under an orthochronous Lorentz transformation.
* An orthochronous Lorentz transformation preserves the causal future of the origin
  (`PoincareGroup.causallyFollows_zero_smul`), so it keeps a vector there with positive Minkowski
  square at positive energy:
  `timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos`.
  This is what carries an elastic transition of positive energies to one of positive energies.
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- A vector in the causal future of the origin with positive Minkowski square, `0 < ⟪y, y⟫ₘ`,
has positive time component. -/
lemma timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos {d : ℕ} {y : Vector d}
    (h : causallyFollows 0 y) (hy : 0 < ⟪y, y⟫ₘ) : 0 < y.timeComponent :=
  (causallyFollows_zero_iff.mp h).2.lt_of_ne'
    (time_component_ne_zero_of_timelike ((timeLike_iff_norm_sq_pos y).mpr hy))

/-- An orthochronous Lorentz transformation keeps a vector in the causal future of the origin with
positive Minkowski square at positive energy: it preserves the causal future of the origin
(`PoincareGroup.causallyFollows_zero_smul`) and the Minkowski square
(`minkowskiProduct_invariant`), and a vector in the causal future of the origin with positive
Minkowski square has positive time component. -/
lemma timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
    {d : ℕ} {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d}
    (hx : causallyFollows 0 x) (hx2 : 0 < ⟪x, x⟫ₘ) : 0 < (Λ • x).timeComponent :=
  timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos
    (PoincareGroup.causallyFollows_zero_smul hΛ hx)
    (by rw [minkowskiProduct_invariant]; exact hx2)

end Vector
end Lorentz
