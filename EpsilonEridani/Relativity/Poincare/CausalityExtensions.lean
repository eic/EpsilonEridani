/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.Relativity.Poincare.Causality
public import EpsilonEridani.Relativity.Causality.CausallyFollowsExtensions

/-!
# Extensions of the action of orthochronous transformations on the causal future

An orthochronous Lorentz transformation preserves the causal future of the origin
(`PoincareGroup.causallyFollows_zero_smul`), so it keeps a vector there with positive Minkowski
square at positive energy:
`timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos`.
This is what carries an elastic transition of positive energies to one of positive energies.
It therefore preserves the chronological future of the origin, the time-like vectors of positive
energy (`smul_mem_interiorFutureLightCone_zero_iff`).
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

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

/-- An orthochronous Lorentz transformation preserves the chronological future of the origin, the
time-like vectors of positive time component. -/
lemma smul_mem_interiorFutureLightCone_zero_iff {d : ℕ} {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d} :
    Λ • x ∈ interiorFutureLightCone 0 ↔ x ∈ interiorFutureLightCone 0 := by
  have key {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) {x : Vector d}
      (hx : x ∈ interiorFutureLightCone 0) : Λ • x ∈ interiorFutureLightCone 0 := by
    obtain ⟨hx2, hx0⟩ := mem_interiorFutureLightCone_zero_iff.1 hx
    refine mem_interiorFutureLightCone_zero_iff.2 ⟨by rwa [minkowskiProduct_invariant], ?_⟩
    exact
      timeComponent_smul_pos_of_isOrthochronous_of_causallyFollows_zero_of_minkowskiProduct_self_pos
        hΛ (Or.inl hx) hx2
  exact ⟨fun h => by simpa using key (LorentzGroup.isOrthochronous_inv_iff.2 hΛ) h, key hΛ⟩

end Vector
end Lorentz
