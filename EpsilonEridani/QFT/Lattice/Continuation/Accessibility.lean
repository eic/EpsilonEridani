/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.Basic
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.GeneralizedExtensions

/-!
# Local and spacelike separations accessible from Euclidean data

The intersection of the Euclidean and Minkowski sections is the equal-time slice. A real
Minkowski separation admits a Euclidean representative in a proper orthochronous Lorentz frame
exactly when it is local (zero) or spacelike. In that frame the squared Euclidean length is the
negative of its Minkowski square. This is the kinematic basis for calculations of local operators
and of equal-time bilinears in boosted hadron states.

## References

* X. Ji, Y.-S. Liu, Y. Liu, J.-H. Zhang and Y. Zhao, *Large-momentum effective theory*,
  Rev. Mod. Phys. 93 (2021) 035005, Sections II and III.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Continuation

open Lorentz Lorentz.Vector LorentzGroup

variable {d : ℕ}

-- Pre-order simplification fires before the existential over the Lorentz-group subtype expands.
/-- **Euclidean accessibility.** A real Minkowski separation is local or spacelike exactly when
it admits a real Euclidean representative in some proper orthochronous Lorentz frame. The
representative has squared Euclidean length equal to the negative Minkowski square. -/
@[simp↓]
theorem exists_mem_restricted_continuation_eq_ofMinkowski_iff {v : Vector d} :
    (∃ Λ ∈ restricted d, ∃ x : EuclideanSeparation d,
      continuation x = ofMinkowski (Λ • v) ∧ ‖x‖ ^ 2 = -⟪v, v⟫ₘ) ↔
      v = 0 ∨ causalCharacter v = .spaceLike := by
  rw [← LorentzGroup.exists_mem_restricted_timeComponent_smul_eq_zero_iff]
  constructor
  · rintro ⟨Λ, hΛ, x, hx, -⟩
    refine ⟨Λ, hΛ, ofMinkowski_mem_euclideanSection_iff.1 ?_⟩
    rw [← hx]
    exact continuation_mem_euclideanSection x
  · rintro ⟨Λ, hΛ, ht⟩
    have hmem := ofMinkowski_mem_euclideanSection_iff.2 ht
    rw [euclideanSection_def, LinearMap.mem_range] at hmem
    obtain ⟨x, hx⟩ := hmem
    refine ⟨Λ, hΛ, x, hx, ?_⟩
    have h := complexMinkowskiProduct_continuation_self x
    rw [hx, complexMinkowskiProduct_ofMinkowski, minkowskiProduct_invariant] at h
    exact_mod_cast (neg_eq_iff_eq_neg.mp h.symm)

end EpsilonEridani.QFT.Lattice.Continuation
