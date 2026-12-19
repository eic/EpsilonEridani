/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.SlitDomain
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.GeneralizedExtensions

/-!
# Local and spacelike separations accessible from Euclidean data

The intersection of the Euclidean and Minkowski sections is the equal-time slice. A real
Minkowski separation admits a Euclidean representative in a proper orthochronous Lorentz frame
exactly when it is local (zero) or spacelike. In that frame the squared Euclidean length is the
negative of its Minkowski square. This is the kinematic basis for calculations of local operators
and of equal-time bilinears in boosted hadron states.

For a matrix element holomorphic on the slit domain, its exact Euclidean values determine all
its spacelike values by `eqOn_slitDomain_of_eq_continuation`. They also determine the local value
when a finite continuous limit at zero separation exists. The local limit is a separate hypothesis,
since the origin is on the frontier of the slit domain.

## References

* X. Ji, Y.-S. Liu, Y. Liu, J.-H. Zhang and Y. Zhao, *Large-momentum effective theory*,
  Rev. Mod. Phys. 93 (2021) 035005, Sections II and III.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Continuation

open Lorentz Lorentz.Vector LorentzGroup Set Filter Topology

variable {d : ℕ}

/-- **Euclidean accessibility.** A real Minkowski separation is local or spacelike exactly when
it admits a real Euclidean representative in some proper orthochronous Lorentz frame. The
representative has squared Euclidean length equal to the negative Minkowski square. -/
theorem exists_mem_restricted_continuation_eq_ofMinkowski_iff {v : Vector d} :
    (∃ Λ ∈ restricted d, ∃ x : EuclideanSeparation d,
      continuation x = ofMinkowski (Λ • v) ∧ ‖x‖ ^ 2 = -⟪v, v⟫ₘ) ↔
      v = 0 ∨ causalCharacter v = .spaceLike := by
  rw [← exists_mem_restricted_timeComponent_smul_eq_zero_iff]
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

/-- Exact Euclidean values at nonzero separations determine the continued matrix element on
the slit domain together with the origin, provided both continuations have a finite continuous
limit at the origin from the slit domain. In particular this determines the value for every
local or spacelike real separation. -/
theorem eqOn_insert_zero_slitDomain_of_eq_continuation [NeZero d]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : ComplexSeparation d → F}
    (hf : AnalyticOnNhd ℂ f (slitDomain d)) (hg : AnalyticOnNhd ℂ g (slitDomain d))
    (hf0 : ContinuousWithinAt f (slitDomain d) 0) (hg0 : ContinuousWithinAt g (slitDomain d) 0)
    (hfg : ∀ x : EuclideanSeparation d, x ≠ 0 → f (continuation x) = g (continuation x)) :
    EqOn f g (insert 0 (slitDomain d)) := by
  have heq := eqOn_slitDomain_of_eq_continuation hf hg hfg
  intro z hz
  rcases mem_insert_iff.mp hz with rfl | hz
  · have : NeBot (𝓝[slitDomain d] (0 : ComplexSeparation d)) :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_slitDomain 0)
    exact tendsto_nhds_unique_of_eventuallyEq hf0 hg0 heq.eventuallyEq_nhdsWithin
  · exact heq hz

end EpsilonEridani.QFT.Lattice.Continuation
