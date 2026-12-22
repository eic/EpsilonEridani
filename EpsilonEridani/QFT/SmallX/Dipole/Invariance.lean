/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Semigroups.ConvexInvariance
public import EpsilonEridani.QFT.SmallX.Dipole.Space

/-!
# Invariance of the admissible set under rapidity evolution

A rapidity evolution of the colour dipole amplitude preserves unitarity exactly when it leaves the
admissible set `SmallX.admissibleSet` of the dipole space invariant: the amplitude then stays in
`[0, 1]` at every later rapidity. This file states the consequences of that invariance and the
criterion by which it is checked on the generator of a linear evolution.

* For a strongly continuous semigroup `S` on the dipole space with generator `K`, the admissible
  set, which is closed and convex, is invariant under every `S Y` if and only if it is invariant
  under the scaled resolvents `μ (μ - K)⁻¹` for all large real `μ`
  (`StronglyContinuousSemigroup.forall_mapsTo_iff_eventually_mapsTo_smul_resolvent`).
  This is how invariance is verified for the linear part of an evolution equation without
  solving it.
* Invariance gives the unitarity bound `0 ≤ N ≤ 1` pointwise along every orbit starting from
  admissible data, and the supremum-norm bound `‖N‖ ≤ 1` along it.
* Conversely, since the admissible set is bounded, an evolution with an unbounded orbit from an
  admissible amplitude cannot leave the admissible set invariant. This is the shape of the
  unitarity violation of linear (BFKL) evolution, whose exponential growth makes some orbit
  unbounded; a non-linear term is needed to restore invariance.

The statements about orbits are stated for an arbitrary family of maps of the dipole space, so
that they apply equally to the solution maps of a non-linear (Balitsky-Kovchegov) evolution.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for unitarity of
the dipole amplitude under BFKL and BK evolution, and Engel and Nagel, *One-Parameter Semigroups
for Linear Evolution Equations*, Springer 2000, ch. II, for semigroups and their resolvents.

## Main results

* `SmallX.forall_mapsTo_admissibleSet_iff_eventually_mapsTo_smul_resolvent`: the resolvent
  criterion for invariance of the admissible set under a strongly continuous semigroup on the
  dipole space.
* `SmallX.toAmplitude_apply_mem_Icc_of_forall_mapsTo` and
  `SmallX.norm_apply_le_one_of_forall_mapsTo`: unitarity along every orbit from admissible data
  of an evolution leaving the admissible set invariant.
* `SmallX.not_forall_mapsTo_admissibleSet_of_not_bddAbove`: an evolution with an orbit from
  admissible data whose norm is unbounded does not leave the admissible set invariant.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Set TauCeti.Semigroups

/-- **Resolvent criterion for unitarity of a linear rapidity evolution.** A strongly continuous
semigroup `S` on the dipole space leaves the admissible set invariant if and only if the scaled
resolvents `μ R(μ, K)` of its generator `K` do, for all sufficiently large real `μ`. -/
theorem forall_mapsTo_admissibleSet_iff_eventually_mapsTo_smul_resolvent
    (S : StronglyContinuousSemigroup dipoleSpace) :
    (∀ Y, MapsTo (S Y) admissibleSet admissibleSet) ↔
      ∀ᶠ μ in Filter.atTop,
        MapsTo ⇑(μ • _root_.LinearPMap.resolvent S.generator μ) admissibleSet admissibleSet :=
  S.forall_mapsTo_iff_eventually_mapsTo_smul_resolvent convex_admissibleSet isClosed_admissibleSet

variable {ι : Type*} {T : ι → dipoleSpace → dipoleSpace} {f : dipoleSpace}

/-- **Unitarity along an orbit.** If every map `T Y` of an evolution leaves the admissible set
invariant, then every orbit from an admissible amplitude stays in the unit interval:
`0 ≤ N x y ≤ 1` for the amplitude `N` of `T Y f`, at all endpoints `x`, `y`. -/
theorem toAmplitude_apply_mem_Icc_of_forall_mapsTo
    (hT : ∀ Y, MapsTo (T Y) admissibleSet admissibleSet) (hf : f ∈ admissibleSet) (Y : ι)
    (x y : EuclideanSpace ℝ (Fin 2)) : toAmplitude (T Y f) x y ∈ Icc 0 1 :=
  (mem_admissibleSet_iff.1 (hT Y hf)).mem_Icc x y

/-- If every map `T Y` of an evolution leaves the admissible set invariant, then every orbit from
an admissible amplitude stays in the closed unit ball of the dipole space. -/
theorem norm_apply_le_one_of_forall_mapsTo (hT : ∀ Y, MapsTo (T Y) admissibleSet admissibleSet)
    (hf : f ∈ admissibleSet) (Y : ι) : ‖T Y f‖ ≤ 1 :=
  norm_le_one_of_mem_admissibleSet (hT Y hf)

/-- **An unbounded orbit violates unitarity.** If the orbit of an admissible amplitude under an
evolution `T` is unbounded in the supremum norm, then `T` does not leave the admissible set
invariant: the admissible set is bounded, so an invariant one would confine the orbit to the unit
ball. -/
theorem not_forall_mapsTo_admissibleSet_of_not_bddAbove (hf : f ∈ admissibleSet)
    (hT : ¬BddAbove (range fun Y ↦ ‖T Y f‖)) :
    ¬∀ Y, MapsTo (T Y) admissibleSet admissibleSet := fun h ↦
  hT ⟨1, forall_mem_range.2 (norm_apply_le_one_of_forall_mapsTo h hf)⟩

end SmallX
end QFT
end EpsilonEridani
