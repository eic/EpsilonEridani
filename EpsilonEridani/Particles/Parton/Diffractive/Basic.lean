/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic

/-!
# Diffractive parton distributions

A diffractive parton distribution `D_f(β, μ², ξ, t)` is the density of a parton of flavour `f` in
a target that is found again in the final state, as itself or as a low-mass system, after losing
the light-cone fraction `ξ` of its momentum at the invariant momentum transfer `t`. The parton
carries the fraction `β` of the momentum lost, hence the fraction `x = ξ β` of the momentum of the
target. It is a density in `β`, `ξ` and `t`, so that the leading-order diffractive structure
function is `∑_f e_f² β D_f(β, Q², ξ, t)`.

Since the parton cannot carry more momentum than the target loses, the distribution vanishes unless
`0 < β ≤ 1` and `x ≤ ξ ≤ 1`. In terms of `(β, ξ)` this is the unit square `0 < β, ξ ≤ 1`, the set
`fractionRegion`. A family of diffractive parton distributions is explicit data with this support,
the structure `DiffractivePartonDistributions`. Non-negativity depends on the renormalisation
scheme and is not part of the structure. At fixed `(ξ, t)` such a family is a family of functions
of `(β, μ²)` of the same type as the inclusive parton densities,
`DiffractivePartonDistributions.slice`.

The construction of such a family from the final states of a target matrix element is in
`EpsilonEridani.Particles.Parton.Diffractive.Correlator`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
* J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
  (1998) 3051; erratum Phys. Rev. D **61** (2000) 019902.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open Set

/-- The triples `(β, ξ, t)` whose momentum fractions are physical, `0 < β ≤ 1` and `0 < ξ ≤ 1`.
With `x = ξ β` this is the region `0 < x ≤ ξ ≤ 1`. The momentum transfer `t` is unrestricted. -/
def fractionRegion : Set (ℝ × ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ×ˢ univ

@[simp]
theorem mem_fractionRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ fractionRegion ↔ p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 := by
  simp [fractionRegion]

/-- For a positive lost fraction `ξ`, the parton fraction `β = x / ξ` is physical exactly when
`0 < x ≤ ξ ≤ 1`. -/
theorem div_mem_fractionRegion_iff {x ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    (x / ξ, ξ, t) ∈ fractionRegion ↔ 0 < x ∧ x ≤ ξ ∧ ξ ≤ 1 := by
  simp [div_pos_iff_of_pos_right hξ, div_le_one hξ, hξ, and_assoc]

@[measurability]
theorem measurableSet_fractionRegion : MeasurableSet fractionRegion :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ)

/-- A family of diffractive parton distributions: a function of the flavour, the parton's fraction
`β` of the momentum lost by the target, the factorisation scale `μ²`, the fraction `ξ` lost by the
target and the momentum transfer `t`, supported in `0 < β ≤ 1`, `0 < ξ ≤ 1`. -/
@[ext]
structure DiffractivePartonDistributions (Flavor : Type) where
  /-- The value `D_f(β, μ², ξ, t)`, with arguments in the order `f β μ² ξ t`. -/
  val : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The distribution vanishes unless `0 < β ≤ 1` and `0 < ξ ≤ 1`. -/
  support : ∀ f β μ2 ξ t, (β, ξ, t) ∉ fractionRegion → val f β μ2 ξ t = 0

namespace DiffractivePartonDistributions

variable {Flavor : Type} (D : DiffractivePartonDistributions Flavor)

/-- **The support in `(x, ξ)`.** At the parton's fraction `x` of the target's momentum, that is at
`β = x / ξ`, a diffractive parton distribution vanishes unless `0 < x ≤ ξ ≤ 1`. -/
theorem val_div_eq_zero (f : Flavor) {x ξ : ℝ} (μ2 t : ℝ) (h : ¬ (0 < x ∧ x ≤ ξ ∧ ξ ≤ 1)) :
    D.val f (x / ξ) μ2 ξ t = 0 := by
  refine D.support f _ μ2 ξ t fun hmem => h ?_
  exact (div_mem_fractionRegion_iff (mem_fractionRegion_iff.1 hmem).2.1 t).1 hmem

/-- The distributions at fixed diffractive variables `(ξ, t)`, as a family of functions of the
flavour, the momentum fraction `β` and the scale of the same type as the inclusive densities. -/
def slice (ξ t : ℝ) : PDF.Pdf Flavor := fun f β μ2 => D.val f β μ2 ξ t

@[simp]
theorem slice_apply (ξ t : ℝ) (f : Flavor) (β μ2 : ℝ) :
    D.slice ξ t f β μ2 = D.val f β μ2 ξ t := (rfl)

/-- At fixed `(ξ, t)`, a non-negative family of diffractive parton distributions is a family of
parton densities in `β`: the support condition is that of the diffractive distributions. -/
theorem isPartonDensity_slice {ξ t : ℝ} (h : ∀ f β μ2, 0 ≤ D.val f β μ2 ξ t) :
    PDF.IsPartonDensity (D.slice ξ t) where
  support f β μ2 hβ := D.support f β μ2 ξ t fun hmem => by
    have := (mem_fractionRegion_iff.1 hmem).1
    rcases hβ with hβ | hβ
    · exact hβ.not_gt this.1
    · exact hβ.not_ge this.2
  nonneg f β μ2 _ _ := h f β μ2

end DiffractivePartonDistributions

end EpsilonEridani.Particles.Parton.Diffractive
