/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Basic
public import EpsilonEridani.QFT.Factorization.DIS.Born

/-!
# The Born term on a diffractive parton slice

At fixed target momentum loss and momentum transfer, the inclusive spin-half elastic coefficient
acts on the quark-plus-antiquark slice of the diffractive distributions. Its atom at unit Mellin
fraction evaluates the slice at `β` and gives `β` times the squared-charge-weighted sum of the
densities. The factorization scale belongs to the density. The normalized Born coefficient is
independent of the hard scale and of the target selection.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS.Diffractive

open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.Diffractive
  (DiffractivePartonDistributions diffractiveRegion notMem_diffractiveRegion_of_neg_or_one_lt)
open EpsilonEridani.Particles.Parton.PDF
  (quarkAddAntiquark)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)

variable {Flavor : Type} [Fintype Flavor]

/-- The Born structure function on a diffractive slice vanishes outside the diffractive region. -/
@[simp]
theorem f2LO_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 = 0 := by
  rw [f2LO_def, D.sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion _ μ2 h,
    mul_zero]

/-- At fixed diffractive variables the Born convolution is the parton-model structure function
of the quark-plus-antiquark slice. -/
@[simp]
theorem loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark_slice_eq_f2LO
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 := by
  apply loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO
  intro hβ
  exact D.sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion _ μ2
    (notMem_diffractiveRegion_of_neg_or_one_lt hβ)

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
