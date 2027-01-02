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
  (quarkAddAntiquark quarkAddAntiquark_apply sum_mul_quarkAddAntiquark_eq_zero)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)

variable {Flavor : Type} [Fintype Flavor]

private theorem sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (c : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    ∑ i, c i * quarkAddAntiquark (D.slice ξ t) i β μ2 = 0 := by
  have hval (f : Species Flavor) : D.slice ξ t f β μ2 = 0 := by
    rw [DiffractivePartonDistributions.slice_apply]
    exact D.support f β μ2 ξ t h
  exact sum_mul_quarkAddAntiquark_eq_zero (s := Finset.univ)
    (fun i _ => ⟨hval (.quark i), hval (.antiquark i)⟩) c

/-- The Born structure function on a diffractive slice vanishes outside the diffractive region. -/
@[simp]
theorem f2LO_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 = 0 := by
  rw [f2LO_def, sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion D _ μ2 h,
    mul_zero]

/-- At fixed diffractive variables the Born convolution is the parton-model structure function
of the quark-plus-antiquark slice. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_slice_eq_f2LO
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 := by
  apply loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO
  intro hβ
  exact sum_mul_quarkAddAntiquark_slice_eq_zero_of_notMem_diffractiveRegion D _ μ2
    (notMem_diffractiveRegion_of_neg_or_one_lt hβ)

/-- At fixed `(ξ, t)`, the Born convolution evaluates to the squared-charge-weighted sum
of the diffractive quark and antiquark densities times `β`. This includes fractions
outside `(0, 1]`, where the support law makes both sides zero. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_slice
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      β * ∑ i, charge i ^ 2 * (D.val (.quark i) β μ2 ξ t + D.val (.antiquark i) β μ2 ξ t) := by
  rw [loCoefficientStructureFunction_bornF2Coefficient_slice_eq_f2LO]
  simp only [f2LO_def, quarkAddAntiquark_apply, DiffractivePartonDistributions.slice_apply]

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
