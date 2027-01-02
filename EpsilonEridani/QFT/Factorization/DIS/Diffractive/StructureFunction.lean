/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.Diffractive.Born
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor

/-!
# Born reduction of the diffractive structure function

Assuming that the dissociation-bounded `F₂^{D(4)}` equals the Born convolution with the
diffractive distributions, it reduces to `β` times the squared-charge-weighted sum of the
quark and antiquark densities at the invariant `(ξ, t)`. The convolution equality is a pointwise
hypothesis. A physical application requires Born factorization for the mass-cut observable
with distributions defined for the same final-state selection.

For the factorization statement, see J. C. Collins, *Proof of factorization for diffractive
hard scattering*, Phys. Rev. D **57** (1998) 3051 and its erratum. The partonic normalization
is that of `Factorization.DIS.isLOFactorizedByCoefficient_f2LO`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS.Diffractive

open MeasureTheory
open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.Diffractive (DiffractivePartonDistributions)
open EpsilonEridani.Particles.Parton.PDF (quarkAddAntiquark quarkAddAntiquark_apply)
open EpsilonEridani.QFT.Scattering.DIS (f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)

variable {Flavor : Type} [Fintype Flavor]

/-- The mass-bounded `F₂^{D(4)}` is `β` times the squared-charge-weighted sum of the diffractive
quark and antiquark densities at `(ξ, t)` and factorization scale `μ²`, assuming the Born
pointwise convolution equality `hBorn`. A physical application requires Born factorization
for the mass-cut observable with `D` defined for the same final-state selection. -/
theorem F2D4_eq_beta_mul_sum_of_bornConvolution
    {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (g : Bilin V) (K : DisKinematics V) (e : V)
    (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ)
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ) (μ2 : ℝ)
    (hBorn : F2D4 g K e w mY MYmax =
      loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice (xi g K) (tMom g K))) (beta g K) μ2) :
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (D.val (.quark i) (beta g K) μ2 (xi g K) (tMom g K) +
          D.val (.antiquark i) (beta g K) μ2 (xi g K) (tMom g K)) := by
  simpa only [loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark_slice_eq_f2LO,
    f2LO_def, quarkAddAntiquark_apply, DiffractivePartonDistributions.slice_apply] using hBorn

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
