/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Basic
public import EpsilonEridani.Particles.Parton.Flavor
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Elastic

/-!
# The Born term of diffractive DIS factorization

At fixed target momentum loss and momentum transfer, the inclusive spin-half elastic coefficient
acts on the quark-plus-antiquark slice of the diffractive distributions. Its atom at unit Mellin
fraction evaluates the slice at `β` and gives the charge-weighted Born prediction for `F₂^{D(4)}`.
The factorization scale belongs to the density. The normalized Born coefficient is independent of
the hard scale and of the target selection.

The identification of the restricted hadronic tensor's `F₂^{D(4)}` with its Born convolution
is an explicit hypothesis of the reduction for that observable. For the factorization statement,
see J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
(1998) 3051 and its erratum. The partonic normalization is that of
`Scattering.DIS.Inclusive.loCoefficientStructureFunction_spinHalfChannel_hardF2`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.Diffractive

open MeasureTheory
open EpsilonEridani.Particles.Parton (LightFlavor Species)
open EpsilonEridani.Particles.Parton.Diffractive (DiffractivePartonDistributions)
open EpsilonEridani.Particles.Parton.PDF (quarkAddAntiquark quarkAddAntiquark_apply)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Inclusive (isLOFactorizedByCoefficient_f2LO)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)
open EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal
  (elasticWeight spinHalfChannel spinHalfChannel_hardF2Coefficient_elasticWeight)

variable {Flavor : Type} [Fintype Flavor]

/-- The electromagnetic Born prediction for `F₂^{D(4)}` from the target-tagged parton densities at
fixed `(ξ, t)`, with the densities evaluated at the factorization scale `μ²`. -/
def bornF2D4 (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) : ℝ :=
  f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2

/-- The Born prediction is the sum of the quark and antiquark contributions with squared electric
charges. The gluon density does not enter. -/
theorem bornF2D4_eq_sum (D : DiffractivePartonDistributions (Species Flavor))
    (charge : Flavor → ℝ) (β μ2 ξ t : ℝ) :
    bornF2D4 D charge β μ2 ξ t =
      β * ∑ i, charge i ^ 2 * (D.val (.quark i) β μ2 ξ t + D.val (.antiquark i) β μ2 ξ t) := by
  simp [bornF2D4, f2LO_def, quarkAddAntiquark_apply]

/-- The same normalized elastic coefficient used in inclusive DIS gives the diffractive Born
prediction on every target slice. The coefficient uses the inclusive normalization parameter
`pq ≠ 0`, which cancels. The coefficient is evaluated at the hard scale `Q²` and the density
at the factorization scale `μ²`. -/
theorem loCoefficientStructureFunction_eq_bornF2D4
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {pq : ℝ} (hpq : pq ≠ 0) (β Q2 μ2 ξ t : ℝ) :
    DIS.loCoefficientStructureFunction
        (fun i z _ =>
          (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient i z Q2)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 = bornF2D4 D charge β μ2 ξ t := by
  have hC :
      (fun i z _ =>
        (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient i z Q2) =
      (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient := by
    funext i z q
    simp only [spinHalfChannel_hardF2Coefficient_elasticWeight _ hpq]
  have hs : ∀ i z s, z < 0 ∨ 1 < z → quarkAddAntiquark (D.slice ξ t) i z s = 0 := by
    intro i z s hz
    have hregion : (z, ξ, t) ∉ Particles.Parton.Diffractive.diffractiveRegion := by
      intro h
      have hz' := (Particles.Parton.Diffractive.mem_diffractiveRegion_iff.mp h).1
      exact hz.elim (fun h => h.not_gt hz'.1) (fun h => h.not_ge hz'.2)
    simp [quarkAddAntiquark_apply, D.support _ _ _ _ _ hregion]
  rw [hC]
  exact ((DIS.isLOFactorizedByCoefficient_iff _ _ _).mp
    (isLOFactorizedByCoefficient_f2LO charge hpq _ hs) β μ2).symm

/-- At `μ² = Q²`, the Born convolution for the dissociation-bounded hadronic tensor reduces to
the charge-weighted diffractive densities. The convolution hypothesis matches the observable
and the density slice for the same target selection. -/
theorem F2D4_eq_sum_of_bornConvolution {V : Type} [AddCommGroup V] [Module ℝ V]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (g : Bilin V) (K : DisKinematics V) (e : V) (w : HadronicTensorDensity V ν)
    (mY : Ω → ℝ) (MYmax : ℝ) (D : DiffractivePartonDistributions (Species Flavor))
    (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (hBorn : F2D4 g K e w mY MYmax =
      DIS.loCoefficientStructureFunction
        (fun i z _ =>
          (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient
            i z (K.Q2 g))
        (quarkAddAntiquark (D.slice (xi g K) (tMom g K))) (beta g K) (K.Q2 g)) :
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (D.val (.quark i) (beta g K) (K.Q2 g) (xi g K) (tMom g K) +
         D.val (.antiquark i) (beta g K) (K.Q2 g) (xi g K) (tMom g K)) := by
  rw [hBorn, loCoefficientStructureFunction_eq_bornF2D4 D charge hpq, bornF2D4_eq_sum]

/-- With three active flavours, the up weight is `4/9` and the down and strange weights are
`1/9`. -/
theorem bornF2D4_lightFlavor (D : DiffractivePartonDistributions (Species LightFlavor))
    (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    bornF2D4 D LightFlavor.charge β μ2 ξ t =
      β * (4 / 9 * q .u + 1 / 9 * q .d + 1 / 9 * q .s) := by
  dsimp only
  rw [bornF2D4, f2LO_def, LightFlavor.sum_univ]
  norm_num

/-- With charm added as the fourth active flavour, its weight is `4/9`, the same as up. -/
theorem bornF2D4_lightFlavor_charm
    (D : DiffractivePartonDistributions (Species (LightFlavor ⊕ Unit))) (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    bornF2D4 D (Sum.elim LightFlavor.charge fun _ => 2 / 3) β μ2 ξ t =
      β * (4 / 9 * q (.inl .u) + 1 / 9 * q (.inl .d) + 1 / 9 * q (.inl .s) +
        4 / 9 * q (.inr ())) := by
  dsimp only
  rw [bornF2D4, f2LO_def, Fintype.sum_sum_type, LightFlavor.sum_univ]
  norm_num

end EpsilonEridani.QFT.Factorization.Diffractive
