/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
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

The observable reduction uses densities constructed from the same final-state set as the
restricted tensor. The identification of its `F₂^{D(4)}` with the Born convolution is an explicit
hypothesis. For the factorization statement,
see J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
(1998) 3051 and its erratum. The partonic normalization is that of
`Scattering.DIS.Inclusive.loCoefficientStructureFunction_spinHalfChannel_hardF2`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.Diffractive

open MeasureTheory
open EpsilonEridani.Particles.Parton (LightFlavor Species)
open EpsilonEridani.Particles.Parton.Diffractive
  (DiffractiveDensityVersion DiffractivePartonDistributions TargetSelection)
open EpsilonEridani.Particles.Parton.PDF
  (FactorizationScheme quarkAddAntiquark quarkAddAntiquark_apply)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4 F2D4_def hadronicTensorD4_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Inclusive (isLOFactorizedByCoefficient_f2LO)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)
open EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic (projectedF2)
open EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal
  (elasticWeight spinHalfChannel spinHalfChannel_hardF2Coefficient_elasticWeight)

variable {Flavor : Type} [Fintype Flavor]

/-- The electromagnetic Born prediction for `F₂^{D(4)}` from the target-tagged parton densities at
fixed `(ξ, t)`, with the densities evaluated at the factorization scale `μ²`. -/
def f2D4LO (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) : ℝ :=
  f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2

/-- The diffractive Born prediction is the inclusive `f2LO` evaluated on the quark-plus-antiquark
densities at fixed `(ξ, t)`. -/
theorem f2D4LO_def (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    f2D4LO D charge β μ2 ξ t = f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 := (rfl)

/-- The Born prediction is the sum of the quark and antiquark contributions with squared electric
charges. The gluon density does not enter. -/
theorem f2D4LO_eq_sum (D : DiffractivePartonDistributions (Species Flavor))
    (charge : Flavor → ℝ) (β μ2 ξ t : ℝ) :
    f2D4LO D charge β μ2 ξ t =
      β * ∑ i, charge i ^ 2 * (D.val (.quark i) β μ2 ξ t + D.val (.antiquark i) β μ2 ξ t) := by
  simp [f2D4LO_def, f2LO_def, quarkAddAntiquark_apply]

/-- The same normalized elastic coefficient used in inclusive DIS gives the diffractive Born
prediction on every target slice. The coefficient uses the inclusive normalization parameter
`pq ≠ 0`, which cancels. The coefficient is evaluated at the hard scale `Q²` and the density
at the factorization scale `μ²`. -/
theorem loCoefficientStructureFunction_spinHalfChannel_hardF2_eq_f2D4LO
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {pq : ℝ} (hpq : pq ≠ 0) (β Q2 μ2 ξ t : ℝ) :
    DIS.loCoefficientStructureFunction
        (fun i z _ =>
          (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient i z Q2)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 = f2D4LO D charge β μ2 ξ t := by
  have hC :
      (fun i z _ =>
        (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient i z Q2) =
      (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient := by
    funext i z q
    simp only [spinHalfChannel_hardF2Coefficient_elasticWeight _ hpq]
  have hs : ∀ i z s, z < 0 ∨ 1 < z → quarkAddAntiquark (D.slice ξ t) i z s = 0 := by
    intro i z s hz
    rw [quarkAddAntiquark_apply, D.slice_eq_zero ξ t (.quark i) s hz,
      D.slice_eq_zero ξ t (.antiquark i) s hz, add_zero]
  rw [hC, f2D4LO_def]
  exact ((DIS.isLOFactorizedByCoefficient_iff _ _ _).mp
    (isLOFactorizedByCoefficient_f2LO charge hpq _ hs) β μ2).symm

/-- The Born convolution for the dissociation-bounded hadronic tensor reduces to the
charge-weighted diffractive densities at factorization scale `μ²`. The tensor and densities
use the states selected by `T`, which are exactly those with `mY ≤ MYmax`. The Born convolution
hypothesis identifies the projection over those states with the convolution evaluated at the
kinematics of `K`, with coefficient scale `Q²`. -/
theorem F2D4_eq_sum_of_eq_loCoefficientStructureFunction
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] {ν : Measure Ω}
    (g : Bilin Lorentz.Vector) (K : DisKinematics Lorentz.Vector) (e : Lorentz.Vector)
    (w : HadronicTensorDensity Lorentz.Vector ν) (mY : Ω → ℝ) (MYmax : ℝ)
    {p : Ω → Lorentz.Vector} {n : Lorentz.Vector}
    {T : TargetSelection K.p (MYmax ^ 2) ν p} (hstates : T.states = mY ⁻¹' Set.Iic MYmax)
    {A : Species Flavor → ℝ → Ω → E} (D : DiffractiveDensityVersion n T A)
    (Z : FactorizationScheme (Species Flavor)) (hZ : ∀ ξ t, D.slice ξ t ∈ Z.domain)
    (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0) (μ2 : ℝ)
    (hBorn : projectedF2 g K e (w.tensorOn T.states) =
      DIS.loCoefficientStructureFunction
        (fun i z _ =>
          (spinHalfChannel (fun j => charge j ^ 2) pq (elasticWeight pq)).hardF2Coefficient
            i z (K.Q2 g))
        (quarkAddAntiquark
          ((DiffractivePartonDistributions.ofFinalStates D Z hZ).slice (xi g K) (tMom g K)))
        (beta g K) μ2) :
    let d := DiffractivePartonDistributions.ofFinalStates D Z hZ
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (d.val (.quark i) (beta g K) μ2 (xi g K) (tMom g K) +
         d.val (.antiquark i) (beta g K) μ2 (xi g K) (tMom g K)) := by
  dsimp only
  rw [F2D4_def, hadronicTensorD4_def, ← hstates, hBorn,
    loCoefficientStructureFunction_spinHalfChannel_hardF2_eq_f2D4LO _ charge hpq,
    f2D4LO_eq_sum]

/-- With three active flavours, the up weight is `4/9` and the down and strange weights are
`1/9`. -/
theorem f2D4LO_lightFlavorCharge (D : DiffractivePartonDistributions (Species LightFlavor))
    (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    f2D4LO D LightFlavor.charge β μ2 ξ t =
      β * (4 / 9 * q .u + 1 / 9 * q .d + 1 / 9 * q .s) := by
  dsimp only
  rw [f2D4LO_def, f2LO_def, LightFlavor.sum_univ]
  norm_num

/-- With charm added as the fourth active flavour, its weight is `4/9`, the same as up. -/
theorem f2D4LO_sumElim_lightFlavorCharge
    (D : DiffractivePartonDistributions (Species (LightFlavor ⊕ Unit))) (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    f2D4LO D (Sum.elim LightFlavor.charge fun _ => 2 / 3) β μ2 ξ t =
      β * (4 / 9 * q (.inl .u) + 1 / 9 * q (.inl .d) + 1 / 9 * q (.inl .s) +
        4 / 9 * q (.inr ())) := by
  dsimp only
  rw [f2D4LO_def, f2LO_def, Fintype.sum_sum_type, LightFlavor.sum_univ]
  norm_num

end EpsilonEridani.QFT.Factorization.Diffractive
