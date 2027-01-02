/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import EpsilonEridani.QFT.Factorization.DIS.Coefficient
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor

/-!
# The Born term of diffractive DIS factorization

At fixed target momentum loss and momentum transfer, the inclusive spin-half elastic coefficient
acts on the quark-plus-antiquark slice of the diffractive distributions. Its atom at unit Mellin
fraction evaluates the slice at `β` and gives `β` times the squared-charge-weighted sum of the
densities for `F₂^{D(4)}`.
The factorization scale belongs to the density. The normalized Born coefficient is independent of
the hard scale and of the target selection.

The observable reduction assumes that the mass-bounded `F₂^{D(4)}` at fixed kinematics equals
the Born convolution of distributions obtained from an independently measured final-state space
with the same dissociation bound. It also assumes the leading-power identification of the
light-cone and invariant momentum losses. For the factorization statement, see J. C. Collins,
*Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57** (1998) 3051 and its
erratum. The partonic normalization is that of `Factorization.DIS.isLOFactorizedByCoefficient_f2LO`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS.Diffractive

open MeasureTheory
open Lorentz.Vector (minkowskiProduct)
open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.Diffractive
  (DiffractiveDensityVersion DiffractivePartonDistributions TargetSelection diffractiveRegion)
open EpsilonEridani.Particles.Parton.PDF
  (FactorizationScheme quarkAddAntiquark sum_mul_quarkAddAntiquark_eq_zero)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)

variable {Flavor : Type} [Fintype Flavor]

/-- The Born structure function on a diffractive slice vanishes outside the diffractive region. -/
@[simp]
theorem f2LO_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 = 0 := by
  have hval (f : Species Flavor) : D.slice ξ t f β μ2 = 0 := by
    rw [DiffractivePartonDistributions.slice_apply]
    exact D.support f β μ2 ξ t h
  rw [f2LO_def, sum_mul_quarkAddAntiquark_eq_zero (s := Finset.univ)
    (fun i _ => ⟨hval (.quark i), hval (.antiquark i)⟩), mul_zero]

/-- At fixed `(ξ, t)`, the Born convolution evaluates to the squared-charge-weighted sum
of the diffractive quark and antiquark densities times `β`. This includes fractions
outside `(0, 1]`, where the support law makes both sides zero. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_slice
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      β * ∑ i, charge i ^ 2 * (D.val (.quark i) β μ2 ξ t + D.val (.antiquark i) β μ2 ξ t) := by
  have hd (s : Species Flavor) (hβ : β ∉ Set.Ioc (0 : ℝ) 1) : D.slice ξ t s β μ2 = 0 := by
    rw [DiffractivePartonDistributions.slice_apply]
    exact D.val_eq_zero_of_notMem_Ioc ξ t s μ2 hβ
  simpa only [DiffractivePartonDistributions.slice_apply] using
    loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark charge (D.slice ξ t) β μ2 hd

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- Assume the dissociation-bounded `F₂^{D(4)}` equals the Born convolution at the kinematics
of `K`. The tensor measure `ν` is for configurations at fixed kinematics, while the
diffractive distributions are obtained from the full final-state measure `ν'`.
The bound `MYmax` applies to both selections.

The hypothesis `hξ` expresses the leading-power identification of the light-cone loss
along `n` with the invariant loss. With this identification, the invariant `β` is used as the
parton's fraction of the lost momentum. The result is `β` times the squared-charge-weighted
sum of quark and antiquark densities at factorization scale `μ²`. -/
theorem F2D4_eq_beta_mul_sum_of_eq_loCoefficientStructureFunction
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [SeminormedAddCommGroup E]
    {ν : Measure Ω} {ν' : Measure Ω'}
    (K : DisKinematics Lorentz.Vector) (e : Lorentz.Vector)
    (w : HadronicTensorDensity Lorentz.Vector ν) (mY : Ω → ℝ) (MYmax : ℝ)
    {p : Ω' → Lorentz.Vector} {n : Lorentz.Vector}
    {T : TargetSelection K.p (MYmax ^ 2) ν' p}
    {A : Species Flavor → ℝ → Ω' → E} (D : DiffractiveDensityVersion n T A)
    (Z : FactorizationScheme (Species Flavor)) (hZ : ∀ ξ t, D.slice ξ t ∈ Z.domain)
    (hξ : lightConeFractionLost K.p n K.pPrime = xi g K) (charge : Flavor → ℝ) (μ2 : ℝ)
    (hBorn : F2D4 g K e w mY MYmax =
      loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark
          ((DiffractivePartonDistributions.ofFinalStates D Z hZ).slice
            (lightConeFractionLost K.p n K.pPrime) (tMom g K))) (beta g K) μ2) :
    let d := DiffractivePartonDistributions.ofFinalStates D Z hZ
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (d.val (.quark i) (beta g K) μ2 (xi g K) (tMom g K) +
          d.val (.antiquark i) (beta g K) μ2 (xi g K) (tMom g K)) := by
  dsimp only
  rw [hBorn, loCoefficientStructureFunction_bornF2Coefficient_slice, hξ]

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
