/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import EpsilonEridani.QFT.Factorization.DIS.Diffractive.Born
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor

/-!
# Born reduction of the diffractive structure function

The observable reduction uses separate measures for the fixed-kinematics tensor and the
full final-state distributions. Its matching premise relates the mass cut to the selected final
states and identifies the accepted tags' masses and kinematic coordinates, all tensor-almost
everywhere. The squared tag-mass bound holds almost everywhere in the final-state measure on
the selected states. The momentum-loss hypothesis assumes exact light-cone and invariant
equality at the supplied kinematics as a leading-power idealization.

For the factorization statement, see J. C. Collins, *Proof of factorization for diffractive
hard scattering*, Phys. Rev. D **57** (1998) 3051 and its erratum. The partonic normalization
is that of `Factorization.DIS.isLOFactorizedByCoefficient_f2LO`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS.Diffractive

open MeasureTheory
open Lorentz.Vector (minkowskiProduct)
open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.Diffractive
  (DiffractiveDensityVersion DiffractivePartonDistributions TargetSelection diffractiveVariables
    notMem_diffractiveRegion_of_lt_zero_or_one_lt)
open EpsilonEridani.Particles.Parton.PDF
  (FactorizationScheme quarkAddAntiquark sum_mul_quarkAddAntiquark_eq_zero)
open EpsilonEridani.QFT.Scattering.DIS (f2LO)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)

open scoped NNReal

variable {Flavor : Type} [Fintype Flavor]

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- If the mass-bounded observable satisfies the Born convolution equality with bundled
diffractive distributions, it is the parton-model structure function of the selected slice. -/
theorem F2D4_eq_f2LO_of_bornConvolution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (K : DisKinematics Lorentz.Vector) (e : Lorentz.Vector)
    (w : HadronicTensorDensity Lorentz.Vector ν) (mY : Ω → ℝ) (MYmax : ℝ)
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ) (μ2 : ℝ)
    (hBorn : F2D4 g K e w mY MYmax =
      loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice (xi g K) (tMom g K))) (beta g K) μ2) :
    F2D4 g K e w mY MYmax =
      f2LO charge (quarkAddAntiquark (D.slice (xi g K) (tMom g K))) (beta g K) μ2 :=
  hBorn.trans (loCoefficientStructureFunction_bornF2Coefficient_slice_eq_f2LO D charge _ _ _ _)

/-- The matching premise identifies the tensor configurations passing `mY ≤ MYmax` with
configurations whose corresponding final states belong to `T.states`, `ν`-almost everywhere.
On the accepted configurations it identifies the invariant mass and the `(ξ, t)` coordinates
of the tag, also `ν`-almost everywhere. The full final-state selection has squared tag-mass
bound `MYmax²`, `ν'`-almost everywhere on `T.states`.

The Born equality in that premise is for the mass-bounded `F₂^{D(4)}`, with coefficient scale
`K.Q2 g` and density scale `μ²`. The hypothesis `hξ` assumes exact equality of the light-cone
and invariant losses at the supplied kinematics as a leading-power idealization, so the
invariant `β` represents the fraction of the lost momentum. The result is `β` times the
squared-charge-weighted sum of the transformed quark and antiquark densities. When every
slice of `D` belongs to `Z.domain`, the bundled form uses
`DiffractivePartonDistributions.slice_ofFinalStates` and
`DiffractivePartonDistributions.val_ofFinalStates`. -/
theorem F2D4_eq_beta_mul_sum_of_bornConvolution
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [SeminormedAddCommGroup E]
    {ν : Measure Ω} {ν' : Measure Ω'}
    (K : DisKinematics Lorentz.Vector) (e : Lorentz.Vector)
    (w : HadronicTensorDensity Lorentz.Vector ν) (mY : Ω → ℝ) (MYmax : ℝ≥0)
    {p : Ω' → Lorentz.Vector} {n : Lorentz.Vector}
    {T : TargetSelection K.p ((MYmax : ℝ) ^ 2) ν' p}
    {A : Species Flavor → ℝ → Ω' → E} (D : DiffractiveDensityVersion n T A)
    (Z : FactorizationScheme (Species Flavor)) (hξ : lightConeFractionLost K.p n K.pPrime = xi g K)
    (hZ : D.slice (lightConeFractionLost K.p n K.pPrime) (tMom g K) ∈ Z.domain)
    (targetState : Ω → Ω') (charge : Flavor → ℝ) (μ2 : ℝ)
    (hBorn :
      (∀ᵐ ω ∂ν, (mY ω ≤ MYmax ↔ targetState ω ∈ T.states) ∧
        (targetState ω ∈ T.states →
          let P' := T.momentum (targetState ω)
          mY ω = √(g P' P') ∧
            (diffractiveVariables K.p n P' (p (targetState ω))).2 =
              (lightConeFractionLost K.p n K.pPrime, tMom g K))) ∧
      F2D4 g K e w mY MYmax =
        loCoefficientStructureFunction (fun i z _ => bornF2Coefficient charge i z (K.Q2 g))
          (quarkAddAntiquark (Z.transform ⟨D.slice (xi g K) (tMom g K), hξ ▸ hZ⟩))
          (beta g K) μ2) :
    let d := Z.transform ⟨_, hZ⟩
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (d (.quark i) (beta g K) μ2 + d (.antiquark i) (beta g K) μ2) := by
  dsimp only
  rw [hBorn.2]
  simp only [← hξ, loCoefficientStructureFunction_bornF2Coefficient_const_scale]
  apply loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark
  intro hβ
  have hregion := notMem_diffractiveRegion_of_lt_zero_or_one_lt
    (ξ := lightConeFractionLost K.p n K.pPrime) (t := tMom g K) hβ
  exact sum_mul_quarkAddAntiquark_eq_zero (s := Finset.univ)
    (fun i _ =>
      ⟨D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ (.quark i) μ2 hregion,
        D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ (.antiquark i) μ2 hregion⟩)
    (fun i => charge i ^ 2)

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
