/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor

/-!
# The Born term of diffractive DIS factorization

At fixed target momentum loss and momentum transfer, the inclusive spin-half elastic coefficient
acts on the quark-plus-antiquark slice of the diffractive distributions. Its atom at unit Mellin
fraction evaluates the slice at `β` and gives `β` times the squared-charge-weighted sum of the
densities for `F₂^{D(4)}`.
The factorization scale belongs to the density. The normalized Born coefficient is independent of
the hard scale and of the target selection.

The observable reduction uses separate measures for the fixed-kinematics tensor and the
full final-state distributions. Its matching premise relates the tensor cut `mY ≤ MYmax`
to the selected final states, whose tag has squared mass at most `MYmax²`, and equates the
mass-bounded `F₂^{D(4)}` to the Born convolution. It also assumes the leading-power identification
of the light-cone and invariant momentum losses. For the factorization statement, see J. C. Collins,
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
  (DiffractiveDensityVersion DiffractivePartonDistributions TargetSelection diffractiveRegion
    notMem_diffractiveRegion_of_notMem_Ioc)
open EpsilonEridani.Particles.Parton.PDF
  (FactorizationScheme quarkAddAntiquark quarkAddAntiquark_apply
    sum_mul_quarkAddAntiquark_eq_zero)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)

open scoped NNReal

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

/-- At fixed diffractive variables the Born convolution is the parton-model structure function
of the quark-plus-antiquark slice, with independent hard and density scales. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_slice_eq_f2LO
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β Q2 μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (fun i z _ => bornF2Coefficient charge i z Q2)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 := by
  apply loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO
  intro i hβ
  have hβ' (hmem : β ∈ Set.Ioc (0 : ℝ) 1) : False :=
    hβ.elim (fun hlt => hlt.not_gt hmem.1) (fun hlt => hlt.not_ge hmem.2)
  simp only [quarkAddAntiquark_apply, DiffractivePartonDistributions.slice_apply,
    D.val_eq_zero_of_notMem_Ioc ξ t _ μ2 hβ', add_zero]

/-- At fixed `(ξ, t)`, the Born convolution evaluates to the squared-charge-weighted sum
of the diffractive quark and antiquark densities times `β`. This includes fractions
outside `(0, 1]`, where the support law makes both sides zero. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_slice
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    (β μ2 ξ t : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      β * ∑ i, charge i ^ 2 * (D.val (.quark i) β μ2 ξ t + D.val (.antiquark i) β μ2 ξ t) := by
  rw [← bornF2Coefficient_const_scale charge μ2,
    loCoefficientStructureFunction_bornF2Coefficient_slice_eq_f2LO]
  simp only [f2LO_def, quarkAddAntiquark_apply, DiffractivePartonDistributions.slice_apply]

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- The matching premise identifies the tensor configurations passing `mY ≤ MYmax` with
configurations whose corresponding final states belong to `T.states`. On those configurations
`mY` is the invariant mass of the identified tag. The tensor measure `ν` is taken at fixed
kinematics, and the density uses the full final-state measure `ν'`, with squared tag-mass
bound `MYmax²`.

The Born equality in that premise is for the mass-bounded `F₂^{D(4)}`, with coefficient scale
`K.Q2 g` and density scale `μ²`. The hypothesis `hξ` identifies the light-cone loss along `n`
with the invariant loss at leading power, so the invariant `β` represents the fraction of the
lost momentum. The result is `β` times the squared-charge-weighted sum of the transformed
quark and antiquark densities. The bundled form follows by rewriting the transformed density
and its values with `DiffractivePartonDistributions.slice_ofFinalStates` and
`DiffractivePartonDistributions.val_ofFinalStates`. -/
theorem F2D4_eq_beta_mul_sum_of_eq_loCoefficientStructureFunction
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
          mY ω = √(g (T.momentum (targetState ω)) (T.momentum (targetState ω))))) ∧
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
  simp only [← hξ]
  apply loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark
  intro i hβ
  have hregion : (beta g K, lightConeFractionLost K.p n K.pPrime, tMom g K) ∉ diffractiveRegion :=
    notMem_diffractiveRegion_of_notMem_Ioc fun hmem =>
      hβ.elim (fun hlt => hlt.not_gt hmem.1) (fun hlt => hlt.not_ge hmem.2)
  rw [quarkAddAntiquark_apply,
    D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ (.quark i) μ2 hregion,
    D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ (.antiquark i) μ2 hregion, add_zero]

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
