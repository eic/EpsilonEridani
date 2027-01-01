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
fraction evaluates the slice at `β` and gives `β` times the squared-charge-weighted sum of the
densities for `F₂^{D(4)}`.
The factorization scale belongs to the density. The normalized Born coefficient is independent of
the hard scale and of the target selection.

The observable reduction uses densities from a final-state selection that agrees with the mass cut
almost everywhere. The identification of its `F₂^{D(4)}` with the Born convolution is an explicit
hypothesis. For the factorization statement, see J. C. Collins, *Proof of factorization for
diffractive hard scattering*, Phys. Rev. D **57** (1998) 3051 and its erratum. The partonic
normalization is that of
`Scattering.DIS.Inclusive.isLOFactorizedByCoefficient_f2LO`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS.Diffractive

open MeasureTheory
open EpsilonEridani.Particles.Parton (LightFlavor Species)
open EpsilonEridani.Particles.Parton.Diffractive
  (DiffractiveDensityVersion DiffractivePartonDistributions TargetSelection diffractiveRegion
    mem_diffractiveRegion_iff)
open EpsilonEridani.Particles.Parton.PDF
  (FactorizationScheme quarkAddAntiquark quarkAddAntiquark_apply)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4 F2D4_def hadronicTensorD4_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
open EpsilonEridani.QFT.Scattering.DIS.Inclusive
  (bornF2Coefficient isLOFactorizedByCoefficient_f2LO
    spinHalfChannel_hardF2Coefficient_eq_bornF2Coefficient)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Tensors (HadronicTensorDensity)
open EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic (projectedF2)

variable {Flavor : Type} [Fintype Flavor]

/-- The Born structure function on a diffractive slice vanishes outside the diffractive region. -/
@[simp]
theorem f2LO_slice_eq_zero_of_notMem_diffractiveRegion
    (D : DiffractivePartonDistributions (Species Flavor)) (charge : Flavor → ℝ)
    {β : ℝ} (μ2 : ℝ) {ξ t : ℝ} (h : (β, ξ, t) ∉ diffractiveRegion) :
    f2LO charge (quarkAddAntiquark (D.slice ξ t)) β μ2 = 0 := by
  have hval (f : Species Flavor) : D.val f β μ2 ξ t = 0 := D.support f β μ2 ξ t h
  simp [f2LO_def, quarkAddAntiquark_apply, hval]

/-- Under the inclusive Born convolution hypothesis, the dissociation-bounded `F₂^{D(4)}`
is `β` times the squared-charge-weighted sum of the quark and antiquark densities at
factorization scale `μ²`. The selection `T` agrees with the mass cut `mY ≤ MYmax` almost
everywhere, and the scheme is evaluated on the slice at the kinematics of `K`. -/
theorem F2D4_eq_sum_of_eq_loCoefficientStructureFunction
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] {ν : Measure Ω}
    (g : Bilin Lorentz.Vector) (K : DisKinematics Lorentz.Vector) (e : Lorentz.Vector)
    (w : HadronicTensorDensity Lorentz.Vector ν) (mY : Ω → ℝ) (MYmax : ℝ)
    {p : Ω → Lorentz.Vector} {n : Lorentz.Vector}
    {T : TargetSelection K.p (MYmax ^ 2) ν p} (hstates : T.states =ᵐ[ν] mY ⁻¹' Set.Iic MYmax)
    {A : Species Flavor → ℝ → Ω → E} (D : DiffractiveDensityVersion n T A)
    (Z : FactorizationScheme (Species Flavor)) (hZ : D.slice (xi g K) (tMom g K) ∈ Z.domain)
    (charge : Flavor → ℝ) (μ2 : ℝ)
    (hBorn : projectedF2 g K e (w.tensorOn T.states) =
      loCoefficientStructureFunction (bornF2Coefficient charge)
        (quarkAddAntiquark (Z.transform ⟨_, hZ⟩)) (beta g K) μ2) :
    let d := Z.transform ⟨_, hZ⟩
    F2D4 g K e w mY MYmax =
      beta g K * ∑ i, charge i ^ 2 *
        (d (.quark i) (beta g K) μ2 + d (.antiquark i) (beta g K) μ2) := by
  let d := Z.transform ⟨_, hZ⟩
  have hs (i : Flavor) (z s : ℝ) (hz : z < 0 ∨ 1 < z) : quarkAddAntiquark d i z s = 0 := by
    have hregion : (z, xi g K, tMom g K) ∉ diffractiveRegion := fun hmem =>
      let hβ := (mem_diffractiveRegion_iff.1 hmem).1
      hz.elim (fun hneg => hneg.not_gt hβ.1) (fun hgt => hgt.not_ge hβ.2)
    have hd (f : Species Flavor) : d f z s = 0 :=
      D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ f s hregion
    simp only [quarkAddAntiquark_apply, hd, add_zero]
  have hfactor := isLOFactorizedByCoefficient_f2LO charge one_ne_zero (quarkAddAntiquark d) hs
  rw [spinHalfChannel_hardF2Coefficient_eq_bornF2Coefficient charge one_ne_zero] at hfactor
  calc
    F2D4 g K e w mY MYmax =
        loCoefficientStructureFunction (bornF2Coefficient charge)
          (quarkAddAntiquark d) (beta g K) μ2 := by
      simpa only [F2D4_def, hadronicTensorD4_def, ← w.tensorOn_congr_set hstates] using hBorn
    _ = f2LO charge (quarkAddAntiquark d) (beta g K) μ2 :=
      ((isLOFactorizedByCoefficient_iff _ _ _).mp hfactor (beta g K) μ2).symm
    _ = _ := by simp only [f2LO_def, quarkAddAntiquark_apply, d]

/-- With three active flavours, the up weight is `4/9` and the down and strange weights are
`1/9`. -/
theorem f2LO_slice_lightFlavorCharge (D : DiffractivePartonDistributions (Species LightFlavor))
    (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    f2LO LightFlavor.charge (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      β * (4 / 9 * q .u + 1 / 9 * q .d + 1 / 9 * q .s) := by
  dsimp only
  norm_num [f2LO_def, LightFlavor.sum_univ]

/-- With charm added as the fourth active flavour, its weight is `4/9`, the same as up. -/
theorem f2LO_slice_lightFlavorCharge_charm
    (D : DiffractivePartonDistributions (Species (LightFlavor ⊕ Unit))) (β μ2 ξ t : ℝ) :
    let q := fun i => quarkAddAntiquark (D.slice ξ t) i β μ2
    f2LO (Sum.elim LightFlavor.charge fun _ => 2 / 3) (quarkAddAntiquark (D.slice ξ t)) β μ2 =
      β * (4 / 9 * q (.inl .u) + 1 / 9 * q (.inl .d) + 1 / 9 * q (.inl .s) +
        4 / 9 * q (.inr ())) := by
  dsimp only
  norm_num [f2LO_def, Fintype.sum_sum_type, LightFlavor.sum_univ]

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
