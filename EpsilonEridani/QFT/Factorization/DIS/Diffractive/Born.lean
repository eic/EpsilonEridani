/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import EpsilonEridani.Particles.Parton.Flavor
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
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

The observable reduction uses densities from a final-state selection that agrees with the mass cut
almost everywhere. The identification of its `F₂^{D(4)}` with the Born convolution is an explicit
hypothesis. For the factorization statement, see J. C. Collins, *Proof of factorization for
diffractive hard scattering*, Phys. Rev. D **57** (1998) 3051 and its erratum. The partonic
normalization is that of `Factorization.DIS.isLOFactorizedByCoefficient_f2LO`.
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
  (FactorizationScheme Pdf quarkAddAntiquark quarkAddAntiquark_apply
    sum_mul_quarkAddAntiquark_eq_zero)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive (F2D4 F2D4_def hadronicTensorD4_def)
open EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (beta tMom xi)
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
  have hval (f : Species Flavor) : D.slice ξ t f β μ2 = 0 := by
    rw [DiffractivePartonDistributions.slice_apply]
    exact D.support f β μ2 ξ t h
  rw [f2LO_def, sum_mul_quarkAddAntiquark_eq_zero (s := Finset.univ)
    (fun i _ => ⟨hval (.quark i), hval (.antiquark i)⟩), mul_zero]

/-- Assume the `F₂` projection of the tensor selected by `T` equals the convolution of the
scheme-transformed diffractive densities with the inclusive Born coefficient. If `T` agrees
with the mass cut `mY ≤ MYmax` almost everywhere, the dissociation-bounded `F₂^{D(4)}` is
`β` times the squared-charge-weighted sum of those quark and antiquark densities at
factorization scale `μ²` and the kinematics of `K`. -/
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
    have hIcc : z ∉ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hz
    have hregion : (z, xi g K, tMom g K) ∉ diffractiveRegion := fun hmem =>
      hIcc (Set.Ioc_subset_Icc_self (mem_diffractiveRegion_iff.1 hmem).1)
    have hd (f : Species Flavor) : d f z s = 0 :=
      D.transform_slice_eq_zero_of_notMem_diffractiveRegion Z hZ f s hregion
    simp only [quarkAddAntiquark_apply, hd, add_zero]
  have hfactor := isLOFactorizedByCoefficient_f2LO charge (quarkAddAntiquark d) hs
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
theorem f2LO_lightFlavorCharge (q : Pdf LightFlavor) (β μ2 : ℝ) :
    f2LO LightFlavor.charge q β μ2 =
      β * (4 / 9 * q .u β μ2 + 1 / 9 * q .d β μ2 + 1 / 9 * q .s β μ2) := by
  norm_num [f2LO_def, LightFlavor.sum_univ]

/-- With charm added as the fourth active flavour, its weight is `4/9`, the same as up. -/
theorem f2LO_lightFlavorCharge_charm (q : Pdf (LightFlavor ⊕ Unit)) (β μ2 : ℝ) :
    f2LO (Sum.elim LightFlavor.charge fun _ => 2 / 3) q β μ2 =
      β * (4 / 9 * q (.inl .u) β μ2 + 1 / 9 * q (.inl .d) β μ2 + 1 / 9 * q (.inl .s) β μ2 +
        4 / 9 * q (.inr ()) β μ2) := by
  rw [f2LO_def, Fintype.sum_sum_type, mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [← f2LO_def LightFlavor.charge (fun i => q (.inl i)) β μ2, f2LO_lightFlavorCharge,
    ← mul_add]
  norm_num

end EpsilonEridani.QFT.Factorization.DIS.Diffractive
