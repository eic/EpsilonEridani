/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Elastic
public import EpsilonEridani.Particles.Parton.PDF.Model

/-!
# Elastic DIS examples

Evaluate the even and odd spin-half and scalar elastic coefficient convolutions for a
single-flavour constant density at Bjorken fraction `1/2` and unit hard scale.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Examples

open Set Tensors.Longitudinal Inclusive
open EpsilonEridani.QFT.Factorization.DIS
open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.PDF

/-- A unit-charge, single-flavour constant valence density gives nonzero spin-half structure
functions satisfying Callan-Gross. At `x = 1/2`, both `F₁` and `F₂` equal `1/2`. -/
theorem spinHalfChannel_modelPdf_half :
    loCoefficientStructureFunction
      (spinHalfChannel (fun _ : Unit => (1 : ℝ) ^ 2) 1 (elasticWeight 1)).hardF1Coefficient
      (modelPdf Unit 0 0) (1 / 2) 1 = 1 / 2 ∧
    loCoefficientStructureFunction
      (spinHalfChannel (fun _ : Unit => (1 : ℝ) ^ 2) 1 (elasticWeight 1)).hardF2Coefficient
      (modelPdf Unit 0 0) (1 / 2) 1 = 1 / 2 := by
  have hx : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hx' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  rw [loCoefficientStructureFunction_spinHalfChannel_hardF1 _ one_ne_zero,
    loCoefficientStructureFunction_spinHalfChannel_hardF2 _ one_ne_zero,
    indicator_of_mem hx, indicator_of_mem hx]
  norm_num [f1LO_def, f2LO_def, modelPdf_zero_zero_apply_of_mem_Icc Unit hx']

/-- The same density and normalization for a scalar parton yield `F_L = 1/2` at `x = 1/2`.
This channel violates Callan-Gross with a nonzero longitudinal structure function. -/
theorem scalarChannel_modelPdf_FL_half :
    FL (1 / 2)
      (loCoefficientStructureFunction
        (scalarChannel (fun _ : Unit => (1 : ℝ) ^ 2) 1 (elasticWeight 1)).hardF1Coefficient
        (modelPdf Unit 0 0) (1 / 2) 1)
      (loCoefficientStructureFunction
        (scalarChannel (fun _ : Unit => (1 : ℝ) ^ 2) 1 (elasticWeight 1)).hardF2Coefficient
        (modelPdf Unit 0 0) (1 / 2) 1) = 1 / 2 := by
  rw [loCoefficientStructureFunction_scalarChannel_hardF1, FL_def,
    loCoefficientStructureFunction_scalarChannel_hardF2 _ one_ne_zero]
  have hx : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hx' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  rw [indicator_of_mem hx]
  norm_num [f2LO_def, modelPdf_zero_zero_apply_of_mem_Icc Unit hx']

/-- A single-flavour constant valence-only density has `F₃ = 2` at unit vector and axial
couplings, so `x F₃ = 1` at `x = 1/2`. This evaluates the odd coefficient convolution. -/
theorem spinHalfChannelOdd_modelPdf_half :
    loCoefficientStructureFunction
      (fun i z q => z • (spinHalfChannelOdd (fun _ : Unit => 1) (fun _ => 1) 1
        (elasticWeight 1)).hardF3Coefficient i z q)
      (fun i z q => valenceDensity
        (weight (fun s : Species Unit => if s = .quark () then 1 else 0)
          (modelPdf (Species Unit) 0 0)) i q z) (1 / 2) 1 = 1 := by
  have hx : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hx' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  rw [loCoefficientStructureFunction_smul_spinHalfChannelOdd_hardF3 _ _ one_ne_zero,
    indicator_of_mem hx]
  norm_num [xf3NCLO_def, weight_apply, modelPdf_zero_zero_apply_of_mem_Icc _ hx']

end EpsilonEridani.QFT.Scattering.DIS.Examples
