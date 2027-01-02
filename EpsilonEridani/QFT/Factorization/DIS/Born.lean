/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.Coefficient
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
import EpsilonEridani.Mathematics.Algebra.Order.GroupWithZero.Indicator

/-!
# The Born coefficient of the electromagnetic DIS structure function

The Born coefficient for `F₂` is an atom at unit Mellin fraction with weight `x e_i²`.
Its convolution gives the parton-model `f2LO` on `(0, 1]`. The equality holds everywhere
for densities supported on `[0, 1]`. The density scale and hard scale can be supplied
independently because the Born coefficient is scale-independent.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS

open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.PDF (Pdf quarkAddAntiquark quarkAddAntiquark_apply)
open EpsilonEridani.QFT.Scattering.DIS (f2LO f2LO_def)

variable {Flavor : Type}

/-- The inclusive electromagnetic Born coefficient for `F₂`, an atom at unit Mellin fraction
with weight `x * charge i ^ 2`. The coefficient is independent of the scale. -/
def bornF2Coefficient (charge : Flavor → ℝ) (i : Flavor) (x _Q2 : ℝ) :
    CoefficientFunctional :=
  CoefficientFunctional.deltaAtOne (x * charge i ^ 2)

/-- The Born `F₂` coefficient samples the unit Mellin fraction at every hard scale. -/
theorem bornF2Coefficient_def (charge : Flavor → ℝ) (i : Flavor) (x Q2 : ℝ) :
    bornF2Coefficient charge i x Q2 = CoefficientFunctional.deltaAtOne (x * charge i ^ 2) :=
  (rfl)

/-- Acting on a test function, the Born coefficient takes its weighted value at one. -/
@[simp]
theorem bornF2Coefficient_apply (charge : Flavor → ℝ) (i : Flavor) (x Q2 : ℝ)
    (φ : ℝ → ℝ) : bornF2Coefficient charge i x Q2 φ = x * charge i ^ 2 * φ 1 := by
  rw [bornF2Coefficient_def, CoefficientFunctional.deltaAtOne_apply]

/-- At a convolution fraction at most one, the Born coefficient multiplies the density there. -/
@[simp]
theorem convolve_bornF2Coefficient (charge : Flavor → ℝ) (i : Flavor) (x Q2 : ℝ)
    (f : ℝ → ℝ) {y : ℝ} (hy : y ≤ 1) :
    CoefficientFunctional.convolve (bornF2Coefficient charge i x Q2) f y =
      x * charge i ^ 2 * f y := by
  rw [bornF2Coefficient_def, CoefficientFunctional.convolve_deltaAtOne _ _ hy]

/-- At a convolution fraction above one, the Born term is zero. -/
@[simp]
theorem convolve_bornF2Coefficient_of_one_lt (charge : Flavor → ℝ) (i : Flavor) (x Q2 : ℝ)
    (f : ℝ → ℝ) {y : ℝ} (hy : 1 < y) :
    CoefficientFunctional.convolve (bornF2Coefficient charge i x Q2) f y = 0 := by
  rw [bornF2Coefficient_def, CoefficientFunctional.convolve_deltaAtOne_of_one_lt _ _ hy]

variable [Fintype Flavor]

/-- Fixing the hard scale of the Born coefficient leaves the flavour-summed convolution
unchanged. -/
@[simp]
theorem loCoefficientStructureFunction_bornF2Coefficient_const_scale (charge : Flavor → ℝ)
    (f : Pdf Flavor) (x Q2 μ2 : ℝ) :
    loCoefficientStructureFunction (fun i z _ => bornF2Coefficient charge i z Q2) f x μ2 =
      loCoefficientStructureFunction (bornF2Coefficient charge) f x μ2 := (rfl)

/-- The Born coefficient convolution recovers the parton-model `F₂` on the physical
Bjorken interval and vanishes elsewhere. -/
theorem loCoefficientStructureFunction_bornF2Coefficient (charge : Flavor → ℝ)
    (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge) f x Q2 =
      (Set.Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, Set.indicator_of_mem hx, f2LO_def,
      Finset.mul_sum, convolve_bornF2Coefficient _ _ _ _ _ hx.2,
      mul_assoc]
  · simp [hx]

/-- At a given fraction and density scale, the Born convolution gives the parton-model `F₂`
provided the charge-weighted density sum vanishes if the fraction is outside `[0, 1]`. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO (charge : Flavor → ℝ)
    (f : Pdf Flavor) (x μ2 : ℝ)
    (hs : x < 0 ∨ 1 < x → (∑ i, charge i ^ 2 * f i x μ2) = 0) :
    loCoefficientStructureFunction (bornF2Coefficient charge) f x μ2 = f2LO charge f x μ2 := by
  rw [loCoefficientStructureFunction_bornF2Coefficient]
  simp only [f2LO_def]
  exact (mul_eq_indicator_Ioc_of_eq_zero _ x hs).symm

/-- The Born convolution is the fraction times the squared-charge-weighted sum of the quark
and antiquark densities, assuming this sum vanishes at fractions outside `[0, 1]`. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark
    (charge : Flavor → ℝ) (d : Pdf (Species Flavor)) (x μ2 : ℝ)
    (hd : x < 0 ∨ 1 < x → (∑ i, charge i ^ 2 * quarkAddAntiquark d i x μ2) = 0) :
    loCoefficientStructureFunction (bornF2Coefficient charge) (quarkAddAntiquark d) x μ2 =
      x * ∑ i, charge i ^ 2 * (d (.quark i) x μ2 + d (.antiquark i) x μ2) := by
  rw [loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO _ _ _ _ hd]
  simp only [f2LO_def, quarkAddAntiquark_apply]

/-- When the charge-weighted sum is supported on the unit interval, the parton-model `F₂`
is factorized by the Born coefficient at every Bjorken fraction. -/
theorem isLOFactorizedByCoefficient_f2LO (charge : Flavor → ℝ)
    (f : Pdf Flavor) (hs : ∀ x μ2, x < 0 ∨ 1 < x → (∑ i, charge i ^ 2 * f i x μ2) = 0) :
    IsLOFactorizedByCoefficient (f2LO charge f) (bornF2Coefficient charge) f := by
  apply (isLOFactorizedByCoefficient_iff _ _ _).mpr
  intro x μ2
  exact (loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO charge f x μ2 (hs x μ2)).symm

end EpsilonEridani.QFT.Factorization.DIS
