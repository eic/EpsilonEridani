/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.Coefficient
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
import EpsilonEridani.Mathematics.Algebra.Order.GroupWithZero.Indicator

/-!
# The Born coefficient of the electromagnetic DIS structure function

The Born coefficient for `F₂` is an atom at unit Mellin fraction with weight `x e_i²`.
Its convolution gives the parton-model `f2LO` on `(0, 1]`. The equality holds everywhere
for densities supported on `[0, 1]`. The last argument of `loCoefficientStructureFunction`
sets the density's factorization scale `μ²`. A separate hard scale `Q²` can be displayed
with `fun i x _ => bornF2Coefficient charge i x Q2`, which is the same coefficient family
by `bornF2Coefficient_const_scale`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS

open EpsilonEridani.Particles.Parton.PDF (Pdf)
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

/-- Fixing the hard-scale argument at `Q2` gives the same Born coefficient family. -/
theorem bornF2Coefficient_const_scale (charge : Flavor → ℝ) (Q2 : ℝ) :
    (fun i x _ => bornF2Coefficient charge i x Q2) = bornF2Coefficient charge := by
  funext i x μ2
  simp only [bornF2Coefficient_def]

variable [Fintype Flavor]

/-- The Born coefficient convolution recovers the parton-model `F₂` on the physical
Bjorken interval and vanishes elsewhere. -/
theorem loCoefficientStructureFunction_bornF2Coefficient (charge : Flavor → ℝ)
    (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge) f x Q2 =
      (Set.Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, Set.indicator_of_mem hx, f2LO_def,
      Finset.mul_sum, bornF2Coefficient_def,
      CoefficientFunctional.convolve_deltaAtOne _ _ (Set.mem_Ioc.mp hx).2, mul_assoc]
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

/-- When the charge-weighted sum is supported on the unit interval, the parton-model `F₂`
is factorized by the Born coefficient at every Bjorken fraction. -/
theorem isLOFactorizedByCoefficient_f2LO (charge : Flavor → ℝ)
    (f : Pdf Flavor) (hs : ∀ x μ2, x < 0 ∨ 1 < x → (∑ i, charge i ^ 2 * f i x μ2) = 0) :
    IsLOFactorizedByCoefficient (f2LO charge f) (bornF2Coefficient charge) f := by
  apply (isLOFactorizedByCoefficient_iff _ _ _).mpr
  intro x μ2
  exact (loCoefficientStructureFunction_bornF2Coefficient_eq_f2LO charge f x μ2 (hs x μ2)).symm

end EpsilonEridani.QFT.Factorization.DIS
