/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
import EpsilonEridani.Mathematics.Algebra.Order.GroupWithZero.Indicator

/-!
# DIS factorization with coefficient functionals

The DIS structure function is a flavour sum of Mellin convolutions with coefficient
functionals. The explicit Bjorken variable in the coefficient allows for the kinematic
prefactors of the individual structure functions, such as the factor of `x` in `F₂`.
The convolution is extended by zero outside the physical interval `(0, 1]`.

The electromagnetic Born coefficient for `F₂` is an atom at unit Mellin fraction with
weight `x e_i²`. Its convolution gives the parton-model `f2LO` on `(0, 1]`, and the
equality holds everywhere for densities supported on `[0, 1]`.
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

variable [Fintype Flavor]

/-- The leading-order flavour sum of coefficient-functional convolutions, extended by
zero outside the physical Bjorken interval. -/
def loCoefficientStructureFunction (C : Flavor → ℝ → ℝ → CoefficientFunctional)
    (f : Pdf Flavor) (x Q2 : ℝ) : ℝ :=
  if x ∈ Set.Ioc (0 : ℝ) 1 then
    ∑ i, CoefficientFunctional.convolve (C i x Q2) (fun z => f i z Q2) x
  else 0

/-- The coefficient-functional flavour sum on the physical interval, and zero outside it. -/
theorem loCoefficientStructureFunction_def (C : Flavor → ℝ → ℝ → CoefficientFunctional)
    (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction C f x Q2 =
      if x ∈ Set.Ioc (0 : ℝ) 1 then
        ∑ i, CoefficientFunctional.convolve (C i x Q2) (fun z => f i z Q2) x
      else 0 := (rfl)

/-- On the physical Bjorken interval the structure function is the flavour sum of convolutions. -/
theorem loCoefficientStructureFunction_of_mem (C : Flavor → ℝ → ℝ → CoefficientFunctional)
    (f : Pdf Flavor) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (Q2 : ℝ) :
    loCoefficientStructureFunction C f x Q2 =
      ∑ i, CoefficientFunctional.convolve (C i x Q2) (fun z => f i z Q2) x := by
  simp [loCoefficientStructureFunction_def, hx]

/-- Outside the physical Bjorken interval the structure function vanishes. -/
@[simp] theorem loCoefficientStructureFunction_eq_zero_of_notMem
    (C : Flavor → ℝ → ℝ → CoefficientFunctional) (f : Pdf Flavor) {x : ℝ}
    (hx : x ∉ Set.Ioc (0 : ℝ) 1) (Q2 : ℝ) : loCoefficientStructureFunction C f x Q2 = 0 := by
  simp [loCoefficientStructureFunction_def, hx]

/-- Multiplying each coefficient by its external Bjorken fraction multiplies the
structure function by that fraction, including outside the physical interval. -/
theorem loCoefficientStructureFunction_smul_id
    (C : Flavor → ℝ → ℝ → CoefficientFunctional) (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction (fun i z q => z • C i z q) f x Q2 =
      x * loCoefficientStructureFunction C f x Q2 := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx,
      CoefficientFunctional.convolve_smul, Finset.mul_sum]
  · simp [hx]

/-- Leading-order factorization of a structure function by coefficient functionals. -/
def IsLOFactorizedByCoefficient (F : ℝ → ℝ → ℝ)
    (C : Flavor → ℝ → ℝ → CoefficientFunctional) (f : Pdf Flavor) : Prop :=
  ∀ x Q2, F x Q2 = loCoefficientStructureFunction C f x Q2

/-- A leading-order coefficient factorization is pointwise equality with the flavour sum. -/
theorem isLOFactorizedByCoefficient_iff (F : ℝ → ℝ → ℝ)
    (C : Flavor → ℝ → ℝ → CoefficientFunctional) (f : Pdf Flavor) :
    IsLOFactorizedByCoefficient F C f ↔ ∀ x Q2, F x Q2 = loCoefficientStructureFunction C f x Q2 :=
  Iff.rfl

/-- The canonical structure function is factorized by its coefficient functionals. -/
theorem loCoefficientStructureFunction_isFactorized
    (C : Flavor → ℝ → ℝ → CoefficientFunctional) (f : Pdf Flavor) :
    IsLOFactorizedByCoefficient (loCoefficientStructureFunction C f) C f :=
  (isLOFactorizedByCoefficient_iff _ _ _).mpr fun _ _ => rfl

/-- The Born coefficient convolution recovers the parton-model `F₂` on the physical
Bjorken interval and vanishes elsewhere. -/
theorem loCoefficientStructureFunction_bornF2Coefficient (charge : Flavor → ℝ)
    (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction (bornF2Coefficient charge) f x Q2 =
      (Set.Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, Set.indicator_of_mem hx, f2LO_def,
      Finset.mul_sum, bornF2Coefficient_def, CoefficientFunctional.convolve_deltaAtOne _ _ hx.2,
      mul_assoc]
  · simp [hx]

/-- At a given fraction and scale, the Born convolution is the squared-charge sum of the
quark and antiquark densities if their values vanish outside the physical fraction interval. -/
theorem loCoefficientStructureFunction_bornF2Coefficient_quarkAddAntiquark
    (charge : Flavor → ℝ) (d : Pdf (Species Flavor)) (β μ2 : ℝ)
    (hd : ∀ s, β ∉ Set.Ioc (0 : ℝ) 1 → d s β μ2 = 0) :
    loCoefficientStructureFunction (bornF2Coefficient charge) (quarkAddAntiquark d) β μ2 =
      β * ∑ i, charge i ^ 2 * (d (.quark i) β μ2 + d (.antiquark i) β μ2) := by
  rw [loCoefficientStructureFunction_bornF2Coefficient]
  by_cases hβ : β ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hβ, f2LO_def, quarkAddAntiquark_apply]
  · have hzero (s : Species Flavor) : d s β μ2 = 0 := hd s hβ
    simp [hβ, hzero]

/-- For densities supported on the unit interval, the parton-model `F₂` is factorized by
the Born coefficient at every Bjorken fraction. -/
theorem isLOFactorizedByCoefficient_f2LO (charge : Flavor → ℝ)
    (f : Pdf Flavor) (hs : ∀ i x Q2, x < 0 ∨ 1 < x → f i x Q2 = 0) :
    IsLOFactorizedByCoefficient (f2LO charge f) (bornF2Coefficient charge) f := by
  apply (isLOFactorizedByCoefficient_iff _ _ _).mpr
  intro x Q2
  rw [loCoefficientStructureFunction_bornF2Coefficient]
  simp only [f2LO_def]
  apply mul_eq_indicator_Ioc_of_eq_zero
  intro hx
  simp [hs _ _ _ hx]

end EpsilonEridani.QFT.Factorization.DIS
