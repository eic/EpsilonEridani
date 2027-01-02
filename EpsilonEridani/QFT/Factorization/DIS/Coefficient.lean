/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import EpsilonEridani.Particles.Parton.PDF.Basic

/-!
# DIS factorization with coefficient functionals

The DIS structure function is a flavour sum of Mellin convolutions with coefficient
functionals. The explicit Bjorken variable in the coefficient allows for the kinematic
prefactors of the individual structure functions, such as the factor of `x` in `F₂`.
The convolution is extended by zero outside the physical interval `(0, 1]`.

The electromagnetic Born coefficient and its evaluation are in
`EpsilonEridani.QFT.Factorization.DIS.Born`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.DIS

open EpsilonEridani.Particles.Parton.PDF (Pdf)

variable {Flavor : Type}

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

end EpsilonEridani.QFT.Factorization.DIS
