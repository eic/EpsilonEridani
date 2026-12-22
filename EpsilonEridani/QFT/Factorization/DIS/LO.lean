/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Properties
public import EpsilonEridani.QFT.Factorization.DIS.HardKernel
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import EpsilonEridani.Particles.Parton.PDF.Basic
/-!

# DIS LO Factorization

This module provides leading-order factorized representations of DIS structure
functions using tensor, PDF, and convolution kernels.

-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace DIS

variable {Flavor : Type}

open MeasureTheory

/-- The flavor-channel LO contribution represented as a convolution against `μ`. -/
def loChannel
    (C : HardKernel Flavor) (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) (μ : Measure ℝ := volume) : ℝ :=
  Convolution.convolveAt (fun x' z => C i x' z Q2) (fun z => f i z Q2) x μ

/-- The full LO structure function as a flavor sum of channel convolutions. -/
def loStructureFunction [Fintype Flavor]
    (C : HardKernel Flavor) (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (x Q2 : ℝ) (μ : Measure ℝ := volume) : ℝ :=
  ∑ i, loChannel C f i x Q2 μ

/-- A point-mass channel evaluates the hard kernel and density at the mass's location when it
lies in the integration interval. -/
@[simp] theorem loChannel_dirac (C : HardKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (i : Flavor) (x Q2 z : ℝ) :
    loChannel C f i x Q2 (Measure.dirac z) =
      if z ∈ Set.Icc (0 : ℝ) 1 then C i x z Q2 * f i z Q2 else 0 := by
  simp [loChannel, Convolution.integrand]

/-- The full structure function against a point mass is the flavour sum at that point. -/
@[simp] theorem loStructureFunction_dirac [Fintype Flavor] (C : HardKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (x Q2 z : ℝ) :
    loStructureFunction C f x Q2 (Measure.dirac z) =
      if z ∈ Set.Icc (0 : ℝ) 1 then ∑ i, C i x z Q2 * f i z Q2 else 0 := by
  by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [loStructureFunction, hz]

/-- Abstract statement that `F` is represented by an LO factorization formula, with the
convolution measure allowed to depend on `x` and `Q2`. -/
def IsLOFactorized [Fintype Flavor]
    (F : ℝ → ℝ → ℝ)
    (C : HardKernel Flavor) (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (μ : ℝ → ℝ → Measure ℝ := fun _ _ => volume) : Prop :=
  ∀ x Q2, F x Q2 = loStructureFunction C f x Q2 (μ x Q2)

/-- Canonical LO representation theorem. -/
lemma loStructureFunction_isFactorized [Fintype Flavor]
    (C : HardKernel Flavor) (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (μ : ℝ → ℝ → Measure ℝ := fun _ _ => volume) :
    IsLOFactorized (fun x Q2 => loStructureFunction C f x Q2 (μ x Q2)) C f μ := by
  intro x Q2
  rfl

/-- A concrete corollary for a flavor-local kernel family. -/
lemma loStructureFunction_singleFlavor_kernel [Fintype Flavor]
    (C0 : ℝ → ℝ → ℝ → ℝ)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (x Q2 : ℝ) (μ : Measure ℝ := volume) :
    loStructureFunction (fun _ x' z q2 => C0 x' z q2) f x Q2 μ
      = ∑ i, Convolution.convolveAt (fun x' z => C0 x' z Q2) (fun z => f i z Q2) x μ := by
  simp [loStructureFunction, loChannel]

/-- Physics-facing marker in the leading-order factorization signature.

This structure previously carried an arbitrary `Prop` field together with a witness for it.
That pair asserts nothing: instantiating the field at `True` satisfies it, so every theorem
taking the bundle held unconditionally in the physics variable. The fields have therefore
been removed rather than restated, because no *parameter-free* proposition can express the
perturbative-regime condition — that condition is a statement about `α_s(Q^2)`, and this
structure is indexed by nothing.

The marker itself is retained only because `loFactorized_of_assumptions` below, and
`QFT/Scattering/DIS/Examples/Basic.lean` downstream, bind it positionally. It carries no
content, as `loPhysicsAssumptions_holds` records. -/
structure LOPhysicsAssumptions : Prop

/-- The leading-order physics marker is unconditionally satisfied: it asserts nothing. -/
lemma loPhysicsAssumptions_holds : LOPhysicsAssumptions := ⟨⟩

/-- Theorem schema separating analytic and physics assumptions in the signature. -/
lemma loFactorized_of_assumptions [Fintype Flavor]
    (F : ℝ → ℝ → ℝ)
    (C : HardKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (_hKernel : HardKernelAssumptions C)
    (_hPdf : EpsilonEridani.Particles.Parton.PDF.Assumptions f)
    (_hPhys : LOPhysicsAssumptions)
    (hRep : IsLOFactorized F C f) :
    ∀ x Q2, F x Q2 = loStructureFunction C f x Q2 :=
  hRep

end DIS
end Factorization
end QFT
end EpsilonEridani
