/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Fracture
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# The evolution equation of fracture functions

The fracture functions `M_h^i(x, ζ, Q²)` evolve in the log scale `τ = log Q²` by the inhomogeneous
equation of Trentadue and Veneziano,

`∂_τ M_h^i(x, ζ) = (α_s / 2π) (∑_j (P_ij ⊗ M_h^j(·, ζ))(x) + S_h^i(x, ζ))`,

on `x, ζ > 0`, `x + ζ < 1`. The first term is the spacelike evolution of the parton `i` at a fixed
hadron, with the generator `dglapGenerator`. The source `S` contains the hadrons from the partons
emitted in the evolution. This file states the equation for any matrix of coefficient functionals
and any source; the leading-order source is `fractureSource`, in `Evolution/Fracture/Source.lean`.

## Main definitions

* `fractureRhsLogScale C αs S M`: the right-hand side of the equation.
* `IsFractureEvolutionLogScaleEquation C αs T S M`: the fracture functions `M` solve the evolution
  equation with kernel matrix `C` and source `S` on the set `T` of log scales.

## Main results

* `IsFractureEvolutionLogScaleEquation.hasDerivWithinAt`,
  `IsFractureEvolutionLogScaleEquation.hasDerivAt`,
  `IsFractureEvolutionLogScaleEquation.deriv_eq`: the derivative of a solution in the scale.
* `IsFractureEvolutionLogScaleEquation.mono`: restriction to a smaller set of log scales.
* `IsFractureEvolutionLogScaleEquation.sub`: the difference of solutions with sources `S` and `S'`
  is a solution with source `S - S'`, where the kernels act linearly;
  `IsFractureEvolutionLogScaleEquation.sub_of_loKernelMatrix` is the leading-order case, in which
  only the integrals of the plus distribution are required to converge.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of target
  fragmentation in hard processes*, Phys. Lett. B323 (1994) 201.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Fragmentation
open EpsilonEridani.QFT.Factorization.Convolution

variable {Hadron ι : Type} [Fintype ι]

/-- The right-hand side `(α_s(e^τ) / 2π) (∑_j (C_ij ⊗ M_h^j(·, ζ, e^τ))(x) + S_h^i(x, ζ, e^τ))` of
the evolution equation of the fracture functions `M` with kernel matrix `C` and source `S`. -/
noncomputable def fractureRhsLogScale (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling)
    (S M : Fracture Hadron ι) (h : Hadron) (i : ι) (x ζ τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) *
    (dglapGenerator C (fun j y => M h j y ζ (Real.exp τ)) i x + S h i x ζ (Real.exp τ))

/-- Unfolding lemma for `fractureRhsLogScale`, whose body is not exposed. -/
theorem fractureRhsLogScale_def (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling)
    (S M : Fracture Hadron ι) (h : Hadron) (i : ι) (x ζ τ : ℝ) :
    fractureRhsLogScale C αs S M h i x ζ τ = αs (Real.exp τ) / (2 * Real.pi) *
      (dglapGenerator C (fun j y => M h j y ζ (Real.exp τ)) i x + S h i x ζ (Real.exp τ)) :=
  (rfl)

/-- The fracture functions `M` solve the evolution equation with kernel matrix `C`, coupling `αs`
and source `S` at the log scales in `T`: `∂_τ M_h^i(x, ζ, e^τ)` is `fractureRhsLogScale` at every
interior point `x, ζ > 0`, `x + ζ < 1` of the unit triangle. -/
def IsFractureEvolutionLogScaleEquation (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (T : Set ℝ) (S M : Fracture Hadron ι) : Prop :=
  ∀ h i x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    HasDerivWithinAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ) T τ

/-- Unfolding lemma for `IsFractureEvolutionLogScaleEquation`. -/
theorem isFractureEvolutionLogScaleEquation_iff {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {S M : Fracture Hadron ι} :
    IsFractureEvolutionLogScaleEquation C αs T S M ↔
      ∀ h i x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
        HasDerivWithinAt (fun s => M h i x ζ (Real.exp s))
          (fractureRhsLogScale C αs S M h i x ζ τ) T τ :=
  Iff.rfl

section API

variable {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T T' : Set ℝ}
  {S M : Fracture Hadron ι}

/-- A solution on a set of log scales is a solution on every subset. -/
theorem IsFractureEvolutionLogScaleEquation.mono
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) (h : T' ⊆ T) :
    IsFractureEvolutionLogScaleEquation C αs T' S M :=
  fun k i x ζ hx hζ hxζ τ hτ => (hM k i x ζ hx hζ hxζ τ (h hτ)).mono h

/-- A solution has the derivative `fractureRhsLogScale` within `T` at every log scale in `T` and
every interior point of the unit triangle. -/
theorem IsFractureEvolutionLogScaleEquation.hasDerivWithinAt
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) (h : Hadron) (i : ι) {x ζ τ : ℝ}
    (hx : 0 < x) (hζ : 0 < ζ) (hxζ : x + ζ < 1) (hτ : τ ∈ T) :
    HasDerivWithinAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ)
      T τ :=
  hM h i x ζ hx hζ hxζ τ hτ

/-- A solution has the derivative `fractureRhsLogScale` at every log scale of which `T` is a
neighbourhood, at every interior point of the unit triangle. -/
theorem IsFractureEvolutionLogScaleEquation.hasDerivAt
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) (h : Hadron) (i : ι) {x ζ τ : ℝ}
    (hx : 0 < x) (hζ : 0 < ζ) (hxζ : x + ζ < 1) (hT : T ∈ nhds τ) :
    HasDerivAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ) τ :=
  (hM.hasDerivWithinAt h i hx hζ hxζ (mem_of_mem_nhds hT)).hasDerivAt hT

/-- The derivative of a solution at a log scale of which `T` is a neighbourhood. -/
theorem IsFractureEvolutionLogScaleEquation.deriv_eq
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) (h : Hadron) (i : ι) {x ζ τ : ℝ}
    (hx : 0 < x) (hζ : 0 < ζ) (hxζ : x + ζ < 1) (hT : T ∈ nhds τ) :
    deriv (fun s => M h i x ζ (Real.exp s)) τ = fractureRhsLogScale C αs S M h i x ζ τ :=
  (hM.hasDerivAt h i hx hζ hxζ hT).deriv

/-- **The difference of two solutions.** If `M` and `M'` solve the evolution equation with the same
kernels and coupling and the sources `S` and `S'`, then `M - M'` solves it with the source `S - S'`,
provided that every kernel is subtractive on the test functions of the two solutions at every
interior point of the unit triangle and every log scale in `T`. For equal sources the difference
solves the homogeneous equation. -/
theorem IsFractureEvolutionLogScaleEquation.sub {S' M' : Fracture Hadron ι}
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M)
    (hM' : IsFractureEvolutionLogScaleEquation C αs T S' M')
    (hC : ∀ h i j x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
      C i j (mellinTestFunction (fun y => M h j y ζ (Real.exp τ)) x -
          mellinTestFunction (fun y => M' h j y ζ (Real.exp τ)) x) =
        C i j (mellinTestFunction (fun y => M h j y ζ (Real.exp τ)) x) -
          C i j (mellinTestFunction (fun y => M' h j y ζ (Real.exp τ)) x)) :
    IsFractureEvolutionLogScaleEquation C αs T (S - S') (M - M') := by
  intro h i x ζ hx hζ hxζ τ hτ
  convert (hM.hasDerivWithinAt h i hx hζ hxζ hτ).sub
    (hM'.hasDerivWithinAt h i hx hζ hxζ hτ) using 1
  simp only [fractureRhsLogScale_def, Pi.sub_apply]
  rw [dglapGenerator_sub_right fun j => hC h i j x ζ hx hζ hxζ τ hτ]
  ring

end API

/-- **The difference of two leading-order solutions.** If `M` and `M'` solve the evolution equation
with the leading-order kernels, the same coupling and the sources `S` and `S'`, then `M - M'` solves
it with the source `S - S'`, provided that the integral of `[1 / (1 - z)]₊` in the convolution
converges for both solutions, at every interior point of the unit triangle and every log scale in
`T`. -/
theorem IsFractureEvolutionLogScaleEquation.sub_of_loKernelMatrix {Hadron Flavor : Type}
    [Fintype Flavor] [DecidableEq Flavor] (c : ColorFactors) {αs : RunningCoupling} {T : Set ℝ}
    {S S' M M' : Fracture Hadron (Species Flavor)}
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M)
    (hM' : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S' M')
    (hMi : ∀ h j x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (fun y => M h j y ζ (Real.exp τ)) x z -
        M h j x ζ (Real.exp τ))) volume 0 1)
    (hMi' : ∀ h j x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (fun y => M' h j y ζ (Real.exp τ)) x z -
        M' h j x ζ (Real.exp τ))) volume 0 1) :
    IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (S - S') (M - M') :=
  hM.sub hM' fun h i j x ζ hx hζ hxζ τ hτ =>
    loKernelMatrix_apply_mellinTestFunction_sub c i j ⟨hx, by linarith⟩
      (fun _ => hMi h j x ζ hx hζ hxζ τ hτ) fun _ => hMi' h j x ζ hx hζ hxζ τ hτ

end Evolution
end Factorization
end QFT
end EpsilonEridani
