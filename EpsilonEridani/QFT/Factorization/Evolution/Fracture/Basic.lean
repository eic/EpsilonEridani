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
and any source. A functional given by an integral is zero where the integral diverges, and the
general equation does not exclude this: `IsLOFractureEvolutionLogScaleEquation`, the leading-order
equation in `Evolution/Fracture/Source.lean`, adds the convergence of its integrals.

## Main definitions

* `fractureRhsLogScale C αs S M`: the right-hand side of the equation.
* `IsFractureEvolutionLogScaleEquation C αs T S M`: the fracture functions `M` have the coupled
  support and solve the equation with kernel matrix `C` and source `S` on the set `T` of log scales.

## Main results

* `IsFractureEvolutionLogScaleEquation.hasDerivAt`: the derivative of a solution in the scale.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive hard
  processes in QCD*, Phys. Lett. B323 (1994) 201.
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
and source `S` at the log scales in `T`. They vanish outside the unit triangle, so that at the
hadron momentum `ζ` the generator only involves partons of momentum at most `1 - ζ`. -/
structure IsFractureEvolutionLogScaleEquation (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (T : Set ℝ) (S M : Fracture Hadron ι) : Prop where
  /-- The coupled support, as in the field `support` of `Fracture.Assumptions`. -/
  support : ∀ τ ∈ T, ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0
  /-- The equation holds at every interior point `x, ζ > 0`, `x + ζ < 1` of the triangle. -/
  hasDerivWithinAt : ∀ h i x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    HasDerivWithinAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ) T τ

variable {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
  {S M : Fracture Hadron ι}

/-- A solution on `T` is a solution on every subset of `T`. -/
theorem IsFractureEvolutionLogScaleEquation.mono
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) {T' : Set ℝ} (h : T' ⊆ T) :
    IsFractureEvolutionLogScaleEquation C αs T' S M :=
  ⟨fun τ hτ => hM.support τ (h hτ), fun a i x ζ hx hζ hxζ τ hτ =>
    (hM.hasDerivWithinAt a i x ζ hx hζ hxζ τ (h hτ)).mono h⟩

/-- A solution has the derivative `fractureRhsLogScale` at every log scale of which `T` is a
neighbourhood, at every interior point of the unit triangle. -/
theorem IsFractureEvolutionLogScaleEquation.hasDerivAt
    (hM : IsFractureEvolutionLogScaleEquation C αs T S M) (h : Hadron) (i : ι) {x ζ τ : ℝ}
    (hx : 0 < x) (hζ : 0 < ζ) (hxζ : x + ζ < 1) (hT : T ∈ nhds τ) :
    HasDerivAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ) τ :=
  (hM.hasDerivWithinAt h i x ζ hx hζ hxζ τ (mem_of_mem_nhds hT)).hasDerivAt hT

end Evolution
end Factorization
end QFT
end EpsilonEridani
