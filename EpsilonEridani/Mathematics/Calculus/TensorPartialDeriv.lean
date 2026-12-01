/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Partial derivatives of a field of matrices

A tensor field with two lower indices on the coordinate space `n → 𝕜` is a function
`X : (n → 𝕜) → Matrix n n 𝕜`. Its partial derivatives `∂_ρ X_{μν}` at a point `x` are the line
derivatives of its entries along the coordinate directions `Pi.single ρ 1`, and they form a family
`n → Matrix n n 𝕜` indexed by the direction of differentiation. Pointwise statements about
derivatives, such as the divergence `EpsilonEridani.tensorDivergence` of a tensor, take this family
as data.

## Main definitions

* `tensorPartialDeriv X x`: the family of partial derivatives `ρ ↦ ∂_ρ X` of `X` at `x`.

## Main statements

* `tensorPartialDeriv_apply_of_hasDerivAt`: an entry of the family is the derivative of that
  entry of `X` along the coordinate line through `x`.
-/

public section

noncomputable section

namespace EpsilonEridani

variable {n 𝕜 : Type*} [DecidableEq n] [NontriviallyNormedField 𝕜]

/-- The partial derivatives `∂_ρ X_{μν}` at `x` of a field `X` of matrices on the coordinate space
`n → 𝕜`, taken entry by entry along the coordinate directions: `tensorPartialDeriv X x ρ = ∂_ρ X`.
Each entry is the line derivative `lineDeriv`, which is zero where it does not exist. -/
def tensorPartialDeriv (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) : n → Matrix n n 𝕜 :=
  fun ρ => Matrix.of fun μ ν => lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1)

@[simp]
lemma tensorPartialDeriv_apply (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) (ρ μ ν : n) :
    tensorPartialDeriv X x ρ μ ν = lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1) := (rfl)

/-- An entry of the partial derivative of a field of matrices is the derivative of that entry along
the coordinate line through the point, whenever that derivative exists. -/
theorem tensorPartialDeriv_apply_of_hasDerivAt {X : (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    {ρ μ ν : n} {d : 𝕜} (h : HasDerivAt (fun s : 𝕜 => X (x + s • Pi.single ρ 1) μ ν) d 0) :
    tensorPartialDeriv X x ρ μ ν = d := by
  rw [tensorPartialDeriv_apply, lineDeriv]
  exact h.deriv

end EpsilonEridani
