/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Partial derivatives of a tensor field

A tensor field with two lower indices on the coordinate space `n → 𝕜` is a function
`X : (n → 𝕜) → Matrix n n 𝕜`. Its partial derivatives `∂_ρ X_{μν}` at a point `x` are the line
derivatives `lineDeriv` of its entries along the coordinate directions `Pi.single ρ 1`, and they
form a family `n → Matrix n n 𝕜` indexed by the direction of differentiation. Pointwise
statements about derivatives, such as the divergence `EpsilonEridani.tensorDivergence` of a
tensor, take this family as data.

## Main definitions

* `EpsilonEridani.tensorPartialDeriv X x`: the family of partial derivatives `ρ ↦ ∂_ρ X` of `X`
  at `x`, computed by `EpsilonEridani.tensorPartialDeriv_eq_of_hasLineDerivAt`.
-/

public section

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace EpsilonEridani

variable {n : Type*} [DecidableEq n]

/-- The partial derivatives `∂_ρ X_{μν}` at `x` of a field `X` of matrices on the coordinate space
`n → 𝕜`, taken entry by entry along the coordinate directions: `tensorPartialDeriv X x ρ = ∂_ρ X`.
Each entry is the line derivative `lineDeriv`, which is zero where it does not exist; where the
entries have line derivatives, `HasLineDerivAt.lineDeriv` computes them. -/
def tensorPartialDeriv (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) : n → Matrix n n 𝕜 :=
  fun ρ => Matrix.of fun μ ν => lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1)

@[simp]
lemma tensorPartialDeriv_apply (X : (n → 𝕜) → Matrix n n 𝕜) (x : n → 𝕜) (ρ μ ν : n) :
    tensorPartialDeriv X x ρ μ ν = lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1) := (rfl)

/-- The partial derivative `∂_ρ X` of a field of matrices is the matrix of the line derivatives
of its entries in the coordinate direction `ρ`, whenever these exist. -/
theorem tensorPartialDeriv_eq_of_hasLineDerivAt {X : (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    {ρ : n} {d : Matrix n n 𝕜}
    (h : ∀ μ ν, HasLineDerivAt 𝕜 (fun y => X y μ ν) (d μ ν) x (Pi.single ρ 1)) :
    tensorPartialDeriv X x ρ = d := by
  ext μ ν
  rw [tensorPartialDeriv_apply]
  exact (h μ ν).lineDeriv

/-- All coordinate derivatives of a constant tensor field vanish. -/
@[simp]
theorem tensorPartialDeriv_const (X : Matrix n n 𝕜) (x : n → 𝕜) :
    tensorPartialDeriv (fun _ => X) x = 0 := by
  funext ρ
  apply tensorPartialDeriv_eq_of_hasLineDerivAt
  intro μ ν
  change HasDerivAt (fun _ : 𝕜 => X μ ν) 0 0
  exact hasDerivAt_const (0 : 𝕜) (X μ ν)

end EpsilonEridani
