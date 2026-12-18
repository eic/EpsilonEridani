/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Self-adjointness for a Hermitian involution

This file extends `Mathlib.LinearAlgebra.Matrix.Hermitian` with two facts about matrices that are
Hermitian after multiplication by a Hermitian involution `β`, `β * β = 1`. With `β = γ⁰` these
are the matrices whose Dirac bilinears `ψ‾ A χ = ψ† β A χ` are Hermitian forms.

## Main results

- `Matrix.conjTranspose_eq_mul_mul_of_isHermitian_mul`: if `β * A` is Hermitian, then `A` is
  `β`-self-adjoint, `Aᴴ = β * A * β`.
- `Matrix.isHermitian_mul_mul_mul_self`: if `β * C` and `β * M` are Hermitian and `M` commutes
  with `C`, then `β * C * (M * M)` is Hermitian.
-/

public section

namespace Matrix

variable {m α : Type*} [Fintype m] [Semiring α] [StarRing α]

/-- For a Hermitian involution `β`, a matrix `A` with `β * A` Hermitian is `β`-self-adjoint,
`Aᴴ = β * A * β`. With `β = γ⁰` this is `γ_μᴴ = γ⁰ γ_μ γ⁰` for the Dirac matrices. -/
theorem conjTranspose_eq_mul_mul_of_isHermitian_mul [DecidableEq m] {β A : Matrix m m α}
    (hβ : β.IsHermitian) (hββ : β * β = 1) (h : (β * A).IsHermitian) : Aᴴ = β * A * β := by
  have := h.eq
  rw [conjTranspose_mul, hβ.eq] at this
  rw [← this, Matrix.mul_assoc, hββ, Matrix.mul_one]

/-- If `β`, `β * C` and `β * M` are Hermitian and `M` commutes with `C`, then `β * C * (M * M)` is
Hermitian: it is the congruence `Mᴴ * (β * C) * M`. -/
theorem isHermitian_mul_mul_mul_self {β C M : Matrix m m α} (hβ : β.IsHermitian)
    (hβC : (β * C).IsHermitian) (hM : (β * M).IsHermitian) (hMC : Commute M C) :
    (β * C * (M * M)).IsHermitian := by
  have hMβ : Mᴴ * β = β * M := by simpa only [conjTranspose_mul, hβ.eq] using hM.eq
  have : β * C * (M * M) = Mᴴ * (β * C) * M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMβ, Matrix.mul_assoc β M, hMC.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc]
  rw [this]
  exact isHermitian_conjTranspose_mul_mul M hβC

end Matrix
