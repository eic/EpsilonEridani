/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Self-adjointness for a Hermitian involution

This file extends `Mathlib.LinearAlgebra.Matrix.Hermitian` with facts about matrices that are
Hermitian after multiplication by a Hermitian involution `β`, `β * β = 1`. With `β = γ⁰` these
are the matrices whose Dirac bilinears `ψ‾ A χ = ψ† β A χ` are Hermitian forms. It also records
that a Hermitian form contracted symmetrically with `i` in one slot has no real part.

## Main results

- `Matrix.conjTranspose_eq_mul_mul_of_isHermitian_mul`: if `β * A` is Hermitian, then `A` is
  `β`-self-adjoint, `Aᴴ = β * A * β`.
- `Matrix.conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul`: the commutator of two
  `β`-self-adjoint matrices gives a skew-Hermitian form after multiplication by `β`.
- `Matrix.isHermitian_mul_mul_mul_self`: if `β * C` and `β * M` are Hermitian and `M` commutes
  with `C`, then `β * C * (M * M)` is Hermitian.
- `Matrix.IsHermitian.re_sum_sum_mul_star_dotProduct_mulVec_smul_eq_zero`: for a Hermitian `H`
  and a real symmetric `c`, `Re (Σ_{ρμ} c_{ρμ} v_ρ† H (i v_μ)) = 0`.
- `Matrix.re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg`:
  the diagonal values of a skew-Hermitian form have zero real part.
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

/-- If `β`, `β * A` and `β * B` are Hermitian, then `β * (A * B - B * A)` is
skew-Hermitian. -/
theorem conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul {R : Type*} [Ring R] [StarRing R]
    {β A B : Matrix m m R} (hβ : β.IsHermitian) (hA : (β * A).IsHermitian)
    (hB : (β * B).IsHermitian) : (β * (A * B - B * A))ᴴ = -(β * (A * B - B * A)) := by
  have hAβ : Aᴴ * β = β * A := by simpa only [conjTranspose_mul, hβ.eq] using hA.eq
  have hBβ : Bᴴ * β = β * B := by simpa only [conjTranspose_mul, hβ.eq] using hB.eq
  simp only [Matrix.mul_sub, conjTranspose_sub, conjTranspose_mul, hβ.eq, Matrix.mul_assoc,
    hAβ, hBβ]
  rw [← Matrix.mul_assoc Bᴴ β A, hBβ, ← Matrix.mul_assoc Aᴴ β B, hAβ]
  noncomm_ring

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

section Complex

open Complex ComplexConjugate

/-- For a Hermitian `H` and a real symmetric `c`, the contraction `Σ_{ρμ} c_{ρμ} v_ρ† H (i v_μ)` is
`i` times the real number `Σ_{ρμ} c_{ρμ} v_ρ† H v_μ`, so it has no real part. -/
theorem IsHermitian.re_sum_sum_mul_star_dotProduct_mulVec_smul_eq_zero {n : Type*} [Fintype n]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {c : Matrix n n ℝ} (hc : c.IsSymm) (v : n → m → ℂ) :
    (∑ ρ, ∑ μ, (c ρ μ : ℂ) * (star (v ρ) ⬝ᵥ H *ᵥ (I • v μ))).re = 0 := by
  set w := ∑ ρ, ∑ μ, (c ρ μ : ℂ) * (star (v ρ) ⬝ᵥ H *ᵥ v μ) with hw_def
  have hw : conj w = w := by
    simp only [hw_def, map_sum, map_mul, conj_ofReal, ← RCLike.star_def,
      hH.star_dotProduct_mulVec_comm]
    rw [Finset.sum_comm]
    simp only [hc.apply]
  have : ∑ ρ, ∑ μ, (c ρ μ : ℂ) * (star (v ρ) ⬝ᵥ H *ᵥ (I • v μ)) = I * w := by
    simp only [hw_def, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [this, mul_re, I_re, I_im, conj_eq_iff_im.mp hw]
  simp

end Complex

section RCLike

open RCLike

/-- The diagonal of a skew-Hermitian form has zero real part. -/
theorem re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg {m 𝕜 : Type*}
    [Fintype m] [RCLike 𝕜] {H : Matrix m m 𝕜} (hH : Hᴴ = -H) (v : m → 𝕜) :
    re (star v ⬝ᵥ H *ᵥ v) = 0 := by
  have h := congrArg re (star_dotProduct v (H *ᵥ v))
  simp [RCLike.star_def, star_mulVec, hH, neg_mulVec, dotProduct_neg, ← dotProduct_mulVec] at h
  linarith

end RCLike

end Matrix
