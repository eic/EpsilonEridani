/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Order.Ring.AbsExtensions
public import EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef
public import EpsilonEridani.Particles.Parton.PDF.SpinDensityC
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Positivity of the leading-twist quark TMD spin-density matrix

At fixed flavour, momentum fraction `x`, transverse momentum `k_T` and gauge-link path, the eight
leading-twist quark transverse-momentum-dependent distributions of a spin-1/2 target,

  `f₁, g_{1L}, h₁, f_{1T}^⊥, h₁^⊥, g_{1T}, h_{1L}^⊥, h_{1T}^⊥`

(`LeadingTwist`, with the Mulders-Tangerman names of the fields), are the entries of one
`4 × 4` hermitian matrix on the tensor product of the quark chirality and the target spin
spaces: the transpose of the light-cone projected correlator, `(Φ γ⁺)ᵀ`. The probability
interpretation of the correlator makes this matrix positive semidefinite, and the pointwise
inequalities among the eight functions are consequences of that one statement. This file
introduces the matrix, characterises its positive semidefiniteness, and derives those
inequalities. Positive semidefiniteness itself is not derived here from a correlator: every
theorem takes it as its only hypothesis.

## The matrix

The transverse momentum enters through the complex number `κ = (k_T^x + i k_T^y) / M` (`M` the
target mass), so that `‖κ‖ = |k_T| / M` and `κ = (|k_T| / M) e^{iφ}` with `φ` the azimuth of
`k_T`. In the helicity basis `(Λ, λ) = (+,+), (+,-), (-,+), (-,-)` of target helicity `Λ` and
quark chirality `λ` (the basis of `EpsilonEridani.Particles.Parton.PDF.SpinDensity`), writing
`A = f₁ + g_{1L}`, `B = f₁ - g_{1L}`, `z = g_{1T} + i f_{1T}^⊥`, `w = h_{1L}^⊥ + i h₁^⊥` and
`*` for complex conjugation, the matrix `LeadingTwist.spinDensityMatrix` is

```
  A              κ* w           κ z            2 h₁
  κ w*           B              κ² h_{1T}^⊥    -κ z*
  κ* z*          κ*² h_{1T}^⊥   B              -κ* w*
  2 h₁           -κ* z          -κ w           A
```
This is the matrix of Bacchetta, Boglione, Henneman and Mulders, with its rows and columns
reordered from their chirality-major order `(R+, R-, L+, L-)` to the target-helicity-major order
above (right-handed chirality is positive quark helicity). The T-odd functions `f_{1T}^⊥` and
`h₁^⊥` are the imaginary parts of `z` and `w`. The field `h₁` is the transversity
`h₁ = h_{1T} + (k_T² / 2M²) h_{1T}^⊥`, the coefficient of `S_T^i` once the `k_T`-dependent
transverse-spin structure is made traceless.

The four bounds on the triple `(f₁, g_{1L}, h₁)` — `f1_nonneg`, `abs_g1L_le_f1`, `soffer_bound`
and `abs_h1_le_f1` — are the pointwise analogues, at fixed `(x, k_T)`, of the collinear bounds of
`PDF.SpinDensityC`; they follow from the entrywise positivity lemmas of
`EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef` alone. At `κ = 0` the matrix is
twice the collinear matrix `PDF.SpinDensityC.ofCollinear` of the triple `(f₁, g_{1L}, h₁)`, with
diagonal `(f₁ ± g_{1L}) / 2` and double-flip entry `h₁`
(`LeadingTwist.spinDensityMatrix_zero_eq_two_smul_mat_ofCollinear`).

## Main results

`LeadingTwist.posSemidef_spinDensityMatrix_iff` characterises positivity completely. The matrix is
the direct sum of two `2 × 2` blocks, on the pairs of vectors
`(1, 0, 0, 1), (0, -u, u*, 0)` and `(1, 0, 0, -1), (0, u, u*, 0)`, where `u = e^{iφ}` is the
phase of `κ`, and it is positive semidefinite exactly when

* `0 ≤ f₁ + g_{1L} + 2 h₁`, `0 ≤ f₁ - g_{1L} - ‖κ‖² h_{1T}^⊥` and
  `‖κ‖² ((g_{1T} - h_{1L}^⊥)² + (f_{1T}^⊥ - h₁^⊥)²) ≤
    (f₁ + g_{1L} + 2 h₁) (f₁ - g_{1L} - ‖κ‖² h_{1T}^⊥)`, and
* the same three inequalities with the signs of `h₁`, `h_{1T}^⊥`, `h_{1L}^⊥` and `h₁^⊥` reversed.

This is the block decomposition behind the four eigenvalues computed by Bacchetta et al., and the
conditions are equivalent to their nonnegativity, eqs. (23)-(26) there. The bounds below follow
from positive semidefiniteness alone:

* `LeadingTwist.f1_nonneg`: `0 ≤ f₁`, and `LeadingTwist.abs_g1L_le_f1`: `|g_{1L}| ≤ f₁`;
* `LeadingTwist.soffer_bound`: the Soffer bound `2 |h₁| ≤ f₁ + g_{1L}`, and
  `LeadingTwist.abs_h1_le_f1`; these four are the pointwise analogues, at fixed `(x, k_T)`, of
  the collinear bounds of `PDF.SpinDensityC`;
* `LeadingTwist.sq_norm_mul_abs_h1Tperp_le_f1_sub_g1L`: the pretzelosity bound
  `‖κ‖² |h_{1T}^⊥| ≤ f₁ - g_{1L}`;
* `LeadingTwist.abs_two_mul_h1_sub_sq_norm_mul_h1Tperp_le_two_mul_f1`: `|h_{1T}| ≤ f₁`;
* `LeadingTwist.sq_norm_mul_g1T_sq_add_f1Tperp_sq_le` and
  `LeadingTwist.sq_norm_mul_h1Lperp_sq_add_h1perp_sq_le`: the two-by-two minors
  `‖κ‖² (g_{1T}² + f_{1T}^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})` and its chiral-odd partner;
* their consequences `‖κ‖ |D| ≤ f₁` for `D` each of `g_{1T}`, `h_{1L}^⊥` and the two T-odd
  functions: the Sivers bound `LeadingTwist.norm_mul_abs_f1Tperp_le_f1` and the Boer-Mulders bound
  `LeadingTwist.norm_mul_abs_h1perp_le_f1`.

The Sivers bound is attained with `f₁ ≠ 0`
(`LeadingTwist.exists_posSemidef_spinDensityMatrix_norm_mul_abs_f1Tperp_eq_f1`), so the T-odd
entries are not forced to vanish by positivity and the bound cannot be improved.

All statements are pointwise in `(x, k_T)`, for the correlator with a fixed gauge-link path. The
general entrywise bounds for positive-semidefinite matrices are in
`EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef`.

## References

* A. Bacchetta, M. Boglione, A. Henneman and P. J. Mulders, *Bounds on transverse momentum
  dependent distribution and fragmentation functions*, Phys. Rev. Lett. **85** (2000) 712,
  arXiv:hep-ph/9912490.
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order `1/Q` for
  polarized deep-inelastic leptoproduction*, Nucl. Phys. B **461** (1996) 197,
  arXiv:hep-ph/9510301.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace TMD

open Complex ComplexConjugate Matrix
open scoped ComplexOrder

/-- The values of the eight leading-twist quark transverse-momentum-dependent distributions of a
spin-1/2 target at one flavour, one momentum fraction `x`, one transverse momentum `k_T` and one
gauge-link path, named after Mulders and Tangerman. The field `h1` is the transversity
`h₁ = h_{1T} + (k_T² / 2M²) h_{1T}^⊥`. -/
@[ext]
structure LeadingTwist where
  /-- The unpolarised distribution `f₁`. -/
  f1 : ℝ
  /-- The helicity distribution `g_{1L}`. -/
  g1L : ℝ
  /-- The transversity distribution `h₁`. -/
  h1 : ℝ
  /-- The Sivers function `f_{1T}^⊥` (T-odd). -/
  f1Tperp : ℝ
  /-- The Boer-Mulders function `h₁^⊥` (T-odd). -/
  h1perp : ℝ
  /-- The worm-gear function `g_{1T}`. -/
  g1T : ℝ
  /-- The worm-gear function `h_{1L}^⊥`. -/
  h1Lperp : ℝ
  /-- The pretzelosity function `h_{1T}^⊥`. -/
  h1Tperp : ℝ

namespace LeadingTwist

/-- The leading-twist quark spin-density matrix `(Φ γ⁺)ᵀ` of Bacchetta, Boglione, Henneman and
Mulders, in the helicity basis `(Λ, λ) = (+,+), (+,-), (-,+), (-,-)` of target helicity and quark
chirality. The transverse momentum enters as `κ = (k_T^x + i k_T^y) / M`. -/
def spinDensityMatrix (D : LeadingTwist) (κ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((D.f1 + D.g1L : ℝ) : ℂ), conj κ * (D.h1Lperp + D.h1perp * I), κ * (D.g1T + D.f1Tperp * I),
      2 * (D.h1 : ℂ);
    κ * (D.h1Lperp - D.h1perp * I), ((D.f1 - D.g1L : ℝ) : ℂ), κ ^ 2 * D.h1Tperp,
      -(κ * (D.g1T - D.f1Tperp * I));
    conj κ * (D.g1T - D.f1Tperp * I), conj κ ^ 2 * D.h1Tperp, ((D.f1 - D.g1L : ℝ) : ℂ),
      -(conj κ * (D.h1Lperp - D.h1perp * I));
    2 * (D.h1 : ℂ), -(conj κ * (D.g1T + D.f1Tperp * I)), -(κ * (D.h1Lperp + D.h1perp * I)),
      ((D.f1 + D.g1L : ℝ) : ℂ)]

/-- The entries of the leading-twist spin-density matrix. -/
lemma spinDensityMatrix_def (D : LeadingTwist) (κ : ℂ) :
    D.spinDensityMatrix κ =
      !![((D.f1 + D.g1L : ℝ) : ℂ), conj κ * (D.h1Lperp + D.h1perp * I), κ * (D.g1T + D.f1Tperp * I),
          2 * (D.h1 : ℂ);
        κ * (D.h1Lperp - D.h1perp * I), ((D.f1 - D.g1L : ℝ) : ℂ), κ ^ 2 * D.h1Tperp,
          -(κ * (D.g1T - D.f1Tperp * I));
        conj κ * (D.g1T - D.f1Tperp * I), conj κ ^ 2 * D.h1Tperp, ((D.f1 - D.g1L : ℝ) : ℂ),
          -(conj κ * (D.h1Lperp - D.h1perp * I));
        2 * (D.h1 : ℂ), -(conj κ * (D.g1T + D.f1Tperp * I)), -(κ * (D.h1Lperp + D.h1perp * I)),
          ((D.f1 + D.g1L : ℝ) : ℂ)] :=
  (rfl)

/-- The leading-twist spin-density matrix is hermitian. -/
lemma isHermitian_spinDensityMatrix (D : LeadingTwist) (κ : ℂ) :
    (D.spinDensityMatrix κ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinDensityMatrix_def, conjTranspose_apply, mul_comm, sub_eq_add_neg]

/-! ### Entries -/

section Entries

variable (D : LeadingTwist) (κ : ℂ)

/-- The `(++, ++)` entry of the leading-twist spin-density matrix, `f₁ + g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_zero : D.spinDensityMatrix κ 0 0 = ((D.f1 + D.g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(+-, +-)` entry of the leading-twist spin-density matrix, `f₁ - g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_one_one : D.spinDensityMatrix κ 1 1 = ((D.f1 - D.g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(-+, -+)` entry of the leading-twist spin-density matrix, `f₁ - g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_two_two : D.spinDensityMatrix κ 2 2 = ((D.f1 - D.g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(--, --)` entry of the leading-twist spin-density matrix, `f₁ + g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_three_three :
    D.spinDensityMatrix κ 3 3 = ((D.f1 + D.g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(++, +-)` entry of the leading-twist spin-density matrix, `κ* (h_{1L}^⊥ + i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_one :
    D.spinDensityMatrix κ 0 1 = conj κ * (D.h1Lperp + D.h1perp * I) :=
  (rfl)

/-- The `(++, -+)` entry of the leading-twist spin-density matrix, `κ (g_{1T} + i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_two :
    D.spinDensityMatrix κ 0 2 = κ * (D.g1T + D.f1Tperp * I) :=
  (rfl)

/-- The `(++, --)` entry of the leading-twist spin-density matrix, the double-flip entry `2 h₁`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_three : D.spinDensityMatrix κ 0 3 = 2 * (D.h1 : ℂ) :=
  (rfl)

/-- The `(+-, ++)` entry of the leading-twist spin-density matrix, `κ (h_{1L}^⊥ - i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_one_zero :
    D.spinDensityMatrix κ 1 0 = κ * (D.h1Lperp - D.h1perp * I) :=
  (rfl)

/-- The `(+-, -+)` entry of the leading-twist spin-density matrix, the pretzelosity entry
`κ² h_{1T}^⊥`. -/
@[simp]
lemma spinDensityMatrix_apply_one_two : D.spinDensityMatrix κ 1 2 = κ ^ 2 * D.h1Tperp :=
  (rfl)

/-- The `(+-, --)` entry of the leading-twist spin-density matrix, `-κ (g_{1T} - i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_one_three :
    D.spinDensityMatrix κ 1 3 = -(κ * (D.g1T - D.f1Tperp * I)) :=
  (rfl)

/-- The `(-+, ++)` entry of the leading-twist spin-density matrix, `κ* (g_{1T} - i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_two_zero :
    D.spinDensityMatrix κ 2 0 = conj κ * (D.g1T - D.f1Tperp * I) :=
  (rfl)

/-- The `(-+, +-)` entry of the leading-twist spin-density matrix, `κ*² h_{1T}^⊥`. -/
@[simp]
lemma spinDensityMatrix_apply_two_one : D.spinDensityMatrix κ 2 1 = conj κ ^ 2 * D.h1Tperp :=
  (rfl)

/-- The `(-+, --)` entry of the leading-twist spin-density matrix,
`-κ* (h_{1L}^⊥ - i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_two_three :
    D.spinDensityMatrix κ 2 3 = -(conj κ * (D.h1Lperp - D.h1perp * I)) :=
  (rfl)

/-- The `(--, ++)` entry of the leading-twist spin-density matrix, the double-flip entry `2 h₁`. -/
@[simp]
lemma spinDensityMatrix_apply_three_zero : D.spinDensityMatrix κ 3 0 = 2 * (D.h1 : ℂ) :=
  (rfl)

/-- The `(--, +-)` entry of the leading-twist spin-density matrix, `-κ* (g_{1T} + i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_three_one :
    D.spinDensityMatrix κ 3 1 = -(conj κ * (D.g1T + D.f1Tperp * I)) :=
  (rfl)

/-- The `(--, -+)` entry of the leading-twist spin-density matrix, `-κ (h_{1L}^⊥ + i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_three_two :
    D.spinDensityMatrix κ 3 2 = -(κ * (D.h1Lperp + D.h1perp * I)) :=
  (rfl)

end Entries

/-- At `κ = 0` only the diagonal and the double-flip entries of the leading-twist spin-density
matrix survive. -/
@[simp]
lemma spinDensityMatrix_zero (D : LeadingTwist) :
    D.spinDensityMatrix 0 =
      !![((D.f1 + D.g1L : ℝ) : ℂ), 0, 0, 2 * (D.h1 : ℂ);
        0, ((D.f1 - D.g1L : ℝ) : ℂ), 0, 0;
        0, 0, ((D.f1 - D.g1L : ℝ) : ℂ), 0;
        2 * (D.h1 : ℂ), 0, 0, ((D.f1 + D.g1L : ℝ) : ℂ)] := by
  simp [spinDensityMatrix_def]

/-! ### The block decomposition -/

section Blocks

/-- The `4 × 2` matrix whose columns `(1, 0, 0, s)` and `(0, -s u, u*, 0)` span the subspace of
the block of sign `s`. -/
private def blockVecs (u : ℂ) (s : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, -(s * u); 0, conj u; (s : ℂ), 0]

/-- The `2 × 2` diagonal block of sign `s` of the spin-density matrix at `κ = a u`. -/
private def block (D : LeadingTwist) (a s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((D.f1 + D.g1L + s * (2 * D.h1) : ℝ) : ℂ),
      (a : ℂ) * ((D.g1T - s * D.h1Lperp : ℝ) + (D.f1Tperp - s * D.h1perp : ℝ) * I);
    star ((a : ℂ) * ((D.g1T - s * D.h1Lperp : ℝ) + (D.f1Tperp - s * D.h1perp : ℝ) * I)),
      ((D.f1 - D.g1L - s * (a ^ 2 * D.h1Tperp) : ℝ) : ℂ)]

variable (D : LeadingTwist) (a : ℝ) {u : ℂ}

/-- For a phase `u`, the spin-density matrix at `κ = a u` is half the sum of its two blocks
placed along `blockVecs u 1` and `blockVecs u (-1)`. -/
private lemma spinDensityMatrix_eq_smul_sum_block (hu : conj u * u = 1) :
    D.spinDensityMatrix (a * u) = (1 / 2 : ℝ) • ∑ i : Fin 2,
      blockVecs u (![1, -1] i) * D.block a (![1, -1] i) * (blockVecs u (![1, -1] i))ᴴ := by
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hu' : conj u = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  ext i j
  simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [blockVecs, block, hu'] <;>
    field_simp <;> ring

/-- For a phase `u`, compressing the spin-density matrix at `κ = a u` to the subspace of the
block of sign `s = ± 1` gives twice that block. -/
private lemma conjTranspose_blockVecs_mul_mul {s : ℝ} (hu : conj u * u = 1)
    (hs : s = 1 ∨ s = -1) :
    (blockVecs u s)ᴴ * D.spinDensityMatrix (a * u) * blockVecs u s = (2 : ℝ) • D.block a s := by
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hu' : conj u = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  obtain rfl | rfl := hs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinDensityMatrix_def, blockVecs, block, Fin.sum_univ_four, Matrix.mul_apply, hu'] <;>
    field_simp <;> ring

/-- The squared norm of `z * (x + y * I)` for real `x` and `y`. -/
private lemma sq_norm_mul_add_mul_I (z : ℂ) (x y : ℝ) :
    ‖z * (x + y * I)‖ ^ 2 = ‖z‖ ^ 2 * (x ^ 2 + y ^ 2) := by
  simp [mul_pow, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- Positivity of a block, by `Matrix.posSemidef_fin_two_iff`. -/
private lemma posSemidef_block_iff (s : ℝ) :
    (D.block a s).PosSemidef ↔
      0 ≤ D.f1 + D.g1L + s * (2 * D.h1) ∧ 0 ≤ D.f1 - D.g1L - s * (a ^ 2 * D.h1Tperp) ∧
        a ^ 2 * ((D.g1T - s * D.h1Lperp) ^ 2 + (D.f1Tperp - s * D.h1perp) ^ 2) ≤
          (D.f1 + D.g1L + s * (2 * D.h1)) * (D.f1 - D.g1L - s * (a ^ 2 * D.h1Tperp)) := by
  have hb (x y : ℝ) : ‖(a : ℂ) * (x + y * I)‖ ^ 2 = a ^ 2 * (x ^ 2 + y ^ 2) := by
    rw [sq_norm_mul_add_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [block, ← hb]
  exact posSemidef_fin_two_iff _ _ _

end Blocks

/-- **Positivity of the leading-twist spin-density matrix.** The matrix is positive semidefinite
exactly when the six scalar inequalities

* `0 ≤ f₁ + g_{1L} + 2 h₁`, `0 ≤ f₁ - g_{1L} - ‖κ‖² h_{1T}^⊥` and
  `‖κ‖² ((g_{1T} - h_{1L}^⊥)² + (f_{1T}^⊥ - h₁^⊥)²) ≤
    (f₁ + g_{1L} + 2 h₁) (f₁ - g_{1L} - ‖κ‖² h_{1T}^⊥)`, and
* the same three with the signs of `h₁`, `h_{1T}^⊥`, `h_{1L}^⊥` and `h₁^⊥` reversed

hold. Behind them the matrix is the direct sum of two `2 × 2` blocks, on the pairs of vectors
`(1, 0, 0, 1), (0, -u, u*, 0)` and `(1, 0, 0, -1), (0, u, u*, 0)`, where `u` is the phase of
`κ`; the six inequalities are the positivity of those blocks, and are equivalent to the
nonnegativity of the four eigenvalues computed by Bacchetta, Boglione, Henneman and Mulders,
eqs. (23)-(26) there. -/
theorem posSemidef_spinDensityMatrix_iff (D : LeadingTwist) (κ : ℂ) :
    (D.spinDensityMatrix κ).PosSemidef ↔
      (0 ≤ D.f1 + D.g1L + 2 * D.h1 ∧ 0 ≤ D.f1 - D.g1L - ‖κ‖ ^ 2 * D.h1Tperp ∧
        ‖κ‖ ^ 2 * ((D.g1T - D.h1Lperp) ^ 2 + (D.f1Tperp - D.h1perp) ^ 2) ≤
          (D.f1 + D.g1L + 2 * D.h1) * (D.f1 - D.g1L - ‖κ‖ ^ 2 * D.h1Tperp)) ∧
      (0 ≤ D.f1 + D.g1L - 2 * D.h1 ∧ 0 ≤ D.f1 - D.g1L + ‖κ‖ ^ 2 * D.h1Tperp ∧
        ‖κ‖ ^ 2 * ((D.g1T + D.h1Lperp) ^ 2 + (D.f1Tperp + D.h1perp) ^ 2) ≤
          (D.f1 + D.g1L - 2 * D.h1) * (D.f1 - D.g1L + ‖κ‖ ^ 2 * D.h1Tperp)) := by
  -- Write `κ = ‖κ‖ u` with `u` the phase of `κ`, and read positivity off the two blocks.
  have hu : conj (exp (arg κ * I)) * exp (arg κ * I) = 1 := by
    rw [conj_mul', norm_exp_ofReal_mul_I]
    simp
  have key := posSemidef_iff_of_eq_smul_sum_mul_mul_conjTranspose (by norm_num) two_pos
    (D.spinDensityMatrix_eq_smul_sum_block ‖κ‖ hu)
    fun i ↦ D.conjTranspose_blockVecs_mul_mul ‖κ‖ hu (by fin_cases i <;> simp)
  rw [norm_mul_exp_arg_mul_I] at key
  rw [key, Fin.forall_fin_two, posSemidef_block_iff, posSemidef_block_iff]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, one_mul, neg_one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg]

/-! ### Bounds on the triple `(f₁, g_{1L}, h₁)` -/

section Triple

variable {D : LeadingTwist} {κ : ℂ}

/-- The norm of `2 x` for real `x`, the form in which the double-flip entry `2 h₁` of the
spin-density matrix enters the Soffer bound. -/
private lemma norm_two_mul_ofReal (x : ℝ) : ‖(2 * x : ℂ)‖ = 2 * |x| := by
  simp

/-- **Positivity of the unpolarised distribution**, `0 ≤ f₁` at fixed `(x, k_T)`: the pointwise
analogue of the collinear `PDF.SpinDensityC.f1_nonneg`. -/
theorem f1_nonneg (hD : (D.spinDensityMatrix κ).PosSemidef) : 0 ≤ D.f1 := by
  have h₀ := hD.re_apply_self_nonneg 0
  have h₁ := hD.re_apply_self_nonneg 1
  rw [spinDensityMatrix_apply_zero_zero] at h₀
  rw [spinDensityMatrix_apply_one_one] at h₁
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h₀ h₁
  linarith

/-- **Helicity dominance**, `|g_{1L}| ≤ f₁` at fixed `(x, k_T)`: the pointwise analogue of the
collinear `PDF.SpinDensityC.abs_deltaQ_le_f1`. -/
theorem abs_g1L_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) : |D.g1L| ≤ D.f1 := by
  have h₀ := hD.re_apply_self_nonneg 0
  have h₁ := hD.re_apply_self_nonneg 1
  rw [spinDensityMatrix_apply_zero_zero] at h₀
  rw [spinDensityMatrix_apply_one_one] at h₁
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h₀ h₁
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The Soffer bound** on the transversity distribution, `2 |h₁| ≤ f₁ + g_{1L}`, at fixed
`(x, k_T)`: the pointwise analogue of the collinear `PDF.SpinDensityC.soffer_bound`. -/
theorem soffer_bound (hD : (D.spinDensityMatrix κ).PosSemidef) :
    2 * |D.h1| ≤ D.f1 + D.g1L := by
  have h := hD.two_mul_norm_apply_le 0 3
  rw [spinDensityMatrix_apply_zero_three, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_three_three, norm_two_mul_ofReal] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  linarith

/-- The transversity distribution is dominated by the unpolarised one, `|h₁| ≤ f₁`, at fixed
`(x, k_T)`: the pointwise analogue of the collinear
`PDF.SpinDensityC.norm_transversity_le_f1`. -/
theorem abs_h1_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) : |D.h1| ≤ D.f1 := by
  obtain ⟨hg₁, hg₂⟩ := abs_le.1 (abs_g1L_le_f1 hD)
  linarith [soffer_bound hD]

end Triple

/-- At `κ = 0` the leading-twist spin-density matrix is twice the collinear helicity-amplitude
matrix `PDF.SpinDensityC.ofCollinear` of the triple `(f₁, g_{1L}, h₁)`. -/
theorem spinDensityMatrix_zero_eq_two_smul_mat_ofCollinear {D : LeadingTwist}
    (hD : (D.spinDensityMatrix 0).PosSemidef) :
    D.spinDensityMatrix 0 = (2 : ℂ) • (PDF.SpinDensityC.ofCollinear D.f1 D.g1L D.h1
      (by simpa using soffer_bound hD) (abs_le.1 (abs_g1L_le_f1 hD)).2).mat := by
  rw [spinDensityMatrix_zero, PDF.SpinDensityC.mat_ofCollinear]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀]

/-! ### Bounds on the eight distributions -/

section Bounds

variable {D : LeadingTwist} {κ : ℂ}

/-- **The pretzelosity bound**, `‖κ‖² |h_{1T}^⊥| ≤ f₁ - g_{1L}`, that is
`(k_T² / 2M²) |h_{1T}^⊥| ≤ (f₁ - g_{1L}) / 2`. -/
theorem sq_norm_mul_abs_h1Tperp_le_f1_sub_g1L (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ ^ 2 * |D.h1Tperp| ≤ D.f1 - D.g1L := by
  obtain ⟨⟨-, h₂, -⟩, ⟨-, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff D κ).1 hD
  rw [← abs_of_nonneg (sq_nonneg ‖κ‖), ← abs_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The bound `|h_{1T}| ≤ f₁` on `h_{1T} = h₁ - (k_T² / 2M²) h_{1T}^⊥`, stated multiplied by `2`:
`|2 h₁ - ‖κ‖² h_{1T}^⊥| ≤ 2 f₁`. -/
theorem abs_two_mul_h1_sub_sq_norm_mul_h1Tperp_le_two_mul_f1
    (hD : (D.spinDensityMatrix κ).PosSemidef) :
    |2 * D.h1 - ‖κ‖ ^ 2 * D.h1Tperp| ≤ 2 * D.f1 := by
  obtain ⟨⟨h₁, h₂, -⟩, ⟨h₃, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff D κ).1 hD
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The two-by-two minor coupling the chiral-even functions `g_{1T}` and `f_{1T}^⊥` to the
diagonal: `‖κ‖² (g_{1T}² + f_{1T}^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})`. -/
theorem sq_norm_mul_g1T_sq_add_f1Tperp_sq_le (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ ^ 2 * (D.g1T ^ 2 + D.f1Tperp ^ 2) ≤ (D.f1 + D.g1L) * (D.f1 - D.g1L) := by
  have h := hD.normSq_le 0 2
  rw [spinDensityMatrix_apply_zero_two, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_two_two] at h
  simp only [RCLike.normSq_to_complex, ← Complex.sq_norm, sq_norm_mul_add_mul_I,
    RCLike.re_to_complex, Complex.ofReal_re] at h
  exact h

/-- The two-by-two minor coupling the chiral-odd functions `h_{1L}^⊥` and `h₁^⊥` to the
diagonal: `‖κ‖² (h_{1L}^⊥² + h₁^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})`. -/
theorem sq_norm_mul_h1Lperp_sq_add_h1perp_sq_le (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ ^ 2 * (D.h1Lperp ^ 2 + D.h1perp ^ 2) ≤ (D.f1 + D.g1L) * (D.f1 - D.g1L) := by
  have h := hD.normSq_le 0 1
  rw [spinDensityMatrix_apply_zero_one, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_one_one] at h
  simp only [RCLike.normSq_to_complex, ← Complex.sq_norm, sq_norm_mul_add_mul_I,
    Complex.norm_conj, RCLike.re_to_complex, Complex.ofReal_re] at h
  exact h

/-- **The Sivers bound**, `‖κ‖ |f_{1T}^⊥| ≤ f₁`, that is `(|k_T| / M) |f_{1T}^⊥| ≤ f₁`. -/
theorem norm_mul_abs_f1Tperp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.f1Tperp| ≤ D.f1 := by
  have h := hD.two_mul_norm_apply_le 0 2
  rw [spinDensityMatrix_apply_zero_two, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_two_two] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  have him : |D.f1Tperp| ≤ ‖((D.g1T : ℝ) : ℂ) + D.f1Tperp * I‖ := by
    simpa using Complex.abs_im_le_norm (((D.g1T : ℝ) : ℂ) + D.f1Tperp * I)
  calc ‖κ‖ * |D.f1Tperp|
      ≤ ‖κ‖ * ‖((D.g1T : ℝ) : ℂ) + D.f1Tperp * I‖ :=
        mul_le_mul_of_nonneg_left him (norm_nonneg κ)
    _ = ‖κ * (((D.g1T : ℝ) : ℂ) + D.f1Tperp * I)‖ := (norm_mul _ _).symm
    _ ≤ D.f1 := by linarith

/-- **The Boer-Mulders bound**, `‖κ‖ |h₁^⊥| ≤ f₁`, that is `(|k_T| / M) |h₁^⊥| ≤ f₁`. -/
theorem norm_mul_abs_h1perp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.h1perp| ≤ D.f1 := by
  have h := hD.two_mul_norm_apply_le 1 0
  rw [spinDensityMatrix_apply_one_zero, spinDensityMatrix_apply_one_one,
    spinDensityMatrix_apply_zero_zero] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  have him : |D.h1perp| ≤ ‖((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I‖ := by
    simpa using Complex.abs_im_le_norm (((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I)
  calc ‖κ‖ * |D.h1perp|
      ≤ ‖κ‖ * ‖((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I‖ :=
        mul_le_mul_of_nonneg_left him (norm_nonneg κ)
    _ = ‖κ * (((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I)‖ := (norm_mul _ _).symm
    _ ≤ D.f1 := by linarith

/-- The bound `‖κ‖ |g_{1T}| ≤ f₁` on the worm-gear function `g_{1T}`. -/
theorem norm_mul_abs_g1T_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.g1T| ≤ D.f1 := by
  have h := hD.two_mul_norm_apply_le 0 2
  rw [spinDensityMatrix_apply_zero_two, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_two_two] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  have hre : |D.g1T| ≤ ‖((D.g1T : ℝ) : ℂ) + D.f1Tperp * I‖ := by
    simpa using Complex.abs_re_le_norm (((D.g1T : ℝ) : ℂ) + D.f1Tperp * I)
  calc ‖κ‖ * |D.g1T|
      ≤ ‖κ‖ * ‖((D.g1T : ℝ) : ℂ) + D.f1Tperp * I‖ :=
        mul_le_mul_of_nonneg_left hre (norm_nonneg κ)
    _ = ‖κ * (((D.g1T : ℝ) : ℂ) + D.f1Tperp * I)‖ := (norm_mul _ _).symm
    _ ≤ D.f1 := by linarith

/-- The bound `‖κ‖ |h_{1L}^⊥| ≤ f₁` on the worm-gear function `h_{1L}^⊥`. -/
theorem norm_mul_abs_h1Lperp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.h1Lperp| ≤ D.f1 := by
  have h := hD.two_mul_norm_apply_le 1 0
  rw [spinDensityMatrix_apply_one_zero, spinDensityMatrix_apply_one_one,
    spinDensityMatrix_apply_zero_zero] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  have hre : |D.h1Lperp| ≤ ‖((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I‖ := by
    simpa using Complex.abs_re_le_norm (((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I)
  calc ‖κ‖ * |D.h1Lperp|
      ≤ ‖κ‖ * ‖((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I‖ :=
        mul_le_mul_of_nonneg_left hre (norm_nonneg κ)
    _ = ‖κ * (((D.h1Lperp : ℝ) : ℂ) - D.h1perp * I)‖ := (norm_mul _ _).symm
    _ ≤ D.f1 := by linarith

end Bounds

/-- **The Sivers bound is attained.** The values `f₁ = f_{1T}^⊥ = 1`, with the other six
distributions zero, at `κ = 1` give a positive-semidefinite spin-density matrix with
`‖κ‖ |f_{1T}^⊥| = f₁ ≠ 0`. So positivity does not force the T-odd entries to vanish, and
`norm_mul_abs_f1Tperp_le_f1` cannot be improved. -/
theorem exists_posSemidef_spinDensityMatrix_norm_mul_abs_f1Tperp_eq_f1 :
    ∃ (D : LeadingTwist) (κ : ℂ), (D.spinDensityMatrix κ).PosSemidef ∧ D.f1 ≠ 0 ∧
      ‖κ‖ * |D.f1Tperp| = D.f1 :=
  ⟨⟨1, 0, 0, 1, 0, 0, 0, 0⟩, 1, (posSemidef_spinDensityMatrix_iff _ _).2 (by norm_num),
    one_ne_zero, by norm_num⟩

end LeadingTwist

end TMD
end Parton
end Particles
end EpsilonEridani
