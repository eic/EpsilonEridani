/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef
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
transverse-spin structure is made traceless. At `κ = 0` the matrix is twice the collinear
helicity matrix `PDF.SpinDensityC.ofCollinear` of the triple `(f₁, g_{1L}, h₁)`, with diagonal
`(f₁ ± g_{1L}) / 2` and double-flip entry `h₁`.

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
  `LeadingTwist.abs_h1_le_f1`;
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

/-- **Positivity of the leading-twist spin-density matrix.** The matrix is positive semidefinite
exactly when its two `2 × 2` diagonal blocks are: the one on `(1, 0, 0, 1), (0, -u, u*, 0)`, with
diagonal `f₁ + g_{1L} + 2 h₁`, `f₁ - g_{1L} - ‖κ‖² h_{1T}^⊥`, and the one on
`(1, 0, 0, -1), (0, u, u*, 0)`, with the signs of `h₁` and `h_{1T}^⊥` reversed, where `u` is the
phase of `κ`. These conditions are equivalent to the nonnegativity of the four eigenvalues
computed by Bacchetta, Boglione, Henneman and Mulders. -/
theorem posSemidef_spinDensityMatrix_iff (D : LeadingTwist) (κ : ℂ) :
    (D.spinDensityMatrix κ).PosSemidef ↔
      (0 ≤ D.f1 + D.g1L + 2 * D.h1 ∧ 0 ≤ D.f1 - D.g1L - ‖κ‖ ^ 2 * D.h1Tperp ∧
        ‖κ‖ ^ 2 * ((D.g1T - D.h1Lperp) ^ 2 + (D.f1Tperp - D.h1perp) ^ 2) ≤
          (D.f1 + D.g1L + 2 * D.h1) * (D.f1 - D.g1L - ‖κ‖ ^ 2 * D.h1Tperp)) ∧
      (0 ≤ D.f1 + D.g1L - 2 * D.h1 ∧ 0 ≤ D.f1 - D.g1L + ‖κ‖ ^ 2 * D.h1Tperp ∧
        ‖κ‖ ^ 2 * ((D.g1T + D.h1Lperp) ^ 2 + (D.f1Tperp + D.h1perp) ^ 2) ≤
          (D.f1 + D.g1L - 2 * D.h1) * (D.f1 - D.g1L + ‖κ‖ ^ 2 * D.h1Tperp)) := by
  -- With `u` the phase of `κ`, the matrix is `(1/2) (V₁ N₁ V₁ᴴ + V₂ N₂ V₂ᴴ)` for the two
  -- `2 × 2` blocks `N₁`, `N₂` and the `4 × 2` matrices `V₁`, `V₂` whose columns span their
  -- subspaces (`hdecomp`), and `Vᵢᴴ M Vᵢ = 2 Nᵢ` (`hblock₁`, `hblock₂`). The first identity gives
  -- the reverse implication and the second the forward one; `posSemidef_fin_two_iff` turns
  -- positivity of each block into the three scalar conditions.
  -- The phase `u` of `κ`: `κ = ‖κ‖ u` and `u* = u⁻¹`.
  set u : ℂ := exp (arg κ * I) with hu_def
  have hκ : (‖κ‖ : ℂ) * u = κ := norm_mul_exp_arg_mul_I κ
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hu : conj u = u⁻¹ := by
    rw [hu_def, ← exp_conj, ← exp_neg, map_mul, conj_ofReal, conj_I, mul_neg]
  set a := ‖κ‖
  -- The two diagonal blocks, and the two pairs of vectors spanning their subspaces.
  set N₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((D.f1 + D.g1L + 2 * D.h1 : ℝ) : ℂ),
        (a : ℂ) * ((D.g1T - D.h1Lperp : ℝ) + (D.f1Tperp - D.h1perp : ℝ) * I);
      star ((a : ℂ) * ((D.g1T - D.h1Lperp : ℝ) + (D.f1Tperp - D.h1perp : ℝ) * I)),
        ((D.f1 - D.g1L - a ^ 2 * D.h1Tperp : ℝ) : ℂ)] with hN₁
  set N₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((D.f1 + D.g1L - 2 * D.h1 : ℝ) : ℂ),
        (a : ℂ) * ((D.g1T + D.h1Lperp : ℝ) + (D.f1Tperp + D.h1perp : ℝ) * I);
      star ((a : ℂ) * ((D.g1T + D.h1Lperp : ℝ) + (D.f1Tperp + D.h1perp : ℝ) * I)),
        ((D.f1 - D.g1L + a ^ 2 * D.h1Tperp : ℝ) : ℂ)] with hN₂
  set V₁ : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, -u; 0, conj u; 1, 0] with hV₁
  set V₂ : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, u; 0, conj u; -1, 0] with hV₂
  have hdecomp :
      D.spinDensityMatrix κ = (1 / 2 : ℂ) • (V₁ * N₁ * V₁ᴴ + V₂ * N₂ * V₂ᴴ) := by
    rw [spinDensityMatrix_def, ← hκ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        conjTranspose_apply] <;>
      simp [hN₁, hN₂, hV₁, hV₂, hu] <;> field_simp <;> ring
  have hblock₁ : V₁ᴴ * D.spinDensityMatrix κ * V₁ = (2 : ℂ) • N₁ := by
    rw [spinDensityMatrix_def, ← hκ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;>
      simp [hN₁, hV₁, hu] <;> field_simp <;> ring
  have hblock₂ : V₂ᴴ * D.spinDensityMatrix κ * V₂ = (2 : ℂ) • N₂ := by
    rw [spinDensityMatrix_def, ← hκ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;>
      simp [hN₂, hV₂, hu] <;> field_simp <;> ring
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hdouble {N : Matrix (Fin 2) (Fin 2) ℂ} (h : ((2 : ℂ) • N).PosSemidef) : N.PosSemidef := by
    simpa [smul_smul] using h.smul hhalf
  have key : (D.spinDensityMatrix κ).PosSemidef ↔ N₁.PosSemidef ∧ N₂.PosSemidef := by
    refine ⟨fun h => ⟨hdouble (hblock₁ ▸ h.conjTranspose_mul_mul_same V₁),
      hdouble (hblock₂ ▸ h.conjTranspose_mul_mul_same V₂)⟩, fun ⟨h₁, h₂⟩ => ?_⟩
    rw [hdecomp]
    exact ((h₁.mul_mul_conjTranspose_same V₁).add (h₂.mul_mul_conjTranspose_same V₂)).smul hhalf
  have hb (x y : ℝ) : ‖(a : ℂ) * (x + y * I)‖ ^ 2 = a ^ 2 * (x ^ 2 + y ^ 2) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm ((x : ℂ) + y * I), Complex.normSq_add_mul_I]
  rw [key, ← hb, ← hb]
  exact and_congr (posSemidef_fin_two_iff _ _ _) (posSemidef_fin_two_iff _ _ _)

/-! ### Bounds on the eight distributions -/

section Bounds

variable {D : LeadingTwist} {κ : ℂ}

/-- Positivity of the unpolarised distribution, `0 ≤ f₁`. -/
theorem f1_nonneg (hD : (D.spinDensityMatrix κ).PosSemidef) : 0 ≤ D.f1 := by
  obtain ⟨⟨h₁, h₂, -⟩, ⟨h₃, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff D κ).1 hD
  linarith

/-- Helicity dominance, `|g_{1L}| ≤ f₁`. -/
theorem abs_g1L_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) : |D.g1L| ≤ D.f1 := by
  obtain ⟨⟨h₁, h₂, -⟩, ⟨h₃, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff D κ).1 hD
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The Soffer bound** on the transversity distribution, `2 |h₁| ≤ f₁ + g_{1L}`, at fixed
transverse momentum. -/
theorem soffer_bound (hD : (D.spinDensityMatrix κ).PosSemidef) :
    2 * |D.h1| ≤ D.f1 + D.g1L := by
  obtain ⟨⟨h₁, -, -⟩, ⟨h₃, -, -⟩⟩ := (posSemidef_spinDensityMatrix_iff D κ).1 hD
  rw [← abs_two, ← abs_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The transversity distribution is dominated by the unpolarised one, `|h₁| ≤ f₁`. -/
theorem abs_h1_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) : |D.h1| ≤ D.f1 := by
  have h₁ := soffer_bound hD
  have h₂ := abs_g1L_le_f1 hD
  linarith [le_abs_self D.g1L, abs_nonneg D.h1]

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
  have hz : ‖(D.g1T : ℂ) + D.f1Tperp * I‖ ^ 2 = D.g1T ^ 2 + D.f1Tperp ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simpa [spinDensityMatrix_def, Complex.normSq_eq_norm_sq, mul_pow, hz] using hD.normSq_le 0 2

/-- The two-by-two minor coupling the chiral-odd functions `h_{1L}^⊥` and `h₁^⊥` to the
diagonal: `‖κ‖² (h_{1L}^⊥² + h₁^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})`. -/
theorem sq_norm_mul_h1Lperp_sq_add_h1perp_sq_le (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ ^ 2 * (D.h1Lperp ^ 2 + D.h1perp ^ 2) ≤ (D.f1 + D.g1L) * (D.f1 - D.g1L) := by
  have hz : ‖(D.h1Lperp : ℂ) + D.h1perp * I‖ ^ 2 = D.h1Lperp ^ 2 + D.h1perp ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simpa [spinDensityMatrix_def, Complex.normSq_eq_norm_sq, mul_pow, hz] using hD.normSq_le 0 1

/-- From `k² (x² + y²) ≤ (f + g) (f - g)` with `0 ≤ k` and `0 ≤ f`, the bound `k |x| ≤ f`. -/
private lemma mul_abs_le_of_sq_mul_sq_add_sq_le {k x y f g : ℝ} (hk : 0 ≤ k) (hf : 0 ≤ f)
    (h : k ^ 2 * (x ^ 2 + y ^ 2) ≤ (f + g) * (f - g)) : k * |x| ≤ f := by
  refine (sq_le_sq₀ (by positivity) hf).1 ?_
  rw [mul_pow, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg y), sq_nonneg g]

/-- **The Sivers bound**, `‖κ‖ |f_{1T}^⊥| ≤ f₁`, that is `(|k_T| / M) |f_{1T}^⊥| ≤ f₁`. -/
theorem norm_mul_abs_f1Tperp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.f1Tperp| ≤ D.f1 :=
  mul_abs_le_of_sq_mul_sq_add_sq_le (y := D.g1T) (g := D.g1L) (norm_nonneg κ) (f1_nonneg hD)
    (by rw [add_comm]; exact sq_norm_mul_g1T_sq_add_f1Tperp_sq_le hD)

/-- **The Boer-Mulders bound**, `‖κ‖ |h₁^⊥| ≤ f₁`, that is `(|k_T| / M) |h₁^⊥| ≤ f₁`. -/
theorem norm_mul_abs_h1perp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.h1perp| ≤ D.f1 :=
  mul_abs_le_of_sq_mul_sq_add_sq_le (y := D.h1Lperp) (g := D.g1L) (norm_nonneg κ) (f1_nonneg hD)
    (by rw [add_comm]; exact sq_norm_mul_h1Lperp_sq_add_h1perp_sq_le hD)

/-- The bound `‖κ‖ |g_{1T}| ≤ f₁` on the worm-gear function `g_{1T}`. -/
theorem norm_mul_abs_g1T_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.g1T| ≤ D.f1 :=
  mul_abs_le_of_sq_mul_sq_add_sq_le (norm_nonneg κ) (f1_nonneg hD)
    (sq_norm_mul_g1T_sq_add_f1Tperp_sq_le hD)

/-- The bound `‖κ‖ |h_{1L}^⊥| ≤ f₁` on the worm-gear function `h_{1L}^⊥`. -/
theorem norm_mul_abs_h1Lperp_le_f1 (hD : (D.spinDensityMatrix κ).PosSemidef) :
    ‖κ‖ * |D.h1Lperp| ≤ D.f1 :=
  mul_abs_le_of_sq_mul_sq_add_sq_le (norm_nonneg κ) (f1_nonneg hD)
    (sq_norm_mul_h1Lperp_sq_add_h1perp_sq_le hD)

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
