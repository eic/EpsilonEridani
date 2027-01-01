/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef
public import EpsilonEridani.Particles.Parton.PDF.SpinDensityC
public import EpsilonEridani.Particles.Parton.TMD.Decomposition
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Physlib.Relativity.PauliMatrices.Basic
import EpsilonEridani.Mathematics.Analysis.Complex.NormExtensions
import EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Physlib.Mathematics.ForMathlib.PosSemidef

/-!
# Positivity of the leading-twist quark TMD spin-density matrix

At fixed flavour, momentum fraction `x`, transverse momentum `k_T` and gauge-link path, the eight
leading-twist quark transverse-momentum-dependent distributions of a spin-1/2 target,

  `f₁, g_{1L}, h₁, f_{1T}^⊥, h₁^⊥, g_{1T}, h_{1L}^⊥, h_{1T}^⊥`

(`LeadingTwistTMD`, of `EpsilonEridani.Particles.Parton.TMD.Decomposition`), are the entries of
one `4 × 4` hermitian matrix on the tensor product of the target spin and the quark chirality
spaces. The probability interpretation of the correlator makes this matrix positive semidefinite,
and the pointwise inequalities among the eight functions are consequences of that one statement.
This file introduces the matrix for values `a : LeadingTwistTMD → ℝ` of the eight functions at
`k_T`, proves that it is the matrix of the parametrization
`LeadingTwistProjection.parametrization` of the three leading-twist projections, characterises its
positive semidefiniteness, and derives those inequalities. Every bound takes positive
semidefiniteness as its only hypothesis; `EpsilonEridani.Particles.Parton.TMD.SpinDensity` proves
it for the values projected out of a translation-covariant quark correlator whose gauge link is
asymptotically flat and which has a finite limit at light-cone infinity.

## The matrix

The transverse momentum enters through the complex number `κ = (k_T^x + i k_T^y) / M`
(`complexMomentum`, `M` the target mass), so that `‖κ‖ = |k_T| / |M|` and
`κ = (|k_T| / M) e^{iφ}` with `φ` the azimuth of `k_T`. In the helicity basis
`(Λ, λ) = (+,+), (+,-), (-,+), (-,-)` of target helicity `Λ` and quark chirality `λ` (the basis of
`EpsilonEridani.Particles.Parton.PDF.SpinDensity`), writing `A = f₁ + g_{1L}`,
`B = f₁ - g_{1L}`, `z = g_{1T} - i f_{1T}^⊥`, `w = h_{1L}^⊥ + i h₁^⊥` and `*` for complex
conjugation, the matrix `LeadingTwistTMD.spinDensityMatrix` is

```
  A              κ* w           κ z            2 h₁
  κ w*           B              κ² h_{1T}^⊥    -κ z*
  κ* z*          κ*² h_{1T}^⊥   B              -κ* w*
  2 h₁           -κ* z          -κ w           A
```
This is the matrix of Bacchetta, Boglione, Henneman and Mulders, with its rows and columns
reordered from their chirality-major order `(R+, R-, L+, L-)` to the target-helicity-major order
above (right-handed chirality is positive quark helicity), and with the Sivers function
`f_{1T}^⊥` entering with the sign that the parametrization of
`EpsilonEridani.Particles.Parton.TMD.Decomposition` gives it,
`Φ^[γ⁺] = f₁ - (ε_T^{ij} k_T^i S_T^j / M) f_{1T}^⊥` with `ε_T^{12} = 1`, which is opposite to the
sign of Bacchetta et al.: their `f_{1T}^⊥` is minus the one here. The T-odd functions
`f_{1T}^⊥` and `h₁^⊥` are minus the imaginary part of `z` and the imaginary part of `w`. The
value `h₁` is the transversity `h₁ = h_{1T} + (k_T² / 2M²) h_{1T}^⊥`, the coefficient of `S_T^i`
once the `k_T`-dependent transverse-spin structure is made traceless.

The entry in row `(Λ, λ)` and column `(Λ', λ')` is the amplitude-level sum
`∑_X A_X(Λ, λ) A_X(Λ', λ')*`, `A_X(Λ, λ)` the amplitude for a target of helicity `Λ` to emit a
quark of chirality `λ` leaving the state `X`. A projection of the correlator for a target with
spin-density matrix `ρ(S) = ½ (1 + S · σ)`, `S = (S_T, S_L)`, is therefore the trace of
the matrix against `ρ(S)ᵀ ⊗ Γ`, with `Γ` the chirality matrix of the Dirac structure
(`LeadingTwistProjection.chiralityMatrix`): `1` for `γ⁺`, `σ₃` for `γ⁺γ⁵` and `σ_j` for
`iσ^{j+}γ⁵`, hence `-(t · σ)` for the Clifford contraction `iσ^{t+}γ⁵ = -t^j iσ^{j+}γ⁵` used by
the parametrization. These chirality matrices are posited in the chirality basis, as the standard
good-component reductions of the three Dirac structures; they are derived from the
gamma matrices in `EpsilonEridani.Particles.Parton.TMD.SpinDensity`.
`LeadingTwistProjection.trace_kronecker_mul_spinDensityMatrix` states that this trace
is `2` times the parametrization, for each of the three projections and every spin vector
`(S_L, S_T)`; the factor `2` is common to the three. The projections determine the matrix:
`TMD.eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq` states that two matrices with the same
contractions are equal.

The four bounds on the triple `(f₁, g_{1L}, h₁)` — `f1_nonneg`, `abs_g1L_le_f1`, `soffer_tmd`
and `abs_h1_le_f1` — are the pointwise analogues, at fixed `(x, k_T)`, of the collinear bounds of
`PDF.SpinDensityC`; they follow from the entrywise positivity lemmas of
`EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef` alone. When the triple
`(f₁, g_{1L}, h₁)` satisfies the Soffer bound and `g_{1L} ≤ f₁`, the two conditions under which
the collinear matrix `PDF.SpinDensityC.ofCollinear` of the triple exists (both hold when the
matrix at any `k_T` is positive semidefinite), the matrix at `k_T = 0` is twice that collinear
matrix, with diagonal `(f₁ ± g_{1L}) / 2` and double-flip entry `h₁`
(`LeadingTwistTMD.spinDensityMatrix_zero_eq_two_smul_mat_ofCollinear`).

## Main results

`LeadingTwistTMD.posSemidef_spinDensityMatrix_iff` characterises positivity completely. The matrix
is the direct sum of two `2 × 2` blocks, on the pairs of vectors
`(1, 0, 0, 1), (0, -u, u*, 0)` and `(1, 0, 0, -1), (0, u, u*, 0)`, where `u = e^{iφ}` is the
phase of `κ`, and it is positive semidefinite exactly when, with `r² = k_T² / M²`,

* `0 ≤ f₁ + g_{1L} + 2 h₁`, `0 ≤ f₁ - g_{1L} - r² h_{1T}^⊥` and
  `r² ((g_{1T} - h_{1L}^⊥)² + (f_{1T}^⊥ + h₁^⊥)²) ≤
    (f₁ + g_{1L} + 2 h₁) (f₁ - g_{1L} - r² h_{1T}^⊥)`, and
* the same three inequalities with the signs of `h₁`, `h_{1T}^⊥`, `h_{1L}^⊥` and `h₁^⊥` reversed.

This is the block decomposition behind the four eigenvalues computed by Bacchetta et al., and the
conditions are equivalent to the nonnegativity of their eigenvalues, eqs. (23)-(26) there, after
`f_{1T}^⊥ ↦ -f_{1T}^⊥`, the Sivers sign convention of
`EpsilonEridani.Particles.Parton.TMD.Decomposition` described above. The bounds below follow
from positive semidefiniteness alone:

* `LeadingTwistTMD.f1_nonneg`: `0 ≤ f₁`, and `LeadingTwistTMD.abs_g1L_le_f1`: `|g_{1L}| ≤ f₁`;
* `LeadingTwistTMD.soffer_tmd`: the Soffer bound `2 |h₁| ≤ f₁ + g_{1L}`, and
  `LeadingTwistTMD.abs_h1_le_f1`; these four are the pointwise analogues, at fixed `(x, k_T)`, of
  the collinear bounds of `PDF.SpinDensityC`;
* `LeadingTwistTMD.pretzelosity_bound`: the pretzelosity bound
  `(k_T² / M²) |h_{1T}^⊥| ≤ f₁ - g_{1L}`;
* `LeadingTwistTMD.abs_two_mul_h1_sub_sq_norm_div_sq_mul_h1Tperp_le_two_mul_f1`: `|h_{1T}| ≤ f₁`;
* `LeadingTwistTMD.sq_norm_div_sq_mul_g1T_sq_add_f1Tperp_sq_le` and
  `LeadingTwistTMD.sq_norm_div_sq_mul_h1Lperp_sq_add_h1perp_sq_le`: the two-by-two minors
  `(k_T² / M²) (g_{1T}² + f_{1T}^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})` and its chiral-odd partner;
* their consequences `(|k_T| / |M|) |D| ≤ f₁` for `D` each of `g_{1T}`, `h_{1L}^⊥` and the two
  T-odd functions: the Sivers bound `LeadingTwistTMD.sivers_bound` and the Boer-Mulders bound
  `LeadingTwistTMD.boer_mulders_bound`.

The Sivers bound is attained with `f₁ ≠ 0`
(`LeadingTwistTMD.exists_posSemidef_spinDensityMatrix_norm_div_mul_abs_f1Tperp_eq_f1`), so the
T-odd entries are not forced to vanish by positivity and the bound cannot be improved.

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
* A. Bacchetta, U. D'Alesio, M. Diehl and C. A. Miller, *Single-spin asymmetries: the Trento
  conventions*, Phys. Rev. D **70** (2004) 117504, arXiv:hep-ph/0410050.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace TMD

open Complex ComplexConjugate Matrix
open scoped ComplexOrder Kronecker
open GTMD (Transverse)

/-! ### The complex transverse momentum -/

/-- The transverse momentum in units of the target mass, as a complex number:
`κ = (k_T^x + i k_T^y) / M`, the transverse momentum read in the coordinates
`Complex.orthonormalBasisOneI` and divided by `M`. -/
def complexMomentum (M : ℝ) (kT : Transverse) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm kT / M

/-- The complex transverse momentum is `(k_T^x + i k_T^y) / M`. -/
lemma complexMomentum_def (M : ℝ) (kT : Transverse) :
    complexMomentum M kT = (kT 0 + kT 1 * I) / M := by
  rw [complexMomentum, Complex.orthonormalBasisOneI_repr_symm_apply]

/-- The complex transverse momentum vanishes at `k_T = 0`. -/
@[simp]
lemma complexMomentum_zero (M : ℝ) : complexMomentum M 0 = 0 := by
  simp [complexMomentum_def]

/-- The norm of the complex transverse momentum is `|k_T| / |M|`. -/
lemma norm_complexMomentum (M : ℝ) (kT : Transverse) :
    ‖complexMomentum M kT‖ = ‖kT‖ / |M| := by
  simp only [complexMomentum, norm_div, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_eq_abs]

/-- The squared norm of the complex transverse momentum is `k_T² / M²`. -/
lemma sq_norm_complexMomentum (M : ℝ) (kT : Transverse) :
    ‖complexMomentum M kT‖ ^ 2 = ‖kT‖ ^ 2 / M ^ 2 := by
  rw [norm_complexMomentum, div_pow, sq_abs]

namespace LeadingTwistTMD

/-! ### The matrix -/

/-- The leading-twist spin-density matrix as a function of the complex transverse momentum
`κ`. -/
private def mat (a : LeadingTwistTMD → ℝ) (κ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((a f1 + a g1L : ℝ) : ℂ), conj κ * (a h1Lperp + a h1perp * I), κ * (a g1T - a f1Tperp * I),
      2 * (a h1 : ℂ);
    κ * (a h1Lperp - a h1perp * I), ((a f1 - a g1L : ℝ) : ℂ), κ ^ 2 * a h1Tperp,
      -(κ * (a g1T + a f1Tperp * I));
    conj κ * (a g1T + a f1Tperp * I), conj κ ^ 2 * a h1Tperp, ((a f1 - a g1L : ℝ) : ℂ),
      -(conj κ * (a h1Lperp - a h1perp * I));
    2 * (a h1 : ℂ), -(conj κ * (a g1T - a f1Tperp * I)), -(κ * (a h1Lperp + a h1perp * I)),
      ((a f1 + a g1L : ℝ) : ℂ)]

/-- The leading-twist quark spin-density matrix of Bacchetta, Boglione, Henneman and Mulders, for
target mass `M`, at transverse parton momentum `kT`, when the eight leading-twist TMDs take the
values `a` at `kT`; in the helicity basis `(Λ, λ) = (+,+), (+,-), (-,+), (-,-)` of target helicity
and quark chirality. The transverse momentum enters as `κ = (k_T^x + i k_T^y) / M`
(`complexMomentum`). The arguments are those of `LeadingTwistProjection.parametrization`, of which
this is the matrix (`LeadingTwistProjection.trace_kronecker_mul_spinDensityMatrix`). The rows and
columns are reordered from the paper's chirality-major order to the target-helicity-major order
above, and `f_{1T}^⊥` has the sign of `LeadingTwistProjection.parametrization`, opposite to the
paper's. -/
def spinDensityMatrix (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  mat a (complexMomentum M kT)

variable (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → ℝ)

local notation "κ" => complexMomentum M kT

/-- The entries of the leading-twist spin-density matrix. -/
lemma spinDensityMatrix_def :
    spinDensityMatrix M kT a =
      !![((a f1 + a g1L : ℝ) : ℂ), conj κ * (a h1Lperp + a h1perp * I),
          κ * (a g1T - a f1Tperp * I), 2 * (a h1 : ℂ);
        κ * (a h1Lperp - a h1perp * I), ((a f1 - a g1L : ℝ) : ℂ), κ ^ 2 * a h1Tperp,
          -(κ * (a g1T + a f1Tperp * I));
        conj κ * (a g1T + a f1Tperp * I), conj κ ^ 2 * a h1Tperp, ((a f1 - a g1L : ℝ) : ℂ),
          -(conj κ * (a h1Lperp - a h1perp * I));
        2 * (a h1 : ℂ), -(conj κ * (a g1T - a f1Tperp * I)), -(κ * (a h1Lperp + a h1perp * I)),
          ((a f1 + a g1L : ℝ) : ℂ)] :=
  (rfl)

/-- The leading-twist spin-density matrix is hermitian. -/
@[simp]
lemma isHermitian_spinDensityMatrix : (spinDensityMatrix M kT a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinDensityMatrix_def, conjTranspose_apply, mul_comm, sub_eq_add_neg]

/-! ### Entries -/

section Entries

/-- The `(++, ++)` entry of the leading-twist spin-density matrix, `f₁ + g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_zero :
    spinDensityMatrix M kT a 0 0 = ((a f1 + a g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(+-, +-)` entry of the leading-twist spin-density matrix, `f₁ - g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_one_one :
    spinDensityMatrix M kT a 1 1 = ((a f1 - a g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(-+, -+)` entry of the leading-twist spin-density matrix, `f₁ - g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_two_two :
    spinDensityMatrix M kT a 2 2 = ((a f1 - a g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(--, --)` entry of the leading-twist spin-density matrix, `f₁ + g_{1L}`. -/
@[simp]
lemma spinDensityMatrix_apply_three_three :
    spinDensityMatrix M kT a 3 3 = ((a f1 + a g1L : ℝ) : ℂ) :=
  (rfl)

/-- The `(++, +-)` entry of the leading-twist spin-density matrix, `κ* (h_{1L}^⊥ + i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_one :
    spinDensityMatrix M kT a 0 1 = conj κ * (a h1Lperp + a h1perp * I) :=
  (rfl)

/-- The `(++, -+)` entry of the leading-twist spin-density matrix, `κ (g_{1T} - i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_two :
    spinDensityMatrix M kT a 0 2 = κ * (a g1T - a f1Tperp * I) :=
  (rfl)

/-- The `(++, --)` entry of the leading-twist spin-density matrix, the double-flip entry `2 h₁`. -/
@[simp]
lemma spinDensityMatrix_apply_zero_three : spinDensityMatrix M kT a 0 3 = 2 * (a h1 : ℂ) :=
  (rfl)

/-- The `(+-, ++)` entry of the leading-twist spin-density matrix, `κ (h_{1L}^⊥ - i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_one_zero :
    spinDensityMatrix M kT a 1 0 = κ * (a h1Lperp - a h1perp * I) :=
  (rfl)

/-- The `(+-, -+)` entry of the leading-twist spin-density matrix, the pretzelosity entry
`κ² h_{1T}^⊥`. -/
@[simp]
lemma spinDensityMatrix_apply_one_two : spinDensityMatrix M kT a 1 2 = κ ^ 2 * a h1Tperp :=
  (rfl)

/-- The `(+-, --)` entry of the leading-twist spin-density matrix, `-κ (g_{1T} + i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_one_three :
    spinDensityMatrix M kT a 1 3 = -(κ * (a g1T + a f1Tperp * I)) :=
  (rfl)

/-- The `(-+, ++)` entry of the leading-twist spin-density matrix, `κ* (g_{1T} + i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_two_zero :
    spinDensityMatrix M kT a 2 0 = conj κ * (a g1T + a f1Tperp * I) :=
  (rfl)

/-- The `(-+, +-)` entry of the leading-twist spin-density matrix, `κ*² h_{1T}^⊥`. -/
@[simp]
lemma spinDensityMatrix_apply_two_one : spinDensityMatrix M kT a 2 1 = conj κ ^ 2 * a h1Tperp :=
  (rfl)

/-- The `(-+, --)` entry of the leading-twist spin-density matrix,
`-κ* (h_{1L}^⊥ - i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_two_three :
    spinDensityMatrix M kT a 2 3 = -(conj κ * (a h1Lperp - a h1perp * I)) :=
  (rfl)

/-- The `(--, ++)` entry of the leading-twist spin-density matrix, the double-flip entry `2 h₁`. -/
@[simp]
lemma spinDensityMatrix_apply_three_zero : spinDensityMatrix M kT a 3 0 = 2 * (a h1 : ℂ) :=
  (rfl)

/-- The `(--, +-)` entry of the leading-twist spin-density matrix, `-κ* (g_{1T} - i f_{1T}^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_three_one :
    spinDensityMatrix M kT a 3 1 = -(conj κ * (a g1T - a f1Tperp * I)) :=
  (rfl)

/-- The `(--, -+)` entry of the leading-twist spin-density matrix, `-κ (h_{1L}^⊥ + i h₁^⊥)`. -/
@[simp]
lemma spinDensityMatrix_apply_three_two :
    spinDensityMatrix M kT a 3 2 = -(κ * (a h1Lperp + a h1perp * I)) :=
  (rfl)

end Entries

/-- At `k_T = 0` only the diagonal and the double-flip entries of the leading-twist spin-density
matrix survive. -/
@[simp]
lemma spinDensityMatrix_zero :
    spinDensityMatrix M 0 a =
      !![((a f1 + a g1L : ℝ) : ℂ), 0, 0, 2 * (a h1 : ℂ);
        0, ((a f1 - a g1L : ℝ) : ℂ), 0, 0;
        0, 0, ((a f1 - a g1L : ℝ) : ℂ), 0;
        2 * (a h1 : ℂ), 0, 0, ((a f1 + a g1L : ℝ) : ℂ)] := by
  simp [spinDensityMatrix_def]

/-! ### The block decomposition -/

section Blocks

/-- The `4 × 2` matrix whose columns `(1, 0, 0, s)` and `(0, -s u, u*, 0)` span the subspace of
the block of sign `s`. -/
private def blockVecs (u : ℂ) (s : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, -(s * u); 0, conj u; (s : ℂ), 0]

/-- The `2 × 2` diagonal block of sign `s` of the spin-density matrix at `κ = r u`. -/
private def block (r s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a f1 + a g1L + s * (2 * a h1) : ℝ) : ℂ),
      (r : ℂ) * ((a g1T - s * a h1Lperp : ℝ) + (-(a f1Tperp + s * a h1perp) : ℝ) * I);
    star ((r : ℂ) * ((a g1T - s * a h1Lperp : ℝ) + (-(a f1Tperp + s * a h1perp) : ℝ) * I)),
      ((a f1 - a g1L - s * (r ^ 2 * a h1Tperp) : ℝ) : ℂ)]

variable (r : ℝ) {u : ℂ}

/-- For a phase `u`, the spin-density matrix at `κ = r u` is half the sum of its two blocks
placed along `blockVecs u 1` and `blockVecs u (-1)`. -/
private lemma mat_eq_smul_sum_block (hu : conj u * u = 1) :
    mat a (r * u) = (1 / 2 : ℝ) • ∑ i : Fin 2,
      blockVecs u (![1, -1] i) * block a r (![1, -1] i) * (blockVecs u (![1, -1] i))ᴴ := by
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hu' : conj u = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  ext i j
  simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [mat, blockVecs, block, hu'] <;>
    field_simp <;> ring

/-- For a phase `u`, compressing the spin-density matrix at `κ = r u` to the subspace of the
block of sign `s = ± 1` gives twice that block. -/
private lemma conjTranspose_blockVecs_mul_mul {s : ℝ} (hu : conj u * u = 1)
    (hs : s = 1 ∨ s = -1) :
    (blockVecs u s)ᴴ * mat a (r * u) * blockVecs u s = (2 : ℝ) • block a r s := by
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hu' : conj u = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  obtain rfl | rfl := hs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mat, blockVecs, block, Fin.sum_univ_four, Matrix.mul_apply, hu'] <;>
    field_simp <;> ring

/-- Positivity of a block, by `Matrix.posSemidef_fin_two_iff`. -/
private lemma posSemidef_block_iff (s : ℝ) :
    (block a r s).PosSemidef ↔
      0 ≤ a f1 + a g1L + s * (2 * a h1) ∧ 0 ≤ a f1 - a g1L - s * (r ^ 2 * a h1Tperp) ∧
        r ^ 2 * ((a g1T - s * a h1Lperp) ^ 2 + (a f1Tperp + s * a h1perp) ^ 2) ≤
          (a f1 + a g1L + s * (2 * a h1)) * (a f1 - a g1L - s * (r ^ 2 * a h1Tperp)) := by
  have hb (x y : ℝ) : ‖(r : ℂ) * (x + y * I)‖ ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) := by
    rw [Complex.sq_norm_mul_add_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [block, ← neg_sq (a f1Tperp + s * a h1perp), ← hb]
  simpa only [Complex.normSq_eq_norm_sq] using Matrix.posSemidef_fin_two_iff _ _ _

/-- Positivity of the spin-density matrix as a function of the complex transverse momentum. -/
private lemma posSemidef_mat_iff (z : ℂ) :
    (mat a z).PosSemidef ↔
      (0 ≤ a f1 + a g1L + 2 * a h1 ∧ 0 ≤ a f1 - a g1L - ‖z‖ ^ 2 * a h1Tperp ∧
        ‖z‖ ^ 2 * ((a g1T - a h1Lperp) ^ 2 + (a f1Tperp + a h1perp) ^ 2) ≤
          (a f1 + a g1L + 2 * a h1) * (a f1 - a g1L - ‖z‖ ^ 2 * a h1Tperp)) ∧
      (0 ≤ a f1 + a g1L - 2 * a h1 ∧ 0 ≤ a f1 - a g1L + ‖z‖ ^ 2 * a h1Tperp ∧
        ‖z‖ ^ 2 * ((a g1T + a h1Lperp) ^ 2 + (a f1Tperp - a h1perp) ^ 2) ≤
          (a f1 + a g1L - 2 * a h1) * (a f1 - a g1L + ‖z‖ ^ 2 * a h1Tperp)) := by
  -- Write `z = ‖z‖ u` with `u` the phase of `z`, and read positivity off the two blocks.
  have hu : conj (exp (arg z * I)) * exp (arg z * I) = 1 := by
    rw [conj_mul', norm_exp_ofReal_mul_I]
    simp
  have key := posSemidef_iff_of_eq_smul_sum_mul_mul_conjTranspose (by norm_num) two_pos
    (mat_eq_smul_sum_block a ‖z‖ hu)
    fun i ↦ conjTranspose_blockVecs_mul_mul a ‖z‖ hu (by fin_cases i <;> simp)
  rw [norm_mul_exp_arg_mul_I] at key
  rw [key, Fin.forall_fin_two, posSemidef_block_iff, posSemidef_block_iff]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, one_mul, neg_one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg]

end Blocks

/-- **Positivity of the leading-twist spin-density matrix.** The matrix is positive semidefinite
exactly when the six scalar inequalities, with `r² = k_T² / M²`,

* `0 ≤ f₁ + g_{1L} + 2 h₁`, `0 ≤ f₁ - g_{1L} - r² h_{1T}^⊥` and
  `r² ((g_{1T} - h_{1L}^⊥)² + (f_{1T}^⊥ + h₁^⊥)²) ≤
    (f₁ + g_{1L} + 2 h₁) (f₁ - g_{1L} - r² h_{1T}^⊥)`, and
* the same three with the signs of `h₁`, `h_{1T}^⊥`, `h_{1L}^⊥` and `h₁^⊥` reversed

hold. Behind them the matrix is the direct sum of two `2 × 2` blocks, on the pairs of vectors
`(1, 0, 0, 1), (0, -u, u*, 0)` and `(1, 0, 0, -1), (0, u, u*, 0)`, where `u` is the phase of
`κ`; the six inequalities are the positivity of those blocks, and are equivalent to the
nonnegativity of the four eigenvalues computed by Bacchetta, Boglione, Henneman and Mulders,
eqs. (23)-(26) there, after `f_{1T}^⊥ ↦ -f_{1T}^⊥`: their Sivers function has the opposite sign to
the one of the parametrization in `EpsilonEridani.Particles.Parton.TMD.Decomposition`. -/
theorem posSemidef_spinDensityMatrix_iff :
    (spinDensityMatrix M kT a).PosSemidef ↔
      (0 ≤ a f1 + a g1L + 2 * a h1 ∧ 0 ≤ a f1 - a g1L - ‖kT‖ ^ 2 / M ^ 2 * a h1Tperp ∧
        ‖kT‖ ^ 2 / M ^ 2 * ((a g1T - a h1Lperp) ^ 2 + (a f1Tperp + a h1perp) ^ 2) ≤
          (a f1 + a g1L + 2 * a h1) * (a f1 - a g1L - ‖kT‖ ^ 2 / M ^ 2 * a h1Tperp)) ∧
      (0 ≤ a f1 + a g1L - 2 * a h1 ∧ 0 ≤ a f1 - a g1L + ‖kT‖ ^ 2 / M ^ 2 * a h1Tperp ∧
        ‖kT‖ ^ 2 / M ^ 2 * ((a g1T + a h1Lperp) ^ 2 + (a f1Tperp - a h1perp) ^ 2) ≤
          (a f1 + a g1L - 2 * a h1) * (a f1 - a g1L + ‖kT‖ ^ 2 / M ^ 2 * a h1Tperp)) := by
  rw [← sq_norm_complexMomentum]
  exact posSemidef_mat_iff a _

/-! ### Bounds on the triple `(f₁, g_{1L}, h₁)` -/

section Triple

variable {M kT a}

/-- **Helicity dominance**, `|g_{1L}| ≤ f₁` at fixed `(x, k_T)`: the pointwise analogue of the
collinear `PDF.SpinDensityC.abs_deltaQ_le_f1`. -/
theorem abs_g1L_le_f1 (hD : (spinDensityMatrix M kT a).PosSemidef) : |a g1L| ≤ a f1 := by
  have h₀ := hD.re_apply_self_nonneg 0
  have h₁ := hD.re_apply_self_nonneg 1
  rw [spinDensityMatrix_apply_zero_zero] at h₀
  rw [spinDensityMatrix_apply_one_one] at h₁
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h₀ h₁
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Positivity of the unpolarised distribution**, `0 ≤ f₁` at fixed `(x, k_T)`: the pointwise
analogue of the collinear `PDF.SpinDensityC.f1_nonneg`. -/
theorem f1_nonneg (hD : (spinDensityMatrix M kT a).PosSemidef) : 0 ≤ a f1 :=
  (abs_nonneg _).trans (abs_g1L_le_f1 hD)

/-- **The Soffer bound** on the transversity distribution, `2 |h₁| ≤ f₁ + g_{1L}`, at fixed
`(x, k_T)`: the pointwise analogue of the collinear `PDF.SpinDensityC.soffer_bound`. -/
theorem soffer_tmd (hD : (spinDensityMatrix M kT a).PosSemidef) :
    2 * |a h1| ≤ a f1 + a g1L := by
  have h := hD.two_mul_norm_apply_le 0 3
  rw [spinDensityMatrix_apply_zero_three, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_three_three] at h
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    RCLike.re_to_complex, Complex.ofReal_re] at h
  linarith

/-- The transversity distribution is dominated by the unpolarised one, `|h₁| ≤ f₁`, at fixed
`(x, k_T)`: the pointwise analogue of the collinear
`PDF.SpinDensityC.norm_transversity_le_f1`. -/
theorem abs_h1_le_f1 (hD : (spinDensityMatrix M kT a).PosSemidef) : |a h1| ≤ a f1 := by
  obtain ⟨hg₁, hg₂⟩ := abs_le.1 (abs_g1L_le_f1 hD)
  linarith [soffer_tmd hD]

end Triple

/-- If the triple `(f₁, g_{1L}, h₁)` satisfies the Soffer bound `2 |h₁| ≤ f₁ + g_{1L}` and
`g_{1L} ≤ f₁`, the conditions under which the collinear helicity-amplitude matrix
`PDF.SpinDensityC.ofCollinear` of the triple exists, then at `k_T = 0` the leading-twist
spin-density matrix is twice that collinear matrix. Both conditions hold when the matrix is
positive semidefinite at some `k_T`, by `soffer_tmd` and `abs_g1L_le_f1`. -/
theorem spinDensityMatrix_zero_eq_two_smul_mat_ofCollinear {a : LeadingTwistTMD → ℝ}
    (hS : 2 * |a h1| ≤ a f1 + a g1L) (hdq : a g1L ≤ a f1) :
    spinDensityMatrix M 0 a = (2 : ℂ) • (PDF.SpinDensityC.ofCollinear (a f1) (a g1L) (a h1)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]) hdq).mat := by
  rw [spinDensityMatrix_zero, PDF.SpinDensityC.mat_ofCollinear]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀]

/-! ### Bounds on the eight distributions -/

section Bounds

variable {M kT a}

/-- **The pretzelosity bound**, `(k_T² / M²) |h_{1T}^⊥| ≤ f₁ - g_{1L}`, that is
`(k_T² / 2M²) |h_{1T}^⊥| ≤ (f₁ - g_{1L}) / 2`. -/
theorem pretzelosity_bound (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ ^ 2 / M ^ 2 * |a h1Tperp| ≤ a f1 - a g1L := by
  obtain ⟨⟨-, h₂, -⟩, ⟨-, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff M kT a).1 hD
  rw [← abs_of_nonneg (show 0 ≤ ‖kT‖ ^ 2 / M ^ 2 by positivity), ← abs_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The bound `|h_{1T}| ≤ f₁` on `h_{1T} = h₁ - (k_T² / 2M²) h_{1T}^⊥`, stated multiplied by `2`:
`|2 h₁ - (k_T² / M²) h_{1T}^⊥| ≤ 2 f₁`. -/
theorem abs_two_mul_h1_sub_sq_norm_div_sq_mul_h1Tperp_le_two_mul_f1
    (hD : (spinDensityMatrix M kT a).PosSemidef) :
    |2 * a h1 - ‖kT‖ ^ 2 / M ^ 2 * a h1Tperp| ≤ 2 * a f1 := by
  obtain ⟨⟨h₁, h₂, -⟩, ⟨h₃, h₄, -⟩⟩ := (posSemidef_spinDensityMatrix_iff M kT a).1 hD
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The two-by-two minor coupling the chiral-even functions `g_{1T}` and `f_{1T}^⊥` to the
diagonal: `(k_T² / M²) (g_{1T}² + f_{1T}^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})`. -/
theorem sq_norm_div_sq_mul_g1T_sq_add_f1Tperp_sq_le
    (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ ^ 2 / M ^ 2 * (a g1T ^ 2 + a f1Tperp ^ 2) ≤ (a f1 + a g1L) * (a f1 - a g1L) := by
  have h := hD.normSq_le 0 2
  rw [spinDensityMatrix_apply_zero_two, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_two_two] at h
  simpa only [RCLike.normSq_to_complex, ← Complex.sq_norm, Complex.sq_norm_mul_sub_mul_I,
    RCLike.re_to_complex, Complex.ofReal_re, sq_norm_complexMomentum] using h

/-- The two-by-two minor coupling the chiral-odd functions `h_{1L}^⊥` and `h₁^⊥` to the
diagonal: `(k_T² / M²) (h_{1L}^⊥² + h₁^⊥²) ≤ (f₁ + g_{1L}) (f₁ - g_{1L})`. -/
theorem sq_norm_div_sq_mul_h1Lperp_sq_add_h1perp_sq_le
    (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ ^ 2 / M ^ 2 * (a h1Lperp ^ 2 + a h1perp ^ 2) ≤ (a f1 + a g1L) * (a f1 - a g1L) := by
  have h := hD.normSq_le 0 1
  rw [spinDensityMatrix_apply_zero_one, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_one_one] at h
  simp only [RCLike.normSq_to_complex, ← Complex.sq_norm, Complex.sq_norm_mul_add_mul_I,
    Complex.norm_conj, RCLike.re_to_complex, Complex.ofReal_re, sq_norm_complexMomentum] at h
  exact h

/-- The off-diagonal entry `κ (g_{1T} - i f_{1T}^⊥)` is bounded by `f₁`: twice its norm is at most
the sum `(f₁ + g_{1L}) + (f₁ - g_{1L}) = 2 f₁` of the two diagonal entries it couples
(`Matrix.PosSemidef.two_mul_norm_apply_le` at `(0, 2)`). -/
private lemma norm_div_mul_norm_g1T_sub_f1Tperp_mul_I_le_f1
    (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * ‖(a g1T : ℂ) - a f1Tperp * I‖ ≤ a f1 := by
  have h := hD.two_mul_norm_apply_le 0 2
  rw [spinDensityMatrix_apply_zero_two, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_two_two, norm_mul, norm_complexMomentum] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  linarith

/-- The off-diagonal entry `κ* (h_{1L}^⊥ + i h₁^⊥)` is bounded by `f₁`: twice its norm is at most
the sum `(f₁ + g_{1L}) + (f₁ - g_{1L}) = 2 f₁` of the two diagonal entries it couples
(`Matrix.PosSemidef.two_mul_norm_apply_le` at `(0, 1)`). -/
private lemma norm_div_mul_norm_h1Lperp_add_h1perp_mul_I_le_f1
    (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * ‖(a h1Lperp : ℂ) + a h1perp * I‖ ≤ a f1 := by
  have h := hD.two_mul_norm_apply_le 0 1
  rw [spinDensityMatrix_apply_zero_one, spinDensityMatrix_apply_zero_zero,
    spinDensityMatrix_apply_one_one, norm_mul, Complex.norm_conj, norm_complexMomentum] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  linarith

/-- **The Sivers bound**, `(|k_T| / |M|) |f_{1T}^⊥| ≤ f₁`. -/
theorem sivers_bound (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * |a f1Tperp| ≤ a f1 :=
  (mul_le_mul_of_nonneg_left
    (by simpa using Complex.abs_im_le_norm ((a g1T : ℂ) - a f1Tperp * I))
    (by positivity)).trans (norm_div_mul_norm_g1T_sub_f1Tperp_mul_I_le_f1 hD)

/-- **The Boer-Mulders bound**, `(|k_T| / |M|) |h₁^⊥| ≤ f₁`. -/
theorem boer_mulders_bound (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * |a h1perp| ≤ a f1 :=
  (mul_le_mul_of_nonneg_left
    (by simpa using Complex.abs_im_le_norm ((a h1Lperp : ℂ) + a h1perp * I))
    (by positivity)).trans (norm_div_mul_norm_h1Lperp_add_h1perp_mul_I_le_f1 hD)

/-- The bound `(|k_T| / |M|) |g_{1T}| ≤ f₁` on the worm-gear function `g_{1T}`. -/
theorem norm_div_mul_abs_g1T_le_f1 (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * |a g1T| ≤ a f1 :=
  (mul_le_mul_of_nonneg_left
    (by simpa using Complex.abs_re_le_norm ((a g1T : ℂ) - a f1Tperp * I))
    (by positivity)).trans (norm_div_mul_norm_g1T_sub_f1Tperp_mul_I_le_f1 hD)

/-- The bound `(|k_T| / |M|) |h_{1L}^⊥| ≤ f₁` on the worm-gear function `h_{1L}^⊥`. -/
theorem norm_div_mul_abs_h1Lperp_le_f1 (hD : (spinDensityMatrix M kT a).PosSemidef) :
    ‖kT‖ / |M| * |a h1Lperp| ≤ a f1 :=
  (mul_le_mul_of_nonneg_left
    (by simpa using Complex.abs_re_le_norm ((a h1Lperp : ℂ) + a h1perp * I))
    (by positivity)).trans (norm_div_mul_norm_h1Lperp_add_h1perp_mul_I_le_f1 hD)

end Bounds

/-- **The Sivers bound is attained.** The values `f₁ = f_{1T}^⊥ = 1`, with the other six
distributions zero, at `k_T = (1, 0)` and `M = 1` give a positive-semidefinite spin-density
matrix with `(|k_T| / |M|) |f_{1T}^⊥| = f₁ ≠ 0`. So positivity does not force the T-odd entries
to vanish, and `sivers_bound` cannot be improved. -/
theorem exists_posSemidef_spinDensityMatrix_norm_div_mul_abs_f1Tperp_eq_f1 :
    ∃ (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → ℝ),
      (spinDensityMatrix M kT a).PosSemidef ∧ a f1 ≠ 0 ∧ ‖kT‖ / |M| * |a f1Tperp| = a f1 :=
  ⟨1, EuclideanSpace.single 0 1, fun | f1 | f1Tperp => 1 | _ => 0,
    (posSemidef_spinDensityMatrix_iff _ _ _).2 (by norm_num), one_ne_zero, by norm_num⟩

end LeadingTwistTMD

/-! ### The matrix of the parametrization -/

namespace LeadingTwistProjection

open LeadingTwistTMD

/-- The matrix of a leading-twist Dirac structure on the two quark chiralities `λ = +, -`, between
good light-cone components: `1` for `γ⁺`, `σ₃` for `γ⁺γ⁵`, and `-(t · σ)` for `iσ^{t+}γ⁵`, the
Clifford contraction `-t^j iσ^{j+}γ⁵` of the chirality-flip matrices `σ_j` of `iσ^{j+}γ⁵`. The
transverse direction `t` enters only the tensor structure. These matrices are posited in the
chirality basis; `LeadingTwistProjection.toMatrix_spinInsertion` of
`EpsilonEridani.Particles.Parton.TMD.SpinDensity` derives them from the gamma matrices. -/
def chiralityMatrix (P : LeadingTwistProjection) (t : Transverse) : Matrix (Fin 2) (Fin 2) ℂ :=
  match P with
  | vector => 1
  | axial => PauliMatrix.pauliMatrix (Sum.inr 2)
  | tensor => -PauliMatrix.vectorMatrix ![t 0, t 1, 0]

/-- The chirality matrix of `γ⁺` is the identity. -/
@[simp]
lemma chiralityMatrix_vector (t : Transverse) : vector.chiralityMatrix t = 1 :=
  (rfl)

/-- The chirality matrix of `γ⁺γ⁵` is `σ₃`. -/
@[simp]
lemma chiralityMatrix_axial (t : Transverse) :
    axial.chiralityMatrix t = PauliMatrix.pauliMatrix (Sum.inr 2) :=
  (rfl)

/-- The chirality matrix of `iσ^{t+}γ⁵` is `-(t · σ)`. -/
@[simp]
lemma chiralityMatrix_tensor (t : Transverse) :
    tensor.chiralityMatrix t = -PauliMatrix.vectorMatrix ![t 0, t 1, 0] :=
  (rfl)

/-- **The leading-twist spin-density matrix is the matrix of the parametrization.** Contracting
`LeadingTwistTMD.spinDensityMatrix` with the hadron spin-density matrix `ρ(S) = ½ (1 + S · σ)`,
`S = (S_T, S_L)` in the helicity basis `Λ = +, -`, and with the chirality matrix of `γ⁺`, `γ⁺γ⁵`
or `iσ^{t+}γ⁵` gives twice the corresponding projection `LeadingTwistProjection.parametrization`
of the correlator, for every spin vector `(S_L, S_T)` and transverse direction `t`. The factor
`2` is the same for the three projections. The entry of the matrix in row `(Λ, λ)` and column
`(Λ', λ')` multiplies `ρ(S)_{ΛΛ'}` and the entry `Γ_{λ'λ}` of the chirality matrix, so the
contraction is the trace against `ρ(S)ᵀ ⊗ Γ`, in the basis `(Λ, λ) ↦ 2 Λ + λ` of
`finProdFinEquiv`. -/
theorem trace_kronecker_mul_spinDensityMatrix (P : LeadingTwistProjection) (M : ℝ)
    (kT : Transverse) (a : LeadingTwistTMD → ℝ) (SL : ℝ) (ST t : Transverse) :
    ((((1 / 2 : ℂ) • (1 + PauliMatrix.vectorMatrix ![ST 0, ST 1, SL]))ᵀ ⊗ₖ P.chiralityMatrix t) *
      (spinDensityMatrix M kT a).submatrix finProdFinEquiv finProdFinEquiv).trace =
      ((2 * P.parametrization M kT a SL ST t : ℝ) : ℂ) := by
  have e₀₀ : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := rfl
  have e₀₁ : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := rfl
  have e₁₀ : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := rfl
  have e₁₁ : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := rfl
  cases P <;> apply Complex.ext <;>
    simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.mul_apply, PauliMatrix.vectorMatrix,
      PauliMatrix.pauliMatrix, e₀₀, e₀₁, e₁₀, e₁₁, complexMomentum_def,
      EuclideanSpace.areaForm_orientation_apply, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, (sq : ∀ z : ℂ, z ^ 2 = z * z),
      -Complex.ofReal_pow] <;>
    ring

end LeadingTwistProjection

/-- A linear functional that vanishes on the chirality matrices is zero. -/
private theorem eq_zero_of_chiralityMatrix {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ}
    (h : ∀ (P : LeadingTwistProjection) t, φ (P.chiralityMatrix t) = 0) : φ = 0 := by
  have h1 := h .tensor (EuclideanSpace.single 0 1)
  have h2 := h .tensor (EuclideanSpace.single 1 1)
  simp only [LeadingTwistProjection.chiralityMatrix_tensor, map_neg, neg_eq_zero,
    PauliMatrix.vectorMatrix, Fin.sum_univ_three] at h1 h2
  refine PauliMatrix.linearMap_ext fun μ => ?_
  rw [LinearMap.zero_apply]
  rcases μ with μ | μ <;> fin_cases μ
  · simpa [PauliMatrix.pauliMatrix_inl_zero_eq_one] using h .vector 0
  · simpa using h1
  · simpa using h2
  · simpa using h .axial 0

/-- **A spin-density matrix is determined by its leading-twist projections**: two matrices on the
product of the target-spin and quark-chirality spaces are equal if their contractions with every
target spin-density matrix and every chirality matrix agree. -/
theorem eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq
    {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ∀ (P : LeadingTwistProjection) (SL : ℝ) (ST t : Transverse),
      ((((1 / 2 : ℂ) • (1 + PauliMatrix.vectorMatrix ![ST 0, ST 1, SL]))ᵀ ⊗ₖ
          P.chiralityMatrix t) * X).trace =
        ((((1 / 2 : ℂ) • (1 + PauliMatrix.vectorMatrix ![ST 0, ST 1, SL]))ᵀ ⊗ₖ
          P.chiralityMatrix t) * Y).trace) : X = Y := by
  rw [← sub_eq_zero]
  let B : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun N M => ((Nᵀ ⊗ₖ M) * (X - Y)).trace)
      (by intros; simp [Matrix.add_kronecker, add_mul]) (by intros; simp [Matrix.smul_kronecker])
      (by intros; simp [Matrix.kronecker_add, add_mul]) (by intros; simp [Matrix.kronecker_smul])
  have hB : B = 0 := by
    refine LinearMap.ext fun N => eq_zero_of_chiralityMatrix fun P t => ?_
    have hP : B.flip (P.chiralityMatrix t) = 0 := PauliMatrix.linearMap_ext_spinDensity fun a => by
      have h := h P (a 2) !₂[a 0, a 1] t
      have ha : ![a 0, a 1, a 2] = a := by ext i; fin_cases i <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha] at h
      simp only [B, LinearMap.zero_apply, LinearMap.flip_apply, LinearMap.mk₂_apply, mul_sub,
        Matrix.trace_sub, h, sub_self]
    exact LinearMap.congr_fun hP N
  ext ⟨i, k⟩ ⟨j, l⟩
  have := LinearMap.congr_fun₂ hB (Matrix.single i j 1) (Matrix.single l k 1)
  simpa [B, Matrix.single_kronecker_single, Matrix.trace_single_mul] using this

end TMD
end Parton
end Particles
end EpsilonEridani
