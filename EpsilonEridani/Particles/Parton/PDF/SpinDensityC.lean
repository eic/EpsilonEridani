/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Positivity

/-!
# The complex forward helicity-amplitude matrix

At fixed flavour, momentum fraction `x` and scale `Q²`, the forward quark-nucleon helicity
amplitudes form a hermitian positive-semidefinite `4 × 4` complex matrix in the helicity basis
`idxPP, idxPM, idxMP, idxMM` of `EpsilonEridani.Particles.Parton.PDF.SpinDensity`. This module
introduces that matrix, `SpinDensityC`, and reads the leading-twist triple off it:

* the unpolarized density `f₁` and the helicity density `Δq` (`SpinDensityC.f1`,
  `SpinDensityC.deltaQ`) are the same combinations of diagonal entries as in the real case, and
  are real because the diagonal of a hermitian matrix is real (`SpinDensityC.ofReal_f1`,
  `SpinDensityC.ofReal_deltaQ`);
* transversity `h₁` (`SpinDensityC.transversity`) is the double-helicity-flip entry, which is a
  complex number in general and is real under time-reversal invariance
  (`SpinDensityC.IsTimeReversalInvariant.im_transversity`) and under parity invariance
  (`SpinDensityC.IsParityInvariant.im_transversity`).

Conversely, every triple obeying the Soffer bound `2 ‖h₁‖ ≤ f₁ + Δq` and `Δq ≤ f₁` is the triple
of a `SpinDensityC`: `SpinDensityC.ofCollinear` builds a matrix with that triple, zero off the
diagonal except at the corner `(idxPP, idxMM)` and its conjugate, and
`SpinDensityC.f1_ofCollinear`, `SpinDensityC.deltaQ_ofCollinear` and
`SpinDensityC.transversity_ofCollinear` read the triple back; the two inequalities are also
necessary, so they characterize the realizable triples
(`SpinDensityC.exists_spinDensityC_iff`). The triple does not determine the matrix, whose other
off-diagonal entries it leaves free. `ofCollinear` is parity and time-reversal
invariant exactly when its transversity is real (`SpinDensityC.isParityInvariant_ofCollinear_iff`,
`SpinDensityC.isTimeReversalInvariant_ofCollinear_iff`).

The same matrix also serves as the fragmentation helicity matrix, read with the produced hadron
in place of the nucleon and the momentum fraction `z` in place of `x`;
`EpsilonEridani.Particles.Fragmentation.Positivity` reads the leading-twist fragmentation
functions off it in the same way.

Time reversal is antiunitary, and in the helicity basis it acts on the forward amplitudes by
complex conjugation, so `SpinDensityC.IsTimeReversalInvariant` says that the matrix is fixed by
entrywise conjugation. For a hermitian matrix this is the same as being symmetric
(`SpinDensityC.isTimeReversalInvariant_iff_isSymm`). Every helicity-amplitude matrix has a real
part `SpinDensityC.re`, a real `SpinDensity` with the same `f₁` and `Δq` and with the real part of
`h₁`. The real `SpinDensity` is exactly the time-reversal-invariant case: `SpinDensityC.re` and
`SpinDensity.toSpinDensityC` are mutually inverse on it and package into
`SpinDensityC.timeReversalInvariantEquiv`. The specialisation is proper: the rank-one matrix
`SpinDensityC.sofferSaturating` has transversity `i` (`SpinDensityC.transversity_sofferSaturating`),
so it is not time-reversal invariant (`SpinDensityC.not_isTimeReversalInvariant_sofferSaturating`),
and it saturates the Soffer bound
(`SpinDensityC.two_mul_norm_transversity_eq_f1_add_deltaQ_sofferSaturating`).

Parity, `SpinDensityC.IsParityInvariant`, is stated on the entries that angular-momentum
conservation allows in the forward direction, and is exactly parity invariance of the real part
together with reality of transversity (`SpinDensityC.isParityInvariant_iff`); it descends to the
real part (`SpinDensityC.IsParityInvariant.re`) and corresponds exactly to the real
`IsParityInvariant` under the specialisation (`SpinDensity.isParityInvariant_toSpinDensityC_iff`).

Positivity of `f₁` and helicity dominance `|Δq| ≤ f₁` (`SpinDensityC.f1_nonneg`,
`SpinDensityC.abs_deltaQ_le_f1`, the real statements applied to the real part) and the Soffer
bound `2 ‖h₁‖ ≤ f₁ + Δq` (`SpinDensityC.soffer_bound`) with its consequence `‖h₁‖ ≤ f₁`
(`SpinDensityC.norm_transversity_le_f1`) use positive semidefiniteness and nothing else: neither
parity nor time reversal. The last is not the real `abs_h1_le_f1` applied to the real part, which
only bounds the real part of `h₁`. The entrywise content of the Soffer bound,
`SpinDensityC.two_mul_norm_transversity_le_diag`, is `Matrix.PosSemidef.two_mul_norm_apply_le`,
whose real specialisation `Matrix.PosSemidef.two_mul_abs_apply_le` is the inequality behind the
real `two_mul_abs_h1_le_diag`.

As in `EpsilonEridani.Particles.Parton.PDF.Positivity`, every statement here is at fixed
`(x, Q²)` and per flavour.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*,
  Nucl. Phys. B **375** (1992) 527.
* J. Soffer, *Positivity constraints for spin-dependent parton distributions*,
  Phys. Rev. Lett. **74** (1995) 1292 (arXiv:hep-ph/9409254).
* V. Barone, A. Drago and P. G. Ratcliffe, *Transverse polarisation of quarks in hadrons*,
  Phys. Rept. **359** (2002) 1 (arXiv:hep-ph/0104283), §3.
-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Matrix ComplexConjugate
open scoped ComplexOrder

/-- The leading-twist quark-nucleon forward helicity-amplitude matrix at one flavour, one
momentum fraction `x` and one scale `Q²`, as a complex matrix in the helicity basis
`idxPP, idxPM, idxMP, idxMM` of `SpinDensity`.

The same matrix serves as the fragmentation helicity matrix, with the produced hadron in place
of the nucleon and the momentum fraction `z` in place of `x`
(`EpsilonEridani.Particles.Fragmentation.Positivity`).

As for the real `SpinDensity`, positive semidefiniteness (the probability interpretation of the
amplitudes) is the only field beyond the matrix itself. No discrete symmetry is assumed:
parity and time reversal are the separate predicates `SpinDensityC.IsParityInvariant` and
`SpinDensityC.IsTimeReversalInvariant`. -/
@[ext]
structure SpinDensityC where
  /-- The matrix of forward quark-nucleon helicity amplitudes, in the basis
  `idxPP, idxPM, idxMP, idxMM`. -/
  mat : Matrix (Fin 4) (Fin 4) ℂ
  /-- Positive semidefiniteness, i.e. the probability interpretation of the amplitudes. -/
  posSemidef : mat.PosSemidef

namespace SpinDensityC

variable (ρ : SpinDensityC)

/-- The diagonal entries of the helicity-amplitude matrix are real: they are number densities. -/
@[simp]
lemma coe_re_mat_apply_self (i : Fin 4) : ((ρ.mat i i).re : ℂ) = ρ.mat i i := by
  simpa using ρ.posSemidef.1.coe_re_apply_self i

/-- The helicity-amplitude matrix is hermitian: conjugating an entry gives the transposed
entry. -/
@[simp]
lemma conj_mat_apply (i j : Fin 4) : conj (ρ.mat i j) = ρ.mat j i := by
  simpa using ρ.posSemidef.1.apply j i

/-- The real spin-density matrix of a helicity-amplitude matrix: its entrywise real part, which
is positive semidefinite (`Matrix.PosSemidef.map_rclikeRe`). On time-reversal-invariant matrices
it is the inverse of `SpinDensity.toSpinDensityC` (`timeReversalInvariantEquiv`). -/
def re : SpinDensity where
  mat := ρ.mat.map Complex.re
  -- `Matrix.PosSemidef.map_rclikeRe` is stated with `RCLike.re`, which on `ℂ` is `Complex.re` by
  -- definition (`RCLike.re_to_complex`).
  posSemidef := ρ.posSemidef.map_rclikeRe

@[simp]
lemma mat_re : ρ.re.mat = ρ.mat.map Complex.re := (rfl)

/-- The entries of the real part are the real parts of the entries. -/
lemma mat_re_apply (i j : Fin 4) : ρ.re.mat i j = (ρ.mat i j).re := (rfl)

/-- The unpolarized leading-twist density `f₁`, the helicity average of the diagonal number
densities. At fixed `(x, Q²)`. -/
def f1 : ℝ := PDF.f1 ρ.re

/-- The quark helicity density `Δq`, the helicity-weighted average of the diagonal number
densities. At fixed `(x, Q²)`. This is the density called `g1` for the real `SpinDensity`. -/
def deltaQ : ℝ := PDF.g1 ρ.re

/-- Transversity `h₁` in the Jaffe-Ji normalisation, the double-helicity-flip entry of the
helicity-amplitude matrix. At fixed `(x, Q²)`. It is complex in general, and real under
time-reversal invariance (`IsTimeReversalInvariant.im_transversity`). -/
def transversity : ℂ := ρ.mat idxPP idxMM

/-- Defining expression for `f1`. -/
lemma f1_def :
    ρ.f1 = ((ρ.mat idxPP idxPP).re + (ρ.mat idxPM idxPM).re + (ρ.mat idxMP idxMP).re
      + (ρ.mat idxMM idxMM).re) / 2 := by
  simp only [f1, PDF.f1_def, mat_re_apply]

/-- Defining expression for `deltaQ`. -/
lemma deltaQ_def :
    ρ.deltaQ = ((ρ.mat idxPP idxPP).re - (ρ.mat idxPM idxPM).re - (ρ.mat idxMP idxMP).re
      + (ρ.mat idxMM idxMM).re) / 2 := by
  simp only [deltaQ, PDF.g1_def, mat_re_apply]

/-- Defining expression for `transversity`. -/
lemma transversity_def : ρ.transversity = ρ.mat idxPP idxMM := (rfl)

/-- `f₁` is real: the helicity average of the complex diagonal entries is the real number
`f1`. -/
lemma ofReal_f1 :
    (ρ.f1 : ℂ) = (ρ.mat idxPP idxPP + ρ.mat idxPM idxPM + ρ.mat idxMP idxMP
      + ρ.mat idxMM idxMM) / 2 := by
  simp [f1_def]

/-- `Δq` is real: the helicity-weighted average of the complex diagonal entries is the real
number `deltaQ`. -/
lemma ofReal_deltaQ :
    (ρ.deltaQ : ℂ) = (ρ.mat idxPP idxPP - ρ.mat idxPM idxPM - ρ.mat idxMP idxMP
      + ρ.mat idxMM idxMM) / 2 := by
  simp [deltaQ_def]

/-- The real part is compatible with `f₁`. -/
@[simp]
lemma f1_re : PDF.f1 ρ.re = ρ.f1 := (rfl)

/-- The real part is compatible with `Δq`, which is `g1` for the real `SpinDensity`. -/
@[simp]
lemma g1_re : PDF.g1 ρ.re = ρ.deltaQ := (rfl)

/-- The real part is compatible with transversity: the real `h1` is the real part of the
double-flip entry. -/
@[simp]
lemma h1_re : PDF.h1 ρ.re = ρ.transversity.re := by
  simp only [PDF.h1_def, mat_re_apply, transversity_def]

/-- When transversity is real, it is the real `h1` of the real part. This applies under parity
invariance (`IsParityInvariant.im_transversity`) and under time-reversal invariance
(`IsTimeReversalInvariant.im_transversity`). -/
lemma ofReal_h1_re (h : ρ.transversity.im = 0) : (PDF.h1 ρ.re : ℂ) = ρ.transversity :=
  Complex.ext (by simp) (by simp [h])

/-- `f₁ + Δq` is the sum of the two aligned diagonal entries of the helicity-amplitude matrix.
This is the combination the Soffer bound constrains. -/
lemma f1_add_deltaQ : ρ.f1 + ρ.deltaQ = (ρ.mat idxPP idxPP).re + (ρ.mat idxMM idxMM).re := by
  rw [← f1_re, ← g1_re, PDF.f1_add_g1, mat_re_apply, mat_re_apply]

/-- `f₁ - Δq` is the sum of the two anti-aligned diagonal entries of the helicity-amplitude
matrix. -/
lemma f1_sub_deltaQ : ρ.f1 - ρ.deltaQ = (ρ.mat idxPM idxPM).re + (ρ.mat idxMP idxMP).re := by
  rw [← f1_re, ← g1_re, PDF.f1_sub_g1, mat_re_apply, mat_re_apply]

/-- **Unpolarized positivity.** `f₁` is nonnegative at fixed `(x, Q²)`, from positive
semidefiniteness alone. This is `PDF.f1_nonneg` for the real part. -/
theorem f1_nonneg : 0 ≤ ρ.f1 :=
  PDF.f1_nonneg ρ.re

/-- **Helicity dominance.** `|Δq| ≤ f₁` at fixed `(x, Q²)`, from positive semidefiniteness
alone. This is `PDF.abs_g1_le_f1` for the real part. -/
theorem abs_deltaQ_le_f1 : |ρ.deltaQ| ≤ ρ.f1 :=
  PDF.abs_g1_le_f1 ρ.re

/-- The positive-semidefiniteness content of the Soffer bound, with the norm of the complex
double-helicity-flip entry in place of an absolute value. This is
`Matrix.PosSemidef.two_mul_norm_apply_le` at the indices `idxPP`, `idxMM`; for a real matrix it
is `two_mul_abs_h1_le_diag`, through `Matrix.PosSemidef.two_mul_abs_apply_le`. -/
theorem two_mul_norm_transversity_le_diag :
    2 * ‖ρ.transversity‖ ≤ (ρ.mat idxPP idxPP).re + (ρ.mat idxMM idxMM).re :=
  ρ.posSemidef.two_mul_norm_apply_le idxPP idxMM

/-- **The Soffer bound for the complex helicity-amplitude matrix.** `2 ‖h₁‖ ≤ f₁ + Δq` at fixed
`(x, Q²)`, from positive semidefiniteness alone; it uses neither parity nor time-reversal
invariance.

J. Soffer, Phys. Rev. Lett. **74** (1995) 1292 (arXiv:hep-ph/9409254). -/
theorem soffer_bound : 2 * ‖ρ.transversity‖ ≤ ρ.f1 + ρ.deltaQ := by
  rw [f1_add_deltaQ]
  exact ρ.two_mul_norm_transversity_le_diag

/-- The weaker transversity bound `‖h₁‖ ≤ f₁`, from the Soffer bound and helicity dominance. This
is the complex analogue of `PDF.abs_h1_le_f1`; that lemma applied to the real part only gives the
weaker `|re h₁| ≤ f₁`. -/
theorem norm_transversity_le_f1 : ‖ρ.transversity‖ ≤ ρ.f1 := by
  linarith [ρ.soffer_bound, ρ.abs_deltaQ_le_f1, le_abs_self ρ.deltaQ]

/-- A helicity-amplitude matrix with vanishing unpolarized density has vanishing helicity
density, by helicity dominance: the real-side `PDF.g1_eq_zero_of_f1_eq_zero` for the real
part. -/
lemma deltaQ_eq_zero_of_f1_eq_zero (h : ρ.f1 = 0) : ρ.deltaQ = 0 :=
  PDF.g1_eq_zero_of_f1_eq_zero ρ.re h

/-- A helicity-amplitude matrix with vanishing unpolarized density has vanishing transversity,
by `norm_transversity_le_f1`. -/
lemma transversity_eq_zero_of_f1_eq_zero (h : ρ.f1 = 0) : ρ.transversity = 0 :=
  norm_le_zero_iff.mp (h ▸ ρ.norm_transversity_le_f1)

/-! ### Construction from the leading-twist triple -/

/-- **A helicity-amplitude matrix with a given leading-twist triple.** For an unpolarized density
`f1`, a helicity density `deltaQ` and a complex transversity `h1` with
`2 ‖h1‖ ≤ f1 + deltaQ` and `deltaQ ≤ f1`, the matrix with diagonal
`((f1 + deltaQ) / 2, (f1 - deltaQ) / 2, (f1 - deltaQ) / 2, (f1 + deltaQ) / 2)` in the basis
`idxPP, idxPM, idxMP, idxMM`, entries `h1` at `(idxPP, idxMM)` and `conj h1` at
`(idxMM, idxPP)`, and zeros elsewhere. Its triple is `(f1, deltaQ, h1)` (`f1_ofCollinear`,
`deltaQ_ofCollinear`, `transversity_ofCollinear`), and the two inequalities are exactly the
conditions for a triple to be that of a `SpinDensityC` (`exists_spinDensityC_iff`, the converse
bounds being `soffer_bound` and `abs_deltaQ_le_f1`). The triple does not determine the matrix:
the other off-diagonal entries are left free in general and are zero here. -/
def ofCollinear (f1 deltaQ : ℝ) (h1 : ℂ) (hS : 2 * ‖h1‖ ≤ f1 + deltaQ) (hdq : deltaQ ≤ f1) :
    SpinDensityC where
  mat := !![((f1 + deltaQ) / 2 : ℝ), 0, 0, h1;
    0, ((f1 - deltaQ) / 2 : ℝ), 0, 0;
    0, 0, ((f1 - deltaQ) / 2 : ℝ), 0;
    conj h1, 0, 0, ((f1 + deltaQ) / 2 : ℝ)]
  posSemidef := by
    -- The matrix is the non-negative diagonal `(a - ‖h1‖, b, b, a - ‖h1‖)`, with
    -- `a = (f1 + deltaQ) / 2` and `b = (f1 - deltaQ) / 2`, plus `‖h1‖ v vᴴ` for
    -- `v = (1, 0, 0, conj u)`, where `u = exp (i arg h1)` is the phase of `h1`.
    set u := Complex.exp (h1.arg * Complex.I)
    have hu : conj u * u = 1 := by
      rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
      simp
    have hH : (‖h1‖ : ℂ) * u = h1 := Complex.norm_mul_exp_arg_mul_I h1
    have hHc : (‖h1‖ : ℂ) * conj u = conj h1 := by simpa using congrArg conj hH
    have key : (!![((f1 + deltaQ) / 2 : ℝ), 0, 0, h1;
        0, ((f1 - deltaQ) / 2 : ℝ), 0, 0;
        0, 0, ((f1 - deltaQ) / 2 : ℝ), 0;
        conj h1, 0, 0, ((f1 + deltaQ) / 2 : ℝ)] : Matrix (Fin 4) (Fin 4) ℂ) =
        diagonal (fun j => ((![(f1 + deltaQ) / 2 - ‖h1‖, (f1 - deltaQ) / 2, (f1 - deltaQ) / 2,
          (f1 + deltaQ) / 2 - ‖h1‖] j : ℝ) : ℂ)) +
        (‖h1‖ : ℂ) • vecMulVec ![1, 0, 0, conj u] (star ![1, 0, 0, conj u]) := by
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, diagonal_apply]
      fin_cases i <;> fin_cases j <;> simp [hH, hHc, hu]
    rw [key]
    refine .add ((posSemidef_diagonal_iff).2 fun j => ?_)
      ((posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.2 (norm_nonneg h1)))
    rw [Complex.zero_le_real]
    fin_cases j <;> simp <;> linarith

section ofCollinear

variable {f1 deltaQ : ℝ} {h1 : ℂ} (hS : 2 * ‖h1‖ ≤ f1 + deltaQ) (hdq : deltaQ ≤ f1)

@[simp]
lemma mat_ofCollinear :
    (ofCollinear f1 deltaQ h1 hS hdq).mat =
      (!![((f1 + deltaQ) / 2 : ℝ), 0, 0, h1;
        0, ((f1 - deltaQ) / 2 : ℝ), 0, 0;
        0, 0, ((f1 - deltaQ) / 2 : ℝ), 0;
        conj h1, 0, 0, ((f1 + deltaQ) / 2 : ℝ)] : Matrix (Fin 4) (Fin 4) ℂ) :=
  (rfl)

/-- The unpolarized density of `ofCollinear f1 deltaQ h1` is `f1`. -/
@[simp]
lemma f1_ofCollinear : (ofCollinear f1 deltaQ h1 hS hdq).f1 = f1 := by
  simp only [f1_def, mat_ofCollinear, idxPP, idxPM, idxMP, idxMM, Matrix.of_apply,
    Matrix.cons_val, Complex.ofReal_re]
  ring

/-- The helicity density of `ofCollinear f1 deltaQ h1` is `deltaQ`. -/
@[simp]
lemma deltaQ_ofCollinear : (ofCollinear f1 deltaQ h1 hS hdq).deltaQ = deltaQ := by
  simp only [deltaQ_def, mat_ofCollinear, idxPP, idxPM, idxMP, idxMM, Matrix.of_apply,
    Matrix.cons_val, Complex.ofReal_re]
  ring

/-- The transversity of `ofCollinear f1 deltaQ h1` is `h1`. -/
@[simp]
lemma transversity_ofCollinear : (ofCollinear f1 deltaQ h1 hS hdq).transversity = h1 := by
  simp [transversity_def, idxPP, idxMM]

end ofCollinear

/-- **Realizability of the leading-twist triple.** A triple `(f1, deltaQ, h1)` is the
leading-twist triple of a `SpinDensityC` exactly when `2 ‖h1‖ ≤ f1 + deltaQ` and
`deltaQ ≤ f1`: the two inequalities are necessary by `soffer_bound` and `abs_deltaQ_le_f1`, and
`ofCollinear` builds a matrix from any triple obeying them. -/
theorem exists_spinDensityC_iff {f1 deltaQ : ℝ} {h1 : ℂ} :
    (∃ ρ : SpinDensityC, ρ.f1 = f1 ∧ ρ.deltaQ = deltaQ ∧ ρ.transversity = h1) ↔
      2 * ‖h1‖ ≤ f1 + deltaQ ∧ deltaQ ≤ f1 := by
  constructor
  · rintro ⟨ρ, rfl, rfl, rfl⟩
    exact ⟨ρ.soffer_bound, (abs_le.mp ρ.abs_deltaQ_le_f1).2⟩
  · rintro ⟨hS, hdq⟩
    exact ⟨ofCollinear f1 deltaQ h1 hS hdq, f1_ofCollinear hS hdq, deltaQ_ofCollinear hS hdq,
      transversity_ofCollinear hS hdq⟩

/-! ### Parity -/

/-- Parity invariance of the helicity-amplitude matrix on the entries that angular-momentum
conservation allows in the forward direction, those with `Λ - λ = Λ' - λ'`. Parity relates
`A_{Λλ,Λ'λ'}` to `A_{-Λ-λ,-Λ'-λ'}` up to the phase `(-1)^{(Λ-λ)-(Λ'-λ')}`, which is `1` on these
entries, so on them it says `A_{Λλ,Λ'λ'} = A_{-Λ-λ,-Λ'-λ'}`: the two aligned diagonal
entries are equal, the two anti-aligned diagonal entries are equal, and the two
double-helicity-flip entries are equal. The entries forbidden in the forward direction are not
constrained. As for the real `SpinDensity`, this is a hypothesis to be
supplied, not a field, because the Soffer bound does not need it.

On a real matrix the double-flip relation is automatic, and this is the real `IsParityInvariant`
(`SpinDensity.isParityInvariant_toSpinDensityC_iff`). On a complex one it makes transversity
real (`IsParityInvariant.im_transversity`). -/
def IsParityInvariant : Prop :=
  ρ.mat idxMM idxMM = ρ.mat idxPP idxPP ∧ ρ.mat idxMP idxMP = ρ.mat idxPM idxPM ∧
    ρ.mat idxMM idxPP = ρ.mat idxPP idxMM

/-- Parity invariance descends to the real part, with no time-reversal assumption. The converse
holds under reality of transversity (`isParityInvariant_iff`). -/
lemma IsParityInvariant.re {ρ : SpinDensityC} (h : ρ.IsParityInvariant) :
    PDF.IsParityInvariant ρ.re := by
  -- The two real diagonal equations are the real parts of the complex ones.
  simp only [PDF.IsParityInvariant, mat_re_apply, h.1, h.2.1, and_self]

/-- Under parity invariance `f₁` reduces to the single-nucleon-helicity expression
`q_{+/+} + q_{−/+}`. -/
lemma f1_eq_of_parityInvariant (h : ρ.IsParityInvariant) :
    ρ.f1 = (ρ.mat idxPP idxPP).re + (ρ.mat idxPM idxPM).re := by
  rw [← f1_re, PDF.f1_eq_of_parityInvariant ρ.re h.re, mat_re_apply, mat_re_apply]

/-- Under parity invariance `Δq` reduces to the single-nucleon-helicity expression
`q_{+/+} - q_{−/+}`. -/
lemma deltaQ_eq_of_parityInvariant (h : ρ.IsParityInvariant) :
    ρ.deltaQ = (ρ.mat idxPP idxPP).re - (ρ.mat idxPM idxPM).re := by
  rw [← g1_re, PDF.g1_eq_of_parityInvariant ρ.re h.re, mat_re_apply, mat_re_apply]

/-- Under parity invariance transversity is real. -/
lemma IsParityInvariant.im_transversity {ρ : SpinDensityC} (h : ρ.IsParityInvariant) :
    ρ.transversity.im = 0 := by
  -- Parity identifies the double-flip entry with its transpose, hermiticity with its conjugate.
  have hconj := ρ.conj_mat_apply idxMM idxPP
  rw [h.2.2] at hconj
  exact Complex.conj_eq_iff_im.mp hconj

/-- Parity invariance is exactly parity invariance of the real part together with reality of
transversity, with no hypothesis beyond positive semidefiniteness. -/
lemma isParityInvariant_iff :
    ρ.IsParityInvariant ↔ PDF.IsParityInvariant ρ.re ∧ ρ.transversity.im = 0 := by
  refine ⟨fun h => ⟨h.re, h.im_transversity⟩, ?_⟩
  rintro ⟨hp, him⟩
  -- The two diagonal equations lift because the diagonal of a hermitian matrix is real.
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg ((↑) : ℝ → ℂ) hp.1
  · simpa using congrArg ((↑) : ℝ → ℂ) hp.2
  · -- Hermiticity identifies the double-flip entry with the conjugate of transversity.
    rw [← ρ.conj_mat_apply, ← transversity_def]
    exact Complex.conj_eq_iff_im.mpr him

/-! ### Time reversal and the real specialisation -/

/-- Time-reversal invariance of the helicity-amplitude matrix. Time reversal is antiunitary and,
with the standard phase conventions for the helicity states, acts on the forward amplitudes in
the helicity basis by complex conjugation, so invariance says that the matrix equals its entrywise
complex conjugate. Under it the double-flip entry is real
and the matrix is the complex matrix of its real part
(`IsTimeReversalInvariant.toSpinDensityC_re`). -/
def IsTimeReversalInvariant : Prop :=
  ρ.mat.map (starRingEnd ℂ) = ρ.mat

/-- Time-reversal invariance says exactly that every entry of the matrix is real. -/
lemma isTimeReversalInvariant_iff_forall_im_eq_zero :
    ρ.IsTimeReversalInvariant ↔ ∀ i j, (ρ.mat i j).im = 0 := by
  simp only [IsTimeReversalInvariant, ← Matrix.ext_iff, map_apply, Complex.conj_eq_iff_im]

/-- For the hermitian helicity-amplitude matrix, time-reversal invariance is the same as
symmetry of the matrix. -/
lemma isTimeReversalInvariant_iff_isSymm :
    ρ.IsTimeReversalInvariant ↔ ρ.mat.IsSymm := by
  simp only [IsTimeReversalInvariant, IsSymm, ← Matrix.ext_iff, map_apply, transpose_apply,
    conj_mat_apply]

/-- Under time-reversal invariance transversity is real. -/
lemma IsTimeReversalInvariant.im_transversity {ρ : SpinDensityC}
    (h : ρ.IsTimeReversalInvariant) : ρ.transversity.im = 0 :=
  (ρ.isTimeReversalInvariant_iff_forall_im_eq_zero.mp h) idxPP idxMM

/-- A time-reversal-invariant matrix is the image of its real part under `ℝ → ℂ`. -/
lemma IsTimeReversalInvariant.map_re_map_ofReal {ρ : SpinDensityC}
    (h : ρ.IsTimeReversalInvariant) : (ρ.mat.map Complex.re).map ((↑) : ℝ → ℂ) = ρ.mat := by
  ext i j
  simp [Complex.ext_iff, (ρ.isTimeReversalInvariant_iff_forall_im_eq_zero.mp h) i j]

end SpinDensityC

namespace SpinDensity

/-- The complex helicity-amplitude matrix of a real spin-density matrix, obtained by the
coercion `ℝ → ℂ`. It is time-reversal invariant (`isTimeReversalInvariant_toSpinDensityC`). -/
def toSpinDensityC (ρ : SpinDensity) : SpinDensityC where
  mat := ρ.mat.map ((↑) : ℝ → ℂ)
  -- `Matrix.posSemidef_map_ofReal_iff` is stated with the `RCLike` coercion `algebraMap ℝ 𝕜`,
  -- which on `ℂ` is `Complex.ofReal` by definition (`Complex.coe_algebraMap`).
  posSemidef := (Matrix.posSemidef_map_ofReal_iff (𝕜 := ℂ)).mpr ρ.posSemidef

variable (ρ : SpinDensity)

@[simp]
lemma mat_toSpinDensityC : ρ.toSpinDensityC.mat = ρ.mat.map ((↑) : ℝ → ℂ) := (rfl)

/-- The complex matrix of a real spin-density matrix is time-reversal invariant. -/
@[simp]
lemma isTimeReversalInvariant_toSpinDensityC : ρ.toSpinDensityC.IsTimeReversalInvariant := by
  simp [SpinDensityC.isTimeReversalInvariant_iff_forall_im_eq_zero]

/-- The complex matrix of a real spin-density matrix has the same `f₁`. -/
@[simp]
lemma f1_toSpinDensityC : ρ.toSpinDensityC.f1 = PDF.f1 ρ := by
  simp [SpinDensityC.f1_def, PDF.f1_def]

/-- The complex matrix of a real spin-density matrix has `Δq` equal to the real `g1`. -/
@[simp]
lemma deltaQ_toSpinDensityC : ρ.toSpinDensityC.deltaQ = PDF.g1 ρ := by
  simp [SpinDensityC.deltaQ_def, PDF.g1_def]

/-- The transversity of the complex matrix of a real spin-density matrix is the real `h1`. -/
@[simp]
lemma transversity_toSpinDensityC : ρ.toSpinDensityC.transversity = (PDF.h1 ρ : ℂ) := by
  simp [SpinDensityC.transversity_def, PDF.h1_def]

/-- The real part of the complex matrix of a real spin-density matrix is the original matrix. -/
@[simp]
lemma re_toSpinDensityC : ρ.toSpinDensityC.re = ρ := by
  ext i j
  simp

/-- Parity invariance of a real spin-density matrix is parity invariance of its complex matrix: the
double-flip relation of the complex predicate holds automatically, because the transversity of
the complex matrix is real (`SpinDensityC.isParityInvariant_iff`). -/
@[simp]
lemma isParityInvariant_toSpinDensityC_iff :
    ρ.toSpinDensityC.IsParityInvariant ↔ PDF.IsParityInvariant ρ := by
  simp [SpinDensityC.isParityInvariant_iff]

end SpinDensity

namespace SpinDensityC

/-- A time-reversal-invariant helicity-amplitude matrix is the complex matrix of its real
part. -/
lemma IsTimeReversalInvariant.toSpinDensityC_re {ρ : SpinDensityC}
    (h : ρ.IsTimeReversalInvariant) :
    ρ.re.toSpinDensityC = ρ := by
  ext : 1
  exact h.map_re_map_ofReal

/-- **The real spin-density matrix is the time-reversal-invariant complex one.** Taking the real
part and coercing back are inverse bijections between the time-reversal-invariant complex
helicity-amplitude matrices and the real spin-density matrices. -/
@[simps]
def timeReversalInvariantEquiv : {ρ : SpinDensityC // ρ.IsTimeReversalInvariant} ≃ SpinDensity where
  toFun ρ := ρ.val.re
  invFun ρ := ⟨ρ.toSpinDensityC, ρ.isTimeReversalInvariant_toSpinDensityC⟩
  left_inv ρ := Subtype.ext (ρ.property.toSpinDensityC_re)
  right_inv ρ := ρ.re_toSpinDensityC

/-! ### Discrete symmetries of `ofCollinear` -/

section ofCollinear

variable {f1 deltaQ : ℝ} {h1 : ℂ} (hS : 2 * ‖h1‖ ≤ f1 + deltaQ) (hdq : deltaQ ≤ f1)

/-- `ofCollinear f1 deltaQ h1` is parity invariant exactly when its transversity `h1` is real:
its diagonal already has the parity pattern, so only the double-flip condition `conj h1 = h1` is
left. -/
@[simp]
lemma isParityInvariant_ofCollinear_iff :
    (ofCollinear f1 deltaQ h1 hS hdq).IsParityInvariant ↔ h1.im = 0 := by
  simp [IsParityInvariant, idxPP, idxPM, idxMP, idxMM, Complex.conj_eq_iff_im]

/-- `ofCollinear f1 deltaQ h1` is time-reversal invariant exactly when its transversity `h1` is
real: its other entries are real by construction. -/
@[simp]
lemma isTimeReversalInvariant_ofCollinear_iff :
    (ofCollinear f1 deltaQ h1 hS hdq).IsTimeReversalInvariant ↔ h1.im = 0 := by
  rw [isTimeReversalInvariant_iff_forall_im_eq_zero]
  refine ⟨fun h => by simpa [idxPP, idxMM] using h idxPP idxMM, fun h i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h]

end ofCollinear

/-- The helicity-amplitude matrix `ofCollinear 1 1 i`, the rank-one `v vᴴ` with
`v = (1, 0, 0, -i)`. Its transversity is `i` (`transversity_sofferSaturating`), so it is not
time-reversal invariant (`not_isTimeReversalInvariant_sofferSaturating`), and it saturates the
Soffer bound (`two_mul_norm_transversity_eq_f1_add_deltaQ_sofferSaturating`). -/
def sofferSaturating : SpinDensityC :=
  ofCollinear 1 1 Complex.I (by norm_num) le_rfl

/-- `sofferSaturating` is `ofCollinear 1 1 i`, the helicity-amplitude matrix of the saturating
triple `(1, 1, i)`. Deliberately not a `@[simp]` lemma: `f1_sofferSaturating`,
`deltaQ_sofferSaturating` and `transversity_sofferSaturating` are the simp interface, and with
this lemma in the simp set as well, `simp` could prove each of them from the `*_ofCollinear`
lemmas, which `simpNF` rejects as duplication. Use it explicitly to unfold `sofferSaturating`
to its `ofCollinear` body. -/
lemma sofferSaturating_def :
    sofferSaturating = ofCollinear 1 1 Complex.I (by norm_num) le_rfl :=
  (rfl)

/-- The transversity of `sofferSaturating` is `i`, which is not real. -/
@[simp]
lemma transversity_sofferSaturating : sofferSaturating.transversity = Complex.I := by
  simp [sofferSaturating_def]

/-- **The real spin-density matrix is a proper specialisation.** `sofferSaturating` is not
time-reversal invariant, because its transversity is not real, so it is not `ρ.toSpinDensityC`
for any real `SpinDensity` `ρ`; it still saturates the Soffer bound
(`two_mul_norm_transversity_eq_f1_add_deltaQ_sofferSaturating`). -/
lemma not_isTimeReversalInvariant_sofferSaturating :
    ¬ sofferSaturating.IsTimeReversalInvariant := by
  simp [sofferSaturating_def]

/-- The unpolarized density of `sofferSaturating` is `1`. -/
@[simp]
lemma f1_sofferSaturating : sofferSaturating.f1 = 1 := by
  simp [sofferSaturating_def]

/-- The helicity density of `sofferSaturating` is `1`: it is fully helicity-aligned. -/
@[simp]
lemma deltaQ_sofferSaturating : sofferSaturating.deltaQ = 1 := by
  simp [sofferSaturating_def]

/-- `sofferSaturating` saturates the Soffer bound: `2 ‖h₁‖ = 2 = f₁ + Δq`. -/
lemma two_mul_norm_transversity_eq_f1_add_deltaQ_sofferSaturating :
    2 * ‖sofferSaturating.transversity‖ = sofferSaturating.f1 + sofferSaturating.deltaQ := by
  rw [transversity_sofferSaturating, f1_sofferSaturating, deltaQ_sofferSaturating]
  norm_num

end SpinDensityC

end PDF
end Parton
end Particles
end EpsilonEridani
