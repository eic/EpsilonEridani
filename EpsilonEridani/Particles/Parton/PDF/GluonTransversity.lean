/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.HelicityChanges
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# No gluon transversity in a spin-half target

At fixed momentum fraction and scale, the leading-twist distributions of a massless parton of
spin `s` in a target of spin `J` are the entries of the forward parton-target helicity matrix
`ρ_{(Λ λ), (Λ' λ')}`, indexed by the target helicity `Λ` and the parton helicity `λ = ±s` on each
side of the cut. The diagonal entries are number densities; an entry with `λ ≠ λ'` flips the
parton helicity, and the entry `ρ_{(Λ, +s), (Λ', -s)}` (`ForwardHelicityMatrix.transversity`) is
the parton transversity entry. For a gluon it is the gluon transversity (the double-helicity-flip,
or linear-polarisation, gluon distribution). This module uses the entry only to count which parton
helicity flips the target allows; for a quark in a nucleon, the canonical transversity `h₁`, with
its positivity and Soffer-bound API, is `SpinDensityC.transversity`.

The matrix is a sum over spectator states `X` of products of the amplitudes for the target to emit
the parton and leave `X`. Rotations about the collision axis act on the entry
`ρ_{(Λ λ), (Λ' λ')}` by the phase `exp(i θ ((Λ - λ) - (Λ' - λ')))`, where `Λ - λ` is the helicity
of the spectator (`spectatorHelicity`), and the forward matrix is invariant under them
(`ForwardHelicityMatrix.rotation_invariant`). All helicities are stored doubled, as integers, in
the encoding of `helicityChanges`.

## Main results

* `ForwardHelicityMatrix.rotation_invariant_iff`: rotation invariance is equivalent to the
  selection rule, so `ForwardHelicityMatrix.ofSelectionRule` builds a forward helicity matrix from
  any matrix obeying it.
* `ForwardHelicityMatrix.mat_eq_zero_of_spectatorHelicity_ne`: the selection rule. An entry whose
  two spectator helicities differ vanishes, that is, `Λ - λ = Λ' - λ'` in the forward direction.
* `ForwardHelicityMatrix.mat_eq_zero_of_notMem_helicityChanges`: if a target of spin `J` cannot
  change its helicity by `2s` (`2s ∉ helicityChanges (2J)`), every parton-helicity-flipping entry
  vanishes.
* `ForwardHelicityMatrix.exists_transversity_ne_zero_iff`: conversely, some forward helicity
  matrix has a nonzero parton transversity exactly when `2s ∈ helicityChanges (2J)`.
* `ForwardHelicityMatrix.transversity_eq_zero_of_spinHalf_gluon`: **a spin-half target admits no
  gluon transversity.** A gluon flips its helicity by two units, a spin-half target cannot
  (`two_notMem_helicityChanges_one`), and so the entry vanishes.
* `ForwardHelicityMatrix.exists_transversity_ne_zero_of_spinOne_gluon`: the contrast, a spin-one
  target with a nonzero gluon transversity.
* `ForwardHelicityMatrix.exists_transversity_ne_zero_of_spinHalf_quark`: the parton transversity
  entry of a quark is not excluded by this counting, since the quark flips its helicity by one
  unit.

Quark transversity does not mix with the gluons under evolution in any target, since the quark
operator is chiral-odd and flips the parton helicity by one unit while a gluon operator flips it
by two; its leading-order kernel is the single quark kernel
`EpsilonEridani.QFT.Factorization.Evolution.deltaTPqq`. That non-mixing does not depend on the
target and is not proved here; this module shows only that a spin-half target has no gluon
transversity at all.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*,
  Nucl. Phys. B **375** (1992) 527.
* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B **312** (1989) 571, §3.
* X. Artru and M. Mekhfi, *Transversely polarized parton densities, their evolution and their
  measurement*, Z. Phys. C **45** (1990) 669.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

/-- The doubled helicity `±2s` of a massless parton of spin `s`, with `twoS = 2 * s`; `true` is
positive helicity. -/
def partonHelicity (twoS : ℕ) (b : Bool) : ℤ := if b then (twoS : ℤ) else -(twoS : ℤ)

@[simp] lemma partonHelicity_true (twoS : ℕ) : partonHelicity twoS true = twoS := (rfl)

@[simp] lemma partonHelicity_false (twoS : ℕ) : partonHelicity twoS false = -(twoS : ℤ) := (rfl)

/-- The doubled helicity `Λ - λ` of the spectator left behind when a parton of spin `twoS / 2` and
helicity `λ` is taken out of a target of helicity `Λ`, for the index `(Λ, λ)`. -/
def spectatorHelicity {twoJ : ℕ} (twoS : ℕ) (a : HelicitySublevel twoJ × Bool) : ℤ :=
  a.1 - partonHelicity twoS a.2

lemma spectatorHelicity_def {twoJ : ℕ} (twoS : ℕ) (a : HelicitySublevel twoJ × Bool) :
    spectatorHelicity twoS a = a.1 - partonHelicity twoS a.2 := (rfl)

@[simp] lemma spectatorHelicity_mk {twoJ : ℕ} (twoS : ℕ) (Λ : HelicitySublevel twoJ) (b : Bool) :
    spectatorHelicity twoS (Λ, b) = (Λ : ℤ) - partonHelicity twoS b := (rfl)

/-- The forward helicity matrix of a massless parton of spin `twoS / 2` in a target of spin
`twoJ / 2`, at one momentum fraction and one scale. Its rows and columns are indexed by the target
helicity and the sign of the parton helicity. The one physics input is invariance under rotations
about the collision axis, which multiply the entry at `(a, b)` by the phase
`exp(i θ (spectatorHelicity a - spectatorHelicity b) / 2)` (doubled helicities, hence the `/ 2`). -/
@[ext]
structure ForwardHelicityMatrix (twoJ twoS : ℕ) where
  /-- The entries `ρ_{(Λ λ), (Λ' λ')}` of the forward parton-target helicity density matrix. -/
  mat : Matrix (HelicitySublevel twoJ × Bool) (HelicitySublevel twoJ × Bool) ℂ
  /-- Invariance under a rotation by the angle `θ` about the collision axis. -/
  rotation_invariant (θ : ℝ) (a b : HelicitySublevel twoJ × Bool) :
    Complex.exp (((θ * (spectatorHelicity twoS a - spectatorHelicity twoS b) / 2 : ℝ) : ℂ) *
      Complex.I) * mat a b = mat a b

namespace ForwardHelicityMatrix

variable {twoJ twoS : ℕ}

/-- **Rotation invariance is the selection rule.** A matrix indexed by target helicity and parton
helicity sign is invariant under every rotation about the collision axis exactly when its entries
vanish unless the spectator carries the same helicity on both sides of the cut. -/
theorem rotation_invariant_iff
    (M : Matrix (HelicitySublevel twoJ × Bool) (HelicitySublevel twoJ × Bool) ℂ) :
    (∀ (θ : ℝ) (a b : HelicitySublevel twoJ × Bool),
      Complex.exp (((θ * (spectatorHelicity twoS a - spectatorHelicity twoS b) / 2 : ℝ) : ℂ) *
        Complex.I) * M a b = M a b) ↔
      ∀ a b, spectatorHelicity twoS a ≠ spectatorHelicity twoS b → M a b = 0 := by
  constructor
  · intro hM a b hab
    -- The rotation by `2π / n`, with `n` the doubled helicity mismatch, multiplies the entry by
    -- `-1`.
    set n : ℤ := spectatorHelicity twoS a - spectatorHelicity twoS b with hn_def
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hab
    have h := hM (2 * Real.pi / n) a b
    have hphase : (2 * Real.pi / n * ((spectatorHelicity twoS a : ℝ) -
        (spectatorHelicity twoS b : ℝ)) / 2 : ℝ) = Real.pi := by
      rw [← Int.cast_sub, ← hn_def]
      field_simp
    rw [hphase, Complex.exp_pi_mul_I] at h
    linear_combination -h / 2
  · intro hM θ a b
    by_cases h : spectatorHelicity twoS a = spectatorHelicity twoS b
    · simp [h]
    · simp [hM a b h]

/-- **Helicity conservation in the forward direction.** An entry of the forward helicity matrix
vanishes unless the spectator carries the same helicity on both sides of the cut,
`Λ - λ = Λ' - λ'`. -/
theorem mat_eq_zero_of_spectatorHelicity_ne (A : ForwardHelicityMatrix twoJ twoS)
    {a b : HelicitySublevel twoJ × Bool}
    (hab : spectatorHelicity twoS a ≠ spectatorHelicity twoS b) : A.mat a b = 0 :=
  (rotation_invariant_iff A.mat).1 A.rotation_invariant a b hab

/-- The forward helicity matrix with entries `M`, for a matrix `M` obeying the selection rule:
its entries vanish unless the spectator carries the same helicity on both sides of the cut. -/
def ofSelectionRule (M : Matrix (HelicitySublevel twoJ × Bool) (HelicitySublevel twoJ × Bool) ℂ)
    (hM : ∀ a b, spectatorHelicity twoS a ≠ spectatorHelicity twoS b → M a b = 0) :
    ForwardHelicityMatrix twoJ twoS where
  mat := M
  rotation_invariant := (rotation_invariant_iff M).2 hM

@[simp] lemma ofSelectionRule_mat
    (M : Matrix (HelicitySublevel twoJ × Bool) (HelicitySublevel twoJ × Bool) ℂ)
    (hM : ∀ a b, spectatorHelicity twoS a ≠ spectatorHelicity twoS b → M a b = 0) :
    (ofSelectionRule M hM).mat = M := (rfl)

/-- The parton transversity entry `ρ_{(Λ, +), (Λ', -)}` of the forward helicity matrix, which
flips the parton helicity from positive to negative while the target goes from helicity `Λ` to
`Λ'`. For a gluon (`twoS = 2`) this is the gluon transversity. It is the entry that the
support-counting results below are about; the canonical quark transversity `h₁` of a nucleon is
`SpinDensityC.transversity`. -/
def transversity (A : ForwardHelicityMatrix twoJ twoS) (Λ Λ' : HelicitySublevel twoJ) : ℂ :=
  A.mat (Λ, true) (Λ', false)

lemma transversity_def (A : ForwardHelicityMatrix twoJ twoS) (Λ Λ' : HelicitySublevel twoJ) :
    A.transversity Λ Λ' = A.mat (Λ, true) (Λ', false) := (rfl)

/-- If a target cannot change its helicity by `twoS` units, which is the helicity change of a
parton of spin `twoS / 2` reversing its helicity, then every entry of the forward helicity matrix
that flips the parton helicity vanishes. -/
theorem mat_eq_zero_of_notMem_helicityChanges (A : ForwardHelicityMatrix twoJ twoS)
    (h : (twoS : ℤ) ∉ helicityChanges twoJ) {a b : HelicitySublevel twoJ × Bool}
    (hab : a.2 ≠ b.2) : A.mat a b = 0 := by
  refine A.mat_eq_zero_of_spectatorHelicity_ne fun heq => h ?_
  obtain ⟨Λ, s⟩ := a
  obtain ⟨Λ', s'⟩ := b
  rw [mem_helicityChanges_iff_exists_sublevel]
  simp only [spectatorHelicity_mk] at heq
  cases s <;> cases s' <;> simp only [ne_eq, not_true_eq_false] at hab <;>
    simp only [partonHelicity_true, partonHelicity_false] at heq
  · exact ⟨Λ', Λ, by omega⟩
  · exact ⟨Λ, Λ', by omega⟩

/-- The parton transversity vanishes when the target cannot change its helicity by `twoS`. -/
theorem transversity_eq_zero_of_notMem_helicityChanges (A : ForwardHelicityMatrix twoJ twoS)
    (h : (twoS : ℤ) ∉ helicityChanges twoJ) (Λ Λ' : HelicitySublevel twoJ) :
    A.transversity Λ Λ' = 0 :=
  A.mat_eq_zero_of_notMem_helicityChanges h (by simp)

/-- The forward helicity matrix whose entries are `1` on the pairs of indices with equal spectator
helicity and `0` elsewhere. It witnesses that the selection rule is the only constraint on the
support of a forward helicity matrix. -/
private def conserving (twoJ twoS : ℕ) : ForwardHelicityMatrix twoJ twoS :=
  ofSelectionRule
    (Matrix.of fun a b => if spectatorHelicity twoS a = spectatorHelicity twoS b then 1 else 0)
    fun _ _ h => by simp [h]

/-- **The counting criterion for parton transversity.** Some forward helicity matrix of a parton
of spin `twoS / 2` in a target of spin `twoJ / 2` has a nonzero parton transversity entry exactly
when the target can change its helicity by `twoS` units. -/
theorem exists_transversity_ne_zero_iff :
    (∃ (A : ForwardHelicityMatrix twoJ twoS) (Λ Λ' : HelicitySublevel twoJ),
      A.transversity Λ Λ' ≠ 0) ↔ (twoS : ℤ) ∈ helicityChanges twoJ := by
  constructor
  · rintro ⟨A, Λ, Λ', hA⟩
    by_contra h
    exact hA (A.transversity_eq_zero_of_notMem_helicityChanges h Λ Λ')
  · intro h
    obtain ⟨Λ, Λ', hd⟩ := mem_helicityChanges_iff_exists_sublevel.1 h
    refine ⟨conserving twoJ twoS, Λ, Λ', ?_⟩
    have heq : spectatorHelicity twoS (Λ, true) = spectatorHelicity twoS (Λ', false) := by
      simp only [spectatorHelicity_mk, partonHelicity_true, partonHelicity_false]
      omega
    simp [transversity_def, conserving, heq]

/-- **A spin-half target admits no gluon transversity.** For a gluon (`twoS = 2`) in a spin-half
target (`twoJ = 1`), the parton transversity entry of every forward helicity matrix vanishes,
because the gluon helicity flip changes the helicity by two units and a spin-half target cannot
(`two_notMem_helicityChanges_one`). -/
theorem transversity_eq_zero_of_spinHalf_gluon (A : ForwardHelicityMatrix 1 2)
    (Λ Λ' : HelicitySublevel 1) : A.transversity Λ Λ' = 0 :=
  A.transversity_eq_zero_of_notMem_helicityChanges two_notMem_helicityChanges_one Λ Λ'

/-- **A spin-one target admits a gluon transversity.** For a gluon (`twoS = 2`) in a spin-one
target (`twoJ = 2`), the obstruction of `transversity_eq_zero_of_spinHalf_gluon` is absent: some
forward helicity matrix has a nonzero gluon transversity entry (Hoodbhoy–Jaffe–Manohar). -/
theorem exists_transversity_ne_zero_of_spinOne_gluon :
    ∃ (A : ForwardHelicityMatrix 2 2) (Λ Λ' : HelicitySublevel 2), A.transversity Λ Λ' ≠ 0 :=
  exists_transversity_ne_zero_iff.2 two_mem_helicityChanges_two

/-- The counting does not exclude a quark helicity flip in a spin-half target: for a quark
(`twoS = 1`) in a spin-half target (`twoJ = 1`), some forward helicity matrix has a nonzero parton
transversity entry. -/
theorem exists_transversity_ne_zero_of_spinHalf_quark :
    ∃ (A : ForwardHelicityMatrix 1 1) (Λ Λ' : HelicitySublevel 1), A.transversity Λ Λ' ≠ 0 :=
  exists_transversity_ne_zero_iff.2 (by simp)

end ForwardHelicityMatrix

end PDF
end Parton
end Particles
end EpsilonEridani
