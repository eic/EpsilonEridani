/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Lattice.Moments.Hypercubic.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.ExpandExtensions
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.Homogeneous.ExpandExtensions
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.Symmetric.ExpandExtensions

/-!
# Fixed harmonic polynomials on the hypercubic lattice

Coordinate sign flips force all exponents of a fixed polynomial to be even. In every degree,
the fixed harmonic polynomials are precisely those symmetric in the squares of the coordinates.
In degree `2 * n`, the polynomial in the squares is homogeneous of degree `n`. This reduces
scalar branching to symmetric polynomial calculations.

The fixed-point criterion uses PhyslibAlpha's
`CondensedMatter.Crystal.pointStabilizerEquivSignedPerm`.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Hypercubic

open CondensedMatter.Crystal MvPolynomial

noncomputable section

local notation "Harmonics" d "," n => harmonicSubmodule (Fin d) ℂ n

variable {d n : ℕ}

/-- A harmonic polynomial is fixed by the point group exactly when every signed coordinate
substitution fixes its underlying polynomial. -/
theorem mem_invariants_iff_aeval_signedPerm_eq {p : Harmonics d,n} :
    p ∈ (harmonicRepresentation d n).invariants ↔
      ∀ (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool),
        aeval (fun i => C ((signOf (ε (π i)) : ℤ) : ℂ) * X (π i)) p.val = p.val := by
  rw [Representation.mem_invariants, ← pointStabilizerEquivSignedPerm.forall_congr_right,
    Prod.forall]
  refine forall_congr' fun π => forall_congr' fun ε => ?_
  refine Subtype.ext_iff.trans ?_
  -- The forward map of the equivalence sends the pair to its signed permutation.
  rw [harmonicRepresentation_apply_of_signedPerm (π := π) (ε := ε) (by rfl)]

/-- In every degree, a harmonic polynomial is fixed precisely when it is a symmetric
polynomial in the squares of the coordinates. -/
theorem mem_invariants_iff_exists_symmetric_expand {p : Harmonics d,n} :
    p ∈ (harmonicRepresentation d n).invariants ↔
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsSymmetric ∧ expand 2 q = p.val := by
  rw [mem_invariants_iff_aeval_signedPerm_eq]
  simpa only [signOf, Int.cast_ite, Int.cast_one, Int.cast_neg] using
    (forall_aeval_signedPerm_eq_iff_exists_expand (p := p.val)
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)))

/-- A monomial with nonzero coefficient in a fixed harmonic polynomial has even
exponent on each axis. -/
theorem even_of_mem_invariants_of_coeff_ne_zero {p : Harmonics d,n}
    (hp : p ∈ (harmonicRepresentation d n).invariants) {m : Fin d →₀ ℕ}
    (hm : p.val.coeff m ≠ 0) (i : Fin d) : Even (m i) := by
  obtain ⟨q, _, hq⟩ := mem_invariants_iff_exists_symmetric_expand.mp hp
  exact even_iff_two_dvd.mpr
    (mem_range_expand_iff.mp ((AlgHom.mem_range _).mpr ⟨q, hq⟩) m (mem_support_iff.mpr hm) i)

/-- A harmonic polynomial of degree `2 * n` is fixed precisely when it is a
symmetric homogeneous polynomial of degree `n` in the squares of the coordinates. -/
theorem mem_invariants_iff_exists_expand {p : Harmonics d,(2 * n)} :
    p ∈ (harmonicRepresentation d (2 * n)).invariants ↔
      ∃ q : MvPolynomial (Fin d) ℂ,
        q.IsSymmetric ∧ q.IsHomogeneous n ∧ expand 2 q = p.val := by
  rw [mem_invariants_iff_exists_symmetric_expand]
  constructor
  · rintro ⟨q, hsym, hq⟩
    have hhom := (mem_harmonicSubmodule_iff.mp p.property).1
    rw [← hq] at hhom
    exact ⟨q, hsym, isHomogeneous_of_expand (by decide) hhom, hq⟩
  · rintro ⟨q, hsym, _, hq⟩
    exact ⟨q, hsym, hq⟩

end

end EpsilonEridani.QFT.Lattice.Hypercubic
