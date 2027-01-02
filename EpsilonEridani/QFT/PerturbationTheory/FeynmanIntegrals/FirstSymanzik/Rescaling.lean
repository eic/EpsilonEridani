/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Scaling the first Symanzik polynomial

For finite edge sets and coefficients in a commutative semiring without zero divisors,
the vanishing of the first Symanzik polynomial is invariant under nonzero rescaling of the
weights. This lets one recognize first-type Landau solutions at any projective representative.
The proof uses TauCeti's `MvPolynomial.IsHomogeneous.eval_smul_ne_zero_iff`.
-/

public section

open Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G : Graph α β}

/-- For a finite edge set over a commutative semiring without zero divisors, the zero locus of
the first Symanzik polynomial is invariant under a common nonzero rescaling of the weights. -/
@[simp]
theorem eval_symanzikU_smul_eq_zero_iff [NoZeroDivisors R] [Finite E(G)] {t : R}
    {x : β → R} (ht : t ≠ 0) : eval (t • x) (symanzikU R G) = 0 ↔
      eval x (symanzikU R G) = 0 := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  exact not_iff_not.mp ((symanzikU_isHomogeneous_of_isSpanningForest hT).eval_smul_ne_zero_iff ht x)

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
