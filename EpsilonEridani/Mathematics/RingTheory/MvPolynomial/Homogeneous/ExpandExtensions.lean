/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand

/-!
# Recovering homogeneity from polynomial expansion

For positive `k`, undoing the substitution `X i ↦ X i ^ k` on a homogeneous polynomial of
degree `k * n` recovers a homogeneous polynomial of degree `n`. In particular, undoing the
substitution by squares reduces a homogeneous quartic to a homogeneous quadratic.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- If expansion by a nonzero factor `k` gives a homogeneous polynomial of degree `k * n`,
then the original polynomial is homogeneous of degree `n`. -/
theorem isHomogeneous_of_expand {k n : ℕ} (hk : k ≠ 0) {q : MvPolynomial σ R}
    (h : (expand k q).IsHomogeneous (k * n)) : q.IsHomogeneous n := by
  intro m hm
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  have hdeg : Finsupp.degree (k • m) = k * n := by
    by_contra hne
    exact hm ((coeff_expand_smul k hk q m).symm.trans (h.coeff_eq_zero hne))
  rw [map_nsmul, smul_eq_mul] at hdeg
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hdeg

end EpsilonEridani
