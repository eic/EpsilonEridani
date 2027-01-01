/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Parity from coordinate sign flips

Over a domain in which two is nonzero, a polynomial fixed by a sign flip has even exponents
in that coordinate. The coefficient calculation uses TauCeti’s `MvPolynomial.coeff_rescale`.
-/

public section

namespace EpsilonEridani

open MvPolynomial

/-- A monomial with nonzero coefficient in a polynomial fixed by a coordinate sign flip
has even exponent in that coordinate. -/
theorem even_of_rescale_eq_of_coeff_ne_zero {σ R : Type*} [DecidableEq σ] [CommRing R]
    [NoZeroDivisors R] [NeZero (2 : R)] {p : MvPolynomial σ R} {i : σ}
    (h : rescale (fun j => if j = i then -1 else 1) p = p)
    {m : σ →₀ ℕ} (hm : p.coeff m ≠ 0) : Even (m i) := by
  have hc := congrArg (fun q : MvPolynomial σ R => q.coeff m) h
  rw [coeff_rescale, Finsupp.prod_eq_single i (by simp +contextual) (by simp)] at hc
  have hpow : (-1 : R) ^ m i = 1 := by
    apply mul_right_cancel₀ hm
    simpa using hc
  refine (neg_one_pow_eq_one_iff_even ?_).mp hpow
  intro he
  exact NeZero.ne (2 : R) (one_add_one_eq_two (R := R) ▸ neg_eq_iff_add_eq_zero.mp he)

end EpsilonEridani
