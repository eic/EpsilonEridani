/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Parity from coordinate sign flips

When two is a non-zero-divisor, a polynomial fixed by a sign flip has even exponents
in that coordinate. The coefficient calculation uses TauCeti’s `MvPolynomial.coeff_rescale`.
-/

public section

namespace EpsilonEridani

open MvPolynomial

/-- When two is a non-zero-divisor, each monomial in a polynomial fixed by a coordinate
sign flip has even exponent in that coordinate. -/
theorem even_of_rescale_eq_of_coeff_ne_zero {σ R : Type*} [DecidableEq σ] [CommRing R]
    (h2 : (2 : R) ∈ nonZeroDivisors R) {p : MvPolynomial σ R} {i : σ}
    (h : rescale (fun j => if j = i then -1 else 1) p = p)
    {m : σ →₀ ℕ} (hm : p.coeff m ≠ 0) : Even (m i) := by
  have hc := congrArg (fun q : MvPolynomial σ R => q.coeff m) h
  rw [coeff_rescale, Finsupp.prod_eq_single i (by simp +contextual) (by simp)] at hc
  by_contra h
  have hodd : Odd (m i) := Nat.not_even_iff_odd.mp h
  have hneg : -p.coeff m = p.coeff m := by
    simpa [hodd.neg_one_pow] using hc
  exact hm (mem_nonZeroDivisors_iff_left.mp h2 _ (by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp hneg))

end EpsilonEridani
