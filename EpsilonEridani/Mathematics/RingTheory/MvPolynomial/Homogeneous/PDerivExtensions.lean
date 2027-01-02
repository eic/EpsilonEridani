/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Degree-order coordinate derivatives of homogeneous polynomials

`MvPolynomial.IsHomogeneous.iterate_pderiv` states that `k` derivatives lower the degree
from `n` to `n - k`.
`MvPolynomial.IsHomogeneous.iterate_pderiv_eq_C` states that for a homogeneous polynomial `p`
of degree `n`, the derivative `∂ᵢⁿ p` is the constant `n! p(eᵢ)`. This evaluates
coordinate-derivative operators on harmonic polynomials.

The coefficient formula uses TauCeti's `MvPolynomial.factorial_smul_hasseDeriv_single`,
`MvPolynomial.hasseDeriv_coeff`, and `MvPolynomial.IsHomogeneous.coeff_single_eq_eval`.
-/

public section

namespace MvPolynomial

/-- Iterating a coordinate derivative `k` times lowers the homogeneous degree by `k`. -/
protected theorem IsHomogeneous.iterate_pderiv {σ R : Type*} [CommSemiring R]
    {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) (i : σ) (k : ℕ) :
    ((pderiv i)^[k] p).IsHomogeneous (n - k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, Nat.sub_zero] using hp
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', Nat.sub_succ, Nat.sub_zero]
      using ih.pderiv (i := i)

/-- The degree-order coordinate derivative of a homogeneous polynomial is the constant
given by the degree factorial times its value at the corresponding coordinate unit vector. -/
theorem IsHomogeneous.iterate_pderiv_eq_C {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) (i : σ) :
    ((pderiv i)^[n] p) = C ((n.factorial : R) * eval (Pi.single i 1) p) := by
  have hconst : ((pderiv i)^[n] p).IsHomogeneous 0 := by
    simpa only [Nat.sub_self] using hp.iterate_pderiv i n
  refine hconst.eq_C_constantCoeff.trans (congrArg C ?_)
  rw [← factorial_smul_hasseDeriv_single, map_nsmul, constantCoeff_eq, hasseDeriv_coeff]
  simp only [zero_apply, zero_add, Nat.choose_self, Finsupp.prod_fun_one, Nat.cast_one, one_mul,
    hp.coeff_single_eq_eval, nsmul_eq_mul]

end MvPolynomial
