/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Data.Finsupp.Pointwise

/-!
# Exponents and homogeneity under expansion

A polynomial whose monomial exponents are all multiples of `k` comes from substituting
`X i ^ k` for each variable. This criterion is adapted from TauCeti’s
`MvPolynomial.mem_range_expand_of_forall_pderiv_eq_zero` in `TauCeti.Algebra.MvPolynomial.PDeriv`
by taking exponent divisibility as a hypothesis. The exponent quotients come from
`Finsupp.exists_pointwise_smul_eq_of_forall_dvd`. For positive `k`, homogeneity descends
through this substitution.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- If every exponent of every monomial of `p` is divisible by `k`, then `p` is in the range of
`expand k`. -/
theorem mem_range_expand_of_forall_dvd {k : ℕ} {p : MvPolynomial σ R}
    (h : ∀ m ∈ p.support, ∀ i, k ∣ m i) : p ∈ (expand k).range := by
  nth_rw 1 [p.as_sum]
  refine sum_mem fun m hm => ?_
  obtain ⟨a, ha⟩ := Finsupp.exists_pointwise_smul_eq_of_forall_dvd
    (s := fun _ => k) (h m hm)
  rw [Finsupp.const_pointwise_smul] at ha
  exact (AlgHom.mem_range _).mpr ⟨monomial a (p.coeff m), by rw [expand_monomial, ha]⟩

/-- If expansion by a nonzero factor `k` gives a homogeneous polynomial of degree `k * n`,
then the original polynomial is homogeneous of degree `n`. -/
theorem isHomogeneous_of_expand {k n : ℕ} (hk : k ≠ 0) {q : MvPolynomial σ R}
    (h : (expand k q).IsHomogeneous (k * n)) : q.IsHomogeneous n := by
  unfold IsHomogeneous IsWeightedHomogeneous
  intro m hm
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  have hdeg : Finsupp.degree (k • m) = k * n := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact h (by rwa [coeff_expand_smul k hk])
  rw [map_nsmul, smul_eq_mul] at hdeg
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hdeg

end EpsilonEridani
