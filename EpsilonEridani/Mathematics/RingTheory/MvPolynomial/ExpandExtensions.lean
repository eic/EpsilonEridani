/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Data.Finsupp.Pointwise

/-!
# Exponents and homogeneity under expansion

A polynomial whose monomial exponents are all multiples of `k` comes from substituting
`X i ^ k` for each variable. This criterion is adapted from TauCeti’s
`MvPolynomial.mem_range_expand_of_forall_pderiv_eq_zero` in `TauCeti.Algebra.MvPolynomial.PDeriv`
by taking exponent divisibility as a hypothesis for range membership. The range criterion uses
TauCeti’s `AddMonoidAlgebra.mem_range_mapDomain_iff` and
`Finsupp.exists_pointwise_smul_eq_of_forall_dvd`. For positive `k`, homogeneity descends
through this substitution.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial is in the range of `expand k` exactly when every supported monomial has
exponents divisible by `k`. -/
theorem mem_range_expand_iff {k : ℕ} {p : MvPolynomial σ R} :
    p ∈ (expand k).range ↔ ∀ m ∈ p.support, ∀ i, k ∣ m i := by
  have hexpand : (expand k : MvPolynomial σ R → MvPolynomial σ R) =
      AddMonoidAlgebra.mapDomain (k • ·) := by
    funext q
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [expand_monomial, ← single_eq_monomial m, AddMonoidAlgebra.mapDomain_single,
        single_eq_monomial]
    | add f g hf hg => rw [map_add, AddMonoidAlgebra.mapDomain_add, hf, hg]
  rw [AlgHom.mem_range', hexpand, AddMonoidAlgebra.mem_range_mapDomain_iff,
    finsupp_support_eq_support]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, by simp⟩
  · intro hm
    obtain ⟨a, ha⟩ := Finsupp.exists_pointwise_smul_eq_of_forall_dvd (s := fun _ => k) hm
    rw [Finsupp.const_pointwise_smul] at ha
    exact ⟨a, ha⟩

/-- If expansion by a nonzero factor `k` gives a homogeneous polynomial of degree `k * n`,
then the original polynomial is homogeneous of degree `n`. -/
theorem isHomogeneous_of_expand {k n : ℕ} (hk : k ≠ 0) {q : MvPolynomial σ R}
    (h : (expand k q).IsHomogeneous (k * n)) : q.IsHomogeneous n := by
  classical
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.mem_supported, finsupp_support_eq_support] at h ⊢
  intro m hm
  have hmem : k • m ∈ (expand k q).support := by
    rw [support_expand q hk]
    exact Finset.mem_image_of_mem _ hm
  have hdeg : Finsupp.degree (k • m) = k * n := by
    exact h hmem
  rw [map_nsmul, smul_eq_mul] at hdeg
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hdeg

end EpsilonEridani
