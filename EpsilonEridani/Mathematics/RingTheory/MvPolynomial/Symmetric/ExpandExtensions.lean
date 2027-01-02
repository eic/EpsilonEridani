/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.Expand
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.ExpandExtensions
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.RescaleExtensions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Symmetric polynomials in the squares of the variables

When two is a non-zero-divisor, a polynomial fixed by the signed coordinate permutations
comes from substituting the squares of the variables into a symmetric polynomial.
TauCeti’s `MvPolynomial.IsSymmetric.expand` preserves symmetry under this substitution.
On a power sum, expansion by any factor multiplies its degree by that factor.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*}

/-- Substituting `X i ^ p` for each variable multiplies the index of a power sum by `p`. -/
@[simp↓] theorem expand_psum [Fintype σ] [CommSemiring R] (p k : ℕ) :
    expand p (psum σ R k) = psum σ R (p * k) := by
  simp only [psum, map_sum, map_pow, expand_X, pow_mul]

/-- When two is a non-zero-divisor, a polynomial is fixed by all signed coordinate
permutations exactly when it is a symmetric polynomial in the squares of the variables. -/
theorem forall_aeval_signedPerm_eq_iff_exists_expand {σ R : Type*} [CommRing R]
    (h2 : (2 : R) ∈ nonZeroDivisors R) {p : MvPolynomial σ R} :
    (∀ (π : Equiv.Perm σ) (ε : σ → Bool),
      aeval (fun i => C (if ε (π i) then 1 else -1) * X (π i)) p = p) ↔
      ∃ q : MvPolynomial σ R, q.IsSymmetric ∧ expand 2 q = p := by
  classical
  constructor
  · intro hp
    have hflip (i : σ) : rescale (fun j => if j = i then -1 else 1) p = p := by
      let ε (j : σ) : Bool := if j = i then false else true
      have hε : (fun j => C (if ε j then (1 : R) else -1) * X j) =
          fun j => C (if j = i then -1 else 1) * X j := by
        funext j
        by_cases hj : j = i <;> simp [ε, hj]
      rw [rescale_eq_aeval, ← hε]
      exact hp (Equiv.refl σ) ε
    have hdiv (m : σ →₀ ℕ) (hm : m ∈ p.support) (i : σ) : 2 ∣ m i :=
      (even_of_rescale_eq_of_coeff_ne_zero h2 (hflip i) (mem_support_iff.mp hm)).two_dvd
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).mp (mem_range_expand_iff.mpr hdiv)
    refine ⟨q, fun π => ?_, hq⟩
    apply expand_injective (by decide : 0 < 2)
    rw [← rename_expand, hq]
    simpa [rename_eq_aeval, Function.comp_def] using hp π (fun _ => true)
  · rintro ⟨q, hsym, rfl⟩ π ε
    rw [aeval_expand]
    have hsubst :
        (fun i => C (if ε (π i) then (1 : R) else -1) * X (π i)) ^ 2 =
          (fun i => X (π i)) ^ 2 := by
      funext i
      cases hε : ε (π i) <;> simp [hε]
    rw [hsubst, ← aeval_expand]
    exact (AlgHom.congr_fun (rename_eq_aeval (π : σ → σ)).symm _).trans ((hsym.expand 2) π)

end EpsilonEridani
