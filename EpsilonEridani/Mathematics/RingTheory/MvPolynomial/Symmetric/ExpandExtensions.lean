/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.Expand
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.ExpandExtensions
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.RescaleExtensions

/-!
# Symmetric polynomials in the squares of the variables

A polynomial fixed by the signed coordinate permutations comes from substituting the squares
of the variables into a symmetric polynomial.
-/

public section

namespace EpsilonEridani

open MvPolynomial

/-- Over a domain in which two is nonzero, a polynomial is fixed by all signed coordinate
permutations exactly when it is a symmetric polynomial in the squares of the variables. -/
theorem forall_aeval_signedPerm_eq_iff_exists_expand {σ R : Type*} [CommRing R]
    [NoZeroDivisors R] [NeZero (2 : R)] {p : MvPolynomial σ R} :
    (∀ (π : Equiv.Perm σ) (ε : σ → Bool),
      aeval (fun i => C (if ε (π i) then 1 else -1) * X (π i)) p = p) ↔
      ∃ q : MvPolynomial σ R, q.IsSymmetric ∧ expand 2 q = p := by
  classical
  constructor
  · intro hp
    have hflip (i : σ) : rescale (fun j => if j = i then -1 else 1) p = p := by
      rw [rescale_eq_aeval]
      convert hp (Equiv.refl σ) (fun j => if j = i then false else true) using 2
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hdiv (m : σ →₀ ℕ) (hm : m ∈ p.support) (i : σ) : 2 ∣ m i :=
      even_iff_two_dvd.mp (even_of_rescale_eq_of_coeff_ne_zero (hflip i) (mem_support_iff.mp hm))
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).mp (mem_range_expand_of_forall_dvd hdiv)
    refine ⟨q, fun π => ?_, hq⟩
    apply expand_injective (by decide : 0 < 2)
    rw [← rename_expand, hq]
    simpa [rename_eq_aeval, Function.comp_def] using hp π (fun _ => true)
  · rintro ⟨q, hsym, rfl⟩ π ε
    rw [aeval_expand]
    have hsubst :
        (fun i => C (if ε (π i) then (1 : R) else -1) * X (π i)) ^ 2 =
          fun i => X (π i) ^ 2 := by
      funext i
      cases hε : ε (π i) <;> simp [hε]
    have hrename : aeval (fun i => (X (π i) : MvPolynomial σ R) ^ 2) =
        (expand 2).comp (rename π) := by
      ext i
      simp
    rw [hsubst, hrename, AlgHom.comp_apply, hsym π]

end EpsilonEridani
