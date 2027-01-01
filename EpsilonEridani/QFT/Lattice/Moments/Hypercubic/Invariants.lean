/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Lattice.Moments.Hypercubic.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.MvPolynomial.Cartier

/-!
# Fixed harmonic polynomials on the hypercubic lattice

Coordinate sign flips force all exponents of a fixed polynomial to be even. In even degree
the fixed polynomials are precisely the harmonic polynomials that are symmetric in the squares
of the coordinates. This reduces scalar branching to symmetric polynomial calculations.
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
  rw [Representation.mem_invariants]
  constructor
  · intro hp π ε
    let g : PeriodicGraph.pointStabilizer (hypercubicGraph d) :=
      ⟨Multiplicative.ofAdd (signedPerm π ε), signedPerm_mem_pointStabilizer π ε⟩
    rw [← harmonicRepresentation_apply_of_signedPerm (g := g)
      (by
        change Multiplicative.toAdd (Multiplicative.ofAdd (signedPerm π ε)) = signedPerm π ε
        exact toAdd_ofAdd _)]
    exact congrArg Subtype.val (hp g)
  · intro hp g
    obtain ⟨π, ε, h⟩ := (mem_pointStabilizer_hypercubic_iff g.val).mp g.property
    apply Subtype.ext
    rw [harmonicRepresentation_apply_of_signedPerm h]
    exact hp π ε

/-- A monomial with nonzero coefficient in a fixed harmonic polynomial has even
exponent on each axis. -/
theorem even_of_coeff_ne_zero_of_mem_invariants {p : Harmonics d,n}
    (hp : p ∈ (harmonicRepresentation d n).invariants) {m : Fin d →₀ ℕ}
    (hm : p.val.coeff m ≠ 0) (i : Fin d) : Even (m i) := by
  let sign : Fin d → ℂ := fun j => if j = i then -1 else 1
  have h : rescale sign p.val = p.val := by
    rw [rescale_eq_aeval]
    have hflip := mem_invariants_iff_aeval_signedPerm_eq.mp hp (Equiv.refl _)
      (fun j => decide (j ≠ i))
    convert hflip using 2
    congr 1
    funext j
    by_cases hj : j = i <;> simp [sign, signOf, hj]
  -- TauCeti’s `coeff_rescale` (from `MvPolynomial.Rescale`) gives the sign on this coefficient.
  have hc := congrArg (fun q : MvPolynomial (Fin d) ℂ => q.coeff m) h
  rw [coeff_rescale, Finsupp.prod_eq_single i (by simp +contextual [sign]) (by simp)] at hc
  have hpow : (-1 : ℂ) ^ m i = 1 := by
    apply mul_right_cancel₀ hm
    simpa [sign] using hc
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hpow

/-- A harmonic polynomial of degree `2 * n` is fixed precisely when it is a
symmetric homogeneous polynomial of degree `n` in the squares of the coordinates. -/
theorem mem_invariants_iff_exists_expand {p : Harmonics d,(2 * n)} :
    p ∈ (harmonicRepresentation d (2 * n)).invariants ↔
      ∃ q : MvPolynomial (Fin d) ℂ,
        q.IsSymmetric ∧ q.IsHomogeneous n ∧ expand 2 q = p.val := by
  classical
  constructor
  · intro hp
    let q := cartier ℂ 2 0 p.val
    have hq : expand 2 q = p.val := by
      rw [← sum_monomial_mul_expand_cartier (n := 2) p.val, Finset.sum_eq_single 0]
      · simp [q]
      · intro β _ hβ
        obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
          by_contra! h
          exact hβ (Finsupp.ext fun i => by simp [h i])
        have hi' : (β i : ℕ) = 1 := by
          have hpos : (β i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          omega
        suffices cartier ℂ 2 (β.mapRange Fin.val (Fin.val_zero 2)) p.val = 0 by
          rw [this, map_zero, mul_zero]
        ext m
        simp only [coeff_cartier, AddMonoidAlgebra.coeff_zero, zero_apply]
        by_contra hm
        obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp
          (even_of_coeff_ne_zero_of_mem_invariants hp hm i)
        simp only [add_apply, Finsupp.mapRange_apply, _root_.smul_apply, smul_eq_mul, hi'] at hk
        omega
      · simp
    refine ⟨q, ?_, ?_, hq⟩
    · intro π
      apply expand_injective (by decide : 0 < 2)
      rw [← rename_expand, hq]
      simpa [signOf, rename_eq_aeval, Function.comp_def] using
        mem_invariants_iff_aeval_signedPerm_eq.mp hp π (fun _ => true)
    · intro m hm
      change Finsupp.weight (fun _ : Fin d => (1 : ℕ)) m = n
      rw [← Finsupp.degree_eq_weight_one]
      have h : Finsupp.degree (2 • m) = 2 * n :=
        ((mem_harmonicSubmodule_iff.mp p.property).1.degree_eq_sum_deg_support
          (s := 2 • m) (by simpa [q, mem_support_iff] using hm)).symm
      rw [map_nsmul, smul_eq_mul] at h
      omega
  · rintro ⟨q, hsym, _, hq⟩
    rw [mem_invariants_iff_aeval_signedPerm_eq]
    intro π ε
    rw [← hq, aeval_expand]
    have hsign (i : Fin d) : ((signOf (ε i) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast (pow_two (signOf (ε i))).trans (signOf_mul_self _)
    have hsubst :
        (fun i => C ((signOf (ε (π i)) : ℤ) : ℂ) * (X (π i) : MvPolynomial (Fin d) ℂ)) ^ 2
          = fun i => X (π i) ^ 2 := by
      funext i
      simp only [Pi.pow_apply, mul_pow, ← map_pow, hsign, map_one, one_mul]
    have hrename : aeval (fun i => (X (π i) : MvPolynomial (Fin d) ℂ) ^ 2) =
        (expand 2).comp (rename π) := by
      apply algHom_ext
      intro i
      simp
    rw [hsubst, hrename, AlgHom.comp_apply, hsym π]

end

end EpsilonEridani.QFT.Lattice.Hypercubic
