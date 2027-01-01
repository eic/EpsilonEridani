/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Hodge-index extensions

This file extends `TauCeti.LinearAlgebra.BilinearForm.HodgeIndex`. Let `B` be a symmetric form
that is negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`, and let `x`, `y` have
nonnegative square and pair nonnegatively with `h`. TauCeti's
`LinearMap.BilinForm.apply_nonneg_of_apply_self_nonneg` bounds their pairing below by `0`. This
file bounds it above: `B h h * B x y ≤ 2 * B x h * B y h`
(`LinearMap.BilinForm.apply_mul_apply_le_two_mul_apply_mul_apply`).

For the Minkowski product of signature `(+,-,-,-)` and a timelike `h`, this says that the product
of two future-directed causal vectors is at most twice the product of their energies in the rest
frame of `h`, with equality for two light-like vectors back to back. In the kinematics of
radiative scattering it bounds the product `k·ℓ` of a lepton and a photon by `2 (p·k)(p·ℓ) / p²`,
so that a bound on the photon energy in the target rest frame bounds the shift it induces.

For a nondegenerate form in finite dimension at least three, the orthogonal complement of
`h` and any other vector contains a negative direction when `B h h ≠ 0`.
`TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank` supplies a common orthogonal
direction, and `LinearMap.BilinForm.apply_eq_zero_of_apply_self_eq_zero` rules out zero square.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {B : LinearMap.BilinForm R M}

/-- **An upper bound on the pairing of the closed positive cone.** Let `B` be symmetric and
negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`. If `x` and `y` both have
nonnegative square and pair nonnegatively with `h`, then `B h h * B x y ≤ 2 * B x h * B y h`.
Together with `LinearMap.BilinForm.apply_nonneg_of_apply_self_nonneg` this places `B x y` in
`[0, 2 (B x h)(B y h) / B h h]`. -/
theorem apply_mul_apply_le_two_mul_apply_mul_apply (hB : B.IsSymm) {h : M} (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 ≤ B y y)
    (hxh : 0 ≤ B x h) (hyh : 0 ≤ B y h) : B h h * B x y ≤ 2 * B x h * B y h := by
  -- The reflection `x' = 2 (B x h) h - (B h h) x` of `x` along `h` has the square
  -- `(B h h)² B x x ≥ 0` and pairs with `h` as `B h h * B x h ≥ 0`, so it pairs nonnegatively
  -- with `y`, and `B x' y = 2 B x h B y h - B h h B x y`.
  have hx'x' : B ((2 * B x h) • h - B h h • x) ((2 * B x h) • h - B h h • x) =
      B h h ^ 2 * B x x := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq h x]
    ring
  have hx'h : B ((2 * B x h) • h - B h h • x) h = B h h * B x h := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hx'y : B ((2 * B x h) • h - B h h • x) y = 2 * B x h * B y h - B h h * B x y := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq h y]
  have h0 := apply_nonneg_of_apply_self_nonneg hB hh hneg
    (by rw [hx'x']; exact mul_nonneg (sq_nonneg _) hx) hy
    (by rw [hx'h]; exact mul_nonneg hh.le hxh) hyh
  rw [hx'y] at h0
  linarith

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] (g : LinearMap.BilinForm K V) {p q : V}

/-- In finite dimension at least three, a symmetric nondegenerate form negative semidefinite on
`p^⊥`, with `g p p ≠ 0`, has a negative direction orthogonal to both `p` and `q`. -/
theorem exists_orthogonal_to_pair_apply_self_neg_of_two_lt_finrank
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (hdim : 2 < Module.finrank K V)
    (hp : g p p ≠ 0) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) :
    ∃ w, g p w = 0 ∧ g q w = 0 ∧ g w w < 0 := by
  obtain ⟨w, hw, hwzero⟩ :=
    TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank ![g p, g q]
      (by simpa using hdim)
  have hpw : g p w = 0 := by simpa using hwzero 0
  have hqw : g q w = 0 := by simpa using hwzero 1
  have hwp := (hg.eq _ _).trans hpw
  refine ⟨w, hpw, hqw, lt_of_le_of_ne (hneg _ hwp) ?_⟩
  intro hzero
  exact hw (hnd.1 _ (g.apply_eq_zero_of_apply_self_eq_zero hg hp hneg hwp hzero))

end OrderedField

end LinearMap.BilinForm
