/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex

/-!
# An upper bound on the pairing of the closed positive cone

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

end LinearMap.BilinForm
