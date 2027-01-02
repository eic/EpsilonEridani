/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Prod.Ker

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

For a symmetric form with image of rank at least three that is negative semidefinite on
`h^⊥`, the orthogonal complement of `h` and any other vector contains a negative direction when
`B h h ≠ 0`. Adding a multiple of that direction changes the squared norm while preserving
both prescribed pairings. For a witness orthogonal to that direction and of nonnegative
self-pairing, `LinearMap.BilinForm.exists_apply_add_smul_self_eq_zero` in
`BilinearForm.Rescaling` gives a correction to zero self-pairing over an ordered field in which
every nonnegative scalar is a square.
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

/-- A symmetric form with image of rank at least three, negative semidefinite on
`p^⊥` and with `g p p ≠ 0`, has a negative direction orthogonal to both `p` and `q`.
Adding a multiple of that direction preserves both pairings. -/
theorem exists_apply_eq_zero_and_apply_eq_zero_and_apply_self_neg_of_two_lt_rank
    (hg : g.IsSymm) (hrank : 2 < Module.rank K (LinearMap.range g))
    (hp : g p p ≠ 0) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) :
    ∃ w, g p w = 0 ∧ g q w = 0 ∧ g w w < 0 := by
  -- Use TauCeti's kernel bound on the two evaluations of the image of the form.
  let f := (LinearMap.applyₗ (R := K) (M₂ := K) p).prod (LinearMap.applyₗ q)
  have hf : f.rank ≤ (2 : ℕ) := by
    simpa only [rank_prod', Module.rank_self, one_add_one_eq_two, Nat.cast_ofNat] using
      f.rank_le_range
  obtain ⟨_, ⟨w, rfl⟩, hwker, hw⟩ :=
    Submodule.exists_mem_ker_ne_zero_of_rank_lt (V := LinearMap.range g) (f := f) hrank hf
  have hpair : g w p = 0 ∧ g w q = 0 := by
    simpa only [LinearMap.applyₗ_apply_apply] using LinearMap.mem_ker_prod.mp hwker
  refine ⟨w, (hg.eq _ _).trans hpair.1, (hg.eq _ _).trans hpair.2,
    lt_of_le_of_ne (hneg w hpair.1) ?_⟩
  intro hzero
  -- TauCeti's Hodge-index radical lemma excludes square zero for this representative.
  exact hw (LinearMap.ext (g.apply_eq_zero_of_apply_self_eq_zero hg hp hneg hpair.1 hzero))

end OrderedField

end LinearMap.BilinForm
