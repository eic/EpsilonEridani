/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# Pairing bounds for a negative hyperplane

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

For a real nondegenerate form, `exists_nullVector_with_pairings_iff` gives the exact range of
the pairing of a null vector with a second vector when its pairing with the positive vector is
fixed. It uses Cauchy–Schwarz on the negative hyperplane and realizes equality as well as every
interior value by choosing the remaining orthogonal component.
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

namespace EpsilonEridani

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} {p q : V}

/-- With a positive vector `p` and a negative definite hyperplane orthogonal to it, a null
vector with prescribed pairings `p·ℓ = u` and `q·ℓ = c` exists precisely when the squared
spatial pairing is at most the product of the squared spatial lengths. The projection of
`q` orthogonal to `p` must be spacelike. In dimension at least three, its orthogonal
complement inside that hyperplane supplies the remaining spatial component of `ℓ`. -/
theorem exists_nullVector_with_pairings_iff (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 2 < Module.finrank ℝ V) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    (hq : 0 < (g p q) ^ 2 / g p p - g q q) {u c : ℝ} :
    (∃ photon, g photon photon = 0 ∧ g p photon = u ∧ g q photon = c) ↔
      (c - g p q * u / g p p) ^ 2 ≤ ((g p q) ^ 2 / g p p - g q q) * (u ^ 2 / g p p) := by
  let z := g.orthogonalProjectionCompl p q
  let D := (g p q) ^ 2 / g p p - g q q
  have hD : 0 < D := hq
  have hz : g z p = 0 := g.apply_orthogonalProjectionCompl_eq_zero hp.ne' q
  have hzz : g z z = -D := by
    rw [g.orthogonalProjectionCompl_pairing, hg.eq q p]
    ring
  constructor
  · rintro ⟨photon, hll, hpl, hql⟩
    have h := g.apply_sq_le_of_apply_eq_zero hg hneg hz
      (g.apply_orthogonalProjectionCompl_eq_zero hp.ne' photon)
    rw [g.orthogonalProjectionCompl_pairing p q photon, g.orthogonalProjectionCompl_pairing p
      photon photon, hzz, hg.eq q p, hg.eq photon p, hpl, hql, hll] at h
    convert h using 1
    ring
  · intro h
    -- Choose a direction orthogonal to the target and the prescribed spatial direction.
    let W := g.orthogonal (Submodule.span ℝ ({p, q} : Set V))
    have hW : 0 < Module.finrank ℝ W := by
      have hspan := finrank_span_le_ncard (R := ℝ) ({p, q} : Set V)
        ((Set.finite_singleton q).insert p)
      have hcard : ({p, q} : Set V).ncard ≤ 2 := by
        by_cases heq : p = q
        · simp [heq]
        · simp [Set.ncard_pair heq]
      rw [g.finrank_orthogonal hnd]
      omega
    obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).mp hW
    have hpw : g p (w : V) = 0 := g.mem_orthogonal_iff.mp w.property p
      (Submodule.subset_span (by simp))
    have hqw : g q (w : V) = 0 := g.mem_orthogonal_iff.mp w.property q
      (Submodule.subset_span (by simp))
    have hwp : g (w : V) p = 0 := (hg.eq _ _).trans hpw
    have hww : g (w : V) w < 0 := lt_of_le_of_ne (hneg _ hwp) fun hzero =>
      hw (Subtype.ext (hnd.1 _ (g.apply_eq_zero_of_apply_self_eq_zero hg hp.ne' hneg hwp hzero)))
    let d := c - g p q * u / g p p
    have hroom : 0 ≤ u ^ 2 / g p p - d ^ 2 / D :=
      sub_nonneg.mpr ((div_le_iff₀ hD).2 (h.trans_eq (mul_comm D _)))
    -- Its length fills the gap left by the prescribed component along the projection.
    let scale := √((u ^ 2 / g p p - d ^ 2 / D) / (-g (w : V) w))
    have hscale : scale ^ 2 * (-g (w : V) w) = u ^ 2 / g p p - d ^ 2 / D :=
      (eq_div_iff (neg_pos.mpr hww).ne').1
        (Real.sq_sqrt (div_nonneg hroom (neg_pos.mpr hww).le))
    have hzp : g p z = 0 := (hg.eq _ _).trans hz
    have hzw : g z (w : V) = 0 := by
      dsimp only [z]
      rw [g.orthogonalProjectionCompl_apply]
      simp [hpw, hqw]
    have hqz : g q z = -D := by
      dsimp only [z]
      rw [g.orthogonalProjectionCompl_apply, map_sub, map_smul, smul_eq_mul, hg.eq q p]
      ring
    refine ⟨(u / g p p) • p + (-d / D) • z + scale • (w : V), ?_, ?_, ?_⟩
    · simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
        hzp, hz, hpw, hwp, hzw, hg.eq (w : V) z, hzz, mul_zero, add_zero, zero_add]
      linear_combination (norm := (field_simp [hp.ne', hD.ne']; ring)) -hscale
    · simp [map_add, map_smul, hzp, hpw, div_mul_cancel₀ _ hp.ne']
    · simp only [map_add, map_smul, smul_eq_mul, hqz, hqw, mul_zero, add_zero, hg.eq q p]
      dsimp only [d]
      field_simp [hD.ne', hp.ne']
      ring

end EpsilonEridani
