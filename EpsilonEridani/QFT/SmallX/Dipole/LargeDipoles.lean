/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
import EpsilonEridani.QFT.SmallX.Evolution.EmissionPoint

/-!
# Dipole amplitudes for large dipoles

This file defines the filter `SmallX.largeDipoles` of large dipoles, along which the size `‖x - y‖`
tends to infinity uniformly in the impact parameter, and describes the amplitudes `N x y` there. The
limit of an amplitude along this filter, or a lower bound for large dipoles, controls the growth of
the solutions of the linear small-`x` evolution equation.

A Golec-Biernat-Wüsthoff amplitude tends to one for large dipoles. More generally, no non-zero
admissible amplitude that depends only on the size of the dipole tends to zero for large dipoles.
The reason is that an admissible amplitude is, up to a factor, the square of a distance
(`SmallX.apply_le_two_mul_add_of_posSemidef_dipoleSMatrix`): a dipole `(x, y)` that scatters forces
one of `(x, z)` and `(z, y)` to scatter, and `z` can be chosen far away and at the same distance
from `x` and `y`. For an amplitude that depends on the impact parameter this argument fails, since a
large dipole can miss a target of finite extent.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the dipole
amplitude.

## Main definitions

- `SmallX.largeDipoles`: the filter of large dipoles on the pairs of endpoints.

## Main results

- `SmallX.eventually_largeDipoles_iff`: a property holds for large dipoles if and only if it holds
  for all dipoles larger than some size; `SmallX.tendsto_largeDipoles_iff` characterises
  convergence to the filter.
- `SmallX.tendsto_golecBiernatWusthoff_largeDipoles`: the Golec-Biernat-Wüsthoff amplitude tends to
  one.
- `SmallX.IsAdmissible.apply_le_four_mul_apply`: a lower bound for isotropic admissible amplitudes.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Filter
open scoped Topology

/-! ### The filter of large dipoles -/

/-- The filter of **large dipoles** on the pairs of endpoints: a property holds eventually if it
holds for all dipoles larger than some size, at every impact parameter. -/
def largeDipoles : Filter (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  comap (fun p ↦ ‖p.1 - p.2‖) atTop

/-- A property holds for large dipoles if and only if it holds for all dipoles whose size is at
least some `R`. -/
theorem eventually_largeDipoles_iff
    {P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᶠ p in largeDipoles, P p) ↔ ∃ R : ℝ, ∀ x y, R ≤ ‖x - y‖ → P (x, y) := by
  simp only [largeDipoles, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨R, h⟩ ↦ ⟨R, fun x y hxy ↦ h _ hxy (x, y) rfl⟩,
    fun ⟨R, h⟩ ↦ ⟨R, fun r hr p hp ↦ h p.1 p.2 (hp ▸ hr)⟩⟩

/-- A family of dipoles tends to large dipoles if and only if their size tends to infinity. -/
theorem tendsto_largeDipoles_iff {ι : Type*} {l : Filter ι}
    {f : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    Tendsto f l largeDipoles ↔ Tendsto (fun i ↦ ‖(f i).1 - (f i).2‖) l atTop :=
  tendsto_comap_iff

/-- The size of the dipole tends to infinity along the filter of large dipoles. -/
theorem tendsto_norm_sub_largeDipoles :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖)
      largeDipoles atTop :=
  tendsto_largeDipoles_iff.1 tendsto_id

/-- There are arbitrarily large dipoles. -/
instance : largeDipoles.NeBot := by
  refine comap_neBot fun t ht ↦ ?_
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (le_max_right R 0)
  exact ⟨(x, 0), hR _ (by simp [hx])⟩

/-- Limits for large dipoles can be exchanged with integrals by dominated convergence. -/
instance : largeDipoles.IsCountablyGenerated :=
  inferInstanceAs (comap _ atTop).IsCountablyGenerated

/-! ### Amplitudes for large dipoles -/

/-- A Golec-Biernat-Wüsthoff amplitude at a non-zero saturation scale tends to one for large
dipoles. -/
theorem tendsto_golecBiernatWusthoff_largeDipoles {Qs : ℝ} (hQs : Qs ≠ 0) :
    Tendsto (fun p ↦ golecBiernatWusthoff Qs p.1 p.2) largeDipoles (𝓝 1) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_sub_largeDipoles).const_mul_atTop
      (by positivity : 0 < Qs ^ 2 / 4))).const_sub 1
  simpa [golecBiernatWusthoff_def, Function.comp_def] using h

/-- **An isotropic admissible amplitude does not decrease much with the size of the dipole.** If the
admissible amplitude `N` depends only on the size of the dipole, then `N x y ≤ 4 N x' y'` for every
dipole `(x', y')` of at least half the size of `(x, y)`. A non-zero `N` is thus bounded below by a
positive constant for large dipoles. -/
theorem IsAdmissible.apply_le_four_mul_apply
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ} (hN : IsAdmissible N)
    (hiso : ∀ x y x' y', ‖x - y‖ = ‖x' - y'‖ → N x y = N x' y')
    {x y x' y' : EuclideanSpace ℝ (Fin 2)} (h : ‖x - y‖ / 2 ≤ ‖x' - y'‖) :
    N x y ≤ 4 * N x' y' := by
  obtain ⟨z, hxz, hzy⟩ := exists_norm_sub_eq_and_norm_sub_eq h
  have := apply_le_two_mul_add_of_posSemidef_dipoleSMatrix hN.posSemidef_dipoleSMatrix
    (hN.apply_self x) (hN.apply_self y) (hN.apply_self z)
  rw [hiso _ _ _ _ hxz, hiso _ _ _ _ hzy] at this
  linarith

end SmallX
end QFT
end EpsilonEridani
