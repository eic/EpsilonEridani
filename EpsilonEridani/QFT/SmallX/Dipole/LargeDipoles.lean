/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
import EpsilonEridani.Mathematics.Geometry.Euclidean.PerpBisector

/-!
# Dipole amplitudes for large dipoles

This file defines the filter `SmallX.largeDipoles` of large dipoles, along which the size `‖x - y‖`
tends to infinity uniformly in the impact parameter, and describes the amplitudes `N x y` there. The
limit of an amplitude along this filter, or a lower bound for large dipoles, controls the growth of
the solutions of the linear small-`x` evolution equation.

A Golec-Biernat-Wüsthoff amplitude at a non-zero saturation scale tends to one for large dipoles.
More generally, no non-zero admissible amplitude that depends only on the size of the dipole tends
to zero for large dipoles. The reason is that, for a colour-transparent amplitude with a
positive-semidefinite S-matrix, `N x y` is half the squared distance between the Kolmogorov feature
vectors of `x` and `y`, which may coincide for `x ≠ y`. This gives a quasi-triangle inequality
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
- `SmallX.tendsto_golecBiernatWusthoff_largeDipoles`: the Golec-Biernat-Wüsthoff amplitude at a
  non-zero saturation scale tends to one.
- `SmallX.apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix`: a lower bound for isotropic
  colour-transparent amplitudes with a positive-semidefinite S-matrix, on any Euclidean affine
  space of dimension at least two.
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

/-- The filter of large dipoles is the preimage of the neighbourhoods of infinity under the size of
the dipole. -/
theorem largeDipoles_def : largeDipoles =
    comap (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖) atTop :=
  (rfl)

/-- A property holds for large dipoles if and only if it holds for all dipoles whose size is at
least some `R`. -/
theorem eventually_largeDipoles_iff
    {P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᶠ p in largeDipoles, P p) ↔ ∃ R : ℝ, ∀ x y, R ≤ ‖x - y‖ → P (x, y) := by
  simp [largeDipoles_def, (atTop_basis.comap _).eventually_iff]

/-- A family of dipoles tends to large dipoles if and only if their size tends to infinity. -/
@[simp]
theorem tendsto_largeDipoles_iff {ι : Type*} {l : Filter ι}
    {f : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    Tendsto f l largeDipoles ↔ Tendsto (fun i ↦ ‖(f i).1 - (f i).2‖) l atTop := by
  rw [largeDipoles_def, tendsto_comap_iff, Function.comp_def]

/-- There are arbitrarily large dipoles. -/
instance : largeDipoles.NeBot := by
  rw [largeDipoles_def]
  refine comap_neBot fun t ht ↦ ?_
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (le_max_right R 0)
  exact ⟨(x, 0), hR _ (by simp [hx])⟩

/-- The filter of large dipoles has a countable basis. This is the hypothesis on the filter in the
dominated convergence theorem `MeasureTheory.tendsto_integral_filter_of_dominated_convergence`. -/
instance : largeDipoles.IsCountablyGenerated := by
  rw [largeDipoles_def]
  infer_instance

/-! ### Amplitudes for large dipoles -/

/-- A Golec-Biernat-Wüsthoff amplitude at a non-zero saturation scale tends to one for large
dipoles. -/
theorem tendsto_golecBiernatWusthoff_largeDipoles {Qs : ℝ} (hQs : Qs ≠ 0) :
    Tendsto (fun p ↦ golecBiernatWusthoff Qs p.1 p.2) largeDipoles (𝓝 1) := by
  simp only [golecBiernatWusthoff_eq_profile]
  exact (tendsto_golecBiernatWusthoffProfile_atTop hQs).comp
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_largeDipoles_iff.1 tendsto_id))

/-- **An isotropic amplitude does not decrease much with the size of the dipole.** If the amplitude
`N` is colour transparent, has a positive-semidefinite S-matrix and depends only on the size of the
dipole, then `N x y ≤ 4 N x' y'` for every dipole `(x', y')` of at least half the size of `(x, y)`.
A non-zero `N`, for instance a non-zero admissible one, is thus bounded below by a positive constant
for large dipoles. The endpoints may lie in any Euclidean affine space of dimension at least two. -/
theorem apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (hV : 2 ≤ Module.rank ℝ V) {N : P → P → ℝ}
    (hS : (dipoleSMatrix N).PosSemidef) (h₀ : ∀ x, N x x = 0)
    (hiso : ∀ x y x' y', dist x y = dist x' y' → N x y = N x' y')
    {x y x' y' : P} (h : dist x y / 2 ≤ dist x' y') :
    N x y ≤ 4 * N x' y' := by
  obtain ⟨z, hxz, hzy⟩ := EuclideanGeometry.exists_dist_eq_and_dist_eq hV h
  have := apply_le_two_mul_add_of_posSemidef_dipoleSMatrix hS (h₀ x) (h₀ y) (h₀ z)
  rw [hiso _ _ _ _ hxz, hiso _ _ _ _ hzy] at this
  linarith

end SmallX
end QFT
end EpsilonEridani
