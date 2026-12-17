/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.MvPolynomial.SphereExtensions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spherical harmonics in `L²` of the unit sphere

Let `S` be the unit sphere of `ℝⁿ = EuclideanSpace ℝ σ`, carrying the surface measure
`μ.toSphere` of an additive Haar measure `μ`. The spherical harmonics of degree `l` are the
restrictions to `S` of the harmonic homogeneous polynomials of degree `l`, here viewed as
elements of the Hilbert space `L²(S, μ.toSphere)`:

`sphericalHarmonics σ μ l = {[p|_S] : p ∈ H_l} ⊆ L²(S)`.

This file proves the two properties of these subspaces that make them a basis-independent
replacement for the `Y_lm`:

* restriction to `S` followed by the passage to `L²` loses nothing, so `sphericalHarmonics σ μ l`
  has the dimension of `H_l`, which in three variables is `2 l + 1`;
* the subspaces of different degrees are orthogonal, by the orthogonality of harmonic polynomials
  of different degrees on the sphere (`MvPolynomial.integral_sphereEval_mul_eq_zero_of_ne`).

On the two-sphere `S² ⊆ ℝ³`, an orthonormal basis of each `sphericalHarmonics (Fin 3) μ l`,
indexed by `Fin (2 l + 1)`, therefore assembles into an orthonormal family of spherical
harmonics indexed by the pairs `(l, m)` with `m : Fin (2 l + 1)`. The basis within a degree is a
choice: no phase or ordering convention, such as that of Condon and Shortley, is fixed, and the
results below hold for every choice.

## Main definitions

* `EpsilonEridani.sphericalHarmonics σ μ l`: the spherical harmonics of degree `l` as a subspace of
  `L²(S, μ.toSphere)`.
* `EpsilonEridani.sphericalHarmonicBasis μ l`: an orthonormal basis of
  `sphericalHarmonics (Fin 3) μ l`, indexed by `Fin (2 l + 1)`.
* `EpsilonEridani.sphericalHarmonic μ`: the family `(l, m) ↦ Y_lm` of all these basis vectors.

## Main statements

* `EpsilonEridani.finrank_sphericalHarmonics`: `dim sphericalHarmonics σ μ l = dim H_l`.
* `EpsilonEridani.finrank_sphericalHarmonics_of_card_eq_three`: in three dimensions this
  dimension is `2 l + 1`.
* `EpsilonEridani.sphericalHarmonics_isOrtho`: spherical harmonics of different degrees are
  orthogonal in `L²(S)`.
* `EpsilonEridani.orthonormal_sphericalHarmonic`: the `Y_lm` on `S²` are orthonormal.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press (1971), Chapter IV, Section 2.
-/

public section

open MeasureTheory MvPolynomial Module

namespace EpsilonEridani

section General

variable (σ : Type*) [Fintype σ] (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]

/-- The **spherical harmonics of degree `l`** on the unit sphere `S` of `EuclideanSpace ℝ σ`, as a
subspace of `L²(S, μ.toSphere)`: the `L²` classes of the restrictions to `S` of the harmonic
homogeneous polynomials of degree `l`. -/
noncomputable def sphericalHarmonics (l : ℕ) : Submodule ℝ (Lp ℝ 2 μ.toSphere) :=
  LinearMap.range ((ContinuousMap.toLp 2 μ.toSphere ℝ).toLinearMap ∘ₗ harmonicSphereRestriction σ l)

variable {σ μ}

/-- An element of `L²` of the sphere is a spherical harmonic of degree `l` exactly when it is the
`L²` class of the restriction to the sphere of a harmonic homogeneous polynomial of degree `l`. -/
theorem mem_sphericalHarmonics_iff {l : ℕ} {f : Lp ℝ 2 μ.toSphere} :
    f ∈ sphericalHarmonics σ μ l ↔
      ∃ p ∈ harmonicSubmodule σ ℝ l, ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) = f := by
  simp [sphericalHarmonics]

/-- The `L²` class of the restriction to the sphere of a harmonic homogeneous polynomial of degree
`l` is a spherical harmonic of degree `l`. -/
theorem toLp_sphereEval_mem_sphericalHarmonics {l : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ harmonicSubmodule σ ℝ l) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) ∈ sphericalHarmonics σ μ l :=
  mem_sphericalHarmonics_iff.2 ⟨p, hp, rfl⟩

instance (l : ℕ) : FiniteDimensional ℝ (sphericalHarmonics σ μ l) :=
  haveI : FiniteDimensional ℝ (homogeneousSubmodule σ ℝ l) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ ℝ l)
  haveI : FiniteDimensional ℝ (harmonicSubmodule σ ℝ l) :=
    Submodule.finiteDimensional_of_le (harmonicSubmodule_le_homogeneousSubmodule l)
  LinearMap.finiteDimensional_range _

/-- The spherical harmonics of degree `l` in `L²` of the sphere have the dimension of the
harmonic homogeneous polynomials of degree `l`. -/
theorem finrank_sphericalHarmonics [Nonempty σ] (l : ℕ) :
    finrank ℝ (sphericalHarmonics σ μ l) = finrank ℝ (harmonicSubmodule σ ℝ l) :=
  LinearMap.finrank_range_of_inj
    ((ContinuousMap.toLp_injective μ.toSphere).comp (harmonicSphereRestriction_injective l))

/-- **The dimension of the spherical harmonics of degree `l` in three dimensions** is `2 l + 1`. -/
theorem finrank_sphericalHarmonics_of_card_eq_three (h3 : Fintype.card σ = 3) (l : ℕ) :
    finrank ℝ (sphericalHarmonics σ μ l) = 2 * l + 1 := by
  have : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  rw [finrank_sphericalHarmonics, finrank_harmonicSubmodule_of_card_eq_three h3]

/-- **Spherical harmonics of different degrees are orthogonal** in `L²` of the sphere. -/
theorem sphericalHarmonics_isOrtho {l m : ℕ} (hlm : l ≠ m) :
    sphericalHarmonics σ μ l ⟂ sphericalHarmonics σ μ m := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ hf _ hg
  obtain ⟨p, hp, rfl⟩ := mem_sphericalHarmonics_iff.1 hf
  obtain ⟨q, hq, rfl⟩ := mem_sphericalHarmonics_iff.1 hg
  simpa [ContinuousMap.inner_toLp, mul_comm] using integral_sphereEval_mul_eq_zero_of_ne μ hp hq hlm

/-- The spherical harmonics of the various degrees form an orthogonal family of subspaces of
`L²` of the sphere. -/
theorem orthogonalFamily_sphericalHarmonics :
    OrthogonalFamily ℝ (fun l ↦ sphericalHarmonics σ μ l)
      (fun l ↦ (sphericalHarmonics σ μ l).subtypeₗᵢ) :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hlm ↦ sphericalHarmonics_isOrtho hlm

end General

section Three

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

/-- An orthonormal basis of the spherical harmonics of degree `l` on the two-sphere, indexed by
`Fin (2 l + 1)`. It is a choice: no phase or ordering convention is fixed. -/
noncomputable def sphericalHarmonicBasis (l : ℕ) :
    OrthonormalBasis (Fin (2 * l + 1)) ℝ (sphericalHarmonics (Fin 3) μ l) :=
  (stdOrthonormalBasis ℝ _).reindex
    (finCongr (finrank_sphericalHarmonics_of_card_eq_three (Fintype.card_fin 3) l))

/-- The **spherical harmonics** `Y_lm` on the two-sphere, for `m : Fin (2 l + 1)`, as elements of
`L²(S², μ.toSphere)`: the vectors of the orthonormal bases `sphericalHarmonicBasis μ l` of the
spherical harmonics of each degree `l`. -/
noncomputable def sphericalHarmonic (i : Σ l : ℕ, Fin (2 * l + 1)) : Lp ℝ 2 μ.toSphere :=
  sphericalHarmonicBasis μ i.1 i.2

@[simp]
theorem sphericalHarmonic_mk (l : ℕ) (m : Fin (2 * l + 1)) :
    sphericalHarmonic μ ⟨l, m⟩ = sphericalHarmonicBasis μ l m :=
  (rfl)

/-- The spherical harmonic `Y_lm` has degree `l`. -/
theorem sphericalHarmonic_mem_sphericalHarmonics (l : ℕ) (m : Fin (2 * l + 1)) :
    sphericalHarmonic μ ⟨l, m⟩ ∈ sphericalHarmonics (Fin 3) μ l := by
  rw [sphericalHarmonic_mk]
  exact SetLike.coe_mem _

/-- Each spherical harmonic `Y_lm` is the `L²` class of the restriction to the sphere of a
harmonic homogeneous polynomial of degree `l`. -/
theorem exists_toLp_sphereEval_eq_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1)) :
    ∃ p ∈ harmonicSubmodule (Fin 3) ℝ l,
      ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) = sphericalHarmonic μ ⟨l, m⟩ :=
  mem_sphericalHarmonics_iff.1 (sphericalHarmonic_mem_sphericalHarmonics μ l m)

/-- The spherical harmonics `Y_lm`, `m : Fin (2 l + 1)`, span the spherical harmonics of
degree `l`. -/
theorem span_sphericalHarmonic (l : ℕ) :
    Submodule.span ℝ (Set.range fun m ↦ sphericalHarmonic μ ⟨l, m⟩) =
      sphericalHarmonics (Fin 3) μ l := by
  simp only [sphericalHarmonic_mk]
  have h := congrArg (Submodule.map (sphericalHarmonics (Fin 3) μ l).subtype)
    (sphericalHarmonicBasis μ l).toBasis.span_eq
  rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
    OrthonormalBasis.coe_toBasis] at h

/-- **Orthonormality of the spherical harmonics**: the `Y_lm` on the two-sphere are orthonormal
in `L²(S², μ.toSphere)`, across all degrees `l` and all `m : Fin (2 l + 1)`. -/
theorem orthonormal_sphericalHarmonic : Orthonormal ℝ (sphericalHarmonic μ) := by
  have hV := orthogonalFamily_sphericalHarmonics (σ := Fin 3) (μ := μ)
  have h := hV.orthonormal_sigma_orthonormal fun l ↦ (sphericalHarmonicBasis μ l).orthonormal
  -- `sphericalHarmonic` is not exposed, so match it to the shape of `h` by its defining equation.
  have heq : sphericalHarmonic μ = fun i ↦
      (sphericalHarmonics (Fin 3) μ i.1).subtypeₗᵢ (sphericalHarmonicBasis μ i.1 i.2) :=
    funext fun i ↦ sphericalHarmonic_mk μ i.1 i.2
  rw [heq]
  exact h

end Three

end EpsilonEridani
