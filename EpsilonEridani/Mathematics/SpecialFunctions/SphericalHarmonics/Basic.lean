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

Let `S` be the unit sphere of `ℝⁿ = EuclideanSpace ℝ σ`, carrying the sphere measure `μ.toSphere`
induced by an additive Haar measure `μ` (a constant multiple of the surface measure, equal to it
when `μ = volume`). The spherical harmonics of degree `l` are the restrictions to `S` of the
harmonic homogeneous polynomials of degree `l`, here viewed as elements of the Hilbert space
`L²(S, μ.toSphere)`:

`sphericalHarmonicSubmodule σ μ l = {[p|_S] : p ∈ H_l} ⊆ L²(S)`.

The definition and the dimension count transport TauCeti's
`MvPolynomial.harmonicSphereRestriction`, `MvPolynomial.harmonicSphereRestriction_injective` and
`MvPolynomial.finrank_range_harmonicSphereRestriction` (in
`TauCeti/Analysis/MvPolynomial/Sphere.lean`) to `L²` via `ContinuousMap.toLp_injective`.

This file proves the two properties of these subspaces that make them a basis-independent
replacement for a basis of spherical harmonics:

* restriction to `S` followed by the passage to `L²` loses nothing, so
  `sphericalHarmonicSubmodule σ μ l` has the dimension of `H_l`, which in three variables is
  `2 l + 1`;
* the subspaces of different degrees are orthogonal, by the orthogonality of harmonic polynomials
  of different degrees on the sphere (`MvPolynomial.integral_sphereEval_mul_eq_zero_of_ne`).

On the two-sphere `S² ⊆ ℝ³`, an orthonormal basis of each `sphericalHarmonicSubmodule (Fin 3) μ l`,
indexed by `Fin (2 l + 1)`, therefore assembles into an orthonormal family of real spherical
harmonics indexed by the pairs `(l, m)` with `m : Fin (2 l + 1)`. The basis within a degree is an
arbitrary orthonormal basis: any orthogonal change of basis within degree `l` is allowed, the
vectors are real-valued and need not be eigenfunctions of `L_z`, and `m` is a bare index unrelated
to the magnetic quantum number or to the Condon–Shortley functions `Y_lm`. The results below hold
for every such choice.

## Main definitions

* `EpsilonEridani.sphericalHarmonicSubmodule σ μ l`: the spherical harmonics of degree `l` as a
  subspace of `L²(S, μ.toSphere)`.
* `EpsilonEridani.sphericalHarmonicBasis μ l`: an orthonormal basis of
  `sphericalHarmonicSubmodule (Fin 3) μ l`, indexed by `Fin (2 l + 1)`.
* `EpsilonEridani.sphericalHarmonic μ`: the family `(l, m) ↦ sphericalHarmonicBasis μ l m` of all
  these basis vectors.
* `EpsilonEridani.sphericalHarmonicFun μ i`: the continuous function on `S²` representing
  `sphericalHarmonic μ i`.

## Main statements

* `EpsilonEridani.finrank_sphericalHarmonicSubmodule`:
  `dim sphericalHarmonicSubmodule σ μ l = dim H_l`.
* `EpsilonEridani.finrank_sphericalHarmonicSubmodule_of_card_eq_three`: in three dimensions this
  dimension is `2 l + 1`.
* `EpsilonEridani.isOrtho_sphericalHarmonicSubmodule`: spherical harmonics of different degrees are
  orthogonal in `L²(S)`.
* `EpsilonEridani.orthonormal_sphericalHarmonic`: the family `sphericalHarmonic μ` on `S²` is
  orthonormal in `L²(S², μ.toSphere)`.
* `EpsilonEridani.toLp_eq_sphericalHarmonic_iff`: `sphericalHarmonicFun μ i` is the unique
  continuous function whose `L²` class is `sphericalHarmonic μ i`.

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
noncomputable def sphericalHarmonicSubmodule (l : ℕ) : Submodule ℝ (Lp ℝ 2 μ.toSphere) :=
  LinearMap.range ((ContinuousMap.toLp 2 μ.toSphere ℝ).toLinearMap ∘ₗ harmonicSphereRestriction σ l)

variable {σ μ}

/-- An element of `L²` of the sphere is a spherical harmonic of degree `l` exactly when it is the
`L²` class of the restriction to the sphere of a harmonic homogeneous polynomial of degree `l`. -/
theorem mem_sphericalHarmonicSubmodule_iff {l : ℕ} {f : Lp ℝ 2 μ.toSphere} :
    f ∈ sphericalHarmonicSubmodule σ μ l ↔
      ∃ p ∈ harmonicSubmodule σ ℝ l, ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) = f := by
  simp [sphericalHarmonicSubmodule]

/-- The `L²` class of the restriction to the sphere of a harmonic homogeneous polynomial of degree
`l` is a spherical harmonic of degree `l`. -/
theorem toLp_sphereEval_mem_sphericalHarmonicSubmodule {l : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ harmonicSubmodule σ ℝ l) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) ∈ sphericalHarmonicSubmodule σ μ l :=
  mem_sphericalHarmonicSubmodule_iff.2 ⟨p, hp, rfl⟩

instance (l : ℕ) : FiniteDimensional ℝ (sphericalHarmonicSubmodule σ μ l) :=
  LinearMap.finiteDimensional_range _

/-- The spherical harmonics of degree `l` in `L²` of the sphere have the dimension of the
harmonic homogeneous polynomials of degree `l`. -/
theorem finrank_sphericalHarmonicSubmodule [Nonempty σ] (l : ℕ) :
    finrank ℝ (sphericalHarmonicSubmodule σ μ l) = finrank ℝ (harmonicSubmodule σ ℝ l) :=
  LinearMap.finrank_range_of_inj
    ((ContinuousMap.toLp_injective μ.toSphere).comp (harmonicSphereRestriction_injective l))

/-- **The dimension of the spherical harmonics of degree `l` in three dimensions** is `2 l + 1`. -/
theorem finrank_sphericalHarmonicSubmodule_of_card_eq_three (h3 : Fintype.card σ = 3) (l : ℕ) :
    finrank ℝ (sphericalHarmonicSubmodule σ μ l) = 2 * l + 1 := by
  have : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  rw [finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_of_card_eq_three h3]

/-- **Spherical harmonics of different degrees are orthogonal** in `L²` of the sphere. -/
theorem isOrtho_sphericalHarmonicSubmodule {l m : ℕ} (hlm : l ≠ m) :
    sphericalHarmonicSubmodule σ μ l ⟂ sphericalHarmonicSubmodule σ μ m := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ hf _ hg
  obtain ⟨p, hp, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.1 hf
  obtain ⟨q, hq, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.1 hg
  simpa [ContinuousMap.inner_toLp] using integral_sphereEval_mul_eq_zero_of_ne μ hq hp hlm.symm

/-- The spherical harmonics of the various degrees form an orthogonal family of subspaces of
`L²` of the sphere. -/
theorem orthogonalFamily_sphericalHarmonicSubmodule :
    OrthogonalFamily ℝ (fun l ↦ sphericalHarmonicSubmodule σ μ l)
      (fun l ↦ (sphericalHarmonicSubmodule σ μ l).subtypeₗᵢ) :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hlm ↦ isOrtho_sphericalHarmonicSubmodule hlm

end General

section Three

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

/-- An orthonormal basis of the spherical harmonics of degree `l` on the two-sphere, indexed by
`Fin (2 l + 1)`. It is an arbitrary orthonormal basis: any orthogonal change of basis within
degree `l` would do, and the index `m : Fin (2 l + 1)` is unrelated to the magnetic quantum
number. -/
noncomputable def sphericalHarmonicBasis (l : ℕ) :
    OrthonormalBasis (Fin (2 * l + 1)) ℝ (sphericalHarmonicSubmodule (Fin 3) μ l) :=
  (stdOrthonormalBasis ℝ _).reindex
    (finCongr (finrank_sphericalHarmonicSubmodule_of_card_eq_three (Fintype.card_fin 3) l))

/-- The **spherical harmonics** on the two-sphere, indexed by the pairs `(l, m)` with
`m : Fin (2 l + 1)`, as elements of `L²(S², μ.toSphere)`: the vectors of the chosen orthonormal
bases `sphericalHarmonicBasis μ l` of the spherical harmonics of each degree `l`. These are real
and need not be the standard complex spherical harmonics `Y_lm`. -/
noncomputable def sphericalHarmonic (i : Σ l : ℕ, Fin (2 * l + 1)) : Lp ℝ 2 μ.toSphere :=
  sphericalHarmonicBasis μ i.1 i.2

@[simp]
theorem sphericalHarmonic_mk (l : ℕ) (m : Fin (2 * l + 1)) :
    sphericalHarmonic μ ⟨l, m⟩ = sphericalHarmonicBasis μ l m :=
  (rfl)

/-- The spherical harmonic `sphericalHarmonic μ ⟨l, m⟩` has degree `l`. -/
theorem sphericalHarmonic_mem_sphericalHarmonicSubmodule (l : ℕ) (m : Fin (2 * l + 1)) :
    sphericalHarmonic μ ⟨l, m⟩ ∈ sphericalHarmonicSubmodule (Fin 3) μ l := by
  rw [sphericalHarmonic_mk]
  exact SetLike.coe_mem _

/-- The continuous function on the two-sphere representing the spherical harmonic
`sphericalHarmonic μ i`: the restriction to the sphere of a harmonic homogeneous polynomial of
degree `i.1` whose `L²` class is `sphericalHarmonic μ i`. It is the only continuous
representative (`toLp_eq_sphericalHarmonic_iff`), so it gives pointwise values to
`sphericalHarmonic μ i`. -/
noncomputable def sphericalHarmonicFun (i : Σ l : ℕ, Fin (2 * l + 1)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
  sphereEval (mem_sphericalHarmonicSubmodule_iff.1
    (sphericalHarmonic_mem_sphericalHarmonicSubmodule μ i.1 i.2)).choose

/-- The `L²` class of `sphericalHarmonicFun μ i` is the spherical harmonic
`sphericalHarmonic μ i`. -/
@[simp]
theorem toLp_sphericalHarmonicFun (i : Σ l : ℕ, Fin (2 * l + 1)) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonicFun μ i) = sphericalHarmonic μ i :=
  (mem_sphericalHarmonicSubmodule_iff.1
    (sphericalHarmonic_mem_sphericalHarmonicSubmodule μ i.1 i.2)).choose_spec.2

/-- A continuous function on the two-sphere represents the spherical harmonic
`sphericalHarmonic μ i` in `L²` exactly when it is `sphericalHarmonicFun μ i`. -/
theorem toLp_eq_sphericalHarmonic_iff {i : Σ l : ℕ, Fin (2 * l + 1)}
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)} :
    ContinuousMap.toLp 2 μ.toSphere ℝ f = sphericalHarmonic μ i ↔ f = sphericalHarmonicFun μ i := by
  rw [← toLp_sphericalHarmonicFun μ i]
  exact (ContinuousMap.toLp_injective μ.toSphere).eq_iff

/-- The continuous representative `sphericalHarmonicFun μ ⟨l, m⟩` is the restriction to the
sphere of a harmonic homogeneous polynomial of degree `l`. -/
theorem exists_sphereEval_eq_sphericalHarmonicFun (l : ℕ) (m : Fin (2 * l + 1)) :
    ∃ p ∈ harmonicSubmodule (Fin 3) ℝ l, sphereEval p = sphericalHarmonicFun μ ⟨l, m⟩ :=
  ⟨_, (mem_sphericalHarmonicSubmodule_iff.1
    (sphericalHarmonic_mem_sphericalHarmonicSubmodule μ l m)).choose_spec.1, rfl⟩

/-- Each spherical harmonic `sphericalHarmonic μ ⟨l, m⟩` is the `L²` class of the restriction to
the sphere of a harmonic homogeneous polynomial of degree `l`. -/
theorem exists_toLp_sphereEval_eq_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1)) :
    ∃ p ∈ harmonicSubmodule (Fin 3) ℝ l,
      ContinuousMap.toLp 2 μ.toSphere ℝ (sphereEval p) = sphericalHarmonic μ ⟨l, m⟩ := by
  obtain ⟨p, hp, hpf⟩ := exists_sphereEval_eq_sphericalHarmonicFun μ l m
  exact ⟨p, hp, (toLp_eq_sphericalHarmonic_iff μ).2 hpf⟩

/-- The spherical harmonics `sphericalHarmonic μ ⟨l, m⟩`, `m : Fin (2 l + 1)`, span the spherical
harmonics of degree `l`. -/
theorem span_sphericalHarmonic (l : ℕ) :
    Submodule.span ℝ (Set.range fun m ↦ sphericalHarmonic μ ⟨l, m⟩) =
      sphericalHarmonicSubmodule (Fin 3) μ l :=
  (Submodule.span_range_subtype_eq_top_iff _
    (sphericalHarmonic_mem_sphericalHarmonicSubmodule μ l)).1
    (by simpa using (sphericalHarmonicBasis μ l).toBasis.span_eq)

/-- **Orthonormality of the spherical harmonics**: the family `sphericalHarmonic μ` on the
two-sphere is orthonormal in `L²(S², μ.toSphere)`, across all degrees `l` and all
`m : Fin (2 l + 1)`. -/
theorem orthonormal_sphericalHarmonic : Orthonormal ℝ (sphericalHarmonic μ) := by
  have hV := orthogonalFamily_sphericalHarmonicSubmodule (σ := Fin 3) (μ := μ)
  have h := hV.orthonormal_sigma_orthonormal fun l ↦ (sphericalHarmonicBasis μ l).orthonormal
  -- `sphericalHarmonic` is not exposed, so match it to the shape of `h` by its defining equation.
  have heq : sphericalHarmonic μ = fun i ↦
      (sphericalHarmonicSubmodule (Fin 3) μ i.1).subtypeₗᵢ (sphericalHarmonicBasis μ i.1 i.2) :=
    funext fun i ↦ sphericalHarmonic_mk μ i.1 i.2
  rw [heq]
  exact h

end Three

end EpsilonEridani
