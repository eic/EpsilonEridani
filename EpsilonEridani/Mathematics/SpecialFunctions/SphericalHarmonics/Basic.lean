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
* `EpsilonEridani.sphericalHarmonicLp μ`: the family `(l, m) ↦ sphericalHarmonicBasis μ l m` of all
  these basis vectors, as elements of `L²(S², μ.toSphere)`.
* `EpsilonEridani.sphericalHarmonic μ i`: the continuous function on `S²` representing
  `sphericalHarmonicLp μ i`, giving the spherical harmonics pointwise values (as Mathlib's
  `AddCircle.fourier` represents `AddCircle.fourierLp`).

## Main statements

* `EpsilonEridani.finrank_sphericalHarmonicSubmodule`:
  `dim sphericalHarmonicSubmodule σ μ l = dim H_l`.
* `EpsilonEridani.finrank_sphericalHarmonicSubmodule_of_card_eq_three`: in three dimensions this
  dimension is `2 l + 1`.
* `EpsilonEridani.isOrtho_sphericalHarmonicSubmodule`: spherical harmonics of different degrees are
  orthogonal in `L²(S)`.
* `EpsilonEridani.orthonormal_sphericalHarmonicLp`: the family `sphericalHarmonicLp μ` on `S²` is
  orthonormal in `L²(S², μ.toSphere)`.
* `EpsilonEridani.integral_sphericalHarmonic_mul_sphericalHarmonic`: the same orthonormality as
  integrals of the continuous spherical harmonics against `μ.toSphere`.
* `EpsilonEridani.toLp_eq_sphericalHarmonicLp_iff`: `sphericalHarmonic μ i` is the unique
  continuous function whose `L²` class is `sphericalHarmonicLp μ i`.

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

/-- The degree subspace is the image in `L²` of the range of harmonic sphere restriction. -/
theorem sphericalHarmonicSubmodule_eq_map (l : ℕ) :
    sphericalHarmonicSubmodule σ μ l =
      (LinearMap.range (harmonicSphereRestriction (R := ℝ) σ l)).map
        (ContinuousMap.toLp 2 μ.toSphere ℝ).toLinearMap :=
  LinearMap.range_comp _ _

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
  -- `ContinuousMap.inner_toLp` puts the second argument first (`g x * conj (f x)`), so the
  -- orthogonality lemma is applied with `q` before `p`.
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
and need not be the standard complex spherical harmonics `Y_lm`. Their continuous representatives
are `sphericalHarmonic μ i`. -/
noncomputable def sphericalHarmonicLp (i : Σ l : ℕ, Fin (2 * l + 1)) : Lp ℝ 2 μ.toSphere :=
  sphericalHarmonicBasis μ i.1 i.2

/-- The vectors of the basis `sphericalHarmonicBasis μ l`, viewed in `L²` of the sphere, are the
spherical harmonics `sphericalHarmonicLp μ ⟨l, m⟩`. -/
@[simp]
theorem coe_sphericalHarmonicBasis (l : ℕ) (m : Fin (2 * l + 1)) :
    (sphericalHarmonicBasis μ l m : Lp ℝ 2 μ.toSphere) = sphericalHarmonicLp μ ⟨l, m⟩ :=
  (rfl)

/-- The spherical harmonic `sphericalHarmonicLp μ ⟨l, m⟩` has degree `l`. -/
theorem sphericalHarmonicLp_mem_sphericalHarmonicSubmodule (l : ℕ) (m : Fin (2 * l + 1)) :
    sphericalHarmonicLp μ ⟨l, m⟩ ∈ sphericalHarmonicSubmodule (Fin 3) μ l := by
  rw [← coe_sphericalHarmonicBasis]
  exact SetLike.coe_mem _

/-- The **spherical harmonic** `sphericalHarmonic μ i` as a continuous function on the two-sphere:
the restriction to the sphere of a harmonic homogeneous polynomial of degree `i.1` whose `L²` class
is `sphericalHarmonicLp μ i`. It is the only continuous representative of `sphericalHarmonicLp μ i`
(`toLp_eq_sphericalHarmonicLp_iff`), so it gives the spherical harmonics pointwise values. -/
noncomputable def sphericalHarmonic (i : Σ l : ℕ, Fin (2 * l + 1)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
  sphereEval (mem_sphericalHarmonicSubmodule_iff.1
    (sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ i.1 i.2)).choose

/-- The defining property of `sphericalHarmonic μ i`, unpacked once from the choice: it is the
restriction to the sphere of a harmonic homogeneous polynomial of degree `i.1`, and its `L²` class
is `sphericalHarmonicLp μ i`. The public API is `exists_sphereEval_eq_sphericalHarmonic` and
`toLp_sphericalHarmonic`. -/
private theorem sphericalHarmonic_spec (i : Σ l : ℕ, Fin (2 * l + 1)) :
    ∃ p ∈ harmonicSubmodule (Fin 3) ℝ i.1, sphereEval p = sphericalHarmonic μ i ∧
      ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonic μ i) = sphericalHarmonicLp μ i := by
  -- `sphericalHarmonic μ i` unfolds to `sphereEval` of the chosen polynomial, and
  -- `⟨i.1, i.2⟩ = i` holds by structure eta.
  obtain ⟨hp, hpf⟩ := (mem_sphericalHarmonicSubmodule_iff.1
    (sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ i.1 i.2)).choose_spec
  exact ⟨_, hp, rfl, hpf⟩

/-- The `L²` class of the spherical harmonic `sphericalHarmonic μ i` is
`sphericalHarmonicLp μ i`. -/
@[simp]
theorem toLp_sphericalHarmonic (i : Σ l : ℕ, Fin (2 * l + 1)) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonic μ i) = sphericalHarmonicLp μ i := by
  obtain ⟨_, _, _, h⟩ := sphericalHarmonic_spec μ i
  exact h

/-- The `L²` class of each degree-`l` basis harmonic belongs to the degree-`l` subspace. -/
theorem toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule (l : ℕ) (m : Fin (2 * l + 1)) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonic μ ⟨l, m⟩) ∈
      sphericalHarmonicSubmodule (Fin 3) μ l := by
  rw [toLp_sphericalHarmonic]
  exact sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ l m

/-- A continuous function on the two-sphere represents `sphericalHarmonicLp μ i` in `L²` exactly
when it is the spherical harmonic `sphericalHarmonic μ i`. -/
theorem toLp_eq_sphericalHarmonicLp_iff {i : Σ l : ℕ, Fin (2 * l + 1)}
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)} :
    ContinuousMap.toLp 2 μ.toSphere ℝ f = sphericalHarmonicLp μ i ↔ f = sphericalHarmonic μ i := by
  rw [← toLp_sphericalHarmonic μ i]
  exact (ContinuousMap.toLp_injective μ.toSphere).eq_iff

/-- The spherical harmonic `sphericalHarmonic μ ⟨l, m⟩` is the restriction to the sphere of a
harmonic homogeneous polynomial of degree `l`. -/
theorem exists_sphereEval_eq_sphericalHarmonic (l : ℕ) (m : Fin (2 * l + 1)) :
    ∃ p ∈ harmonicSubmodule (Fin 3) ℝ l, sphereEval p = sphericalHarmonic μ ⟨l, m⟩ := by
  obtain ⟨p, hp, hpf, _⟩ := sphericalHarmonic_spec μ ⟨l, m⟩
  exact ⟨p, hp, hpf⟩

/-- The spherical harmonics `sphericalHarmonicLp μ ⟨l, m⟩`, `m : Fin (2 l + 1)`, span the
spherical harmonics of degree `l`. -/
theorem span_sphericalHarmonicLp (l : ℕ) :
    Submodule.span ℝ (Set.range fun m ↦ sphericalHarmonicLp μ ⟨l, m⟩) =
      sphericalHarmonicSubmodule (Fin 3) μ l :=
  (Submodule.span_range_subtype_eq_top_iff _
    (sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ l)).1
    (by simpa [← coe_sphericalHarmonicBasis] using (sphericalHarmonicBasis μ l).toBasis.span_eq)

/-- **Orthonormality of the spherical harmonics**: the family `sphericalHarmonicLp μ` on the
two-sphere is orthonormal in `L²(S², μ.toSphere)`, across all degrees `l` and all
`m : Fin (2 l + 1)`. -/
theorem orthonormal_sphericalHarmonicLp : Orthonormal ℝ (sphericalHarmonicLp μ) := by
  have hV := orthogonalFamily_sphericalHarmonicSubmodule (σ := Fin 3) (μ := μ)
  have h := hV.orthonormal_sigma_orthonormal fun l ↦ (sphericalHarmonicBasis μ l).orthonormal
  -- `h` is about `fun i ↦ (V i.1).subtypeₗᵢ (sphericalHarmonicBasis μ i.1 i.2)`; `subtypeₗᵢ`
  -- acts as the coercion (`Submodule.coe_subtypeₗᵢ`), which `coe_sphericalHarmonicBasis` turns
  -- into `sphericalHarmonicLp μ ⟨i.1, i.2⟩`.
  simpa [Submodule.coe_subtypeₗᵢ] using h

/-- Each normalized spherical harmonic is nonzero as a continuous function. -/
@[simp]
theorem sphericalHarmonic_ne_zero (i : Σ l : ℕ, Fin (2 * l + 1)) :
    sphericalHarmonic μ i ≠ 0 := by
  intro h
  apply (orthonormal_sphericalHarmonicLp μ).ne_zero i
  rw [← toLp_sphericalHarmonic, h]
  simp

/-- The `L²` class `sphericalHarmonicLp μ i` agrees almost everywhere with the continuous spherical
harmonic `sphericalHarmonic μ i`. -/
theorem coeFn_sphericalHarmonicLp (i : Σ l : ℕ, Fin (2 * l + 1)) :
    sphericalHarmonicLp μ i =ᵐ[μ.toSphere] sphericalHarmonic μ i := by
  rw [← toLp_sphericalHarmonic μ i]
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ.toSphere _

/-- The normalized spherical harmonic of degree zero is a nonzero constant. The
sign depends on the choice of real orthonormal basis. -/
theorem exists_ne_zero_sphericalHarmonic_zero_eq_const :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      sphericalHarmonic μ ⟨0, 0⟩ ω = c := by
  obtain ⟨p, hp, heq⟩ := exists_sphereEval_eq_sphericalHarmonic μ 0 0
  have hdeg := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr
    (MvPolynomial.mem_harmonicSubmodule_iff.1 hp).1
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg
  have hval (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      sphericalHarmonic μ ⟨0, 0⟩ ω = p.coeff 0 := by
    rw [← heq, hc]
    simp
  refine ⟨p.coeff 0, ?_, hval⟩
  intro hz
  apply sphericalHarmonic_ne_zero μ ⟨0, 0⟩
  ext ω
  simpa only [hz, zero_apply] using hval ω

/-- **Orthonormality of the spherical harmonics with respect to the sphere measure**: the
continuous spherical harmonics satisfy `∫ Y_i Y_j dμ.toSphere = δ_ij`. -/
theorem integral_sphericalHarmonic_mul_sphericalHarmonic (i j : Σ l : ℕ, Fin (2 * l + 1)) :
    ∫ x, sphericalHarmonic μ i x * sphericalHarmonic μ j x ∂μ.toSphere =
      if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (orthonormal_sphericalHarmonicLp μ) i j
  rw [← toLp_sphericalHarmonic μ i, ← toLp_sphericalHarmonic μ j, ContinuousMap.inner_toLp] at h
  simpa [mul_comm] using h

end Three

end EpsilonEridani
