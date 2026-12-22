/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Completeness of the spherical harmonics

The degree subspaces have dense span by the harmonic polynomial decomposition and
Stone–Weierstrass theorem, via `TauCeti.topologicalClosure_iSup_map_toLp_harmonicSphereRestriction`.
The orthonormal family on the two-sphere therefore gives a Hilbert basis with the same
continuous representatives as `sphericalHarmonic`. This is the angular basis for partial waves.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Chapter IV, Section 2.
-/

public section

open MeasureTheory MvPolynomial

namespace EpsilonEridani

variable {σ : Type*} [Fintype σ] (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]

/-- The subspaces of spherical harmonics of all degrees together have dense span in `L²(S)`. -/
theorem topologicalClosure_iSup_sphericalHarmonicSubmodule :
    (⨆ l, sphericalHarmonicSubmodule σ μ l).topologicalClosure = ⊤ := by
  simp_rw [sphericalHarmonicSubmodule_eq_map]
  exact TauCeti.topologicalClosure_iSup_map_toLp_harmonicSphereRestriction 2 (by simp) μ.toSphere

variable (ν : Measure (EuclideanSpace ℝ (Fin 3))) [ν.IsAddHaarMeasure]

/-- The span of the chosen spherical harmonics is dense in `L²` of the two-sphere. -/
theorem topologicalClosure_span_sphericalHarmonicLp :
    (Submodule.span ℝ (Set.range (sphericalHarmonicLp ν))).topologicalClosure = ⊤ := by
  have heq : Set.range (sphericalHarmonicLp ν) =
      ⋃ l, Set.range (fun m ↦ sphericalHarmonicLp ν ⟨l, m⟩) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, Sigma.exists]
  rw [heq, Submodule.span_iUnion]
  simp_rw [span_sphericalHarmonicLp]
  exact topologicalClosure_iSup_sphericalHarmonicSubmodule ν

/-- The real spherical harmonics on the two-sphere, indexed by degree and a basis index,
form a Hilbert basis of `L²` of the sphere. -/
noncomputable def sphericalHarmonicHilbertBasis :
    HilbertBasis (Σ l : ℕ, Fin (2 * l + 1)) ℝ (Lp ℝ 2 ν.toSphere) :=
  HilbertBasis.mk (orthonormal_sphericalHarmonicLp ν)
    (topologicalClosure_span_sphericalHarmonicLp ν).ge

/-- The vectors of the Hilbert basis are the chosen spherical harmonics
`sphericalHarmonicLp ν i`. -/
@[simp]
theorem sphericalHarmonicHilbertBasis_apply (i : Σ l : ℕ, Fin (2 * l + 1)) :
    sphericalHarmonicHilbertBasis ν i = sphericalHarmonicLp ν i := by
  simp [sphericalHarmonicHilbertBasis]

end EpsilonEridani
