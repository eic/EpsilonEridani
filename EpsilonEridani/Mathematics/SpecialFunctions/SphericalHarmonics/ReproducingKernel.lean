/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The reproducing kernel of spherical harmonics of fixed degree

The kernel is a finite sum of products of the chosen degree-`l` basis harmonics.
Integration against it recovers every continuous degree-`l` harmonic and vanishes on
the orthogonal complement. Expanding the kernel in any orthonormal basis gives the
same sum of products. This basis independence is a step toward the addition theorem,
which identifies the kernel with a multiple of a Legendre polynomial evaluated at
the inner product of the two directions.

See Stein and Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
Chapter IV, Section 2.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace EpsilonEridani

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The degree-`l` reproducing kernel on the two-sphere, built from the continuous
representatives of the chosen orthonormal basis `sphericalHarmonicBasis μ l`. -/
noncomputable def sphericalHarmonicKernel (l : ℕ) (x : 𝕊) : C(𝕊, ℝ) :=
  ∑ m : Fin (2 * l + 1), sphericalHarmonic μ ⟨l, m⟩ x • sphericalHarmonic μ ⟨l, m⟩

/-- Pointwise formula for the kernel in the chosen basis. -/
theorem sphericalHarmonicKernel_apply (l : ℕ) (x y : 𝕊) :
    sphericalHarmonicKernel μ l x y =
      ∑ m : Fin (2 * l + 1),
        sphericalHarmonic μ ⟨l, m⟩ x * sphericalHarmonic μ ⟨l, m⟩ y := by
  simp [sphericalHarmonicKernel, ContinuousMap.sum_apply]

/-- The kernel is symmetric in its two arguments. -/
theorem sphericalHarmonicKernel_comm (l : ℕ) (x y : 𝕊) :
    sphericalHarmonicKernel μ l x y = sphericalHarmonicKernel μ l y x := by
  simp only [sphericalHarmonicKernel_apply, mul_comm]

/-- The kernel is jointly continuous on the product of two spheres. -/
@[fun_prop]
theorem continuous_sphericalHarmonicKernel (l : ℕ) :
    Continuous (fun p : 𝕊 × 𝕊 ↦ sphericalHarmonicKernel μ l p.1 p.2) := by
  simp_rw [sphericalHarmonicKernel_apply]
  fun_prop

/-- Each section of the kernel is a spherical harmonic of degree `l`. -/
theorem toLp_sphericalHarmonicKernel_mem_sphericalHarmonicSubmodule (l : ℕ) (x : 𝕊) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonicKernel μ l x) ∈
      sphericalHarmonicSubmodule (Fin 3) μ l := by
  rw [sphericalHarmonicKernel, map_sum]
  exact Submodule.sum_mem _ fun m _ ↦ by
    rw [map_smul, toLp_sphericalHarmonic]
    exact Submodule.smul_mem _ _ (sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ l m)

/-- Integration against the kernel sums the degree-`l` Fourier coefficients of any
integrable function against the corresponding basis harmonics. -/
theorem integral_sphericalHarmonicKernel_mul_eq_sum (l : ℕ) (x : 𝕊)
    {f : 𝕊 → ℝ} (hf : Integrable f μ.toSphere) :
    ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere =
      ∑ m : Fin (2 * l + 1), sphericalHarmonic μ ⟨l, m⟩ x *
        ∫ y, sphericalHarmonic μ ⟨l, m⟩ y * f y ∂μ.toSphere := by
  simp only [sphericalHarmonicKernel_apply, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro m _
    apply Integrable.const_mul
    simpa only [mul_comm] using
      hf.mul_continuous_of_compactSpace (sphericalHarmonic μ ⟨l, m⟩).continuous

variable {μ}

/-- Pointwise expansion of the continuous representative `g` of the orthogonal projection
of `f` onto degree `l`, using continuous representatives `Y` of an orthonormal basis. -/
theorem sum_mul_integral_eq_of_sphericalHarmonicBasis {l : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (sphericalHarmonicSubmodule (Fin 3) μ l))
    (Y : ι → C(𝕊, ℝ)) (hY : ∀ i, ContinuousMap.toLp 2 μ.toSphere ℝ (Y i) = b i)
    {f g : C(𝕊, ℝ)} (hg : ContinuousMap.toLp 2 μ.toSphere ℝ g =
      (sphericalHarmonicSubmodule (Fin 3) μ l).starProjection
        (ContinuousMap.toLp 2 μ.toSphere ℝ f)) (x : 𝕊) :
    ∑ i, Y i x * ∫ y, Y i y * f y ∂μ.toSphere = g x := by
  have he : ∑ i, (∫ y, Y i y * f y ∂μ.toSphere) • Y i = g := by
    apply ContinuousMap.toLp_injective μ.toSphere (p := 2) (𝕜 := ℝ)
    rw [hg, Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
    simp [map_sum, ← hY, ContinuousMap.inner_toLp, mul_comm]
  simpa [ContinuousMap.sum_apply, mul_comm] using DFunLike.congr_fun he x

/-- Integrating against the kernel evaluates the continuous representative `g` of the
degree-`l` orthogonal projection of a continuous function `f`. -/
theorem integral_sphericalHarmonicKernel_mul_of_eq_starProjection {l : ℕ}
    {f g : C(𝕊, ℝ)} (hg : ContinuousMap.toLp 2 μ.toSphere ℝ g =
      (sphericalHarmonicSubmodule (Fin 3) μ l).starProjection
        (ContinuousMap.toLp 2 μ.toSphere ℝ f)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere = g x := by
  rw [integral_sphericalHarmonicKernel_mul_eq_sum μ l x (f.integrable μ.toSphere)]
  exact sum_mul_integral_eq_of_sphericalHarmonicBasis (sphericalHarmonicBasis μ l)
    (fun m ↦ sphericalHarmonic μ ⟨l, m⟩) (by simp) hg x

/-- The kernel reproduces every continuous spherical harmonic of degree `l` pointwise. -/
theorem integral_sphericalHarmonicKernel_mul_of_mem {l : ℕ} {f : C(𝕊, ℝ)}
    (hf : ContinuousMap.toLp 2 μ.toSphere ℝ f ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) : ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere = f x :=
  integral_sphericalHarmonicKernel_mul_of_eq_starProjection
    (Submodule.starProjection_eq_self_iff.mpr hf).symm x

/-- The kernel annihilates every continuous function orthogonal to the degree-`l` subspace. -/
theorem integral_sphericalHarmonicKernel_mul_of_mem_orthogonal {l : ℕ} {f : C(𝕊, ℝ)}
    (hf : ContinuousMap.toLp 2 μ.toSphere ℝ f ∈ (sphericalHarmonicSubmodule (Fin 3) μ l)ᗮ)
    (x : 𝕊) : ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere = 0 := by
  apply integral_sphericalHarmonicKernel_mul_of_eq_starProjection (g := 0)
  rw [map_zero, eq_comm, Submodule.starProjection_apply_eq_zero_iff]
  exact hf

/-- The sum of products is independent of the orthonormal basis. Here `Y` gives the
continuous representatives of the vectors of an arbitrary degree-`l` basis `b`. -/
theorem sphericalHarmonicKernel_eq_sum {l : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (sphericalHarmonicSubmodule (Fin 3) μ l))
    (Y : ι → C(𝕊, ℝ)) (hY : ∀ i, ContinuousMap.toLp 2 μ.toSphere ℝ (Y i) = b i)
    (x y : 𝕊) : sphericalHarmonicKernel μ l x y = ∑ i, Y i x * Y i y := by
  have hx := toLp_sphericalHarmonicKernel_mem_sphericalHarmonicSubmodule μ l x
  rw [← sum_mul_integral_eq_of_sphericalHarmonicBasis b Y hY
    (Submodule.starProjection_eq_self_iff.mpr hx).symm y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := integral_sphericalHarmonicKernel_mul_of_mem (μ := μ) (l := l) (f := Y i)
    (by rw [hY]; exact SetLike.coe_mem _) x
  rw [← hi]
  simp only [mul_comm]

variable (μ)

/-- The degree-`l` kernel reproduces every basis spherical harmonic of degree `l`. -/
@[simp]
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic (l : ℕ)
    (m : Fin (2 * l + 1)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      sphericalHarmonic μ ⟨l, m⟩ x := by
  apply integral_sphericalHarmonicKernel_mul_of_mem
  rw [toLp_sphericalHarmonic]
  exact sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ l m

/-- The degree-`l` kernel annihilates every basis spherical harmonic of a different degree. -/
@[simp]
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic_of_ne
    {l k : ℕ} (h : l ≠ k) (m : Fin (2 * k + 1)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨k, m⟩ y ∂μ.toSphere =
      0 := by
  apply integral_sphericalHarmonicKernel_mul_of_mem_orthogonal
  rw [toLp_sphericalHarmonic]
  exact (isOrtho_sphericalHarmonicSubmodule h).ge
    (sphericalHarmonicLp_mem_sphericalHarmonicSubmodule μ k m)

end EpsilonEridani
