/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.Basic
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.FiniteRank
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The reproducing kernel of spherical harmonics of fixed degree

The kernel is `TauCeti.finiteRankKernel` applied to the chosen degree-`l` basis harmonics.
Integration against it recovers every continuous degree-`l` harmonic and vanishes on
the orthogonal complement. Expanding the kernel in any orthonormal basis gives the
same sum of products. This basis independence is a step toward the addition theorem,
which identifies the kernel with a multiple of a Legendre polynomial evaluated at
the inner product of the two directions.

See Stein and Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
Chapter IV, Section 2.
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace EpsilonEridani

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The degree-`l` reproducing kernel on the two-sphere, built from the continuous
representatives of the chosen orthonormal basis `sphericalHarmonicBasis μ l`. -/
noncomputable def sphericalHarmonicKernel (l : ℕ) (x : 𝕊) : C(𝕊, ℝ) :=
  ⟨finiteRankKernel (fun m y ↦ sphericalHarmonic μ ⟨l, m⟩ y) x,
    (continuous_finiteRankKernel (fun m ↦ (sphericalHarmonic μ ⟨l, m⟩).continuous)).comp
      (continuous_const.prodMk continuous_id)⟩

/-- Pointwise formula for the kernel in the chosen basis. -/
@[simp]
theorem sphericalHarmonicKernel_apply (l : ℕ) (x y : 𝕊) :
    sphericalHarmonicKernel μ l x y =
      ∑ m : Fin (2 * l + 1),
        sphericalHarmonic μ ⟨l, m⟩ x * sphericalHarmonic μ ⟨l, m⟩ y := by
  simp only [sphericalHarmonicKernel, ContinuousMap.coe_mk, finiteRankKernel_def, star_trivial]

/-- The kernel is symmetric in its two arguments. -/
theorem sphericalHarmonicKernel_comm (l : ℕ) (x y : 𝕊) :
    sphericalHarmonicKernel μ l x y = sphericalHarmonicKernel μ l y x := by
  simpa only [sphericalHarmonicKernel, ContinuousMap.coe_mk, star_trivial] using
    star_finiteRankKernel (fun m z ↦ sphericalHarmonic μ ⟨l, m⟩ z) x y

/-- The kernel is jointly continuous on the product of two spheres. -/
@[fun_prop]
theorem continuous_uncurry_sphericalHarmonicKernel (l : ℕ) :
    Continuous (fun p : 𝕊 × 𝕊 ↦ sphericalHarmonicKernel μ l p.1 p.2) := by
  simp only [sphericalHarmonicKernel, ContinuousMap.coe_mk]
  exact continuous_finiteRankKernel fun m ↦ (sphericalHarmonic μ ⟨l, m⟩).continuous

/-- Each section of the kernel is a spherical harmonic of degree `l`. -/
theorem toLp_sphericalHarmonicKernel_mem_sphericalHarmonicSubmodule (l : ℕ) (x : 𝕊) :
    ContinuousMap.toLp 2 μ.toSphere ℝ (sphericalHarmonicKernel μ l x) ∈
      sphericalHarmonicSubmodule (Fin 3) μ l := by
  have hx : sphericalHarmonicKernel μ l x =
      ∑ m : Fin (2 * l + 1), sphericalHarmonic μ ⟨l, m⟩ x • sphericalHarmonic μ ⟨l, m⟩ := by
    ext y
    simp [sum_apply]
  rw [hx, map_sum]
  exact Submodule.sum_mem _ fun m _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule μ l m)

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

/-- Integrating against the kernel evaluates the continuous representative `g` of the
degree-`l` orthogonal projection of a continuous function `f`. -/
theorem integral_sphericalHarmonicKernel_mul_of_eq_starProjection {l : ℕ}
    {f g : C(𝕊, ℝ)} (hg : ContinuousMap.toLp 2 μ.toSphere ℝ g =
      (sphericalHarmonicSubmodule (Fin 3) μ l).starProjection
        (ContinuousMap.toLp 2 μ.toSphere ℝ f)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere = g x := by
  rw [integral_sphericalHarmonicKernel_mul_eq_sum μ l x (f.integrable μ.toSphere)]
  exact sum_mul_integral_eq_of_eq_starProjection (b := sphericalHarmonicBasis μ l)
    (fun m ↦ sphericalHarmonic μ ⟨l, m⟩) (by simp) hg x

/-- The kernel reproduces every continuous spherical harmonic of degree `l` pointwise. -/
theorem integral_sphericalHarmonicKernel_mul_of_mem {l : ℕ} {f : C(𝕊, ℝ)}
    (hf : ContinuousMap.toLp 2 μ.toSphere ℝ f ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (x : 𝕊) : ∫ y, sphericalHarmonicKernel μ l x y * f y ∂μ.toSphere = f x :=
  integral_sphericalHarmonicKernel_mul_of_eq_starProjection
    (Submodule.starProjection_eq_self_iff.mpr hf).symm x

/-- A kernel with degree-`l` harmonic sections is uniquely determined by reproducing
every continuous spherical harmonic of degree `l`. -/
theorem eq_sphericalHarmonicKernel_of_reproducing {l : ℕ} {k : 𝕊 → C(𝕊, ℝ)}
    (hk : ∀ x, ContinuousMap.toLp 2 μ.toSphere ℝ (k x) ∈ sphericalHarmonicSubmodule (Fin 3) μ l)
    (hrep : ∀ x (f : C(𝕊, ℝ)),
      ContinuousMap.toLp 2 μ.toSphere ℝ f ∈ sphericalHarmonicSubmodule (Fin 3) μ l →
        ∫ y, k x y * f y ∂μ.toSphere = f x) :
    k = sphericalHarmonicKernel μ l := by
  ext x y
  rw [← integral_sphericalHarmonicKernel_mul_of_mem (hk x) y, sphericalHarmonicKernel_comm μ l x y]
  simpa only [mul_comm] using
    hrep x _ (toLp_sphericalHarmonicKernel_mem_sphericalHarmonicSubmodule μ l y)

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
  rw [← sum_mul_integral_eq_of_eq_starProjection Y hY
    (Submodule.starProjection_eq_self_iff.mpr hx).symm y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := integral_sphericalHarmonicKernel_mul_of_mem (μ := μ) (l := l) (f := Y i)
    (by rw [hY]; exact SetLike.coe_mem _) x
  rw [← hi]
  simp only [mul_comm]

variable (μ)

-- Simplify these integrals before `sphericalHarmonicKernel_apply` expands their integrands.
/-- The degree-`l` kernel reproduces every basis spherical harmonic of degree `l`. -/
@[simp↓]
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic (l : ℕ)
    (m : Fin (2 * l + 1)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      sphericalHarmonic μ ⟨l, m⟩ x := by
  simp only [sphericalHarmonicKernel, ContinuousMap.coe_mk]
  refine integral_finiteRankKernel_mul_generator
    (φ := fun i y ↦ sphericalHarmonic μ ⟨l, i⟩ y)
    (fun i ↦ (sphericalHarmonic μ ⟨l, i⟩).memLp μ.toSphere ℝ) ?_ x m
  intro i j
  simp [integral_sphericalHarmonic_mul_sphericalHarmonic]

/-- The degree-`l` kernel annihilates every basis spherical harmonic of a different degree. -/
@[simp↓]
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic_of_ne
    {l k : ℕ} (h : l ≠ k) (m : Fin (2 * k + 1)) (x : 𝕊) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨k, m⟩ y ∂μ.toSphere =
      0 := by
  apply integral_sphericalHarmonicKernel_mul_of_mem_orthogonal
  exact (isOrtho_sphericalHarmonicSubmodule h).ge
    (toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule μ k m)

/-- The diagonal of the degree-`l` reproducing kernel integrates to the dimension of the
space of degree-`l` harmonics. -/
@[simp↓]
theorem integral_sphericalHarmonicKernel_diag (l : ℕ) :
    ∫ x, sphericalHarmonicKernel μ l x x ∂μ.toSphere = (2 * l + 1 : ℝ) := by
  simp only [sphericalHarmonicKernel, ContinuousMap.coe_mk]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    integral_finiteRankKernel_self (μ := μ.toSphere)
      (φ := fun m : Fin (2 * l + 1) ↦ sphericalHarmonic μ ⟨l, m⟩)
      (fun m ↦ by simp [integral_sphericalHarmonic_mul_sphericalHarmonic])

end EpsilonEridani
