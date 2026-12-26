/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Functional

/-!
# Factorisation schemes of parton densities

In a physical scheme a parton density is a density of squared matrix elements and is non-negative.
In any other scheme, such as `MS-bar`, it is obtained from the physical one by a finite
renormalisation, `f'ᵢ(x, μ²) = ∑ⱼ (Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²))(x)`, and need not be non-negative
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`). A `FactorizationScheme` is the matrix `Z`
of coefficient functionals that leads from the physical scheme to the given one, and
`FactorizationScheme.transform` is its action on a family of densities. The physical scheme itself
is `FactorizationScheme.physical`, with `Zᵢⱼ = δᵢⱼ δ(1 - z)`.

The kernels act on the momentum fractions `0 < z ≤ 1`, so a change of scheme preserves the support
of the densities (`FactorizationScheme.transform_eq_zero`). The perturbative expansion of such a
change, and the inverse change of the coefficient functions, are in
`EpsilonEridani.QFT.Factorization.Theorems.Framework.SchemeChange`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Set
open QFT.Factorization QFT.Factorization.CoefficientFunctional QFT.Factorization.Convolution

/-- A factorisation scheme, given by the finite renormalisation that leads to it from the physical
scheme, in which parton densities are densities of squared matrix elements. -/
@[ext]
structure FactorizationScheme (Flavor : Type) where
  /-- The kernel `Zᵢⱼ(μ²)` of the parton `i` in the parton `j`, in the order `i j μ²`. -/
  kernel : Flavor → Flavor → ℝ → CoefficientFunctional
  /-- The kernels only involve the momentum fractions `0 < z ≤ 1`. -/
  dependsOn_kernel : ∀ i j μ2, DependsOn (kernel i j μ2) (Ioc 0 1)
  /-- The kernels vanish on the zero test function. -/
  kernel_zero : ∀ i j μ2, kernel i j μ2 0 = 0

namespace FactorizationScheme

variable {Flavor : Type}

/-- The physical scheme, with the trivial renormalisation `Zᵢⱼ = δᵢⱼ δ(1 - z)`. -/
def physical (Flavor : Type) [DecidableEq Flavor] : FactorizationScheme Flavor where
  kernel i j _ := deltaAtOne (if i = j then 1 else 0)
  dependsOn_kernel _ _ _ _ _ h := dependsOn_deltaAtOne _ fun z hz =>
    h z (by rw [mem_singleton_iff.1 hz]; exact right_mem_Ioc.2 one_pos)
  kernel_zero _ _ _ := by simp

@[simp]
theorem kernel_physical [DecidableEq Flavor] (i j : Flavor) (μ2 : ℝ) :
    (physical Flavor).kernel i j μ2 = deltaAtOne (if i = j then 1 else 0) := (rfl)

variable [Fintype Flavor] (Z : FactorizationScheme Flavor)

/-- The densities in the scheme `Z` of a family with the densities `f` in the physical scheme,
`∑ⱼ Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²)`. -/
def transform (f : Pdf Flavor) : Pdf Flavor := fun i x μ2 =>
  ∑ j, convolve (Z.kernel i j μ2) (fun y => f j y μ2) x

theorem transform_apply (f : Pdf Flavor) (i : Flavor) (x μ2 : ℝ) :
    Z.transform f i x μ2 = ∑ j, convolve (Z.kernel i j μ2) (fun y => f j y μ2) x := (rfl)

/-- **A change of scheme preserves the support.** The transformed density at `x` only involves the
original densities at the fractions `x / z` with `0 < z ≤ 1` and `x ≤ z`. -/
theorem transform_eq_zero {f : Pdf Flavor} {x μ2 : ℝ}
    (h : ∀ j, ∀ z ∈ Ioc (0 : ℝ) 1, x ≤ z → f j (x / z) μ2 = 0) (i : Flavor) :
    Z.transform f i x μ2 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [convolve_def, ← Z.kernel_zero i j μ2]
  refine Z.dependsOn_kernel i j μ2 fun z hz => ?_
  rw [mellinTestFunction_eq_ite]
  split_ifs with hxz
  · rw [h j z hz hxz, zero_div, Pi.zero_apply]
  · rfl

/-- The physical scheme leaves a family of densities unchanged that vanishes above `x = 1`. -/
theorem transform_physical [DecidableEq Flavor] {f : Pdf Flavor}
    (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) : (physical Flavor).transform f = f := by
  ext i x μ2
  rw [transform_apply]
  rcases le_or_gt x 1 with hx | hx
  · simp [hx]
  · simp [hx, hf i x μ2 hx]

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
