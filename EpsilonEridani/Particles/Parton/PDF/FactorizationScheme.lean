/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# Factorisation schemes of parton densities

In a physical scheme a parton density is a density of squared matrix elements and is non-negative.
In any other scheme, such as `MS-bar`, it is obtained from the physical one by a finite
renormalisation, `f'ᵢ(x, μ²) = ∑ⱼ (Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²))(x)`, and need not be non-negative
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`). A `FactorizationScheme` is the matrix `Z`
of coefficient functionals that leads from the physical scheme to the given one, and
`FactorizationScheme.transform` is its action on a family of densities. The physical scheme itself
is `FactorizationScheme.physical`, with `Zᵢⱼ = δᵢⱼ δ(1 - z)`.

A `CoefficientFunctional` is an arbitrary function on test functions, and integrals and plus
distributions are additive only on test functions for which they converge. Additivity and
invertibility of the change of scheme are therefore stated on a given class of densities, as the
predicate `FactorizationScheme.IsRenormalizationOn`. The structure alone does not imply them.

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
scheme, in which parton densities are densities of squared matrix elements. That the change of
scheme is additive and invertible on the densities at hand is the separate predicate
`FactorizationScheme.IsRenormalizationOn`. -/
@[ext]
structure FactorizationScheme (Flavor : Type) where
  /-- The kernel `Zᵢⱼ(μ²)` of the parton `i` in the parton `j`, in the order `i j μ²`. -/
  kernel : Flavor → Flavor → ℝ → CoefficientFunctional
  /-- The kernels only involve the momentum fractions `0 < z ≤ 1`. -/
  dependsOn_kernel : ∀ i j μ2, DependsOn (kernel i j μ2) (Ioc 0 1)
  /-- The kernels are positively homogeneous. -/
  kernel_smul : ∀ i j μ2 (c : ℝ), 0 < c → ∀ φ, kernel i j μ2 (c • φ) = c * kernel i j μ2 φ

namespace FactorizationScheme

variable {Flavor : Type}

/-- The physical scheme, with the trivial renormalisation `Zᵢⱼ = δᵢⱼ δ(1 - z)`. -/
def physical (Flavor : Type) [DecidableEq Flavor] : FactorizationScheme Flavor where
  kernel i j _ := deltaAtOne (if i = j then 1 else 0)
  dependsOn_kernel _ _ _ _ _ h := dependsOn_deltaAtOne _ fun z hz =>
    h z (by rw [mem_singleton_iff.1 hz]; exact right_mem_Ioc.2 one_pos)
  kernel_smul _ _ _ c _ φ := deltaAtOne_apply_smul _ c φ

@[simp]
theorem kernel_physical [DecidableEq Flavor] (i j : Flavor) (μ2 : ℝ) :
    (physical Flavor).kernel i j μ2 = deltaAtOne (if i = j then 1 else 0) := (rfl)

variable [Fintype Flavor] (Z : FactorizationScheme Flavor)

/-- The densities in the scheme `Z` of a family with the densities `f` in the physical scheme,
`∑ⱼ Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²)`. At each scale it is the action `Evolution.dglapGenerator` of the matrix of
coefficient functionals `Z(μ²)`. -/
def transform (f : Pdf Flavor) : Pdf Flavor := fun i x μ2 =>
  Evolution.dglapGenerator (fun i j => Z.kernel i j μ2) (fun j y => f j y μ2) i x

theorem transform_apply (f : Pdf Flavor) (i : Flavor) (x μ2 : ℝ) :
    Z.transform f i x μ2 = ∑ j, convolve (Z.kernel i j μ2) (fun y => f j y μ2) x :=
  Evolution.dglapGenerator_apply _ _ _ _

/-- **A change of scheme preserves the support.** The transformed density at `x` only involves the
original densities at the fractions `x / z` with `0 < z ≤ 1` and `x ≤ z`. -/
theorem transform_eq_zero {f : Pdf Flavor} {x μ2 : ℝ}
    (h : ∀ j, ∀ z ∈ Ioc (0 : ℝ) 1, x ≤ z → f j (x / z) μ2 = 0) (i : Flavor) :
    Z.transform f i x μ2 = 0 := by
  rw [transform_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [convolve_def, ← apply_zero_of_smul (Z.kernel_smul i j μ2)]
  refine Z.dependsOn_kernel i j μ2 fun z hz => ?_
  rw [mellinTestFunction_eq_ite]
  split_ifs with hxz
  · rw [h j z hz hxz, zero_div, Pi.zero_apply]
  · rfl

/-- The densities in every scheme scale with a positive factor in the physical ones. -/
theorem transform_smul {c : ℝ} (hc : 0 < c) (f : Pdf Flavor) :
    Z.transform (c • f) = c • Z.transform f := by
  ext i x μ2
  simp only [transform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convolve_def, convolve_def, ← Z.kernel_smul i j μ2 c hc]
  congr 1
  ext z
  simp only [mellinTestFunction_eq_ite, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem transform_zero : Z.transform 0 = 0 := by
  ext i x μ2
  exact Z.transform_eq_zero (fun _ _ _ _ => rfl) i

/-- The physical scheme leaves a family of densities unchanged that vanishes above `x = 1`. -/
theorem transform_physical [DecidableEq Flavor] {f : Pdf Flavor}
    (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) : (physical Flavor).transform f = f := by
  ext i x μ2
  rw [transform_apply]
  rcases le_or_gt x 1 with hx | hx
  · simp [hx]
  · simp [hx, hf i x μ2 hx]

/-- The change of scheme `Z` is a finite renormalisation of the class `S` of densities: it is
additive on `S`, and another change of scheme undoes it. -/
structure IsRenormalizationOn (S : AddSubmonoid (Pdf Flavor)) : Prop where
  /-- The change of scheme is additive on `S`. -/
  transform_add : ∀ f ∈ S, ∀ g ∈ S, Z.transform (f + g) = Z.transform f + Z.transform g
  /-- The change of scheme is undone by another one. -/
  exists_transform_transform : ∃ Z' : FactorizationScheme Flavor,
    ∀ f ∈ S, Z'.transform (Z.transform f) = f

variable {Z} in
/-- Under a finite renormalisation the densities in the new scheme determine the physical ones. -/
theorem IsRenormalizationOn.injOn_transform {S : AddSubmonoid (Pdf Flavor)}
    (h : Z.IsRenormalizationOn S) : InjOn Z.transform S := by
  obtain ⟨Z', hZ'⟩ := h.exists_transform_transform
  exact LeftInvOn.injOn (f₁' := Z'.transform) hZ'

/-- The physical scheme is a finite renormalisation of the densities that vanish above `x = 1`. -/
theorem isRenormalizationOn_physical [DecidableEq Flavor] {S : AddSubmonoid (Pdf Flavor)}
    (hS : ∀ f ∈ S, ∀ i x μ2, 1 < x → f i x μ2 = 0) :
    (physical Flavor).IsRenormalizationOn S where
  transform_add f hf g hg := by
    rw [transform_physical (hS _ (add_mem hf hg)), transform_physical (hS f hf),
      transform_physical (hS g hg)]
  exists_transform_transform :=
    ⟨physical Flavor, fun f hf => by simp only [transform_physical (hS f hf)]⟩

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
