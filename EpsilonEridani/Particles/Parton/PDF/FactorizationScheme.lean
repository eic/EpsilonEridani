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
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`). A `RenormalizationKernel` is a matrix `Z`
of coefficient functionals, and `RenormalizationKernel.transform` is its action on a family of
densities.

A `CoefficientFunctional` is an arbitrary function on test functions, and integrals and plus
distributions are additive only on test functions for which they converge. Additivity and
invertibility of the action of `Z` are therefore stated on a given class of densities, as the
predicate `RenormalizationKernel.IsRenormalizationOn`. A kernel alone does not imply them. A
`FactorizationScheme` is a kernel together with a class of densities, its `domain`, on which the
kernel is a finite renormalisation. The physical scheme itself is `FactorizationScheme.physical`,
with `Zᵢⱼ = δᵢⱼ δ(1 - z)` and the densities that vanish above `x = 1` as its domain.

The kernels act on the momentum fractions `0 < z ≤ 1`, so a change of scheme preserves the support
of the densities (`RenormalizationKernel.transform_eq_zero`). The perturbative expansion of such a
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

/-- A matrix `Zᵢⱼ(μ²)` of coefficient functionals that acts on families of parton densities. That
its action is additive and invertible on the densities at hand is the separate predicate
`RenormalizationKernel.IsRenormalizationOn`. -/
@[ext]
structure RenormalizationKernel (Flavor : Type) where
  /-- The kernel `Zᵢⱼ(μ²)` of the parton `i` in the parton `j`, in the order `i j μ²`. -/
  kernel : Flavor → Flavor → ℝ → CoefficientFunctional
  /-- The kernels only involve the momentum fractions `0 < z ≤ 1`. -/
  dependsOn_kernel : ∀ i j μ2, DependsOn (kernel i j μ2) (Ioc 0 1)
  /-- The kernels are positively homogeneous. -/
  kernel_smul : ∀ i j μ2 (c : ℝ), 0 < c → ∀ φ, kernel i j μ2 (c • φ) = c * kernel i j μ2 φ

namespace RenormalizationKernel

variable {Flavor : Type}

/-- The trivial renormalisation `Zᵢⱼ = δᵢⱼ δ(1 - z)`. -/
protected def id (Flavor : Type) [DecidableEq Flavor] : RenormalizationKernel Flavor where
  kernel i j _ := deltaAtOne (if i = j then 1 else 0)
  dependsOn_kernel _ _ _ _ _ h := dependsOn_deltaAtOne _ fun z hz =>
    h z (by rw [mem_singleton_iff.1 hz]; exact right_mem_Ioc.2 one_pos)
  kernel_smul _ _ _ c _ φ := deltaAtOne_apply_smul _ c φ

@[simp]
theorem kernel_id [DecidableEq Flavor] (i j : Flavor) (μ2 : ℝ) :
    (RenormalizationKernel.id Flavor).kernel i j μ2 = deltaAtOne (if i = j then 1 else 0) :=
  (rfl)

variable [Fintype Flavor] (Z : RenormalizationKernel Flavor)

/-- The action `∑ⱼ Zᵢⱼ(μ²) ⊗ fⱼ(·, μ²)` of `Z` on the family of densities `f`. At each scale it is
the action `Evolution.dglapGenerator` of the matrix of coefficient functionals `Z(μ²)`. -/
def transform (f : Pdf Flavor) : Pdf Flavor := fun i x μ2 =>
  Evolution.dglapGenerator (fun i j => Z.kernel i j μ2) (fun j y => f j y μ2) i x

theorem transform_apply (f : Pdf Flavor) (i : Flavor) (x μ2 : ℝ) :
    Z.transform f i x μ2 = ∑ j, convolve (Z.kernel i j μ2) (fun y => f j y μ2) x :=
  Evolution.dglapGenerator_apply _ _ _ _

/-- **A renormalisation preserves the support.** The transformed density at `x` only involves the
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

/-- The action of `Z` commutes with positive factors. -/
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

/-- The trivial renormalisation leaves a family of densities unchanged that vanishes above
`x = 1`. -/
theorem transform_id [DecidableEq Flavor] {f : Pdf Flavor}
    (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) : (RenormalizationKernel.id Flavor).transform f = f := by
  ext i x μ2
  rw [transform_apply]
  rcases le_or_gt x 1 with hx | hx
  · simp [hx]
  · simp [hx, hf i x μ2 hx]

/-- The kernel `Z` is a finite renormalisation of the class `S` of densities: it is
additive on `S`, and the action of another kernel undoes it. -/
structure IsRenormalizationOn (S : AddSubmonoid (Pdf Flavor)) : Prop where
  /-- The action is additive on `S`. -/
  transform_add : ∀ f ∈ S, ∀ g ∈ S, Z.transform (f + g) = Z.transform f + Z.transform g
  /-- The action on `S` is undone by that of another kernel. -/
  exists_transform_transform : ∃ Z' : RenormalizationKernel Flavor,
    ∀ f ∈ S, Z'.transform (Z.transform f) = f

variable {Z} in
/-- The renormalised densities determine the original ones. -/
theorem IsRenormalizationOn.injOn_transform {S : AddSubmonoid (Pdf Flavor)}
    (h : Z.IsRenormalizationOn S) : InjOn Z.transform S := by
  obtain ⟨Z', hZ'⟩ := h.exists_transform_transform
  exact LeftInvOn.injOn (f₁' := Z'.transform) hZ'

/-- The trivial renormalisation is a finite renormalisation of the densities that vanish above
`x = 1`. -/
theorem isRenormalizationOn_id [DecidableEq Flavor] {S : AddSubmonoid (Pdf Flavor)}
    (hS : ∀ f ∈ S, ∀ i x μ2, 1 < x → f i x μ2 = 0) :
    (RenormalizationKernel.id Flavor).IsRenormalizationOn S where
  transform_add f hf g hg := by
    rw [transform_id (hS _ (add_mem hf hg)), transform_id (hS f hf), transform_id (hS g hg)]
  exists_transform_transform :=
    ⟨.id Flavor, fun f hf => by simp only [transform_id (hS f hf)]⟩

end RenormalizationKernel

/-- A factorisation scheme, given by the finite renormalisation that leads to it from the physical
scheme, in which parton densities are densities of squared matrix elements. The scheme is defined
for the physical densities in `domain`, on which the change of scheme is additive and invertible. -/
@[ext]
structure FactorizationScheme (Flavor : Type) [Fintype Flavor] extends
    RenormalizationKernel Flavor where
  /-- The physical densities for which the scheme is defined. -/
  domain : AddSubmonoid (Pdf Flavor)
  /-- The kernel is a finite renormalisation of the densities in the domain. -/
  isRenormalizationOn : toRenormalizationKernel.IsRenormalizationOn domain

namespace FactorizationScheme

variable {Flavor : Type} [Fintype Flavor]

/-- The physical scheme: the trivial renormalisation of the densities that vanish above `x = 1`. -/
def physical (Flavor : Type) [Fintype Flavor] [DecidableEq Flavor] :
    FactorizationScheme Flavor where
  toRenormalizationKernel := .id Flavor
  domain :=
    { carrier := {f | ∀ i x μ2, 1 < x → f i x μ2 = 0}
      add_mem' := fun hf hg i x μ2 hx => by simp [hf i x μ2 hx, hg i x μ2 hx]
      zero_mem' := fun _ _ _ _ => rfl }
  isRenormalizationOn := RenormalizationKernel.isRenormalizationOn_id fun _ hf => hf

@[simp]
theorem toRenormalizationKernel_physical [DecidableEq Flavor] :
    (physical Flavor).toRenormalizationKernel = .id Flavor := (rfl)

@[simp]
theorem mem_domain_physical_iff [DecidableEq Flavor] {f : Pdf Flavor} :
    f ∈ (physical Flavor).domain ↔ ∀ i x μ2, 1 < x → f i x μ2 = 0 := Iff.rfl

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
