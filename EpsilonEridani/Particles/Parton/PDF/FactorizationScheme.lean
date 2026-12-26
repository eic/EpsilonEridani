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
`FactorizationScheme` is a class of physical densities, its `domain`, with an additive map on it
that is the action of a finite renormalisation. The kernel is not part of the data, since different
kernels can act in the same way on the domain.

The physical scheme itself is `FactorizationScheme.physical`, with `Zᵢⱼ = δᵢⱼ δ(1 - z)` and the
densities that vanish above `x = 1` as its domain. `FactorizationScheme.ofTriangularKernel` is the
scheme `Zᵢⱼ = δᵢⱼ δ(1 - z) + Kᵢⱼ(z, μ²)` for integrable `K` with `Kᵢⱼ Kⱼₖ = 0`, such as a gluon
contribution to the quark densities. It is defined for the densities that are bounded away from
`x = 0`.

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

open Set MeasureTheory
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

/-! ### Regular kernels -/

/-- The kernel `δᵢⱼ δ(1 - z) + Kᵢⱼ(z, μ²)` with a regular part `K`, in the order `i j μ² z`. -/
def idAddRegular [DecidableEq Flavor] (K : Flavor → Flavor → ℝ → ℝ → ℝ) :
    RenormalizationKernel Flavor where
  kernel i j μ2 := deltaAtOne (if i = j then 1 else 0) + ofRegular (K i j μ2)
  dependsOn_kernel i j μ2 φ ψ h := by
    exact congrArg₂ (· + ·) ((RenormalizationKernel.id Flavor).dependsOn_kernel i j μ2 h)
      (dependsOn_ofRegular _ h)
  kernel_smul i j μ2 c _ φ := by
    rw [Pi.add_apply, Pi.add_apply, deltaAtOne_apply_smul, ofRegular_apply_smul, mul_add]

omit [Fintype Flavor] in
@[simp]
theorem kernel_idAddRegular [DecidableEq Flavor] (K : Flavor → Flavor → ℝ → ℝ → ℝ) (i j : Flavor)
    (μ2 : ℝ) : (idAddRegular K).kernel i j μ2 =
      deltaAtOne (if i = j then 1 else 0) + ofRegular (K i j μ2) := (rfl)

/-- A kernel with a regular part adds the convolution with that part. -/
theorem transform_idAddRegular [DecidableEq Flavor] (K : Flavor → Flavor → ℝ → ℝ → ℝ)
    {f : Pdf Flavor} (hf : ∀ i x μ2, 1 < x → f i x μ2 = 0) (i : Flavor) (x μ2 : ℝ) :
    (idAddRegular K).transform f i x μ2 =
      f i x μ2 + ∑ j, convolve (ofRegular (K i j μ2)) (fun y => f j y μ2) x := by
  have h := congr_fun₃ (transform_id hf) i x μ2
  rw [transform_apply] at h
  simp only [transform_apply, kernel_idAddRegular, convolve_add, Finset.sum_add_distrib]
  exact congrArg (· + _) h

variable (Flavor) in
/-- The families of measurable densities on `0 < x ≤ 1`, extended by zero, that are bounded on every
interval `[a, 1]` with `a > 0`. They may grow without bound as `x → 0`. -/
def boundedAwayFromZero : AddSubmonoid (Pdf Flavor) where
  carrier := {f | ∀ i μ2, Measurable (fun x => f i x μ2) ∧ (∀ x ∉ Ioc (0 : ℝ) 1, f i x μ2 = 0) ∧
    ∀ a > 0, ∃ C, ∀ x ≥ a, |f i x μ2| ≤ C}
  zero_mem' _ _ := ⟨measurable_const, fun _ _ => rfl, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩
  add_mem' {f g} hf hg i μ2 := by
    obtain ⟨hfm, hf0, hfb⟩ := hf i μ2
    obtain ⟨hgm, hg0, hgb⟩ := hg i μ2
    refine ⟨hfm.add hgm, fun x hx => by simp [hf0 x hx, hg0 x hx], fun a ha => ?_⟩
    obtain ⟨C, hC⟩ := hfb a ha
    obtain ⟨D, hD⟩ := hgb a ha
    exact ⟨C + D, fun x hx => (abs_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

omit [Fintype Flavor] in
@[simp]
theorem mem_boundedAwayFromZero_iff {f : Pdf Flavor} : f ∈ boundedAwayFromZero Flavor ↔
    ∀ i μ2, Measurable (fun x => f i x μ2) ∧ (∀ x ∉ Ioc (0 : ℝ) 1, f i x μ2 = 0) ∧
      ∀ a > 0, ∃ C, ∀ x ≥ a, |f i x μ2| ≤ C := Iff.rfl

omit [Fintype Flavor] in
/-- The convolution of an integrable kernel with a density that is bounded away from `x = 0`
converges absolutely. -/
theorem integrableOn_mul_mellinTestFunction {K : ℝ → ℝ} (hK : IntegrableOn K (Icc 0 1))
    {f : Pdf Flavor} (hf : f ∈ boundedAwayFromZero Flavor) (i : Flavor) (x μ2 : ℝ) :
    IntegrableOn (K * mellinTestFunction (fun y => f i y μ2) x) (Icc 0 1) := by
  obtain ⟨hm, h0, hb⟩ := mem_boundedAwayFromZero_iff.1 hf i μ2
  rcases le_or_gt x 0 with hx | hx
  · refine integrableOn_zero.congr_fun (fun z hz => ?_) measurableSet_Icc
    have : f i (x / z) μ2 = 0 := h0 _ fun h => h.1.not_ge (div_nonpos_of_nonpos_of_nonneg hx hz.1)
    simp [mellinTestFunction_eq_ite, this]
  · obtain ⟨C, hC⟩ := hb x hx
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x le_rfl)
    refine Integrable.mul_bdd (c := C / x) hK
      ((measurable_mellinTestFunction hm).comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun z hz => ?_)
    rw [mellinTestFunction_eq_ite, Real.norm_eq_abs]
    split_ifs with hxz
    · have hz0 := hx.trans_le hxz
      rw [abs_div, abs_of_pos hz0]
      exact div_le_div₀ hC0 (hC _ (le_div_self hx.le hz0 hz.2)) hx hxz
    · simpa using div_nonneg hC0 hx.le

/-- **Triangular kernels are finite renormalisations.** If the regular part `K` is integrable and
does not act twice, `Kᵢⱼ Kⱼₖ = 0`, then `1 + K` is additive on the densities that are bounded away
from `x = 0`, and `1 - K` is its inverse. -/
theorem isRenormalizationOn_idAddRegular [DecidableEq Flavor] {K : Flavor → Flavor → ℝ → ℝ → ℝ}
    (hK : ∀ i j μ2, IntegrableOn (K i j μ2) (Icc 0 1))
    (hK2 : ∀ i j k μ2, K i j μ2 = 0 ∨ K j k μ2 = 0) :
    (idAddRegular K).IsRenormalizationOn (boundedAwayFromZero Flavor) := by
  have h1 : ∀ f ∈ boundedAwayFromZero Flavor, ∀ i x μ2, 1 < x → f i x μ2 = 0 :=
    fun f hf i x μ2 hx => (hf i μ2).2.1 x fun h => hx.not_ge h.2
  refine ⟨fun f hf g hg => ?_, idAddRegular (-K), fun f hf => ?_⟩
  · ext i x μ2
    simp only [Pi.add_apply, transform_idAddRegular K (h1 _ hf), transform_idAddRegular K (h1 _ hg),
      transform_idAddRegular K (h1 _ (add_mem hf hg))]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [convolve_def]
    rw [← ofRegular_apply_add (integrableOn_mul_mellinTestFunction (hK i j μ2) hf j x μ2)
      (integrableOn_mul_mellinTestFunction (hK i j μ2) hg j x μ2)]
    congr 1
    ext z
    simp only [mellinTestFunction_eq_ite, Pi.add_apply]
    split_ifs <;> ring
  · ext i x μ2
    have hTf : ∀ i x μ2, 1 < x → (idAddRegular K).transform f i x μ2 = 0 := fun i x μ2 hx =>
      transform_eq_zero _ (fun j z hz _ =>
        h1 f hf j _ μ2 ((one_lt_div hz.1).2 (hz.2.trans_lt hx))) i
    rw [transform_idAddRegular _ hTf, transform_idAddRegular K (h1 f hf), add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro j _
    have hneg : ofRegular ((-K) i j μ2) = -ofRegular (K i j μ2) := by
      simpa using ofRegular_smul (-1) (K i j μ2)
    rw [hneg, convolve_neg]
    by_cases h : K i j μ2 = 0
    · simp [h]
    · -- The densities `j` on which `K` acts are not changed by it.
      have hj : ∀ y, (idAddRegular K).transform f j y μ2 = f j y μ2 := fun y => by
        rw [transform_idAddRegular K (h1 f hf), Finset.sum_eq_zero fun k _ => ?_, add_zero]
        simp [(hK2 i j k μ2).resolve_left h]
      simp [hj]

end RenormalizationKernel

/-- A factorisation scheme: the finite renormalisation that leads to it from the physical scheme, in
which parton densities are densities of squared matrix elements. The scheme is defined for the
physical densities in `domain`, on which the change of scheme is additive and invertible. -/
structure FactorizationScheme (Flavor : Type) [Fintype Flavor] where
  /-- The physical densities for which the scheme is defined. -/
  domain : AddSubmonoid (Pdf Flavor)
  /-- The densities in the scheme that belong to given physical densities. -/
  transform : domain →+ Pdf Flavor
  /-- The change of scheme is the action of a finite renormalisation. -/
  exists_kernel : ∃ Z : RenormalizationKernel Flavor, Z.IsRenormalizationOn domain ∧
    ∀ f : domain, transform f = Z.transform f

namespace FactorizationScheme

variable {Flavor : Type} [Fintype Flavor]

/-- Factorisation schemes are equal if they are defined for the same physical densities and agree on
them. -/
@[ext]
theorem ext {Z Z' : FactorizationScheme Flavor} (hdomain : Z.domain = Z'.domain)
    (htransform : ∀ f (hf : f ∈ Z.domain) (hf' : f ∈ Z'.domain),
      Z.transform ⟨f, hf⟩ = Z'.transform ⟨f, hf'⟩) : Z = Z' := by
  obtain ⟨S, F, _⟩ := Z
  obtain ⟨S', F', _⟩ := Z'
  obtain rfl : S = S' := hdomain
  obtain rfl : F = F' := AddMonoidHom.ext fun f => htransform f f.property f.property
  rfl

section

variable (Z : FactorizationScheme Flavor)

/-- **The densities in any scheme determine the physical ones.** -/
theorem injective_transform : Function.Injective Z.transform := by
  obtain ⟨K, hK, h⟩ := Z.exists_kernel
  intro f g hfg
  rw [h, h] at hfg
  exact Subtype.ext (hK.injOn_transform f.property g.property hfg)

/-- **A change of scheme preserves the support.** The transformed density at `x` only involves the
original densities at the fractions `x / z` with `0 < z ≤ 1` and `x ≤ z`. -/
theorem transform_eq_zero {f : Z.domain} {x μ2 : ℝ}
    (h : ∀ j, ∀ z ∈ Ioc (0 : ℝ) 1, x ≤ z → f.val j (x / z) μ2 = 0) (i : Flavor) :
    Z.transform f i x μ2 = 0 := by
  obtain ⟨K, -, hK⟩ := Z.exists_kernel
  rw [hK, K.transform_eq_zero h]

end

/-- The factorisation scheme of a finite renormalisation of the densities in `S`. -/
def ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) : FactorizationScheme Flavor where
  domain := S
  transform :=
    { toFun f := K.transform f
      map_zero' := K.transform_zero
      map_add' f g := h.transform_add f f.property g g.property }
  exists_kernel := ⟨K, h, fun _ => rfl⟩

@[simp]
theorem domain_ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) : (ofKernel K S h).domain = S := (rfl)

@[simp]
theorem transform_ofKernel (K : RenormalizationKernel Flavor) (S : AddSubmonoid (Pdf Flavor))
    (h : K.IsRenormalizationOn S) (f : (ofKernel K S h).domain) :
    (ofKernel K S h).transform f = K.transform f := (rfl)

variable [DecidableEq Flavor]

variable (Flavor) in
/-- The physical scheme: the trivial renormalisation of the densities that vanish above `x = 1`. -/
def physical : FactorizationScheme Flavor :=
  ofKernel (.id Flavor)
    { carrier := {f | ∀ i x μ2, 1 < x → f i x μ2 = 0}
      add_mem' := fun hf hg i x μ2 hx => by simp [hf i x μ2 hx, hg i x μ2 hx]
      zero_mem' := fun _ _ _ _ => rfl }
    (RenormalizationKernel.isRenormalizationOn_id fun _ hf => hf)

@[simp]
theorem mem_domain_physical_iff {f : Pdf Flavor} :
    f ∈ (physical Flavor).domain ↔ ∀ i x μ2, 1 < x → f i x μ2 = 0 := Iff.rfl

/-- The physical scheme leaves the physical densities unchanged. -/
@[simp]
theorem transform_physical (f : (physical Flavor).domain) : (physical Flavor).transform f = f :=
  RenormalizationKernel.transform_id f.property

/-- The scheme `Zᵢⱼ = δᵢⱼ δ(1 - z) + Kᵢⱼ(z, μ²)` of an integrable regular kernel `K` that does not
act twice, `Kᵢⱼ Kⱼₖ = 0`, for the densities that are bounded away from `x = 0`. -/
def ofTriangularKernel (K : Flavor → Flavor → ℝ → ℝ → ℝ)
    (hK : ∀ i j μ2, IntegrableOn (K i j μ2) (Icc 0 1))
    (hK2 : ∀ i j k μ2, K i j μ2 = 0 ∨ K j k μ2 = 0) : FactorizationScheme Flavor :=
  ofKernel (.idAddRegular K) (RenormalizationKernel.boundedAwayFromZero Flavor)
    (RenormalizationKernel.isRenormalizationOn_idAddRegular hK hK2)

section

variable {K : Flavor → Flavor → ℝ → ℝ → ℝ} (hK : ∀ i j μ2, IntegrableOn (K i j μ2) (Icc 0 1))
  (hK2 : ∀ i j k μ2, K i j μ2 = 0 ∨ K j k μ2 = 0)

@[simp]
theorem domain_ofTriangularKernel : (ofTriangularKernel K hK hK2).domain =
    RenormalizationKernel.boundedAwayFromZero Flavor := (rfl)

/-- In the scheme of a triangular kernel, the densities receive the convolution with the regular
part of the kernel. -/
theorem transform_ofTriangularKernel (f : (ofTriangularKernel K hK hK2).domain) (i : Flavor)
    (x μ2 : ℝ) : (ofTriangularKernel K hK hK2).transform f i x μ2 =
      f.val i x μ2 + ∑ j, convolve (ofRegular (K i j μ2)) (fun y => f.val j y μ2) x :=
  RenormalizationKernel.transform_idAddRegular K
    (fun i x μ2 hx => (f.property i μ2).2.1 x fun h => hx.not_ge h.2) i x μ2

end

end FactorizationScheme

end EpsilonEridani.Particles.Parton.PDF
