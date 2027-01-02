/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Effective Lagrangians and the grading by mass dimension

An effective Lagrangian adds to a renormalisable Lagrangian `ℒ₀` operators `Oᵢ` of mass dimension
`dᵢ > 4`, suppressed by powers of a scale `Λ`:
`ℒ = ℒ₀ + ∑ᵢ Cᵢ Λ^(4 - dᵢ) Oᵢ`.

The space of operators is the free module `ι →₀ K` on an index type `ι` of operators, graded by
the mass dimension `dim : ι → ℕ`. The scalars are `ℝ` or `ℂ`, according to whether the
coefficients of Hermitian operators or of all operators are considered. An effective Lagrangian
is the image of a coefficient vector under a linear map to the module `V` in which `ℒ₀` and the
operators `Oᵢ` take their values.

Two normalisations of the coefficients are in use. In the first, `Cᵢ` is dimensionless and the
power of `Λ` is explicit. In the second, the power of `Λ` is absorbed in `Cᵢ`. The type
`WilsonCoefficients` records the normalisation, so that a coefficient of one kind cannot be used
as one of the other kind, and `WilsonCoefficients.absorb` converts between them.

## Main definitions

* `homogeneousSubmodule K dim n`: the span of the operators of mass dimension `n`.
* `CoefficientNormalization`, `WilsonCoefficients`: coefficient vectors with their normalisation.
* `WilsonCoefficients.effectiveLagrangian`: the effective Lagrangian of a coefficient vector.

## Main results

* `isInternal_homogeneousSubmodule`: the operator space is the direct sum of its homogeneous
  parts.
* `WilsonCoefficients.effectiveLagrangian_absorb`: the two normalisations describe the same
  Lagrangian.
* `WilsonCoefficients.effectiveLagrangian_of_mem_homogeneousSubmodule`: operators of a single
  mass dimension `d` are suppressed by the common factor `Λ^(4 - d)`.

## References

* S. Weinberg, *Phenomenological Lagrangians*, Physica A 96 (1979) 327.
* W. Buchmüller and D. Wyler, *Effective Lagrangian analysis of new interactions and flavour
  conservation*, Nucl. Phys. B 268 (1986) 621.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.EFT

open Finsupp

variable {ι K : Type*} [Field K]

section Grading

variable (K) (dim : ι → ℕ)

/-- The span of the operators of mass dimension `n` in the free module on an index type of
operators. -/
def homogeneousSubmodule (n : ℕ) : Submodule K (ι →₀ K) := supported K K (dim ⁻¹' {n})

variable {K dim}

/-- An element is homogeneous of dimension `n` if every operator that occurs in it has mass
dimension `n`. -/
theorem mem_homogeneousSubmodule_iff {n : ℕ} {x : ι →₀ K} :
    x ∈ homogeneousSubmodule K dim n ↔ ∀ i, x i ≠ 0 → dim i = n := by
  simp [homogeneousSubmodule, mem_supported, Set.subset_def]

/-- An operator with a nonzero coefficient is homogeneous of its own mass dimension. -/
@[simp]
theorem single_mem_homogeneousSubmodule_iff {n : ℕ} {i : ι} {a : K} (ha : a ≠ 0) :
    single i a ∈ homogeneousSubmodule K dim n ↔ dim i = n := by
  classical
  simp [mem_homogeneousSubmodule_iff, single_apply, ha]

variable (K dim)

/-- The operator space is the direct sum of its parts of fixed mass dimension. -/
theorem isInternal_homogeneousSubmodule :
    DirectSum.IsInternal (homogeneousSubmodule K dim) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine (disjoint_supported_supported
      (Set.disjoint_compl_right_iff_subset.mpr (subset_refl (dim ⁻¹' {n})))).mono_right ?_
    exact iSup₂_le fun m hm => supported_mono fun i hi hin => hm (hi.symm.trans hin)
  · rw [iSup_congr fun n => homogeneousSubmodule.eq_def K dim n, ← supported_iUnion,
      ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ,
      supported_univ]

/-- The number of independent operators of mass dimension `n` is the number of indices of
dimension `n`. -/
theorem finrank_homogeneousSubmodule (n : ℕ) [Fintype (dim ⁻¹' {n})] :
    Module.finrank K (homogeneousSubmodule K dim n) = Fintype.card (dim ⁻¹' {n}) := by
  rw [homogeneousSubmodule, (supportedEquivFinsupp (dim ⁻¹' {n})).finrank_eq,
    Module.finrank_finsupp_self]

end Grading

/-- The normalisation of the coefficients of an effective Lagrangian. -/
inductive CoefficientNormalization where
  /-- The coefficients are dimensionless, and the power of the suppression scale is explicit. -/
  | dimensionless
  /-- The power of the suppression scale is absorbed in the coefficients. -/
  | absorbed

/-- The factor that multiplies a coefficient of an operator of mass dimension `d` in an effective
Lagrangian with suppression scale `Λ`. -/
def CoefficientNormalization.factor (Λ : K) (d : ℕ) : CoefficientNormalization → K
  | .dimensionless => Λ ^ (4 - d : ℤ)
  | .absorbed => 1

@[simp]
theorem CoefficientNormalization.factor_dimensionless (Λ : K) (d : ℕ) :
    dimensionless.factor Λ d = Λ ^ (4 - d : ℤ) := (rfl)

@[simp]
theorem CoefficientNormalization.factor_absorbed (Λ : K) (d : ℕ) :
    absorbed.factor Λ d = 1 := (rfl)

/-- A vector of coefficients of the operators indexed by `ι`, in the normalisation `N`. -/
@[ext]
structure WilsonCoefficients (N : CoefficientNormalization) (ι K : Type*) [Zero K] where
  /-- The element of the operator space with these coefficients. -/
  toFinsupp : ι →₀ K

namespace WilsonCoefficients

variable {V : Type*} [AddCommGroup V] [Module K V] {N : CoefficientNormalization}

/-- The effective Lagrangian `ℒ₀ + ∑ᵢ Cᵢ Λ^(4 - dᵢ) Oᵢ`, where the power of `Λ` is omitted if it
is absorbed in the coefficients. -/
def effectiveLagrangian (C : WilsonCoefficients N ι K) (dim : ι → ℕ) (Λ : K) (L₀ : V)
    (O : ι → V) : V :=
  L₀ + linearCombination K (fun i => N.factor Λ (dim i) • O i) C.toFinsupp

theorem effectiveLagrangian_def (C : WilsonCoefficients N ι K) (dim : ι → ℕ) (Λ : K) (L₀ : V)
    (O : ι → V) :
    C.effectiveLagrangian dim Λ L₀ O =
      L₀ + linearCombination K (fun i => N.factor Λ (dim i) • O i) C.toFinsupp := (rfl)

/-- The effective Lagrangian with vanishing coefficients is `ℒ₀`. -/
@[simp]
theorem effectiveLagrangian_mk_zero (dim : ι → ℕ) (Λ : K) (L₀ : V) (O : ι → V) :
    effectiveLagrangian (N := N) ⟨0⟩ dim Λ L₀ O = L₀ := by
  simp [effectiveLagrangian_def]

/-- The effective Lagrangian of a single operator of mass dimension `d` with dimensionless
coefficient `a` is `ℒ₀ + a Λ^(4 - d) O`. -/
theorem effectiveLagrangian_mk_single (dim : ι → ℕ) (Λ : K) (L₀ : V) (O : ι → V) (i : ι) (a : K) :
    effectiveLagrangian (N := N) ⟨single i a⟩ dim Λ L₀ O =
      L₀ + (a * N.factor Λ (dim i)) • O i := by
  simp [effectiveLagrangian_def, mul_smul]

/-- For operators of a single mass dimension `d` the suppression by `Λ` is a common factor. -/
theorem effectiveLagrangian_of_mem_homogeneousSubmodule {dim : ι → ℕ} {d : ℕ}
    {C : WilsonCoefficients N ι K} (hC : C.toFinsupp ∈ homogeneousSubmodule K dim d) (Λ : K)
    (L₀ : V) (O : ι → V) :
    C.effectiveLagrangian dim Λ L₀ O =
      L₀ + N.factor Λ d • linearCombination K O C.toFinsupp := by
  rw [effectiveLagrangian_def, linearCombination_apply, linearCombination_apply, smul_sum]
  refine congrArg (L₀ + ·) (sum_congr fun i hi => ?_)
  rw [mem_homogeneousSubmodule_iff.mp hC i (mem_support_iff.mp hi), smul_comm]

/-- Absorb the powers of the suppression scale in dimensionless coefficients. -/
def absorb (dim : ι → ℕ) (Λ : K) (C : WilsonCoefficients .dimensionless ι K) :
    WilsonCoefficients .absorbed ι K :=
  ⟨linearCombination K (fun i => single i (Λ ^ (4 - dim i : ℤ))) C.toFinsupp⟩

/-- The absorbed coefficient of `Oᵢ` is `Cᵢ Λ^(4 - dᵢ)`. -/
@[simp]
theorem toFinsupp_absorb_apply (dim : ι → ℕ) (Λ : K) (C : WilsonCoefficients .dimensionless ι K)
    (i : ι) : (C.absorb dim Λ).toFinsupp i = C.toFinsupp i * Λ ^ (4 - dim i : ℤ) := by
  classical
  simp +contextual [absorb, linearCombination_apply, sum_apply, single_apply, Finsupp.sum]

/-- The two normalisations of the coefficients describe the same effective Lagrangian. -/
@[simp]
theorem effectiveLagrangian_absorb (dim : ι → ℕ) (Λ : K)
    (C : WilsonCoefficients .dimensionless ι K) (L₀ : V) (O : ι → V) :
    (C.absorb dim Λ).effectiveLagrangian dim Λ L₀ O = C.effectiveLagrangian dim Λ L₀ O := by
  simp [effectiveLagrangian_def, absorb, apply_linearCombination, Function.comp_def]

/-- At a nonzero suppression scale, the absorbed coefficients determine the dimensionless ones. -/
theorem absorb_injective (dim : ι → ℕ) {Λ : K} (hΛ : Λ ≠ 0) :
    Function.Injective (absorb dim Λ : WilsonCoefficients .dimensionless ι K → _) := by
  intro C D h
  ext i
  have hi := congrArg (fun E => E.toFinsupp i) h
  simpa [zpow_ne_zero _ hΛ] using hi

end WilsonCoefficients

end EpsilonEridani.QFT.EFT

end

end
