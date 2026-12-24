/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.Eigenspace.Transport
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Chirality of Dirac current insertions

Conjugation by `γ⁵` acts by `−1` on vector and axial-vector insertions and by `+1` on
tensor and pseudotensor insertions. The signs refer to the current insertion `Γ` between
the Dirac adjoint of `ψ` and `ψ`. The two eigenspaces are disjoint, and the proper
orthochronous Lorentz spin action preserves them. This insertion-level grading supports the
separation of quark tensor correlators from the vector and axial channels in generalized
parton distributions.

The Dirac representation intertwines the Clifford grade involution with conjugation by
`γ⁵` after transport by any Minkowski isometry of either orientation.

## Formal sources

This module builds on Physlib's `Fermion.Dirac.rep` from
`Physlib.Relativity.Fermions.Dirac.Basic` and `Fermion.Dirac.gammaMatrix` and
`Fermion.Dirac.gamma5` from `Physlib.Relativity.Fermions.Dirac.GammaMatrices`.
The Clifford representation uses Mathlib's `CliffordAlgebra.lift`. The transport proofs use
TauCeti's `TauCeti.genEigenspace_eq_comap_of_intertwine`,
`CliffordAlgebra.comp_eq_map_comp_of_forall_ι`, and `CliffordAlgebra.map_involute`.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §§3.2 and 3.5.2.
-/

public section

noncomputable section

namespace EpsilonEridani

open Fermion Fermion.Dirac Lorentz MatrixGroups

/-- The grading automorphism of Dirac endomorphisms, given by conjugation by `γ⁵`. -/
def gamma5Conjugation : Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac :=
  (LinearEquiv.ofInvolutive gamma5 fun v =>
    LinearMap.congr_fun gamma5_mul_self v).conjAlgEquiv ℂ

/-- The inverse of the equivalence constructed from an involution has the same action. -/
private theorem coe_symm_ofInvolutive {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : M →ₗ[R] M) (hf : Function.Involutive f) :
    ⇑(LinearEquiv.ofInvolutive f hf).symm = f := rfl

/-- Conjugation by chirality multiplies by `γ⁵` on each side. -/
theorem gamma5Conjugation_apply (A : Module.End ℂ Dirac) :
    gamma5Conjugation A = gamma5 * A * gamma5 := by
  rw [gamma5Conjugation, LinearEquiv.conjAlgEquiv_apply]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp]
  exact congrArg₂ (fun f g : Dirac → Dirac => f (A (g v)))
    (LinearEquiv.coe_ofInvolutive gamma5 _) (coe_symm_ofInvolutive gamma5 _)

/-- Conjugation by chirality is an involution. -/
@[simp] theorem gamma5Conjugation_gamma5Conjugation (A : Module.End ℂ Dirac) :
    gamma5Conjugation (gamma5Conjugation A) = A := by
  simp only [gamma5Conjugation_apply]
  calc
    gamma5 * (gamma5 * A * gamma5) * gamma5 = (gamma5 * gamma5) * A * (gamma5 * gamma5) := by
      simp only [mul_assoc]
    _ = A := by simp

/-- The inverse of chirality conjugation is chirality conjugation itself. -/
@[simp] theorem gamma5Conjugation_symm : gamma5Conjugation.symm = gamma5Conjugation := by
  ext A : 1
  exact gamma5Conjugation.symm_apply_eq.mpr (gamma5Conjugation_gamma5Conjugation A).symm

/-- Chirality itself belongs to the positive eigenspace. -/
@[simp] theorem gamma5Conjugation_gamma5 : gamma5Conjugation gamma5 = gamma5 := by
  rw [gamma5Conjugation_apply, gamma5_mul_self, one_mul]

/-- Vector current insertions are odd under conjugation by chirality. -/
@[simp] theorem gamma5Conjugation_gammaMatrix (v : Lorentz.Vector) :
    gamma5Conjugation (gammaMatrix v) = -gammaMatrix v := by
  rw [gamma5Conjugation_apply, gamma5_mul_gammaMatrix, neg_mul, mul_assoc, gamma5_mul_self, mul_one]

/-- Axial-vector current insertions are odd under conjugation by chirality. -/
@[simp] theorem gamma5Conjugation_gammaMatrix_mul_gamma5 (v : Lorentz.Vector) :
    gamma5Conjugation (gammaMatrix v * gamma5) = -(gammaMatrix v * gamma5) := by
  rw [map_mul, gamma5Conjugation_gammaMatrix, gamma5Conjugation_gamma5, neg_mul]

/-- Tensor current insertions are even under conjugation by chirality. -/
@[simp] theorem gamma5Conjugation_sigmaMatrix (v w : Lorentz.Vector) :
    gamma5Conjugation (sigmaMatrix v w) = sigmaMatrix v w := by
  simp [sigmaMatrix_def]

/-- Pseudotensor current insertions are even under conjugation by chirality. -/
@[simp] theorem gamma5Conjugation_sigmaMatrix_mul_gamma5 (v w : Lorentz.Vector) :
    gamma5Conjugation (sigmaMatrix v w * gamma5) = sigmaMatrix v w * gamma5 := by
  rw [map_mul, gamma5Conjugation_sigmaMatrix, gamma5Conjugation_gamma5]

/-- A Dirac endomorphism is chirality-even exactly when it commutes with `γ⁵`. -/
theorem mem_eigenspace_gamma5Conjugation_one_iff (A : Module.End ℂ Dirac) :
    A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 ↔ Commute gamma5 A := by
  rw [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply, one_smul,
    gamma5Conjugation_apply, Commute, SemiconjBy, ← isUnit_gamma5.mul_left_inj (b := gamma5 * A)]
  simp [mul_assoc]

/-- A Dirac endomorphism is chirality-odd exactly when it anticommutes with `γ⁵`. -/
theorem mem_eigenspace_gamma5Conjugation_neg_one_iff (A : Module.End ℂ Dirac) :
    A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) ↔
      gamma5 * A = -(A * gamma5) := by
  rw [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply, neg_one_smul,
    gamma5Conjugation_apply, ← isUnit_gamma5.mul_left_inj (b := gamma5 * A)]
  simp [mul_assoc]

/-- Vector current insertions lie in the negative chirality eigenspace. -/
theorem gammaMatrix_mem_eigenspace_gamma5Conjugation (v : Lorentz.Vector) :
    gammaMatrix v ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Axial-vector current insertions lie in the negative chirality eigenspace. -/
theorem gammaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation (v : Lorentz.Vector) :
    gammaMatrix v * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Tensor current insertions lie in the positive chirality eigenspace. -/
theorem sigmaMatrix_mem_eigenspace_gamma5Conjugation (v w : Lorentz.Vector) :
    sigmaMatrix v w ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Pseudotensor current insertions lie in the positive chirality eigenspace. -/
theorem sigmaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation (v w : Lorentz.Vector) :
    sigmaMatrix v w * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- The two chirality eigenspaces have zero intersection, so an insertion in one
sector can lie in the other only when it vanishes. -/
theorem disjoint_eigenspace_gamma5Conjugation :
    Disjoint (Module.End.eigenspace gamma5Conjugation.toLinearMap 1)
      (Module.End.eigenspace gamma5Conjugation.toLinearMap (-1)) := by
  have h : (1 : ℂ) ≠ -1 := by norm_num
  exact (Module.End.eigenspaces_iSupIndep gamma5Conjugation.toLinearMap).pairwiseDisjoint h

/-- Dirac endomorphisms form a simple ring, via the matrix algebra over `ℂ`. -/
private instance : IsSimpleRing (Module.End ℂ Dirac) :=
  IsSimpleRing.of_ringEquiv endEquivMatrix.symm.toRingEquiv inferInstance

/-- An algebra homomorphism taking `γ⁵` to itself or its negative preserves
chirality eigenspace membership. -/
theorem map_mem_eigenspace_gamma5Conjugation_iff
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (h : e gamma5 = gamma5 ∨ e gamma5 = -gamma5) (z : ℂ) (A : Module.End ℂ Dirac) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have he (B : Module.End ℂ Dirac) : e (gamma5Conjugation B) = gamma5Conjugation (e B) := by
    simp only [gamma5Conjugation_apply, map_mul]
    rcases h with h | h <;> simp [h]
  have hcomap := TauCeti.genEigenspace_eq_comap_of_intertwine (e := e.toLinearMap)
    (f := gamma5Conjugation.toLinearMap) (g := gamma5Conjugation.toLinearMap)
    e.toRingHom.injective he z 1
  simpa only [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    using (SetLike.ext_iff.mp hcomap A).symm

/-- An algebra endomorphism preserving the range of Clifford multiplication commutes with
chirality conjugation. -/
theorem gamma5Conjugation_map_of_preserves_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    (A : Module.End ℂ Dirac) :
    gamma5Conjugation (e A) = e (gamma5Conjugation A) := by
  have h : (Set.range gammaMatrix).EqOn
      (gamma5Conjugation.toAlgHom.comp e)
      (e.comp gamma5Conjugation.toAlgHom) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := he (Set.mem_range_self v)
    simp [← hw]
  apply AlgHom.adjoin_le_equalizer _ _ h
  rw [adjoin_range_gammaMatrix_eq_top]
  trivial

/-- An algebra endomorphism preserving the range of Clifford multiplication preserves each
chirality eigenspace. -/
theorem map_mem_eigenspace_gamma5Conjugation_iff_of_preserves_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    (z : ℂ) (A : Module.End ℂ Dirac) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have hinj : Function.Injective e := e.toRingHom.injective
  simp only [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply,
    gamma5Conjugation_map_of_preserves_gammaMatrix e he, ← map_smul, hinj.eq_iff]

local notation "Q" => LinearMap.BilinMap.toQuadraticMap
  (ContinuousLinearMap.toBilinForm (Lorentz.Vector.minkowskiProduct (d := 3)))

/-- In the Dirac representation, Clifford grade involution acts by conjugation by `γ⁵`. -/
@[simp] theorem gamma5Conjugation_diracCliffordRepresentation (A : CliffordAlgebra Q) :
    gamma5Conjugation (diracCliffordRepresentation A) =
      diracCliffordRepresentation (CliffordAlgebra.involute A) := by
  have h : gamma5 * diracCliffordRepresentation A =
      diracCliffordRepresentation (CliffordAlgebra.involute A) * gamma5 := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    simpa only [CliffordAlgebra.map_id, AlgHom.id_apply, AlgHom.comp_apply] using
      CliffordAlgebra.comp_eq_map_comp_of_forall_ι
        (ρ₁ := diracCliffordRepresentation)
        (ρ₂ := diracCliffordRepresentation.comp CliffordAlgebra.involute)
        (f := QuadraticMap.Isometry.id Q) (U := gamma5) (fun v => by
          simp [← Module.End.mul_eq_comp, gamma5_mul_gammaMatrix]) A
  rw [gamma5Conjugation_apply, h, mul_assoc, gamma5_mul_self, mul_one]

/-- Any Minkowski isometry preserves the chirality grading when a Clifford current is
transported by the isometry and evaluated in the Dirac representation. -/
theorem gamma5Conjugation_diracCliffordRepresentation_map
    (L : Q →qᵢ Q) (A : CliffordAlgebra Q) :
    gamma5Conjugation (diracCliffordRepresentation (CliffordAlgebra.map L A)) =
      diracCliffordRepresentation (CliffordAlgebra.map L (CliffordAlgebra.involute A)) := by
  simp only [gamma5Conjugation_diracCliffordRepresentation, CliffordAlgebra.map_involute]

/-- Conjugation by the Dirac spin representative commutes with chirality conjugation. -/
theorem gamma5Conjugation_rep_mul_mul_rep_inv (g : SL(2, ℂ)) (A : Module.End ℂ Dirac) :
    gamma5Conjugation (rep g * A * rep g⁻¹) = rep g * gamma5Conjugation A * rep g⁻¹ := by
  simp only [gamma5Conjugation_apply, mul_assoc, (commute_rep_gamma5 g⁻¹).eq]
  rw [← mul_assoc gamma5, ← (commute_rep_gamma5 g).eq, mul_assoc]

/-- Conjugation by the Dirac spin representative preserves each chirality eigenspace. -/
@[simp↓] theorem rep_mul_mul_rep_inv_mem_eigenspace_gamma5Conjugation_iff
    (g : SL(2, ℂ)) (z : ℂ) (A : Module.End ℂ Dirac) :
    rep g * A * rep g⁻¹ ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have hUnit (k : SL(2, ℂ)) : IsUnit (rep k) := by
    simpa only [Representation.asGroupHom_apply] using (rep.asGroupHom k).isUnit
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    gamma5Conjugation_rep_mul_mul_rep_inv, ← smul_mul_assoc, ← mul_smul_comm,
    (hUnit g⁻¹).mul_left_inj, (hUnit g).mul_right_inj]

end EpsilonEridani
