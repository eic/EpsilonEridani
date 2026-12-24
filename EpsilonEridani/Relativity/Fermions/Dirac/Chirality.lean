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
import TauCeti.LinearAlgebra.Matrix.Diagonal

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
The chiral basis calculation uses TauCeti's `Module.Basis.toMatrix_eq_diagonal_iff`.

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

/-- Conjugation by chirality multiplies by `γ⁵` on each side. -/
theorem gamma5Conjugation_apply (A : Module.End ℂ Dirac) :
    gamma5Conjugation A = gamma5 * A * gamma5 := by
  let e := LinearEquiv.ofInvolutive gamma5 fun v =>
    LinearMap.congr_fun gamma5_mul_self v
  have he (v : Dirac) : e v = gamma5 v :=
    congrFun (LinearEquiv.coe_ofInvolutive gamma5 _) v
  have hsymm (v : Dirac) : e.symm v = gamma5 v :=
    e.symm_apply_eq.mpr ((he (gamma5 v)).trans (LinearMap.congr_fun gamma5_mul_self v)).symm
  calc
    gamma5Conjugation A = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap :=
      LinearEquiv.conjAlgEquiv_apply e A
    _ = gamma5 * A * gamma5 := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, hsymm, mul_apply_eq_comp]

/-- Conjugation by chirality is an involution. -/
@[simp] theorem gamma5Conjugation_gamma5Conjugation (A : Module.End ℂ Dirac) :
    gamma5Conjugation (gamma5Conjugation A) = A := by
  simp only [gamma5Conjugation_apply]
  calc
    gamma5 * (gamma5 * A * gamma5) * gamma5 = (gamma5 * gamma5) * A * (gamma5 * gamma5) := by
      simp only [mul_assoc]
    _ = A := by simp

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

/-- The two chirality eigenspaces have zero intersection, so an insertion in one
sector can lie in the other only when it vanishes. -/
theorem disjoint_eigenspace_gamma5Conjugation :
    Disjoint (Module.End.eigenspace gamma5Conjugation.toLinearMap 1)
      (Module.End.eigenspace gamma5Conjugation.toLinearMap (-1)) := by
  have h : (1 : ℂ) ≠ -1 := by norm_num
  exact (Module.End.eigenspaces_iSupIndep gamma5Conjugation.toLinearMap).pairwiseDisjoint h

/-- An injective algebra homomorphism taking `γ⁵` to itself or its negative preserves
chirality eigenspace membership. -/
theorem map_mem_eigenspace_gamma5Conjugation_iff
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac) (heinj : Function.Injective e)
    (h : e gamma5 = gamma5 ∨ e gamma5 = -gamma5) (z : ℂ) (A : Module.End ℂ Dirac) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have he (B : Module.End ℂ Dirac) : e (gamma5Conjugation B) = gamma5Conjugation (e B) := by
    simp only [gamma5Conjugation_apply, map_mul]
    rcases h with h | h <;> simp [h]
  have hcomap := TauCeti.genEigenspace_eq_comap_of_intertwine (e := e.toLinearMap)
    (f := gamma5Conjugation.toLinearMap) (g := gamma5Conjugation.toLinearMap) heinj he z 1
  simpa only [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    using (SetLike.ext_iff.mp hcomap A).symm

/-- If an algebra action transports Clifford multiplication by real vectors, it
commutes with chirality conjugation on the algebra generated by those multiplications.
This applies to a Lorentz transformation acting on the vector arguments, with either
orientation. -/
theorem gamma5Conjugation_apply_map_of_preserves_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    {A : Module.End ℂ Dirac} (hA : A ∈ Algebra.adjoin ℂ (Set.range gammaMatrix)) :
    gamma5Conjugation (e A) = e (gamma5Conjugation A) := by
  have h : (Set.range gammaMatrix).EqOn
      (gamma5Conjugation.toAlgHom.comp e)
      (e.comp gamma5Conjugation.toAlgHom) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := he (Set.mem_range_self v)
    simp [← hw]
  exact AlgHom.adjoin_le_equalizer _ _ h hA

/-- The chirality operator is in the complex algebra generated by Clifford multiplication. -/
theorem gamma5_mem_adjoin_range_gammaMatrix :
    gamma5 ∈ Algebra.adjoin ℂ (Set.range gammaMatrix) := by
  have h (μ : Fin 1 ⊕ Fin 3) : gamma μ ∈ Algebra.adjoin ℂ (Set.range gammaMatrix) :=
    Algebra.subset_adjoin ⟨minkowskiMatrix μ μ • Lorentz.Vector.basis μ, by
      rw [map_smul, gammaMatrix_basis, smul_smul]
      cases μ <;> simp [minkowskiMatrix.as_diagonal]⟩
  rw [gamma5]
  exact Subalgebra.smul_mem _ (mul_mem (mul_mem (mul_mem (h _) (h _)) (h _)) (h _)) _

/-- An action transporting Clifford multiplication preserves each chirality eigenspace
on the algebra generated by the slash matrices. The algebra contains the vector
insertions, `γ⁵`, and the spin tensors, and is closed under their products. -/
theorem map_mem_eigenspace_gamma5Conjugation_iff_of_preserves_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac) (heinj : Function.Injective e)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    {A : Module.End ℂ Dirac} (hA : A ∈ Algebra.adjoin ℂ (Set.range gammaMatrix)) (z : ℂ) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  simp only [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply,
    gamma5Conjugation_apply_map_of_preserves_gammaMatrix e he hA, ← map_smul, heinj.eq_iff]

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

/-- Chirality acts with signs `(-1, +1)` on the two Weyl summands of a Dirac spinor. -/
@[simp] theorem gamma5_apply_mk (l : LeftHandedWeyl) (r : DualRightHandedWeyl) :
    gamma5 ⟨l, r⟩ = ⟨-l, r⟩ := by
  let f : Module.End ℂ Dirac := decomposeLinEquiv.symm.toLinearMap ∘ₗ
    ((-LinearMap.id : Module.End ℂ LeftHandedWeyl).prodMap
      (LinearMap.id : Module.End ℂ DualRightHandedWeyl)) ∘ₗ decomposeLinEquiv.toLinearMap
  have hf : gamma5 = f := by
    apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
    rw [gamma5_toMatrix]
    rw [eq_comm, Module.Basis.toMatrix_eq_diagonal_iff]
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_
    · intro k
      have hk : (![(-1 : ℂ), -1, 1, 1] : Fin 4 → ℂ) (Fin.castAdd 2 k) = -1 := by
        fin_cases k <;> rfl
      rw [hk, chiralBasis_cast_add, neg_one_smul]
      exact congrArg (fun r : DualRightHandedWeyl => Dirac.mk (-(LeftHandedWeyl.basis k)) r)
        neg_zero.symm
    · intro k
      have hk : (![(-1 : ℂ), -1, 1, 1] : Fin 4 → ℂ) (Fin.natAdd 2 k) = 1 := by
        fin_cases k <;> rfl
      rw [hk, chiralBasis_nat_add, one_smul]
      exact congrArg (fun l : LeftHandedWeyl => Dirac.mk l _) neg_zero
  simp only [hf, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinEquiv_apply_mk, LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply]
  rw [← decomposeLinEquiv_apply_mk, LinearEquiv.symm_apply_apply]

/-- The proper orthochronous Lorentz spin representation commutes with chirality. -/
theorem commute_rep_gamma5 (g : SL(2, ℂ)) : Commute (rep g) gamma5 := by
  apply LinearMap.ext
  rintro ⟨l, r⟩
  simp [mul_apply_eq_comp, rep_apply_mk]

/-- Conjugation by the Dirac spin representative preserves the grading eigenspaces for
every element of the spin cover of the proper orthochronous Lorentz group. -/
@[simp↓] theorem spin_mem_eigenspace_gamma5Conjugation_iff (g : SL(2, ℂ)) (z : ℂ)
    (A : Module.End ℂ Dirac) :
    ((LinearMap.GeneralLinearGroup.toLinearEquiv (rep.asGroupHom g)).conjAlgEquiv ℂ) A ∈
      Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
    A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  let S := LinearMap.GeneralLinearGroup.toLinearEquiv (rep.asGroupHom g)
  apply map_mem_eigenspace_gamma5Conjugation_iff (S.conjAlgEquiv ℂ).toAlgHom
    (S.conjAlgEquiv ℂ).injective
  left
  have hS : S.toLinearMap = rep g := Representation.asGroupHom_apply rep g
  have hSinv : S.symm.toLinearMap = rep g⁻¹ := by
    have h := Representation.asGroupHom_apply rep g⁻¹
    rw [map_inv] at h
    apply LinearMap.ext
    intro v
    calc
      S.symm v =
          (LinearMap.GeneralLinearGroup.toLinearEquiv ((rep.asGroupHom g)⁻¹)) v := by
        simp only [LinearMap.GeneralLinearGroup.toLinearEquiv_inv, LinearEquiv.coe_inv, S]
      _ = rep g⁻¹ v :=
        (congrFun (LinearMap.GeneralLinearGroup.coe_toLinearEquiv _) v).trans
          (LinearMap.congr_fun h v)
  rw [AlgEquiv.toAlgHom_apply, LinearEquiv.conjAlgEquiv_apply, hS, hSinv, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, ← mul_assoc, (commute_rep_gamma5 g).eq, mul_assoc,
    ← map_mul, mul_inv_cancel, map_one, mul_one]

end EpsilonEridani
