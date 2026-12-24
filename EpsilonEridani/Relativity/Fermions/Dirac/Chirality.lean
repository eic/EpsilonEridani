/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.CentralSimple.End
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Chirality of Dirac current insertions

Conjugation by `γ⁵` acts by `−1` on vector and axial-vector insertions and by `+1` on
tensor and pseudotensor insertions. The signs refer to the current insertion `Γ` between
the Dirac adjoint of `ψ` and `ψ`. The two eigenspaces are disjoint, and the proper
orthochronous Lorentz spin action preserves them. This insertion-level grading supports the
separation of quark tensor correlators from the vector and axial channels in generalized
parton distributions.

The Dirac representation intertwines the Clifford grade involution with conjugation by `γ⁵`.

This module builds on Physlib's `Fermion.Dirac.rep` from
`Physlib.Relativity.Fermions.Dirac.Basic` and `Fermion.Dirac.gammaMatrix` and
`Fermion.Dirac.gamma5` from `Physlib.Relativity.Fermions.Dirac.GammaMatrices`.
The Clifford representation uses Mathlib's `CliffordAlgebra.lift`.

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
  let e := LinearEquiv.ofInvolutive gamma5 fun v => LinearMap.congr_fun gamma5_mul_self v
  have happly (v : Dirac) : e v = gamma5 v :=
    congrFun (LinearEquiv.coe_ofInvolutive gamma5 _) v
  have hsymm (v : Dirac) : e.symm v = gamma5 v := by
    apply e.symm_apply_eq.mpr
    rw [happly]
    exact (LinearMap.congr_fun gamma5_mul_self v).symm
  rw [gamma5Conjugation, LinearEquiv.conjAlgEquiv_apply, mul_assoc]
  apply LinearMap.ext
  intro v
  change e (A (e.symm v)) = gamma5 (A (gamma5 v))
  rw [hsymm, happly]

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

/-- Tensor current insertions are even under conjugation by chirality. -/
@[simp] theorem gamma5Conjugation_sigmaMatrix (v w : Lorentz.Vector) :
    gamma5Conjugation (sigmaMatrix v w) = sigmaMatrix v w := by
  simp [sigmaMatrix_def]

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
theorem gammaMatrix_mem_eigenspace_gamma5Conjugation_neg_one (v : Lorentz.Vector) :
    gammaMatrix v ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Axial-vector current insertions lie in the negative chirality eigenspace. -/
theorem gammaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation_neg_one (v : Lorentz.Vector) :
    gammaMatrix v * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Tensor current insertions lie in the positive chirality eigenspace. -/
theorem sigmaMatrix_mem_eigenspace_gamma5Conjugation_one (v w : Lorentz.Vector) :
    sigmaMatrix v w ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- Pseudotensor current insertions lie in the positive chirality eigenspace. -/
theorem sigmaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation_one (v w : Lorentz.Vector) :
    sigmaMatrix v w * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 := by
  exact Module.End.mem_eigenspace_iff.mpr (by simp)

/-- The two chirality eigenspaces have zero intersection, so an insertion in one
sector can lie in the other only when it vanishes. -/
theorem disjoint_eigenspace_gamma5Conjugation :
    Disjoint (Module.End.eigenspace gamma5Conjugation.toLinearMap 1)
      (Module.End.eigenspace gamma5Conjugation.toLinearMap (-1)) := by
  have h : (1 : ℂ) ≠ -1 := by norm_num
  exact (Module.End.eigenspaces_iSupIndep gamma5Conjugation.toLinearMap).pairwiseDisjoint h

/-- An algebra endomorphism preserving the range of Clifford multiplication commutes with
chirality conjugation. -/
theorem map_gamma5Conjugation_of_mapsTo_range_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    (A : Module.End ℂ Dirac) :
    e (gamma5Conjugation A) = gamma5Conjugation (e A) := by
  have h : (Set.range gammaMatrix).EqOn
      (e.comp gamma5Conjugation.toAlgHom)
      (gamma5Conjugation.toAlgHom.comp e) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := he (Set.mem_range_self v)
    simp [← hw]
  apply AlgHom.adjoin_le_equalizer _ _ h
  rw [adjoin_range_gammaMatrix_eq_top]
  trivial

/-- An algebra endomorphism preserving the range of Clifford multiplication preserves each
chirality eigenspace. -/
theorem map_mem_eigenspace_gamma5Conjugation_iff_of_mapsTo_range_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    (z : ℂ) (A : Module.End ℂ Dirac) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have hcomap := TauCeti.genEigenspace_eq_comap_of_intertwine (e := e.toLinearMap)
    (f := gamma5Conjugation.toLinearMap) (g := gamma5Conjugation.toLinearMap)
    e.toRingHom.injective (map_gamma5Conjugation_of_mapsTo_range_gammaMatrix e he) z 1
  exact (SetLike.ext_iff.mp hcomap A).symm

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
  let e := MulSemiringAction.toAlgEquiv ℂ (Module.End ℂ Dirac)
    (ConjAct.toConjAct (rep.asGroupHom g))
  have happly (B : Module.End ℂ Dirac) : e B = rep g * B * rep g⁻¹ := by
    simp only [e, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct, ← map_inv rep.asGroupHom, Representation.asGroupHom_apply]
  have he (B : Module.End ℂ Dirac) : e (gamma5Conjugation B) = gamma5Conjugation (e B) := by
    simpa only [happly] using (gamma5Conjugation_rep_mul_mul_rep_inv g B).symm
  have hcomap := TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv)
    (f := gamma5Conjugation.toLinearMap) (g := gamma5Conjugation.toLinearMap) he z
  rw [← happly]
  exact (SetLike.ext_iff.mp hcomap A).symm

end EpsilonEridani
