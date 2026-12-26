/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.CliffordRepresentation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Chirality of Dirac current and spin insertions

A quark bilinear `ψbar Γ ψ = ψ† A ψ` is recorded by its spin insertion `A = γ⁰ Γ`, an
endomorphism of the Dirac spinors. Physlib's chiral projectors `P_L = (1 - γ⁵)/2` and
`P_R = (1 + γ⁵)/2` resolve the identity, so `A` splits into the four blocks `P_χ A P_χ'`, and the
bilinear into the terms `(P_χ ψ)† A (P_χ' ψ)`. The *chiral-even part* `P_L A P_L + P_R A P_R`
connects each chirality with itself; the *chiral-odd part* `P_L A P_R + P_R A P_L` connects
opposite chiralities. Equivalently they are the parts of `A` that commute and anticommute with
`γ⁵`, `(A ± γ⁵ A γ⁵)/2`, and `A` is chiral-even (chiral-odd) exactly when it commutes
(anticommutes) with `γ⁵`.

Since `γ⁰` anticommutes with `γ⁵`, the insertion `γ⁰ Γ` commutes with `γ⁵` exactly when `Γ`
anticommutes with it. So the vector and axial structures `γ^μ`, `γ^μ γ⁵` are chiral-even, and the
scalar, pseudoscalar and tensor structures `1`, `γ⁵`, `σ^{μν}` are chiral-odd. This is the
distinction between the chiral-even quark distributions (`f₁`, `g₁`, `g_T`) and the chiral-odd ones
(`h₁`, `h_L`, `e`). The splitting commutes with the chiral adjoint and with chiral conjugation, so
hermiticity and antiunitary symmetries act within each family.

For the bare current structure `Γ` in `ψbar Γ ψ`, conjugation by `γ⁵` acts by `−1` on vector
and axial-vector structures and by `+1` on tensor and pseudotensor structures. Multiplying by
`γ⁰` reverses the sign, so the `−1` eigenspace on bare structures gives chiral-even bilinears
and the `+1` eigenspace gives chiral-odd bilinears.
The two eigenspaces are disjoint and are preserved by transport along every
Minkowski isometry. The proper orthochronous Lorentz spin action also preserves these eigenspaces.
This separates the tensor channel from the vector and axial channels of the quark correlator.
The Dirac representation intertwines the Clifford grade involution with conjugation by `γ⁵`.

## Main definitions

* `EpsilonEridani.gamma5Conjugation`: conjugation by `γ⁵` as a complex algebra automorphism.

* `EpsilonEridani.chiralEvenPart`, `EpsilonEridani.chiralOddPart`: the chiral-even and
  chiral-odd parts of a Dirac endomorphism, as complex-linear projections: the idempotents
  `TauCeti.halfOneAdd` of `±` conjugation `A ↦ γ⁵ A γ⁵` by `γ⁵`, which squares to the identity
  (`EpsilonEridani.gamma5Conjugation_gamma5Conjugation`).

## Main statements

* `EpsilonEridani.range_chiralEvenPart`, `EpsilonEridani.range_chiralOddPart`: the projection
  ranges are the `+1` and `-1` eigenspaces.
* `EpsilonEridani.disjoint_range_chiralEvenPart_chiralOddPart`: the two ranges are disjoint.
* `EpsilonEridani.diracLorentzTransport_gamma5Conjugation`,
  `EpsilonEridani.chiralEvenPart_diracLorentzTransport`,
  `EpsilonEridani.chiralOddPart_diracLorentzTransport`: Minkowski isometry transport commutes
  with conjugation by `γ⁵` and both projections.
* `EpsilonEridani.diracLorentzTransport_mem_eigenspace_gamma5Conjugation_iff`: every Minkowski
  isometry preserves the eigenspaces of `gamma5Conjugation`.
* `EpsilonEridani.rep_mul_mul_rep_inv_mem_eigenspace_gamma5Conjugation_iff`: the spin action
  preserves the eigenspaces of `gamma5Conjugation`.

* `EpsilonEridani.chiralEvenPart_add_chiralOddPart`: the two parts add up to the endomorphism.
* `EpsilonEridani.chiralEvenPart_eq_smul`, `EpsilonEridani.chiralOddPart_eq_smul`: the parts are
  `(A ± γ⁵ A γ⁵)/2`.
* `EpsilonEridani.isIdempotentElem_chiralEvenPart`, `EpsilonEridani.isIdempotentElem_chiralOddPart`,
  `EpsilonEridani.chiralEvenPart_mul_chiralOddPart`: the parts are complementary orthogonal
  idempotents.
* `EpsilonEridani.chiralEvenPart_eq_self_iff`, `EpsilonEridani.chiralOddPart_eq_self_iff`,
  `EpsilonEridani.mem_range_chiralEvenPart_iff`, `EpsilonEridani.mem_range_chiralOddPart_iff`: an
  endomorphism is its own chiral-even (chiral-odd) part, or lies in its range, exactly when it
  commutes (anticommutes) with `γ⁵`.
* `EpsilonEridani.leftChiralProjector_mul_mul_leftChiralProjector_eq_zero`,
  `EpsilonEridani.rightChiralProjector_mul_mul_rightChiralProjector_eq_zero`: an endomorphism
  anticommuting with `γ⁵` connects no chirality with itself.
* `EpsilonEridani.commute_gamma5_gamma_inl_zero_mul_iff`: `γ⁰ Γ` commutes with `γ⁵` exactly when
  `Γ` anticommutes with it.
* `EpsilonEridani.commute_gamma5_vectorSpinInsertion`,
  `EpsilonEridani.commute_gamma5_vectorSpinInsertion_mul_gamma5`,
  `EpsilonEridani.gamma5_mul_gamma_inl_zero_mul_sigmaMatrix`: the vector and axial insertions are
  chiral-even and the tensor insertion is chiral-odd.
* `EpsilonEridani.chiralAdjoint_vectorSpinInsertion_mul_gamma5`: the axial insertion is
  self-adjoint.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*, Nucl. Phys.
  B **375** (1992) 527: the chiral-even and chiral-odd quark distributions.
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §§3.2 and 3.5.2.
-/

public section

namespace EpsilonEridani

open Fermion Fermion.Dirac MatrixGroups

/-! ### The chiral projectors under the chiral adjoint and conjugation -/

/-- The left chiral projector is self-adjoint. -/
@[simp]
theorem chiralAdjoint_leftChiralProjector :
    chiralAdjoint leftChiralProjector = leftChiralProjector := by
  simp [leftChiralProjector]

/-- The right chiral projector is self-adjoint. -/
@[simp]
theorem chiralAdjoint_rightChiralProjector :
    chiralAdjoint rightChiralProjector = rightChiralProjector := by
  simp [rightChiralProjector]

/-- The left chiral projector is real in the chiral basis. -/
@[simp]
theorem chiralConj_leftChiralProjector : chiralConj leftChiralProjector = leftChiralProjector := by
  simp [leftChiralProjector]

/-- The right chiral projector is real in the chiral basis. -/
@[simp]
theorem chiralConj_rightChiralProjector :
    chiralConj rightChiralProjector = rightChiralProjector := by
  simp [rightChiralProjector]

/-! ### Conjugation by `γ⁵` -/

/-- An endomorphism is fixed by conjugation with `γ⁵` exactly when it commutes with `γ⁵`. -/
theorem gamma5_mul_mul_gamma5_eq_self_iff {A : Module.End ℂ Dirac} :
    gamma5 * A * gamma5 = A ↔ Commute gamma5 A := by
  refine ⟨fun h => ?_, fun h => by rw [h.eq, mul_assoc, gamma5_mul_self, mul_one]⟩
  rw [Commute, SemiconjBy]
  conv_lhs => rw [← h]
  rw [← mul_assoc, ← mul_assoc, gamma5_mul_self, one_mul]

/-- An endomorphism is negated by conjugation with `γ⁵` exactly when it anticommutes with `γ⁵`. -/
theorem gamma5_mul_mul_gamma5_eq_neg_iff {A : Module.End ℂ Dirac} :
    gamma5 * A * gamma5 = -A ↔ gamma5 * A = -(A * gamma5) := by
  refine ⟨fun h => ?_, fun h => by rw [h, neg_mul, mul_assoc, gamma5_mul_self, mul_one]⟩
  have h' := congrArg (· * gamma5) h
  simp only [mul_assoc, gamma5_mul_self, mul_one, neg_mul] at h'
  exact h'

/-! ### The chirality grading and its transport -/

private noncomputable def conjByUnit (u : (Module.End ℂ Dirac)ˣ) :
    Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac :=
  MulSemiringAction.toAlgEquiv ℂ (Module.End ℂ Dirac) (ConjAct.toConjAct u)

private theorem conjByUnit_apply (u : (Module.End ℂ Dirac)ˣ) (A : Module.End ℂ Dirac) :
    conjByUnit u A = ↑u * A * ↑u⁻¹ := by
  simp only [conjByUnit, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]

/-- The grading automorphism of Dirac endomorphisms, given by conjugation by `γ⁵`. -/
noncomputable def gamma5Conjugation : Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac :=
  conjByUnit ⟨gamma5, gamma5, gamma5_mul_self, gamma5_mul_self⟩

/-- Conjugation by `γ⁵` multiplies by `γ⁵` on each side. -/
@[simp low] theorem gamma5Conjugation_apply (A : Module.End ℂ Dirac) :
    gamma5Conjugation A = gamma5 * A * gamma5 := by
  simp only [gamma5Conjugation, conjByUnit_apply, Units.val_mk, Units.inv_mk]

-- Apply the sign-specific characterizations before `Module.End.mem_genEigenspace_one`.
/-- The `+1` eigenspace of conjugation by `γ⁵` consists of endomorphisms commuting with `γ⁵`. -/
@[simp↓] theorem mem_eigenspace_gamma5Conjugation_one_iff {A : Module.End ℂ Dirac} :
    A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 ↔ Commute gamma5 A := by
  rw [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply, one_smul,
    gamma5Conjugation_apply, gamma5_mul_mul_gamma5_eq_self_iff]

/-- The `−1` eigenspace of conjugation by `γ⁵` consists of endomorphisms anticommuting with
`γ⁵`. -/
@[simp↓] theorem mem_eigenspace_gamma5Conjugation_neg_one_iff {A : Module.End ℂ Dirac} :
    A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) ↔
      gamma5 * A = -(A * gamma5) := by
  rw [Module.End.mem_eigenspace_iff, AlgEquiv.toLinearMap_apply, neg_one_smul,
    gamma5Conjugation_apply, gamma5_mul_mul_gamma5_eq_neg_iff]

/-- The linear map underlying conjugation by `γ⁵` is left and right multiplication by `γ⁵`. -/
theorem gamma5Conjugation_toLinearMap :
    gamma5Conjugation.toLinearMap = LinearMap.mulLeftRight ℂ (gamma5, gamma5) := by
  ext A : 1
  rw [AlgEquiv.toLinearMap_apply, gamma5Conjugation_apply, LinearMap.mulLeftRight_apply]

private theorem gamma5Conjugation_toLinearMap_smul (A : Module.End ℂ Dirac) :
    gamma5Conjugation.toLinearMap • A = gamma5 * A * gamma5 := by
  rw [Module.End.smul_def, AlgEquiv.toLinearMap_apply, gamma5Conjugation_apply]

/-- Conjugation by `γ⁵` is an involution. -/
@[simp↓] theorem gamma5Conjugation_gamma5Conjugation (A : Module.End ℂ Dirac) :
    gamma5Conjugation (gamma5Conjugation A) = A := by
  simp only [gamma5Conjugation_apply, ← mul_assoc, gamma5_mul_self, one_mul]
  rw [mul_assoc, gamma5_mul_self, mul_one]

private theorem gamma5Conjugation_toLinearMap_mul_self :
    gamma5Conjugation.toLinearMap * gamma5Conjugation.toLinearMap = 1 :=
  LinearMap.ext gamma5Conjugation_gamma5Conjugation

/-- Conjugation by `γ⁵` is its own inverse. -/
@[simp] theorem gamma5Conjugation_symm : gamma5Conjugation.symm = gamma5Conjugation := by
  ext A : 1
  exact gamma5Conjugation.symm_apply_eq.mpr (gamma5Conjugation_gamma5Conjugation A).symm

/-- Conjugation by `γ⁵` fixes `γ⁵` itself. -/
@[simp] theorem gamma5Conjugation_gamma5 : gamma5Conjugation gamma5 = gamma5 := by
  rw [gamma5Conjugation_apply, gamma5_mul_self, one_mul]

/-- Conjugation by `γ⁵` fixes the Dirac spin representatives. -/
@[simp] theorem gamma5Conjugation_rep (g : SL(2, ℂ)) : gamma5Conjugation (rep g) = rep g := by
  rw [gamma5Conjugation_apply]
  exact gamma5_mul_mul_gamma5_eq_self_iff.mpr (commute_rep_gamma5 g).symm

/-- Bare vector current structures are odd under conjugation by `γ⁵`. -/
@[simp] theorem gamma5Conjugation_gammaMatrix (v : Lorentz.Vector) :
    gamma5Conjugation (gammaMatrix v) = -gammaMatrix v := by
  rw [gamma5Conjugation_apply, gamma5_mul_gammaMatrix, neg_mul, mul_assoc, gamma5_mul_self, mul_one]

/-- Bare tensor current structures are even under conjugation by `γ⁵`. -/
@[simp] theorem gamma5Conjugation_sigmaMatrix (v w : Lorentz.Vector) :
    gamma5Conjugation (sigmaMatrix v w) = sigmaMatrix v w := by
  rw [gamma5Conjugation_apply]
  exact gamma5_mul_mul_gamma5_eq_self_iff.mpr (commute_gamma5_sigmaMatrix v w)

/-- An algebra endomorphism sending every slashed vector to an endomorphism odd under conjugation by
`γ⁵` commutes with `gamma5Conjugation`. -/
theorem map_gamma5Conjugation_of_map_gammaMatrix_odd
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : ∀ v, gamma5Conjugation (e (gammaMatrix v)) = -e (gammaMatrix v))
    (A : Module.End ℂ Dirac) :
    e (gamma5Conjugation A) = gamma5Conjugation (e A) := by
  have h : e.comp gamma5Conjugation.toAlgHom = gamma5Conjugation.toAlgHom.comp e := by
    apply algHom_ext_gammaMatrix
    intro v
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, gamma5Conjugation_gammaMatrix, map_neg]
      using (he v).symm
  exact AlgHom.congr_fun h A

/-- An algebra endomorphism preserving the range of Clifford multiplication commutes with
conjugation by `γ⁵`. -/
theorem map_gamma5Conjugation_of_mapsTo_range_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac)
    (he : Set.MapsTo e (Set.range gammaMatrix) (Set.range gammaMatrix))
    (A : Module.End ℂ Dirac) :
    e (gamma5Conjugation A) = gamma5Conjugation (e A) :=
  map_gamma5Conjugation_of_map_gammaMatrix_odd e (fun v => by
    obtain ⟨w, hw⟩ := he (Set.mem_range_self v)
    rw [← hw, gamma5Conjugation_gammaMatrix]) A

-- Commute transport with conjugation before expanding `gamma5Conjugation_apply`.
/-- Transport by a Minkowski isometry commutes with conjugation by `γ⁵`. -/
@[simp↓] theorem diracLorentzTransport_gamma5Conjugation
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (A : Module.End ℂ Dirac) :
    diracLorentzTransport L (gamma5Conjugation A) =
      gamma5Conjugation (diracLorentzTransport L A) := by
  have hmaps : Set.MapsTo (diracLorentzTransport L).toAlgHom
      (Set.range gammaMatrix) (Set.range gammaMatrix) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨L v, (diracLorentzTransport_gammaMatrix L v).symm⟩
  exact map_gamma5Conjugation_of_mapsTo_range_gammaMatrix _ hmaps A

private theorem mem_eigenspace_gamma5Conjugation_iff_of_commute
    (e : Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac)
    (he : ∀ B, e (gamma5Conjugation B) = gamma5Conjugation (e B))
    (z : ℂ) (A : Module.End ℂ Dirac) :
    e A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  have hcomap := TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv)
    (f := gamma5Conjugation.toLinearMap) (g := gamma5Conjugation.toLinearMap) he z
  exact (SetLike.ext_iff.mp hcomap A).symm

/-- Transport by a Minkowski isometry preserves and reflects membership in every
eigenspace of `gamma5Conjugation`. -/
@[simp↓] theorem diracLorentzTransport_mem_eigenspace_gamma5Conjugation_iff
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (z : ℂ) (A : Module.End ℂ Dirac) :
    diracLorentzTransport L A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z :=
  mem_eigenspace_gamma5Conjugation_iff_of_commute (diracLorentzTransport L)
    (diracLorentzTransport_gamma5Conjugation L) z A

/-- In the Dirac representation, Clifford grade involution acts by conjugation by `γ⁵`. -/
@[simp] theorem gamma5Conjugation_diracCliffordRepresentation
    (A : CliffordAlgebra (minkowskiQuadraticForm (d := 3))) :
    gamma5Conjugation (diracCliffordRepresentation A) =
      diracCliffordRepresentation (CliffordAlgebra.involute A) := by
  have h : gamma5 * diracCliffordRepresentation A =
      diracCliffordRepresentation (CliffordAlgebra.involute A) * gamma5 := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    simpa only [CliffordAlgebra.map_id, AlgHom.id_apply, AlgHom.comp_apply] using
      CliffordAlgebra.comp_eq_map_comp_of_forall_ι
        (ρ₁ := diracCliffordRepresentation)
        (ρ₂ := diracCliffordRepresentation.comp CliffordAlgebra.involute)
        (f := QuadraticMap.Isometry.id minkowskiQuadraticForm) (U := gamma5) (fun v => by
          simp [← Module.End.mul_eq_comp, gamma5_mul_gammaMatrix]) A
  rw [gamma5Conjugation_apply, h, mul_assoc, gamma5_mul_self, mul_one]

/-- Conjugation by a unit that sends `γ⁵` to `γ⁵` or `-γ⁵` commutes with conjugation by
`γ⁵`. -/
theorem units_mul_mul_inv_gamma5Conjugation
    (u : (Module.End ℂ Dirac)ˣ)
    (hu : ↑u * gamma5 * ↑u⁻¹ = gamma5 ∨ ↑u * gamma5 * ↑u⁻¹ = -gamma5)
    (A : Module.End ℂ Dirac) :
    ↑u * gamma5Conjugation A * ↑u⁻¹ = gamma5Conjugation (↑u * A * ↑u⁻¹) := by
  simp only [← conjByUnit_apply] at hu ⊢
  simp only [gamma5Conjugation_apply, map_mul]
  rcases hu with hu | hu <;> simp [hu]

/-- Conjugation by a unit that sends `γ⁵` to `γ⁵` or `-γ⁵` preserves and reflects membership
in each eigenspace of `gamma5Conjugation`. -/
theorem units_mul_mul_inv_mem_eigenspace_gamma5Conjugation_iff
    (u : (Module.End ℂ Dirac)ˣ)
    (hu : ↑u * gamma5 * ↑u⁻¹ = gamma5 ∨ ↑u * gamma5 * ↑u⁻¹ = -gamma5)
    (z : ℂ) (A : Module.End ℂ Dirac) :
    (↑u * A * ↑u⁻¹) ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  rw [← conjByUnit_apply]
  apply mem_eigenspace_gamma5Conjugation_iff_of_commute
  intro B
  simpa only [conjByUnit_apply] using units_mul_mul_inv_gamma5Conjugation u hu B

/-- Conjugation by the Dirac spin representative preserves and reflects membership in each
eigenspace of `gamma5Conjugation`. -/
@[simp↓] theorem rep_mul_mul_rep_inv_mem_eigenspace_gamma5Conjugation_iff
    (g : SL(2, ℂ)) (z : ℂ) (A : Module.End ℂ Dirac) :
    rep g * A * rep g⁻¹ ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z ↔
      A ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap z := by
  simpa only [← map_inv rep.asGroupHom, Representation.asGroupHom_apply] using
    units_mul_mul_inv_mem_eigenspace_gamma5Conjugation_iff
      (rep.asGroupHom g) (Or.inl (by
        simpa only [Representation.asGroupHom_apply, (commute_rep_gamma5 g).eq] using
          Units.mul_inv_cancel_right gamma5 (rep.asGroupHom g))) z A

/-! ### The chiral-even and chiral-odd parts -/

/-- The chiral-even part `(A + γ⁵ A γ⁵)/2 = P_L A P_L + P_R A P_R` of a Dirac endomorphism `A`
(`chiralEvenPart_apply`): the part of the spin insertion `A = γ⁰ Γ` of a quark bilinear that
connects each chirality with itself. It is the idempotent `TauCeti.halfOneAdd` of conjugation by
`γ⁵`. -/
noncomputable def chiralEvenPart : Module.End ℂ (Module.End ℂ Dirac) :=
  TauCeti.halfOneAdd ℂ gamma5Conjugation.toLinearMap

/-- The chiral-odd part `(A - γ⁵ A γ⁵)/2 = P_L A P_R + P_R A P_L` of a Dirac endomorphism `A`
(`chiralOddPart_apply`): the part of the spin insertion `A = γ⁰ Γ` of a quark bilinear that
connects opposite chiralities. It is the idempotent `TauCeti.halfOneAdd` of minus conjugation by
`γ⁵`. -/
noncomputable def chiralOddPart : Module.End ℂ (Module.End ℂ Dirac) :=
  TauCeti.halfOneAdd ℂ (-gamma5Conjugation.toLinearMap)

/-- The chiral-even part is the idempotent `TauCeti.halfOneAdd` of conjugation by `γ⁵`. -/
theorem chiralEvenPart_def :
    chiralEvenPart = TauCeti.halfOneAdd ℂ gamma5Conjugation.toLinearMap := (rfl)

/-- The chiral-odd part is the idempotent `TauCeti.halfOneAdd` of minus conjugation by `γ⁵`. -/
theorem chiralOddPart_def :
    chiralOddPart = TauCeti.halfOneAdd ℂ (-gamma5Conjugation.toLinearMap) := (rfl)

/-- Taking the chiral-even part commutes with transport by a Minkowski isometry. -/
@[simp] theorem chiralEvenPart_diracLorentzTransport
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (A : Module.End ℂ Dirac) :
    chiralEvenPart (diracLorentzTransport L A) = diracLorentzTransport L (chiralEvenPart A) := by
  simp only [chiralEvenPart_def, TauCeti.halfOneAdd_def, LinearMap.smul_apply, LinearMap.add_apply,
    one_apply_eq_self, AlgEquiv.toLinearMap_apply, map_smul, map_add,
    diracLorentzTransport_gamma5Conjugation]

/-- Taking the chiral-odd part commutes with transport by a Minkowski isometry. -/
@[simp] theorem chiralOddPart_diracLorentzTransport
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (A : Module.End ℂ Dirac) :
    chiralOddPart (diracLorentzTransport L A) = diracLorentzTransport L (chiralOddPart A) := by
  simp only [chiralOddPart_def, TauCeti.halfOneAdd_def, LinearMap.smul_apply, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.neg_apply, AlgEquiv.toLinearMap_apply, map_smul, map_add, map_neg,
    diracLorentzTransport_gamma5Conjugation]

/-- The chiral-even part is `(A + γ⁵ A γ⁵)/2`. -/
theorem chiralEvenPart_eq_smul (A : Module.End ℂ Dirac) :
    chiralEvenPart A = (2 : ℂ)⁻¹ • (A + gamma5 * A * gamma5) := by
  simp [chiralEvenPart_def, TauCeti.halfOneAdd_def, invOf_eq_inv,
    gamma5Conjugation_apply]

/-- The chiral-odd part is `(A - γ⁵ A γ⁵)/2`. -/
theorem chiralOddPart_eq_smul (A : Module.End ℂ Dirac) :
    chiralOddPart A = (2 : ℂ)⁻¹ • (A - gamma5 * A * gamma5) := by
  simp [chiralOddPart_def, TauCeti.halfOneAdd_def, invOf_eq_inv,
    gamma5Conjugation_apply, sub_eq_add_neg]

/-- The chiral-even part is `P_L A P_L + P_R A P_R`. -/
theorem chiralEvenPart_apply (A : Module.End ℂ Dirac) :
    chiralEvenPart A =
      leftChiralProjector * A * leftChiralProjector +
        rightChiralProjector * A * rightChiralProjector := by
  simp only [chiralEvenPart_eq_smul, leftChiralProjector, rightChiralProjector, smul_mul_assoc,
    mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
  module

/-- The chiral-odd part is `P_L A P_R + P_R A P_L`. -/
theorem chiralOddPart_apply (A : Module.End ℂ Dirac) :
    chiralOddPart A =
      leftChiralProjector * A * rightChiralProjector +
        rightChiralProjector * A * leftChiralProjector := by
  simp only [chiralOddPart_eq_smul, leftChiralProjector, rightChiralProjector, smul_mul_assoc,
    mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
  module

/-- The chiral-even and chiral-odd parts add up to the identity. -/
@[simp]
theorem chiralEvenPart_add_chiralOddPart_eq_one : chiralEvenPart + chiralOddPart = 1 :=
  TauCeti.halfOneAdd_add_halfOneAdd_neg ℂ _

/-- Every Dirac endomorphism is the sum of its chiral-even and chiral-odd parts. -/
@[simp]
theorem chiralEvenPart_add_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralEvenPart A + chiralOddPart A = A := by
  rw [← LinearMap.add_apply, chiralEvenPart_add_chiralOddPart_eq_one, one_apply_eq_self]

/-- The chiral-even part is idempotent. -/
theorem isIdempotentElem_chiralEvenPart : IsIdempotentElem chiralEvenPart :=
  TauCeti.isIdempotentElem_halfOneAdd ℂ gamma5Conjugation_toLinearMap_mul_self

/-- The chiral-odd part is idempotent. -/
theorem isIdempotentElem_chiralOddPart : IsIdempotentElem chiralOddPart :=
  TauCeti.isIdempotentElem_halfOneAdd_neg ℂ gamma5Conjugation_toLinearMap_mul_self

/-- The chiral-even part is idempotent, as a product of endomorphisms. -/
@[simp]
theorem chiralEvenPart_mul_self : chiralEvenPart * chiralEvenPart = chiralEvenPart :=
  isIdempotentElem_chiralEvenPart.eq

/-- The chiral-odd part is idempotent, as a product of endomorphisms. -/
@[simp]
theorem chiralOddPart_mul_self : chiralOddPart * chiralOddPart = chiralOddPart :=
  isIdempotentElem_chiralOddPart.eq

/-- The chiral-even part annihilates the chiral-odd part. -/
@[simp]
theorem chiralEvenPart_mul_chiralOddPart : chiralEvenPart * chiralOddPart = 0 :=
  TauCeti.halfOneAdd_mul_halfOneAdd_neg ℂ gamma5Conjugation_toLinearMap_mul_self

/-- The chiral-odd part annihilates the chiral-even part. -/
@[simp]
theorem chiralOddPart_mul_chiralEvenPart : chiralOddPart * chiralEvenPart = 0 :=
  TauCeti.halfOneAdd_neg_mul_halfOneAdd ℂ gamma5Conjugation_toLinearMap_mul_self

/-- The chiral-even part acts as the idempotent `TauCeti.halfOneAdd` of conjugation by `γ⁵`. -/
theorem chiralEvenPart_apply_eq_halfOneAdd_smul (A : Module.End ℂ Dirac) :
    chiralEvenPart A = TauCeti.halfOneAdd ℂ gamma5Conjugation.toLinearMap • A := by
  rw [chiralEvenPart_def, Module.End.smul_def]

/-- The chiral-odd part acts as the idempotent `TauCeti.halfOneAdd` of minus conjugation by
`γ⁵`. -/
theorem chiralOddPart_apply_eq_halfOneAdd_smul (A : Module.End ℂ Dirac) :
    chiralOddPart A = TauCeti.halfOneAdd ℂ (-gamma5Conjugation.toLinearMap) • A := by
  rw [chiralOddPart_def, Module.End.smul_def]

/-- An endomorphism is its own chiral-even part exactly when it commutes with `γ⁵`. -/
@[simp]
theorem chiralEvenPart_eq_self_iff {A : Module.End ℂ Dirac} :
    chiralEvenPart A = A ↔ Commute gamma5 A := by
  rw [chiralEvenPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_self_iff,
    gamma5Conjugation_toLinearMap_smul, gamma5_mul_mul_gamma5_eq_self_iff]

/-- An endomorphism is its own chiral-odd part exactly when it anticommutes with `γ⁵`. -/
@[simp]
theorem chiralOddPart_eq_self_iff {A : Module.End ℂ Dirac} :
    chiralOddPart A = A ↔ gamma5 * A = -(A * gamma5) := by
  rw [chiralOddPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_self_iff, neg_smul,
    gamma5Conjugation_toLinearMap_smul, neg_eq_iff_eq_neg, gamma5_mul_mul_gamma5_eq_neg_iff]

/-- The chiral-odd part vanishes exactly when the endomorphism commutes with `γ⁵`. -/
@[simp]
theorem chiralOddPart_eq_zero_iff {A : Module.End ℂ Dirac} :
    chiralOddPart A = 0 ↔ Commute gamma5 A := by
  rw [chiralOddPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_zero_iff, neg_smul,
    gamma5Conjugation_toLinearMap_smul, neg_inj, gamma5_mul_mul_gamma5_eq_self_iff]

/-- The chiral-even part vanishes exactly when the endomorphism anticommutes with `γ⁵`. -/
@[simp]
theorem chiralEvenPart_eq_zero_iff {A : Module.End ℂ Dirac} :
    chiralEvenPart A = 0 ↔ gamma5 * A = -(A * gamma5) := by
  rw [chiralEvenPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_zero_iff,
    gamma5Conjugation_toLinearMap_smul, gamma5_mul_mul_gamma5_eq_neg_iff]

/-- The chiral-even endomorphisms, the range of the chiral-even part, are those commuting with
`γ⁵`. -/
-- `simp↓`: the simp lemma `LinearMap.mem_range'` would otherwise first rewrite the membership
-- into an existential, which no simp lemma closes.
@[simp↓]
theorem mem_range_chiralEvenPart_iff {A : Module.End ℂ Dirac} :
    A ∈ LinearMap.range chiralEvenPart ↔ Commute gamma5 A := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff isIdempotentElem_chiralEvenPart,
    chiralEvenPart_eq_self_iff]

/-- The chiral-odd endomorphisms, the range of the chiral-odd part, are those anticommuting with
`γ⁵`. -/
-- `simp↓`: the simp lemma `LinearMap.mem_range'` would otherwise first rewrite the membership
-- into an existential, which no simp lemma closes.
@[simp↓]
theorem mem_range_chiralOddPart_iff {A : Module.End ℂ Dirac} :
    A ∈ LinearMap.range chiralOddPart ↔ gamma5 * A = -(A * gamma5) := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff isIdempotentElem_chiralOddPart,
    chiralOddPart_eq_self_iff]

/-- The chiral-even projection on spin insertions has range equal to the `+1` eigenspace of
conjugation by `γ⁵`. For bare current structures `Γ`, this eigenspace gives chiral-odd
bilinears `ψbar Γ ψ`. -/
theorem range_chiralEvenPart :
    LinearMap.range chiralEvenPart = Module.End.eigenspace gamma5Conjugation.toLinearMap 1 :=
  Module.End.range_halfOneAdd_of_involutive gamma5Conjugation_gamma5Conjugation

/-- The chiral-odd projection on spin insertions has range equal to the `−1` eigenspace of
conjugation by `γ⁵`. For bare current structures `Γ`, this eigenspace gives chiral-even
bilinears `ψbar Γ ψ`. -/
theorem range_chiralOddPart :
    LinearMap.range chiralOddPart = Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) := by
  have h : Function.Involutive (-gamma5Conjugation.toLinearMap) := by
    intro A
    simp only [LinearMap.neg_apply, AlgEquiv.toLinearMap_apply, map_neg, neg_neg,
      gamma5Conjugation_gamma5Conjugation]
  rw [chiralOddPart_def, Module.End.range_halfOneAdd_of_involutive h, Module.End.eigenspace_neg]

/-- The bare vector structure is odd under conjugation by `γ⁵`, giving a
chiral-even bilinear. -/
theorem gammaMatrix_mem_eigenspace_gamma5Conjugation_neg_one
    (v : Lorentz.Vector) :
    gammaMatrix v ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) :=
  mem_eigenspace_gamma5Conjugation_neg_one_iff.mpr (gamma5_mul_gammaMatrix v)

/-- The bare axial-vector structure is odd under conjugation by `γ⁵`, giving a
chiral-even bilinear. -/
theorem gammaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation_neg_one
    (v : Lorentz.Vector) :
    gammaMatrix v * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap (-1) :=
  mem_eigenspace_gamma5Conjugation_neg_one_iff.mpr (by
    rw [← mul_assoc, gamma5_mul_gammaMatrix, neg_mul, mul_assoc])

/-- The bare tensor structure is even under conjugation by `γ⁵`, giving a
chiral-odd bilinear. -/
theorem sigmaMatrix_mem_eigenspace_gamma5Conjugation_one
    (v w : Lorentz.Vector) :
    sigmaMatrix v w ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 :=
  mem_eigenspace_gamma5Conjugation_one_iff.mpr (commute_gamma5_sigmaMatrix v w)

/-- The bare pseudotensor structure is even under conjugation by `γ⁵`, giving a
chiral-odd bilinear. -/
theorem sigmaMatrix_mul_gamma5_mem_eigenspace_gamma5Conjugation_one
    (v w : Lorentz.Vector) :
    sigmaMatrix v w * gamma5 ∈ Module.End.eigenspace gamma5Conjugation.toLinearMap 1 :=
  mem_eigenspace_gamma5Conjugation_one_iff.mpr
    ((commute_gamma5_sigmaMatrix v w).mul_right (Commute.refl gamma5))

/-- The ranges of the two projections on spin insertions intersect only at zero.
On bare current structures `Γ`, the respective `+1` and `−1` eigenspaces of conjugation by
`γ⁵` give chiral-odd and chiral-even bilinears `ψbar Γ ψ`. -/
theorem disjoint_range_chiralEvenPart_chiralOddPart :
    Disjoint (LinearMap.range chiralEvenPart) (LinearMap.range chiralOddPart) := by
  rw [range_chiralEvenPart, range_chiralOddPart]
  have h : (1 : ℂ) ≠ -1 := by norm_num
  exact (Module.End.eigenspaces_iSupIndep gamma5Conjugation.toLinearMap).pairwiseDisjoint h

/-- The chiral-even part is idempotent: a chiral-even endomorphism is its own chiral-even part. -/
@[simp]
theorem chiralEvenPart_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralEvenPart (chiralEvenPart A) = chiralEvenPart A :=
  congrArg (· A) isIdempotentElem_chiralEvenPart.eq

/-- The chiral-odd part is idempotent: a chiral-odd endomorphism is its own chiral-odd part. -/
@[simp]
theorem chiralOddPart_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralOddPart (chiralOddPart A) = chiralOddPart A :=
  congrArg (· A) isIdempotentElem_chiralOddPart.eq

/-- The chiral-odd part annihilates the chiral-even part: a chiral-even endomorphism has no
chiral-odd part. -/
@[simp]
theorem chiralOddPart_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralOddPart (chiralEvenPart A) = 0 :=
  congrArg (· A) chiralOddPart_mul_chiralEvenPart

/-- The chiral-even part annihilates the chiral-odd part: a chiral-odd endomorphism has no
chiral-even part. -/
@[simp]
theorem chiralEvenPart_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralEvenPart (chiralOddPart A) = 0 :=
  congrArg (· A) chiralEvenPart_mul_chiralOddPart

/-- The chiral-even part commutes with `γ⁵`. -/
theorem commute_gamma5_chiralEvenPart (A : Module.End ℂ Dirac) :
    Commute gamma5 (chiralEvenPart A) :=
  chiralEvenPart_eq_self_iff.1 (chiralEvenPart_chiralEvenPart A)

/-- The chiral-odd part anticommutes with `γ⁵`. -/
theorem gamma5_mul_chiralOddPart (A : Module.End ℂ Dirac) :
    gamma5 * chiralOddPart A = -(chiralOddPart A * gamma5) :=
  chiralOddPart_eq_self_iff.1 (chiralOddPart_chiralOddPart A)

/-- Taking the chiral adjoint commutes with taking the chiral-even part. -/
@[simp]
theorem chiralAdjoint_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralEvenPart A) = chiralEvenPart (chiralAdjoint A) := by
  simp [chiralEvenPart_apply, mul_assoc]

/-- Taking the chiral adjoint commutes with taking the chiral-odd part. -/
@[simp]
theorem chiralAdjoint_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralOddPart A) = chiralOddPart (chiralAdjoint A) := by
  simp [chiralOddPart_apply, mul_assoc, add_comm]

/-- Chiral conjugation commutes with taking the chiral-even part. -/
@[simp]
theorem chiralConj_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralConj (chiralEvenPart A) = chiralEvenPart (chiralConj A) := by
  simp [chiralEvenPart_apply]

/-- Chiral conjugation commutes with taking the chiral-odd part. -/
@[simp]
theorem chiralConj_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralConj (chiralOddPart A) = chiralOddPart (chiralConj A) := by
  simp [chiralOddPart_apply]

/-- The left chiral projector is the idempotent `TauCeti.halfOneAdd` of `-γ⁵`. -/
theorem leftChiralProjector_eq_halfOneAdd :
    leftChiralProjector = TauCeti.halfOneAdd ℂ (-gamma5) := by
  rw [leftChiralProjector, TauCeti.halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]

/-- The right chiral projector is the idempotent `TauCeti.halfOneAdd` of `γ⁵`. -/
theorem rightChiralProjector_eq_halfOneAdd :
    rightChiralProjector = TauCeti.halfOneAdd ℂ gamma5 := by
  rw [rightChiralProjector, TauCeti.halfOneAdd_def, invOf_eq_inv]

/-- The left chiral projector moves past an endomorphism anticommuting with `γ⁵` by switching
chirality, `P_L A = A P_R`. -/
theorem leftChiralProjector_mul_eq_mul_rightChiralProjector {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    leftChiralProjector * A = A * rightChiralProjector := by
  rw [leftChiralProjector_eq_halfOneAdd, rightChiralProjector_eq_halfOneAdd]
  exact (TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul ℂ hA).symm

/-- The right chiral projector moves past an endomorphism anticommuting with `γ⁵` by switching
chirality, `P_R A = A P_L`. -/
theorem rightChiralProjector_mul_eq_mul_leftChiralProjector {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    rightChiralProjector * A = A * leftChiralProjector := by
  have h := TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul ℂ (ω := -gamma5) (x := A)
    (by rw [neg_mul, mul_neg, hA])
  rw [neg_neg] at h
  rw [leftChiralProjector_eq_halfOneAdd, rightChiralProjector_eq_halfOneAdd]
  exact h.symm

/-- An endomorphism anticommuting with `γ⁵` does not connect the left chirality with itself,
`P_L A P_L = 0`. -/
theorem leftChiralProjector_mul_mul_leftChiralProjector_eq_zero {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    leftChiralProjector * (A * leftChiralProjector) = 0 := by
  rw [← mul_assoc, leftChiralProjector_mul_eq_mul_rightChiralProjector hA, mul_assoc,
    rightChiralProjector_mul_leftChiralProjector, mul_zero]

/-- An endomorphism anticommuting with `γ⁵` does not connect the right chirality with itself,
`P_R A P_R = 0`. -/
theorem rightChiralProjector_mul_mul_rightChiralProjector_eq_zero {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    rightChiralProjector * (A * rightChiralProjector) = 0 := by
  rw [← mul_assoc, rightChiralProjector_mul_eq_mul_leftChiralProjector hA, mul_assoc,
    leftChiralProjector_mul_rightChiralProjector, mul_zero]

/-! ### The standard Dirac structures -/

/-- The insertion `γ⁰ Γ` commutes with `γ⁵` exactly when `Γ` anticommutes with it: a Dirac
structure `Γ` anticommuting with `γ⁵` gives a chiral-even bilinear `ψbar Γ ψ`. -/
theorem commute_gamma5_gamma_inl_zero_mul_iff {Γ : Module.End ℂ Dirac} :
    Commute gamma5 (gamma (Sum.inl 0) * Γ) ↔ gamma5 * Γ = -(Γ * gamma5) := by
  rw [Commute, SemiconjBy, ← mul_assoc, gamma5_mul_gamma, neg_mul, mul_assoc, mul_assoc, ← mul_neg,
    (isUnit_gamma (Sum.inl 0)).mul_right_inj, neg_eq_iff_eq_neg]

/-- The insertion `γ⁰ Γ` anticommutes with `γ⁵` exactly when `Γ` commutes with it: a Dirac
structure `Γ` commuting with `γ⁵` gives a chiral-odd bilinear `ψbar Γ ψ`. -/
theorem gamma5_mul_gamma_inl_zero_mul_eq_neg_iff {Γ : Module.End ℂ Dirac} :
    gamma5 * (gamma (Sum.inl 0) * Γ) = -(gamma (Sum.inl 0) * Γ * gamma5) ↔
      Commute gamma5 Γ := by
  rw [← mul_assoc, gamma5_mul_gamma, neg_mul, neg_inj, mul_assoc, mul_assoc,
    (isUnit_gamma (Sum.inl 0)).mul_right_inj, Commute, SemiconjBy]

/-- The vector insertion `γ⁰ /v` is chiral-even. -/
theorem commute_gamma5_vectorSpinInsertion (v : Lorentz.Vector) :
    Commute gamma5 (vectorSpinInsertion v) := by
  rw [vectorSpinInsertion_apply, commute_gamma5_gamma_inl_zero_mul_iff]
  exact gamma5_mul_gammaMatrix v

/-- The axial insertion `γ⁰ /v γ⁵` is chiral-even. -/
theorem commute_gamma5_vectorSpinInsertion_mul_gamma5 (v : Lorentz.Vector) :
    Commute gamma5 (vectorSpinInsertion v * gamma5) :=
  (commute_gamma5_vectorSpinInsertion v).mul_right (Commute.refl gamma5)

/-- The axial insertion `γ⁰ /v γ⁵` is fixed by the chiral adjoint: its adjoint `γ⁵ γ⁰ /v` equals it
because the vector insertion `γ⁰ /v` commutes with `γ⁵`. -/
theorem chiralAdjoint_vectorSpinInsertion_mul_gamma5 (v : Lorentz.Vector) :
    chiralAdjoint (vectorSpinInsertion v * gamma5) = vectorSpinInsertion v * gamma5 := by
  rw [Module.End.chiralAdjoint_mul, chiralAdjoint_gamma5, chiralAdjoint_vectorSpinInsertion,
    (commute_gamma5_vectorSpinInsertion v).eq]

/-- The tensor insertion `γ⁰ σ^{vw}` is chiral-odd. -/
theorem gamma5_mul_gamma_inl_zero_mul_sigmaMatrix (v w : Lorentz.Vector) :
    gamma5 * (gamma (Sum.inl 0) * sigmaMatrix v w) =
      -(gamma (Sum.inl 0) * sigmaMatrix v w * gamma5) :=
  gamma5_mul_gamma_inl_zero_mul_eq_neg_iff.2 (commute_gamma5_sigmaMatrix v w)

/-- The insertion `γ⁰ iσ^{vw} γ⁵` of the tensor bilinear is fixed by the chiral adjoint. -/
theorem chiralAdjoint_I_smul_gamma_inl_zero_mul_sigmaMatrix_mul_gamma5 (v w : Lorentz.Vector) :
    chiralAdjoint (Complex.I • (gamma (Sum.inl 0) * sigmaMatrix v w * gamma5)) =
      Complex.I • (gamma (Sum.inl 0) * sigmaMatrix v w * gamma5) := by
  have h := gamma5_mul_gamma_inl_zero_mul_sigmaMatrix v w
  rw [chiralAdjoint_smul, Module.End.chiralAdjoint_mul, Module.End.chiralAdjoint_mul,
    chiralAdjoint_gamma5, chiralAdjoint_gamma_inl_zero, chiralAdjoint_sigmaMatrix,
    mul_assoc _ (gamma (Sum.inl 0)) (gamma (Sum.inl 0)), gamma_inl_zero_mul_self, mul_one, h]
  simp

end EpsilonEridani
