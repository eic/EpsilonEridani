/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Physlib.Relativity.CliffordAlgebra
import EpsilonEridani.Relativity.CliffordAlgebraExtensions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Clifford representation on Dirac spinors

The real Minkowski Clifford algebra acts on Dirac spinors by Clifford multiplication
on vector generators (`EpsilonEridani.diracCliffordRepresentation`). Their images generate
the full complex algebra of Dirac endomorphisms (`EpsilonEridani.adjoin_range_gammaMatrix_eq_top`),
so algebra maps out of Dirac endomorphisms are determined by their action on slashed vectors
(`EpsilonEridani.algHom_ext_gammaMatrix`).

The complexified representation `EpsilonEridani.diracCliffordRepresentationComplex`
is an algebra equivalence. Through it a Minkowski isometry induces
`EpsilonEridani.diracLorentzTransport`, which acts on each vector argument of
Clifford multiplication and of the spin tensor.

## References

* Physlib, `Physlib.Relativity.CliffordAlgebra`: the Clifford representations
  `spaceTime.γ.ofCliffordAlgebra` and `spaceTime.γ.ofCliffordAlgebraEquiv`, and the ordered gamma
  products `spaceTime.γ.γProd` spanning `spaceTime.γ.diracAlgebra` over `ℝ`.
-/

public section

namespace EpsilonEridani

open Fermion Fermion.Dirac

open spaceTime γ in
/-- The slashed real Lorentz vectors generate the complex algebra of Dirac endomorphisms. -/
theorem adjoin_range_gammaMatrix_eq_top :
    Algebra.adjoin ℂ (Set.range gammaMatrix) = ⊤ := by
  classical
  let S := (Algebra.adjoin ℂ (Set.range gammaMatrix)).map endEquivMatrix.toAlgHom
  have hγ : diracAlgebra ≤ S.restrictScalars ℝ := by
    apply Algebra.adjoin_le
    rintro _ ⟨μ, rfl⟩
    refine Subalgebra.mem_map.mpr ⟨gamma μ, Algebra.subset_adjoin ?_, rfl⟩
    refine ⟨minkowskiMatrix μ μ • Lorentz.Vector.basis μ, ?_⟩
    rw [map_smul, gammaMatrix_basis, smul_smul]
    cases μ <;> simp [minkowskiMatrix.as_diagonal]
  have hspan : Submodule.span ℂ (Set.range γProd) = ⊤ :=
    linearIndependent_γProd_complex.span_eq_top_of_card_eq_finrank
      (by simp [Module.finrank_matrix])
  have htop : S = ⊤ := by
    rw [← Algebra.toSubmodule_eq_top, eq_top_iff, ← hspan]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s => hγ (γProd_mem_diracAlgebra s))
  apply Subalgebra.map_injective (f := endEquivMatrix.toAlgHom) endEquivMatrix.injective
  rw [Algebra.map_top, (AlgHom.range_eq_top _).mpr endEquivMatrix.surjective]
  exact htop

section

variable {B : Type*} [Semiring B] [Algebra ℂ B]

/-- Complex algebra homomorphisms out of the Dirac endomorphisms agree if they agree
on Clifford multiplication by each Lorentz vector. -/
theorem algHom_ext_gammaMatrix {f g : Module.End ℂ Dirac →ₐ[ℂ] B}
    (h : ∀ v, f (gammaMatrix v) = g (gammaMatrix v)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top adjoin_range_gammaMatrix_eq_top (Set.eqOn_range.mpr (funext h))

/-- Complex algebra equivalences out of the Dirac endomorphisms agree if they agree
on Clifford multiplication by each Lorentz vector. -/
theorem algEquiv_ext_gammaMatrix {f g : Module.End ℂ Dirac ≃ₐ[ℂ] B}
    (h : ∀ v, f (gammaMatrix v) = g (gammaMatrix v)) : f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext_gammaMatrix h)

end

/-- The Dirac representation of the real Clifford algebra of Minkowski space. -/
noncomputable def diracCliffordRepresentation :
    CliffordAlgebra (minkowskiQuadraticForm (d := 3)) →ₐ[ℝ] Module.End ℂ Dirac :=
  CliffordAlgebra.lift (minkowskiQuadraticForm (d := 3)) ⟨gammaMatrix, fun v => by
    simpa only [Algebra.algebraMap_eq_smul_one, minkowskiQuadraticForm_apply] using
      gammaMatrix_mul_self v⟩

/-- The Clifford vector generators act by the corresponding slashed vectors. -/
@[simp] theorem diracCliffordRepresentation_ι (v : Lorentz.Vector) :
    diracCliffordRepresentation (CliffordAlgebra.ι minkowskiQuadraticForm v) = gammaMatrix v :=
  CliffordAlgebra.lift_ι_apply _ _ v

open scoped TensorProduct

private theorem diracCliffordRepresentation_liftEquiv_surjective :
    Function.Surjective (AlgHom.liftEquiv ℝ ℂ _ _ diracCliffordRepresentation) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_gammaMatrix_eq_top]
  exact Algebra.adjoin_le fun _ ⟨v, hv⟩ =>
    (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ[ℝ] CliffordAlgebra.ι minkowskiQuadraticForm v, by
      simpa only [AlgHom.liftEquiv_tmul, one_smul, diracCliffordRepresentation_ι] using hv⟩

private theorem diracCliffordRepresentationComplex_finrank_eq :
    Module.finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra (minkowskiQuadraticForm (d := 3))) =
      Module.finrank ℂ (Module.End ℂ Dirac) := by
  rw [Module.finrank_baseChange, CliffordAlgebra.finrank_eq_two_pow,
    Module.finrank_eq_card_basis Lorentz.Vector.basis, endEquivMatrix.toLinearEquiv.finrank_eq]
  norm_num [Module.finrank_matrix, Fintype.card_sum]

/-- The Dirac representation identifies the complexified Minkowski Clifford algebra with
the algebra of complex endomorphisms of Dirac spinors. -/
noncomputable def diracCliffordRepresentationComplex :
    (ℂ ⊗[ℝ] CliffordAlgebra (minkowskiQuadraticForm (d := 3))) ≃ₐ[ℂ] Module.End ℂ Dirac :=
  AlgEquiv.ofBijective (AlgHom.liftEquiv ℝ ℂ _ _ diracCliffordRepresentation)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        diracCliffordRepresentationComplex_finrank_eq).mpr
        diracCliffordRepresentation_liftEquiv_surjective,
      diracCliffordRepresentation_liftEquiv_surjective⟩

private theorem diracCliffordRepresentationComplex_apply
    (x : ℂ ⊗[ℝ] CliffordAlgebra (minkowskiQuadraticForm (d := 3))) :
    diracCliffordRepresentationComplex x =
      AlgHom.liftEquiv ℝ ℂ _ _ diracCliffordRepresentation x := by
  unfold diracCliffordRepresentationComplex
  exact AlgEquiv.ofBijective_apply _ _ x

/-- On a pure tensor, the complexified representation scales the real Clifford action. -/
@[simp] theorem diracCliffordRepresentationComplex_tmul (z : ℂ)
    (a : CliffordAlgebra (minkowskiQuadraticForm (d := 3))) :
    diracCliffordRepresentationComplex (z ⊗ₜ[ℝ] a) = z • diracCliffordRepresentation a := by
  rw [diracCliffordRepresentationComplex_apply, AlgHom.liftEquiv_tmul]

/-- The vector generators in the complexified Clifford algebra act by slashed vectors. -/
theorem diracCliffordRepresentationComplex_one_tmul_ι (v : Lorentz.Vector) :
    diracCliffordRepresentationComplex (1 ⊗ₜ[ℝ] CliffordAlgebra.ι minkowskiQuadraticForm v) =
      gammaMatrix v := by
  simp

/-- A Minkowski isometry acts on Dirac endomorphisms through the complexified Clifford algebra. -/
noncomputable def diracLorentzTransport
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac :=
  diracCliffordRepresentationComplex.symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)
      (CliffordAlgebra.equivOfIsometry L)).trans diracCliffordRepresentationComplex)

/-- Transport by a Minkowski isometry acts on the vector argument of Clifford multiplication. -/
@[simp] theorem diracLorentzTransport_gammaMatrix
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (v : Lorentz.Vector) :
    diracLorentzTransport L (gammaMatrix v) = gammaMatrix (L v) := by
  rw [← diracCliffordRepresentationComplex_one_tmul_ι v]
  simp only [diracLorentzTransport, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply]
  exact diracCliffordRepresentationComplex_one_tmul_ι (L v)

/-- The identity Minkowski isometry acts as the identity on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_refl :
    diracLorentzTransport (QuadraticMap.IsometryEquiv.refl minkowskiQuadraticForm) =
      AlgEquiv.refl := by
  apply algEquiv_ext_gammaMatrix
  intro v
  simp only [diracLorentzTransport_gammaMatrix, AlgEquiv.coe_refl, id_eq,
    QuadraticMap.IsometryEquiv.refl_apply]

/-- Successive Minkowski isometries act by successive transports on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_trans
    (L M : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    diracLorentzTransport (L.trans M) =
      (diracLorentzTransport L).trans (diracLorentzTransport M) := by
  apply algEquiv_ext_gammaMatrix
  intro v
  simp only [diracLorentzTransport_gammaMatrix, AlgEquiv.trans_apply,
    QuadraticMap.IsometryEquiv.trans_apply]

/-- The inverse Minkowski isometry reverses transport on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_symm
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    (diracLorentzTransport L).symm = diracLorentzTransport L.symm := by
  apply algEquiv_ext_gammaMatrix
  intro v
  apply (diracLorentzTransport L).symm_apply_eq.mpr
  rw [diracLorentzTransport_gammaMatrix, diracLorentzTransport_gammaMatrix]
  simp

/-- Transport by a Minkowski isometry acts on both vector arguments of the spin tensor. -/
@[simp] theorem diracLorentzTransport_sigmaMatrix
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (v w : Lorentz.Vector) :
    diracLorentzTransport L (sigmaMatrix v w) = sigmaMatrix (L v) (L w) :=
  map_sigmaMatrix_of_map_gammaMatrix (diracLorentzTransport L).toAlgHom L
    (diracLorentzTransport_gammaMatrix L) v w

end EpsilonEridani
