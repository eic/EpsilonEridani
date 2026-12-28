/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Gradings of tensor products by additive commutative monoids

For internal gradings by any additive commutative monoid `ι`, the interchange
`(M ⊗ N) ⊗ (P ⊗ Q) ≃ (M ⊗ P) ⊗ (N ⊗ Q)` preserves the total degree, and consequently the
comultiplication of a tensor product of graded coalgebras with homogeneous comultiplications of
degrees `dC` and `dD` is homogeneous of degree `dC + dD`. These generalise the `ℤ`-graded
statements `InternalGrading.isHomogeneous_tensorTensorTensorComm` and
`Coalgebra.isHomogeneous_comul_tensorProduct` of Tau Ceti, whose proofs they adapt; the case
`ι = ℕ` is the one needed for connected graded bialgebras.

## Main statements

* `EpsilonEridani.isHomogeneous_tensorTensorTensorComm`: the interchange of a fourfold tensor
  product preserves the total degree.
* `EpsilonEridani.isHomogeneous_comul_tensorProduct`: the comultiplication of a tensor product of
  graded coalgebras is homogeneous of the sum of the degrees.
-/

public section

open scoped TensorProduct
open TauCeti

namespace EpsilonEridani

section TensorProduct

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid D]
  [Module R D] {ι : Type*} [DecidableEq ι] [AddCommMonoid ι]

/-- The interchange `(M ⊗ N) ⊗ (P ⊗ Q) ≃ (M ⊗ P) ⊗ (N ⊗ Q)` preserves the total degree, for
gradings by any additive commutative monoid; `InternalGrading.isHomogeneous_tensorTensorTensorComm`
is the case of `ℤ`-gradings. -/
theorem isHomogeneous_tensorTensorTensorComm {M N P Q : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (GM : InternalGrading R M ι) (GN : InternalGrading R N ι) (GP : InternalGrading R P ι)
    (GQ : InternalGrading R Q ι) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.tensorTensorTensorComm R M N P Q).toLinearMap
      ((GM.tensorProduct GN).tensorProduct (GP.tensorProduct GQ)).piece
      ((GM.tensorProduct GP).tensorProduct (GN.tensorProduct GQ)).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro n z hz
  set e := (TensorProduct.tensorTensorTensorComm R M N P Q).toLinearMap
  set target := ((GM.tensorProduct GP).tensorProduct (GN.tensorProduct GQ)).piece (n + 0)
  -- Reduce to pure tensors `(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂)` of homogeneous elements, one factor at a time.
  refine (GM.tensorProduct GN).tensorProduct_piece_le_of_add_eq (GP.tensorProduct GQ)
    (C := target.comap e) (fun p q hpq u hu v hv => ?_) hz
  refine GM.tensorProduct_piece_le_of_add_eq GN
    (C := target.comap (e ∘ₗ (TensorProduct.mk R (M ⊗[R] N) (P ⊗[R] Q)).flip v))
    (fun p₁ p₂ hp x₁ hx₁ x₂ hx₂ => ?_) hu
  refine GP.tensorProduct_piece_le_of_add_eq GQ
    (C := target.comap (e ∘ₗ TensorProduct.mk R (M ⊗[R] N) (P ⊗[R] Q) (x₁ ⊗ₜ x₂)))
    (fun q₁ q₂ hq y₁ hy₁ y₂ hy₂ => ?_) hv
  simp only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply, e,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, target]
  rw [add_zero, ← hpq, ← hp, ← hq, add_add_add_comm]
  exact InternalGrading.tmul_mem_tensorProduct _ _
    (InternalGrading.tmul_mem_tensorProduct GM GP hx₁ hy₁)
    (InternalGrading.tmul_mem_tensorProduct GN GQ hx₂ hy₂)

/-- The comultiplication of a tensor product of graded coalgebras whose comultiplications are
homogeneous of degrees `dC` and `dD` is homogeneous of degree `dC + dD` for the total grading, for
gradings by any additive commutative monoid; `Coalgebra.isHomogeneous_comul_tensorProduct` is the
case of `ℤ`-gradings. -/
theorem isHomogeneous_comul_tensorProduct [Coalgebra R C] [Coalgebra R D]
    (GC : InternalGrading R C ι) (GD : InternalGrading R D ι) {dC dD : ι}
    (hC : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) GC.piece
      (GC.tensorProduct GC).piece dC)
    (hD : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := D)) GD.piece
      (GD.tensorProduct GD).piece dD) :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C ⊗[R] D))
      (GC.tensorProduct GD).piece
      ((GC.tensorProduct GD).tensorProduct (GC.tensorProduct GD)).piece (dC + dD) := by
  have hdef : Coalgebra.comul (R := R) (A := C ⊗[R] D) =
      (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R) (A := C))
          (Coalgebra.comul (R := R) (A := D)) :=
    TensorProduct.ext' fun x y => by
      simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
  rw [hdef]
  simpa using (isHomogeneous_tensorTensorTensorComm GC GC GD GD).comp (hC.tensorProduct hD)

end TensorProduct

end EpsilonEridani
