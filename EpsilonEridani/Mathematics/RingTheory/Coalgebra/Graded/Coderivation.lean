/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Coalgebra.Graded.Convolution
public import TauCeti.LinearAlgebra.End.DiagonalAction
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.Basic

/-!
# The grading operator of a graded coalgebra is a coderivation

Let `C` be a coalgebra over `R` graded by `𝒞 : ι → Submodule R C`, whose comultiplication preserves
degree, and let `w : ι →+ R` be additive. The operator `Y` that multiplies an element of degree `i`
by `w i`, given by Tau Ceti's `DirectSum.IsInternal.diagonalAlgHom`, is a coderivation,
`Δ ∘ Y = (Y ⊗ id + id ⊗ Y) ∘ Δ`, because `w` is additive on the degrees of the two tensor factors.
It follows that `Y` acts as a derivation of the convolution product of linear maps out of `C`. If
addition in `R` is cancellative, for example if `R` is a ring, it follows further that the counit
vanishes on the range of `Y`.

On a graded bialgebra `Y` is also a derivation, see `TauCeti.BimoduleDerivation.ofGrading` and, in
the commutative case, `Derivation.ofGrading`. In perturbative renormalisation the bialgebra is the
Hopf algebra of Feynman graphs and `Y` multiplies a graph by its loop number (`ι = ℕ` and `w` the
cast `ℕ → R`). Let `φ₋` be the counterterm character in minimal subtraction, normalised so that the
renormalised character is the convolution product `φ₊ = φ₋ * φ` with the regularised character `φ`,
and let `Res` be the coefficient of `1 / ε`. In `d = 4 - 2 * ε` the generator of the change of `φ₊`
at `ε = 0` with increasing `log μ ^ 2`, from which the beta function is obtained, is
`(Res φ₋⁻¹) ∘ Y = -(Res φ₋) ∘ Y`, where `φ₋⁻¹` is the convolution inverse (Connes–Kreimer). The sign
is that of the inverse: the residue of `φ₋` itself gives the generator for decreasing scale.

## Main statements

* `EpsilonEridani.comul_comp_diagonalAlgHom`: the grading operator is a coderivation.
* `EpsilonEridani.convMul_comp_diagonalAlgHom`: the Leibniz rule for the convolution product.
* `EpsilonEridani.counit_diagonalAlgHom`: the counit vanishes on its range, for scalars with
  cancellative addition.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365.
-/

public section

open scoped TensorProduct
open DirectSum TauCeti WithConv

namespace EpsilonEridani

variable {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [DecidableEq ι]
  [AddMonoid ι] {𝒞 : ι → Submodule R C} [Decomposition 𝒞] (w : ι →+ R)

/-- **The grading operator is a coderivation**: `Δ ∘ Y = (Y ⊗ id + id ⊗ Y) ∘ Δ`, for the
operator `Y` that multiplies an element of degree `i` by `w i`, on a graded coalgebra whose
comultiplication preserves degree. -/
theorem comul_comp_diagonalAlgHom [CoalgebraStruct R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0) :
    Coalgebra.comul (R := R) (A := C) ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom w =
      (((Decomposition.isInternal 𝒞).diagonalAlgHom w).rTensor C +
        ((Decomposition.isInternal 𝒞).diagonalAlgHom w).lTensor C) ∘ₗ Coalgebra.comul := by
  refine (InternalGrading.ofDecomposition 𝒞).linearMap_ext fun n x hx => ?_
  rw [InternalGrading.ofDecomposition_piece] at hx
  -- In total degree `n` the right-hand operator is multiplication by `w n`.
  have h := LinearMap.apply_comul_congr_of_mem hΔ
    (f := ((Decomposition.isInternal 𝒞).diagonalAlgHom w).rTensor C +
      ((Decomposition.isInternal 𝒞).diagonalAlgHom w).lTensor C)
    (g := w n • LinearMap.id) hx fun i j hij x hx y hy => by
      simp [IsInternal.diagonalAlgHom_apply_of_mem _ w hx,
        IsInternal.diagonalAlgHom_apply_of_mem _ w hy, ← hij, add_smul, TensorProduct.smul_tmul']
  simpa [IsInternal.diagonalAlgHom_apply_of_mem _ w hx] using h.symm

/-- **The Leibniz rule for the convolution product**: on linear maps from a graded coalgebra to an
algebra, not necessarily unital or associative, composition with the grading operator `Y` satisfies
`(f * g) ∘ Y = (f ∘ Y) * g + f * (g ∘ Y)`. -/
theorem convMul_comp_diagonalAlgHom [CoalgebraStruct R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    {S : Type*} [NonUnitalNonAssocSemiring S] [Module R S]
    [SMulCommClass R S S] [IsScalarTower R S S] (f g : WithConv (C →ₗ[R] S)) :
    toConv ((f * g).ofConv ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom w) =
      toConv (f.ofConv ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom w) * g +
        f * toConv (g.ofConv ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom w) := by
  simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_assoc,
    comul_comp_diagonalAlgHom w hΔ, ← toConv_add]
  simp only [← LinearMap.comp_assoc, ← LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.rTensor, LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- The counit vanishes on the range of the grading operator if addition in `R` is cancellative. -/
@[simp]
theorem counit_diagonalAlgHom [Coalgebra R C] [IsCancelAdd R]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0) (x : C) :
    Coalgebra.counit (R := R) ((Decomposition.isInternal 𝒞).diagonalAlgHom w x) = 0 := by
  -- The counit is the unit of the convolution product, and a derivation vanishes on the unit.
  have h := congr($(convMul_comp_diagonalAlgHom w hΔ (1 : WithConv (C →ₗ[R] R)) 1) x)
  simpa using h

end EpsilonEridani
