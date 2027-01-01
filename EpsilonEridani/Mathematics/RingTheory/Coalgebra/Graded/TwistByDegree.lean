/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Graded.TwistByDegree
public import TauCeti.Algebra.Coalgebra.Graded.Convolution
import EpsilonEridani.Mathematics.Algebra.Module.GradedModule.TensorProduct.BasicExtensions
import EpsilonEridani.Mathematics.RingTheory.GradedAlgebra.TwistByDegreeExtensions

/-!
# Twisting by the degree and the convolution product

Let `C` be a coalgebra over `R` graded by `ℕ`, whose comultiplication preserves degree. The twist
`LinearMap.twistByDegree` multiplies the value in degree `n` of a linear map `f` on `C` by `a ^ n`.
It is compatible with the convolution product, `(f * g)ᵃ = fᵃ * gᵃ`, and fixes its unit. If `a` runs
through a commutative monoid `S` acting on the target algebra, `S` therefore acts by endomorphisms
of the convolution algebra of linear maps. This applies to infinitesimal characters as well as to
characters.

If `C` is a bialgebra and `a` an element of the commutative target algebra `A`, the twist of an
algebra map is Tau Ceti's `AlgHom.twistByDegree`, and the multiplicative monoid of `A` acts by
endomorphisms of the convolution monoid of algebra maps `C → A`, the characters of `C`. The scale
`a` lies in `A` and not only in `R`.

In perturbative renormalisation the bialgebra is the Hopf algebra of Feynman graphs graded by loop
number. If in the regularised character each loop contributes the same power of the renormalisation
scale, a change of the scale twists this character by that power of the ratio of the scales. In
dimensional regularisation the exponent is proportional to the regulator (Connes–Kreimer).

## Main definitions

* `EpsilonEridani.twistByDegreeAlgHom`: the action of `S` on the convolution algebra of linear maps.
* `EpsilonEridani.twistByDegreeHom`: the action of `A` on the `A`-valued characters.

## Main statements

* `LinearMap.toConv_twistByDegree_convOne`, `AlgHom.toConv_twistByDegree_convOne`: the twist of the
  unit.
* `LinearMap.toConv_twistByDegree_convMul`, `AlgHom.toConv_twistByDegree_convMul`: the twist of a
  convolution product.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
-/

public section

open TauCeti WithConv

namespace LinearMap

variable {R S C T : Type*} [CommSemiring R] [Monoid S] [AddCommMonoid C] [Module R C]
  {𝒞 : ℕ → Submodule R C} [DirectSum.Decomposition 𝒞]

/-- Twisting by the degree fixes the unit `η ∘ ε` of the convolution product. -/
@[simp]
theorem toConv_twistByDegree_convOne [Coalgebra R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    [Semiring T] [Algebra R T] [DistribMulAction S T] [SMulCommClass R S T] (a : S) :
    toConv ((1 : WithConv (C →ₗ[R] T)).ofConv.twistByDegree 𝒞 a) = 1 := by
  refine WithConv.ext (DirectSum.decompose_lhom_ext 𝒞 fun n => LinearMap.ext fun x => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hn x.property]

/-- **Twisting by the degree is multiplicative for the convolution product**, because the
comultiplication preserves degree. The target algebra need not be unital or associative. -/
@[simp]
theorem toConv_twistByDegree_convMul [CoalgebraStruct R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    [NonUnitalNonAssocSemiring T] [Module R T] [SMulCommClass R T T] [IsScalarTower R T T]
    [DistribMulAction S T] [SMulCommClass R S T] [SMulCommClass S T T] [IsScalarTower S T T]
    (f g : WithConv (C →ₗ[R] T)) (a : S) :
    toConv ((f * g).ofConv.twistByDegree 𝒞 a) =
      toConv (f.ofConv.twistByDegree 𝒞 a) * toConv (g.ofConv.twistByDegree 𝒞 a) := by
  refine WithConv.ext (DirectSum.decompose_lhom_ext 𝒞 fun n => LinearMap.ext fun x => ?_)
  have hmem := hΔ.map_mem x.property
  rw [add_zero] at hmem
  -- In total degree `n` the product of the twists is the twist by `a ^ n` of the product.
  have h := InternalGrading.apply_eq_of_mem_tensorProduct_piece _ _
    (f := a ^ n • mul' R T ∘ₗ TensorProduct.map f.ofConv g.ofConv)
    (g := mul' R T ∘ₗ TensorProduct.map (f.ofConv.twistByDegree 𝒞 a) (g.ofConv.twistByDegree 𝒞 a))
    hmem fun i j hij y hy z hz => by
      rw [InternalGrading.ofDecomposition_piece] at hy hz
      simp [twistByDegree_of_mem _ _ hy, twistByDegree_of_mem _ _ hz, ← hij, add_comm i j, pow_add,
        mul_smul, smul_mul_assoc, mul_smul_comm]
  simpa using h

end LinearMap

namespace AlgHom

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R H} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)

include hΔ

/-- Twisting by the degree fixes the unit `η ∘ ε` of the convolution product. -/
@[simp]
theorem toConv_twistByDegree_convOne (a : A) :
    toConv ((1 : WithConv (H →ₐ[R] A)).ofConv.twistByDegree 𝒜 a) = 1 := by
  refine WithConv.ext (toLinearMap_injective (toConv_injective ?_))
  rw [ofConv_toConv, toLinearMap_twistByDegree, toLinearMap_convOne]
  exact LinearMap.toConv_twistByDegree_convOne hΔ a

/-- **Twisting by the degree is multiplicative for the convolution product**, because the
comultiplication preserves degree. -/
@[simp]
theorem toConv_twistByDegree_convMul (φ ψ : WithConv (H →ₐ[R] A)) (a : A) :
    toConv ((φ * ψ).ofConv.twistByDegree 𝒜 a) =
      toConv (φ.ofConv.twistByDegree 𝒜 a) * toConv (ψ.ofConv.twistByDegree 𝒜 a) := by
  refine WithConv.ext (toLinearMap_injective (toConv_injective ?_))
  rw [ofConv_toConv, toLinearMap_twistByDegree, toLinearMap_convMul, ofConv_toConv, ofConv_toConv,
    toLinearMap_twistByDegree, toLinearMap_twistByDegree]
  exact LinearMap.toConv_twistByDegree_convMul hΔ (toConv φ.ofConv.toLinearMap)
    (toConv ψ.ofConv.toLinearMap) a

end AlgHom

namespace EpsilonEridani

section LinearMap

variable {R S C T : Type*} [CommSemiring R] [CommMonoid S] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] {𝒞 : ℕ → Submodule R C} [DirectSum.Decomposition 𝒞]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
    ((InternalGrading.ofDecomposition 𝒞).tensorProduct (InternalGrading.ofDecomposition 𝒞)).piece 0)
  [Semiring T] [Algebra R T] [DistribMulAction S T] [SMulCommClass R S T] [SMulCommClass S T T]
  [IsScalarTower S T T]

/-- The action of a commutative monoid `S` on the convolution algebra of linear maps from an
`ℕ`-graded coalgebra, whose comultiplication preserves degree, to an algebra on which `S` acts: `a`
multiplies the value of a linear map in degree `n` by `a ^ n`. -/
noncomputable def twistByDegreeAlgHom :
    S →* (WithConv (C →ₗ[R] T) →ₐ[R] WithConv (C →ₗ[R] T)) where
  toFun a := .ofLinearMap
    { toFun f := toConv (f.ofConv.twistByDegree 𝒞 a)
      map_add' f g := by simp
      map_smul' r f := by simp }
    (LinearMap.toConv_twistByDegree_convOne hΔ a)
    (fun f g => LinearMap.toConv_twistByDegree_convMul hΔ f g a)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm a b]

/-- The scale `a` acts on a linear map by the twist by the degree. -/
@[simp]
theorem twistByDegreeAlgHom_apply (a : S) (f : WithConv (C →ₗ[R] T)) :
    twistByDegreeAlgHom hΔ a f = toConv (f.ofConv.twistByDegree 𝒞 a) :=
  (rfl)

end LinearMap

section Character

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R H} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)

/-- The twist of characters by a fixed scale `a`, as an endomorphism of the convolution monoid. -/
private noncomputable def twistByDegreeEnd (a : A) : Monoid.End (WithConv (H →ₐ[R] A)) where
  toFun φ := toConv (φ.ofConv.twistByDegree 𝒜 a)
  map_one' := AlgHom.toConv_twistByDegree_convOne hΔ a
  map_mul' φ ψ := AlgHom.toConv_twistByDegree_convMul hΔ φ ψ a

/-- The action of the multiplicative monoid of `A` on the `A`-valued characters of an `ℕ`-graded
bialgebra whose comultiplication preserves degree: `a` multiplies the value of a character in
degree `n` by `a ^ n`. It acts by endomorphisms for the convolution product, so that the units of
`A` act by automorphisms. -/
noncomputable def twistByDegreeHom : A →* Monoid.End (WithConv (H →ₐ[R] A)) where
  toFun := twistByDegreeEnd hΔ
  -- The value of `twistByDegreeEnd hΔ a` at `φ` is by definition the twist of `φ` by `a`.
  map_one' := Monoid.End.ext _ fun φ => congrArg toConv (φ.ofConv.twistByDegree_one 𝒜)
  map_mul' a b := Monoid.End.ext _ fun φ => congrArg toConv <| by
    rw [mul_comm]
    exact (φ.ofConv.twistByDegree_twistByDegree b a).symm

/-- The scale `a` acts on a character by Tau Ceti's twist by the degree. -/
@[simp]
theorem twistByDegreeHom_apply (a : A) (φ : WithConv (H →ₐ[R] A)) :
    twistByDegreeHom hΔ a φ = toConv (φ.ofConv.twistByDegree 𝒜 a) :=
  (rfl)

end Character

end EpsilonEridani
