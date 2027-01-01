/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.Rescale
import EpsilonEridani.Mathematics.Algebra.Module.GradedModule.TensorProduct.BasicExtensions
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.BasicExtensions
import TauCeti.Algebra.Coalgebra.Graded.Convolution
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Rescaling a graded bialgebra by a character of the degrees

Let `H` be a bialgebra over `R` graded by `𝒜 : ι → Submodule R H`, whose comultiplication preserves
degree. Tau Ceti's `TauCeti.GradedAlgebra.rescale` multiplies the elements of degree `i` by `χ i`,
for an additive character `χ` of the degrees. It is an algebra map because `χ` turns sums into
products. For the same reason it preserves the comultiplication.

Preservation of the counit needs a further hypothesis. It holds if addition of degrees is right
cancellative, because the counit then vanishes in every degree `i ≠ 0`, and it holds for every `ι`
if `χ` is invertible, because the counit is determined by the comultiplication. It fails for the
monoid algebra of `{1, g}` with `g * g = g`, graded by the monoid itself, and the character with
`χ g = 0`: the counit of the group-like element `g` is `1`, and `g` is rescaled to `0`.

In perturbative renormalisation the bialgebra is the Hopf algebra of Feynman graphs graded by loop
number. Suppose that in the regularised character each loop contributes the same power of the
renormalisation scale, with an exponent proportional to the dimensional regulator, as in the example
of Connes and Kreimer. For a fixed value of the regulator, a change of the scale then composes this
character with the rescaling by an exponential additive character of the degrees. If the character
takes values in functions of the regulator, the scale lies in its target algebra, and the action is
`EpsilonEridani.twistByDegreeHom`.

## Main definitions

* `EpsilonEridani.rescaleBialgHom`: the rescaling of a graded bialgebra as a bialgebra map, for
  right cancellative degrees.
* `EpsilonEridani.rescaleUnitsBialgHom`, `EpsilonEridani.rescaleBialgEquiv`: the rescaling by an
  invertible character as a bialgebra map and as a bialgebra automorphism, for arbitrary degrees.

## Main statements

* `EpsilonEridani.map_rescale_comp_comulAlgHom`: rescaling preserves the comultiplication.
* `EpsilonEridani.counitAlgHom_comp_rescale`: rescaling preserves the counit for right cancellative
  degrees.
* `EpsilonEridani.counitAlgHom_comp_rescale_of_isUnit`: rescaling by an invertible character
  preserves the counit.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
-/

public section

open TauCeti

namespace EpsilonEridani

section Rescale

variable {R H ι : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [DecidableEq ι]
  [AddMonoid ι] {𝒜 : ι → Submodule R H} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)

include hΔ in
/-- Rescaling by an additive character of the degrees preserves the comultiplication of a graded
bialgebra whose comultiplication preserves degree. -/
theorem map_rescale_comp_comulAlgHom (χ : AddChar ι R) :
    (Algebra.TensorProduct.map (GradedAlgebra.rescale 𝒜 χ).toAlgHom
        (GradedAlgebra.rescale 𝒜 χ).toAlgHom).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R H).comp (GradedAlgebra.rescale 𝒜 χ).toAlgHom := by
  refine AlgHom.toLinearMap_injective
    ((InternalGrading.ofDecomposition 𝒜).linearMap_ext fun n x hx => ?_)
  rw [InternalGrading.ofDecomposition_piece] at hx
  have hmem := hΔ.map_mem hx
  rw [add_zero] at hmem
  -- In total degree `n` the tensor square of the rescaling is multiplication by `χ n`.
  have h := InternalGrading.apply_eq_of_mem_tensorProduct_piece _ _
    (f := (Algebra.TensorProduct.map (GradedAlgebra.rescale 𝒜 χ).toAlgHom
      (GradedAlgebra.rescale 𝒜 χ).toAlgHom).toLinearMap) (g := χ n • LinearMap.id) hmem
    fun i j hij x hx y hy => by
      rw [InternalGrading.ofDecomposition_piece] at hx hy
      simp [GradedAlgebra.rescale_of_mem 𝒜 χ hx, GradedAlgebra.rescale_of_mem 𝒜 χ hy, ← hij,
        AddChar.map_add_eq_mul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simpa [GradedAlgebra.rescale_of_mem 𝒜 χ hx] using h

include hΔ in
/-- If addition of degrees is right cancellative, rescaling by an additive character of the degrees
preserves the counit of a graded bialgebra whose comultiplication preserves degree. -/
theorem counitAlgHom_comp_rescale [IsRightCancelAdd ι] (χ : AddChar ι R) :
    (Bialgebra.counitAlgHom R H).comp (GradedAlgebra.rescale 𝒜 χ).toAlgHom =
      Bialgebra.counitAlgHom R H :=
  AlgHom.toLinearMap_injective <| Submodule.hom_ext_of_iSup_eq_top
    (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top fun i x hx => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [GradedAlgebra.rescale_of_mem 𝒜 χ hx]
    · simp [GradedAlgebra.rescale_of_mem 𝒜 χ hx,
        Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hi hx]

include hΔ in
/-- Rescaling by an invertible additive character of the degrees preserves the counit of a graded
bialgebra whose comultiplication preserves degree. -/
theorem counitAlgHom_comp_rescale_of_isUnit {χ : AddChar ι R} (hχ : IsUnit χ) :
    (Bialgebra.counitAlgHom R H).comp (GradedAlgebra.rescale 𝒜 χ).toAlgHom =
      Bialgebra.counitAlgHom R H := by
  obtain ⟨ψ, hψ⟩ := hχ.exists_left_inv
  have hinj : Function.Injective (GradedAlgebra.rescale 𝒜 χ).toAlgHom.toLinearMap :=
    Function.LeftInverse.injective (g := GradedAlgebra.rescale 𝒜 ψ) fun x => by
      simp [← GradedAlgebra.rescale_mul_apply, hψ]
  have hcomul : TensorProduct.map (GradedAlgebra.rescale 𝒜 χ).toAlgHom.toLinearMap
      (GradedAlgebra.rescale 𝒜 χ).toAlgHom.toLinearMap ∘ₗ Coalgebra.comul =
        Coalgebra.comul ∘ₗ (GradedAlgebra.rescale 𝒜 χ).toAlgHom.toLinearMap := by
    simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_comulAlgHom] using
      congr(($(map_rescale_comp_comulAlgHom hΔ χ)).toLinearMap)
  refine AlgHom.toLinearMap_injective ?_
  rw [AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_counitAlgHom,
    LinearMap.counit_comp_eq_of_injective hinj hcomul]

/-- Rescaling the elements of degree `i` by `χ i`, for an additive character `χ` of the degrees, as
an endomorphism of a graded bialgebra whose comultiplication preserves degree. The degrees are
assumed right cancellative, so that the counit vanishes in every degree `i ≠ 0`. -/
noncomputable def rescaleBialgHom [IsRightCancelAdd ι] : AddChar ι R →* (H →ₐc[R] H) where
  toFun χ := .ofAlgHom (GradedAlgebra.rescale 𝒜 χ).toAlgHom
    (counitAlgHom_comp_rescale hΔ χ) (map_rescale_comp_comulAlgHom hΔ χ)
  map_one' := BialgHom.coe_toAlgHom_injective <|
    map_one (GradedAlgHom.toEnd.comp (GradedAlgebra.rescale 𝒜))
  map_mul' χ ψ := BialgHom.coe_toAlgHom_injective <|
    map_mul (GradedAlgHom.toEnd.comp (GradedAlgebra.rescale 𝒜)) χ ψ

/-- The bialgebra endomorphism `rescaleBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleBialgHom_apply [IsRightCancelAdd ι] (χ : AddChar ι R) (x : H) :
    rescaleBialgHom hΔ χ x = GradedAlgebra.rescale 𝒜 χ x :=
  (rfl)

/-- The algebra map underlying `rescaleBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem toAlgHom_rescaleBialgHom [IsRightCancelAdd ι] (χ : AddChar ι R) :
    (rescaleBialgHom hΔ χ : H →ₐ[R] H) = (GradedAlgebra.rescale 𝒜 χ).toAlgHom :=
  (rfl)

/-- Rescaling by the invertible additive characters of the degrees, as endomorphisms of a graded
bialgebra whose comultiplication preserves degree. In contrast to `rescaleBialgHom`, addition of
degrees need not be cancellative. -/
noncomputable def rescaleUnitsBialgHom : (AddChar ι R)ˣ →* (H →ₐc[R] H) where
  toFun χ := .ofAlgHom (GradedAlgebra.rescale 𝒜 (χ : AddChar ι R)).toAlgHom
    (counitAlgHom_comp_rescale_of_isUnit hΔ χ.isUnit) (map_rescale_comp_comulAlgHom hΔ χ)
  map_one' := BialgHom.coe_toAlgHom_injective <|
    map_one (GradedAlgHom.toEnd.comp (GradedAlgebra.rescale 𝒜))
  map_mul' χ ψ := BialgHom.coe_toAlgHom_injective <|
    map_mul (GradedAlgHom.toEnd.comp (GradedAlgebra.rescale 𝒜)) (χ : AddChar ι R) ψ

/-- The bialgebra endomorphism `rescaleUnitsBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleUnitsBialgHom_apply (χ : (AddChar ι R)ˣ) (x : H) :
    rescaleUnitsBialgHom hΔ χ x = GradedAlgebra.rescale 𝒜 (χ : AddChar ι R) x :=
  (rfl)

/-- The algebra map underlying `rescaleUnitsBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem toAlgHom_rescaleUnitsBialgHom (χ : (AddChar ι R)ˣ) :
    (rescaleUnitsBialgHom hΔ χ : H →ₐ[R] H) =
      (GradedAlgebra.rescale 𝒜 (χ : AddChar ι R)).toAlgHom :=
  (rfl)

/-- Rescaling by an invertible additive character `χ` of the degrees, as an automorphism of a graded
bialgebra whose comultiplication preserves degree. Its inverse is the rescaling by `χ⁻¹`. -/
noncomputable def rescaleBialgEquiv (χ : (AddChar ι R)ˣ) : H ≃ₐc[R] H :=
  .ofBialgHom (rescaleUnitsBialgHom hΔ χ) (rescaleUnitsBialgHom hΔ χ⁻¹)
    ((map_mul _ χ χ⁻¹).symm.trans (by rw [mul_inv_cancel, map_one, BialgHom.End_toOne_one]))
    ((map_mul _ χ⁻¹ χ).symm.trans (by rw [inv_mul_cancel, map_one, BialgHom.End_toOne_one]))

/-- The bialgebra automorphism `rescaleBialgEquiv hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleBialgEquiv_apply (χ : (AddChar ι R)ˣ) (x : H) :
    rescaleBialgEquiv hΔ χ x = GradedAlgebra.rescale 𝒜 (χ : AddChar ι R) x :=
  (rfl)

/-- The bialgebra map underlying `rescaleBialgEquiv hΔ χ` is `rescaleUnitsBialgHom hΔ χ`. -/
@[simp]
theorem toBialgHom_rescaleBialgEquiv (χ : (AddChar ι R)ˣ) :
    (rescaleBialgEquiv hΔ χ).toBialgHom = rescaleUnitsBialgHom hΔ χ :=
  BialgEquiv.toBialgHom_ofBialgHom ..

/-- The inverse of rescaling by `χ` is rescaling by `χ⁻¹`. -/
@[simp]
theorem rescaleBialgEquiv_symm (χ : (AddChar ι R)ˣ) :
    (rescaleBialgEquiv hΔ χ).symm = rescaleBialgEquiv hΔ χ⁻¹ := by
  simp only [rescaleBialgEquiv, BialgEquiv.ofBialgHom_symm, inv_inv]

/-- Rescaling by the trivial character is the identity. -/
@[simp]
theorem rescaleBialgEquiv_one : rescaleBialgEquiv hΔ 1 = BialgEquiv.refl R H :=
  BialgEquiv.toBialgHom_injective (by simp [BialgHom.End_toOne_one])

/-- Rescaling by `χ * ψ` is rescaling by `ψ` followed by rescaling by `χ`. -/
theorem rescaleBialgEquiv_mul (χ ψ : (AddChar ι R)ˣ) :
    rescaleBialgEquiv hΔ (χ * ψ) = (rescaleBialgEquiv hΔ ψ).trans (rescaleBialgEquiv hΔ χ) :=
  BialgEquiv.toBialgHom_injective (by simp [BialgHom.End_toMul_mul])

end Rescale

end EpsilonEridani
