/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.TwistByDegree
public import EpsilonEridani.Mathematics.RingTheory.GradedAlgebra.TwistByDegreeExtensions
public import TauCeti.RingTheory.GradedAlgebra.Rescale
import EpsilonEridani.Mathematics.Algebra.DirectSum.DecompositionExtensions
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.Basic
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.HomExtensions

/-!
# Rescaling a graded bialgebra and its characters by the degree

Let `H` be a bialgebra over `R` graded by `𝒜 : ι → Submodule R H`, whose comultiplication preserves
degree. Tau Ceti's `TauCeti.GradedAlgebra.rescale` multiplies the elements of degree `i` by `χ i`,
for an additive character `χ` of the degrees. It is an algebra map because `χ` turns sums into
products. For the same reason it preserves the comultiplication.

Preservation of the counit needs a further hypothesis. It holds if addition of degrees is right
cancellative, because the counit then vanishes in every degree `i ≠ 0`, and it holds for every `ι`
if `χ` is invertible, because the counit is determined by the comultiplication. It fails for the
monoid algebra of `{1, g}` with `g * g = g`, graded by the monoid itself, and the character with
`χ g = 0`: the counit of the group-like element `g` is `1`, and `g` is rescaled to `0`.

For a grading by `ℕ` and a commutative `R`-algebra `A`, Tau Ceti's `AlgHom.twistByDegree` multiplies
the value of a character `H → A` in degree `n` by `a ^ n`. The scale `a` lies in `A` and not only in
`R`. This is an action of the multiplicative monoid of `A` by endomorphisms of the convolution
monoid of characters.

In perturbative renormalisation a change of the renormalisation scale acts in this way on the
characters of the Hopf algebra of Feynman graphs graded by loop number, with `a` a power of the
ratio of the scales whose exponent is proportional to the dimensional regulator (Connes–Kreimer).

## Main definitions

* `EpsilonEridani.rescaleBialgHom`: the rescaling of a graded bialgebra as a bialgebra map, for
  right cancellative degrees.
* `EpsilonEridani.rescaleUnitsBialgHom`, `EpsilonEridani.rescaleBialgEquiv`: the rescaling by an
  invertible character as a bialgebra map and as a bialgebra automorphism, for arbitrary degrees.
* `EpsilonEridani.twistByDegreeHom`: the action of `A` on the `A`-valued characters.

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

open TauCeti WithConv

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
  -- In total degree `n` the tensor square of the rescaling is multiplication by `χ n`.
  have h := LinearMap.apply_comul_congr_of_mem hΔ
    (f := (Algebra.TensorProduct.map (GradedAlgebra.rescale 𝒜 χ).toAlgHom
      (GradedAlgebra.rescale 𝒜 χ).toAlgHom).toLinearMap) (g := χ n • LinearMap.id) hx
    fun i j hij x hx y hy => by
      simp [GradedAlgebra.rescale_of_mem 𝒜 χ hx, GradedAlgebra.rescale_of_mem 𝒜 χ hy, ← hij,
        AddChar.map_add_eq_mul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simpa [GradedAlgebra.rescale_of_mem 𝒜 χ hx] using h

include hΔ in
/-- If addition of degrees is right cancellative, rescaling by an additive character of the degrees
preserves the counit of a graded bialgebra whose comultiplication preserves degree. -/
theorem counitAlgHom_comp_rescale [IsRightCancelAdd ι] (χ : AddChar ι R) :
    (Bialgebra.counitAlgHom R H).comp (GradedAlgebra.rescale 𝒜 χ).toAlgHom =
      Bialgebra.counitAlgHom R H :=
  DirectSum.decompose_algHom_ext 𝒜 fun i x hx => by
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
  refine AlgHom.toLinearMap_injective (LinearMap.counit_comp_eq_of_leftInverse
    (g := (GradedAlgebra.rescale 𝒜 ψ).toAlgHom.toLinearMap) ?_
    congr(($(map_rescale_comp_comulAlgHom hΔ χ)).toLinearMap))
  ext x
  simpa [hψ] using (GradedAlgebra.rescale_mul_apply 𝒜 ψ χ x).symm

/-- Rescaling the elements of degree `i` by `χ i`, for an additive character `χ` of the degrees, as
an endomorphism of a graded bialgebra whose comultiplication preserves degree. The degrees are
assumed right cancellative, so that the counit vanishes in every degree `i ≠ 0`. -/
noncomputable def rescaleBialgHom [IsRightCancelAdd ι] : AddChar ι R →* (H →ₐc[R] H) where
  toFun χ := .ofAlgHom (GradedAlgebra.rescale 𝒜 χ).toAlgHom
    (counitAlgHom_comp_rescale hΔ χ) (map_rescale_comp_comulAlgHom hΔ χ)
  map_one' := by ext; simp
  map_mul' χ ψ := by ext; simp

/-- The bialgebra endomorphism `rescaleBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleBialgHom_apply [IsRightCancelAdd ι] (χ : AddChar ι R) (x : H) :
    rescaleBialgHom hΔ χ x = GradedAlgebra.rescale 𝒜 χ x :=
  (rfl)

/-- Rescaling by the invertible additive characters of the degrees, as endomorphisms of a graded
bialgebra whose comultiplication preserves degree. In contrast to `rescaleBialgHom`, addition of
degrees need not be cancellative. -/
noncomputable def rescaleUnitsBialgHom : (AddChar ι R)ˣ →* (H →ₐc[R] H) where
  toFun χ := .ofAlgHom (GradedAlgebra.rescale 𝒜 (χ : AddChar ι R)).toAlgHom
    (counitAlgHom_comp_rescale_of_isUnit hΔ χ.isUnit) (map_rescale_comp_comulAlgHom hΔ χ)
  map_one' := by ext; simp
  map_mul' χ ψ := by ext; simp

/-- The bialgebra endomorphism `rescaleUnitsBialgHom hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleUnitsBialgHom_apply (χ : (AddChar ι R)ˣ) (x : H) :
    rescaleUnitsBialgHom hΔ χ x = GradedAlgebra.rescale 𝒜 (χ : AddChar ι R) x :=
  (rfl)

/-- Rescaling by an invertible additive character `χ` of the degrees, as an automorphism of a graded
bialgebra whose comultiplication preserves degree. Its inverse is the rescaling by `χ⁻¹`. -/
noncomputable def rescaleBialgEquiv (χ : (AddChar ι R)ˣ) : H ≃ₐc[R] H :=
  .ofBialgHom (rescaleUnitsBialgHom hΔ χ) (rescaleUnitsBialgHom hΔ χ⁻¹)
    (by ext x; simp [← GradedAlgebra.rescale_mul_apply])
    (by ext x; simp [← GradedAlgebra.rescale_mul_apply])

/-- The bialgebra automorphism `rescaleBialgEquiv hΔ χ` is Tau Ceti's rescaling of the graded
algebra. -/
@[simp]
theorem rescaleBialgEquiv_apply (χ : (AddChar ι R)ˣ) (x : H) :
    rescaleBialgEquiv hΔ χ x = GradedAlgebra.rescale 𝒜 (χ : AddChar ι R) x :=
  (rfl)

@[simp]
theorem rescaleBialgEquiv_symm (χ : (AddChar ι R)ˣ) :
    (rescaleBialgEquiv hΔ χ).symm = rescaleBialgEquiv hΔ χ⁻¹ := by
  simp only [rescaleBialgEquiv, BialgEquiv.ofBialgHom_symm, inv_inv]

/-- Rescaling by the trivial character is the identity. -/
@[simp]
theorem rescaleBialgEquiv_one : rescaleBialgEquiv hΔ 1 = BialgEquiv.refl R H := by
  ext x
  simp

/-- Rescaling by `χ * ψ` is rescaling by `ψ` followed by rescaling by `χ`. -/
theorem rescaleBialgEquiv_mul (χ ψ : (AddChar ι R)ˣ) :
    rescaleBialgEquiv hΔ (χ * ψ) = (rescaleBialgEquiv hΔ ψ).trans (rescaleBialgEquiv hΔ χ) := by
  ext x
  simp

end Rescale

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

private theorem twistByDegreeEnd_apply (a : A) (φ : WithConv (H →ₐ[R] A)) :
    twistByDegreeEnd hΔ a φ = toConv (φ.ofConv.twistByDegree 𝒜 a) :=
  (rfl)

/-- The action of the multiplicative monoid of `A` on the `A`-valued characters of an `ℕ`-graded
bialgebra whose comultiplication preserves degree: `a` multiplies the value of a character in
degree `n` by `a ^ n`. It acts by endomorphisms for the convolution product, so that the units of
`A` act by automorphisms. -/
noncomputable def twistByDegreeHom : A →* Monoid.End (WithConv (H →ₐ[R] A)) where
  toFun := twistByDegreeEnd hΔ
  map_one' := Monoid.End.ext _ fun φ => by simp [twistByDegreeEnd_apply]
  map_mul' a b := Monoid.End.ext _ fun φ => by simp [twistByDegreeEnd_apply, mul_comm]

@[simp]
theorem twistByDegreeHom_apply (a : A) (φ : WithConv (H →ₐ[R] A)) :
    twistByDegreeHom hΔ a φ = toConv (φ.ofConv.twistByDegree 𝒜 a) :=
  twistByDegreeEnd_apply hΔ a φ

end Character

end EpsilonEridani
