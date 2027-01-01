/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Coalgebra.Graded.Convolution
import EpsilonEridani.Mathematics.Algebra.DirectSum.DecompositionExtensions
import EpsilonEridani.Mathematics.RingTheory.GradedAlgebra.TwistByDegreeExtensions

/-!
# Twisting algebra maps by the degree and the convolution product

Tau Ceti's `AlgHom.twistByDegree` multiplies the value in degree `n` of an algebra map `φ : B → A`
from an `ℕ`-graded algebra by `a ^ n`, for an element `a` of the commutative algebra `A`. If `B` is
a bialgebra whose comultiplication preserves degree, twisting is compatible with the convolution
product of algebra maps, `(φ * ψ)ᵃ = φᵃ * ψᵃ`, and fixes its unit. The multiplicative monoid of `A`
therefore acts by endomorphisms of the convolution monoid of algebra maps `B → A`, the characters of
`B`. The scale `a` lies in `A` and not only in `R`.

In perturbative renormalisation a change of the renormalisation scale acts in this way on the
characters of the Hopf algebra of Feynman graphs graded by loop number, with `a` a power of the
ratio of the scales whose exponent is proportional to the dimensional regulator (Connes–Kreimer).

## Main definitions

* `EpsilonEridani.twistByDegreeHom`: the action of `A` on the `A`-valued characters.

## Main statements

* `AlgHom.toConv_twistByDegree_convOne`: the twist of the unit.
* `AlgHom.toConv_twistByDegree_convMul`: the twist of a convolution product.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
-/

public section

open TauCeti WithConv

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
  refine congrArg toConv (DirectSum.decompose_algHom_ext 𝒜 (g := (1 : WithConv (H →ₐ[R] A)).ofConv)
    fun n x hx => ?_)
  rw [twistByDegree_of_mem _ _ hx]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hn hx]

/-- **Twisting by the degree is multiplicative for the convolution product**, because the
comultiplication preserves degree. -/
theorem toConv_twistByDegree_convMul (φ ψ : WithConv (H →ₐ[R] A)) (a : A) :
    toConv ((φ * ψ).ofConv.twistByDegree 𝒜 a) =
      toConv (φ.ofConv.twistByDegree 𝒜 a) * toConv (ψ.ofConv.twistByDegree 𝒜 a) := by
  refine congrArg toConv (DirectSum.decompose_algHom_ext 𝒜
    (g := (toConv (φ.ofConv.twistByDegree 𝒜 a) * toConv (ψ.ofConv.twistByDegree 𝒜 a)).ofConv)
    fun n x hx => ?_)
  rw [twistByDegree_of_mem _ _ hx, mul_comm, ← smul_eq_mul]
  have h := LinearMap.convMul_apply_congr_of_mem hΔ
    (f := a ^ n • toConv φ.ofConv.toLinearMap) (g := toConv ψ.ofConv.toLinearMap)
    (f' := toConv (φ.ofConv.twistByDegree 𝒜 a).toLinearMap)
    (g' := toConv (ψ.ofConv.twistByDegree 𝒜 a).toLinearMap) hx
    fun i j hij y hy z hz => by
      simp [twistByDegree_of_mem _ _ hy, twistByDegree_of_mem _ _ hz, ← hij, pow_add]
      ring
  rw [smul_mul_assoc, ← AlgHom.toLinearMap_convMul, ← AlgHom.toLinearMap_convMul] at h
  simpa only [ofConv_smul, LinearMap.smul_apply, ofConv_toConv, AlgHom.toLinearMap_apply] using h

end AlgHom

namespace EpsilonEridani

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

end EpsilonEridani
