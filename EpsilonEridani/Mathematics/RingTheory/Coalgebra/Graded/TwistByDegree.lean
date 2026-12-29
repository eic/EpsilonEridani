/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Coalgebra.Graded.Convolution

/-!
# Twisting algebra maps by the degree and the convolution product

Tau Ceti's `AlgHom.twistByDegree` multiplies the value in degree `n` of an algebra map `φ : B → A`
from an `ℕ`-graded algebra by `a ^ n`, for an element `a` of the commutative algebra `A`. Successive
twists multiply. If `B` is a bialgebra whose comultiplication preserves degree, twisting is moreover
compatible with the convolution product of algebra maps, `(φ * ψ)ᵃ = φᵃ * ψᵃ`.

## Main statements

* `AlgHom.twistByDegree_twistByDegree`: twisting by `a` and then by `b` is twisting by `a * b`.
* `AlgHom.toConv_twistByDegree_convMul`: the twist of a convolution product.
-/

public section

open TauCeti WithConv

namespace AlgHom

variable {R B A : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [CommSemiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]

/-- Twisting by `a` and then by `b` is twisting by `a * b`. -/
@[simp]
theorem twistByDegree_twistByDegree (φ : B →ₐ[R] A) (a b : A) :
    (φ.twistByDegree 𝒜 a).twistByDegree 𝒜 b = φ.twistByDegree 𝒜 (a * b) := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | homogeneous x => simp only [twistByDegree_of_mem _ _ x.property, mul_pow, mul_assoc]

section Convolution

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R H} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)

include hΔ

/-- Twisting by the degree fixes the unit `η ∘ ε` of the convolution product. -/
theorem toConv_twistByDegree_convOne (a : A) :
    toConv ((1 : WithConv (H →ₐ[R] A)).ofConv.twistByDegree 𝒜 a) = 1 := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    rw [ofConv_toConv, twistByDegree_of_mem _ _ x.property]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hn x.property]

/-- **Twisting by the degree is multiplicative for the convolution product**, because the
comultiplication preserves degree. -/
theorem toConv_twistByDegree_convMul (φ ψ : WithConv (H →ₐ[R] A)) (a : A) :
    toConv ((φ * ψ).ofConv.twistByDegree 𝒜 a) =
      toConv (φ.ofConv.twistByDegree 𝒜 a) * toConv (ψ.ofConv.twistByDegree 𝒜 a) := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    rw [ofConv_toConv, twistByDegree_of_mem _ _ x.property, mul_comm, ← smul_eq_mul]
    have h := LinearMap.convMul_apply_congr_of_mem hΔ
      (f := a ^ n • toConv φ.ofConv.toLinearMap) (g := toConv ψ.ofConv.toLinearMap)
      (f' := toConv (φ.ofConv.twistByDegree 𝒜 a).toLinearMap)
      (g' := toConv (ψ.ofConv.twistByDegree 𝒜 a).toLinearMap) x.property
      fun i j hij y hy z hz => by
        simp [twistByDegree_of_mem _ _ hy, twistByDegree_of_mem _ _ hz, ← hij, pow_add]
        ring
    rwa [smul_mul_assoc] at h

end Convolution

end AlgHom
