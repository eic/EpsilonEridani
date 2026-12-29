/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HopfAlgebra.ConnectedGraded.Unipotent
public import EpsilonEridani.Mathematics.HopfAlgebra.ConvolutionExponential
import TauCeti.Algebra.Coalgebra.Graded.Convolution

/-!
# Infinitesimal characters of a connected graded Hopf algebra

A character of a Hopf algebra `H` with values in a commutative algebra `A` is an algebra map
`H → A`; characters form a group under convolution. An *infinitesimal character* is a linear map
`δ : H → A` that vanishes at `1` and on products of two elements of the augmentation ideal. These
are the derivations of `H` into `A` with `H` acting through the counit
(`exists_derivation_eq_iff`), that is, Tau Ceti's
`Derivation R H (Bialgebra.CounitAlgebra R H A)`, on which the convolution commutator is a Lie
bracket (`Derivation.instLieAlgebraCounitAlgebra`).

Let `H` be commutative over a field `k`, with an `ℕ`-grading preserved by the comultiplication and
with degree-zero piece consisting of scalars. Then `H` is the coordinate ring of a unipotent group
(`unipotentCommHopfAlgProperty_of_connectedGrading`). In characteristic zero Tau Ceti's exponential
`unipotentCommHopfAlgProperty.expValuePointEquiv` is therefore a bijection from infinitesimal
characters to characters. In degree `n` it is the exponential series for the convolution product
truncated after the `n`-th power, and its inverse is the logarithm series truncated there.

In perturbative renormalisation `H` is the Hopf algebra of Feynman graphs graded by loop number.
Its characters are the Feynman rules, the counterterms and the renormalised values, and the change
of the renormalisation scale acts by the exponentials of multiples of one infinitesimal character,
the beta function (Connes–Kreimer).

## Main statements

* `EpsilonEridani.exists_derivation_eq_iff`: infinitesimal characters are the counit-valued
  derivations.
* `EpsilonEridani.expValuePointEquiv_apply_eq_sum_of_mem_piece` and
  `EpsilonEridani.algEquivSelf_expValuePointEquiv_symm_apply_eq_sum_of_mem_piece`: the exponential
  bijection and its inverse, degree by degree.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365.
-/

public section

open scoped TensorProduct
open TauCeti WithConv Finset

namespace EpsilonEridani

section Leibniz

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]

/-- **Infinitesimal characters are counit-valued derivations.** A linear map `δ : H → A` underlies a
derivation of `H` into `A`, with `H` acting through the counit, if and only if it vanishes at `1`
and on products of two elements of the augmentation ideal. -/
theorem exists_derivation_eq_iff {δ : H →ₗ[R] A} :
    (∃ d : Derivation R H (Bialgebra.CounitAlgebra R H A),
        (Bialgebra.CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ d.toLinearMap = δ) ↔
      δ 1 = 0 ∧ ∀ x y, Coalgebra.counit (R := R) x = 0 → Coalgebra.counit (R := R) y = 0 →
        δ (x * y) = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨by rw [LinearMap.comp_apply, Derivation.coeFn_coe, d.map_one_eq_zero, map_zero],
      fun x y hx hy => ?_⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, d.leibniz, map_add,
      AlgEquiv.toLinearMap_apply, Bialgebra.CounitAlgebra.algEquivSelf_smul, hx, hy, map_zero,
      zero_mul, add_zero]
  · rintro ⟨h1, hmul⟩
    refine ⟨Derivation.ofConvLeibniz (toConv δ) (ofConv_injective ?_), ?_⟩
    · ext x y
      have h := hmul (x - algebraMap R H (Coalgebra.counit x))
        (y - algebraMap R H (Coalgebra.counit y)) (by simp) (by simp)
      simp only [sub_mul, mul_sub, map_sub, map_smul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, smul_zero, sub_zero] at h
      suffices δ (x * y) = algebraMap R A (Coalgebra.counit x) * δ y +
          δ x * algebraMap R A (Coalgebra.counit y) by simpa using this
      rw [Algebra.smul_def, Algebra.smul_def] at h
      linear_combination h
    · exact congrArg ofConv (Derivation.toConv_algEquivSelf_comp_ofConvLeibniz (toConv δ) _)

end Leibniz

section Exponential

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] (G : InternalGrading k H ℕ)
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := k) (A := H)) G.piece
    (G.tensorProduct G).piece 0)
  (h₀ : G.piece 0 ≤ 1)

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- **The exponential of an infinitesimal character, degree by degree.** On the piece of degree `n`
of a connected graded commutative Hopf algebra, the character `exp d` is `∑ i ≤ n, δ ^ i / i!`,
with `δ : H → A` the linear map underlying `d` and the powers taken for the convolution product. -/
theorem expValuePointEquiv_apply_eq_sum_of_mem_piece
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) {n : ℕ} {x : H} (hx : x ∈ G.piece n) :
    ((unipotentCommHopfAlgProperty_of_connectedGrading G hΔ h₀).expValuePointEquiv A d).ofConv x =
      ∑ i ∈ range (n + 1), (i.factorial : k)⁻¹ •
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
          d.toLinearMap) ^ i).ofConv x :=
  unipotentCommHopfAlgProperty.expValuePointEquiv_apply_eq_sum _ d fun _ hi =>
    LinearMap.convPow_apply_eq_zero_of_lt (by rwa [InternalGrading.ofDecomposition_piece_eq])
      (fun _ hc => LinearMap.mem_ker.mp
        (piece_zero_le_ker h₀ (exists_derivation_eq_iff.mp ⟨d, rfl⟩).1 hc)) hi hx

/-- **The logarithm of a character, degree by degree.** On the piece of degree `n` of a connected
graded commutative Hopf algebra, the infinitesimal character whose exponential is the character `g`
is `∑ 1 ≤ i ≤ n, (-1) ^ (i + 1) (γ - 1) ^ i / i`, with `γ : H → A` the linear map underlying `g`,
`1 = η ∘ ε`, and the powers taken for the convolution product; the term `i = 0` of the sum
is `0`. -/
theorem algEquivSelf_expValuePointEquiv_symm_apply_eq_sum_of_mem_piece
    (g : WithConv (H →ₐ[k] A)) {n : ℕ} {x : H} (hx : x ∈ G.piece n) :
    Bialgebra.CounitAlgebra.algEquivSelf k H A
        (((unipotentCommHopfAlgProperty_of_connectedGrading G hΔ h₀).expValuePointEquiv A).symm
          g x) =
      ∑ i ∈ range (n + 1), ((-1) ^ (i + 1) / i : k) •
        ((toConv g.ofConv.toLinearMap - 1) ^ i).ofConv x :=
  unipotentCommHopfAlgProperty.algEquivSelf_expValuePointEquiv_symm_apply_eq_sum _ g fun _ hi =>
    LinearMap.convPow_apply_eq_zero_of_lt (by rwa [InternalGrading.ofDecomposition_piece_eq])
      (fun _ hc => LinearMap.mem_ker.mp (piece_zero_le_ker h₀ (by simp) hc)) hi hx

end Exponential

end EpsilonEridani
