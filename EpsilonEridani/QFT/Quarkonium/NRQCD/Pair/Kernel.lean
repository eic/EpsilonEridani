/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.FourFermion
import TauCeti.Analysis.Complex.Sqrt

import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Pair kernels and production operators in coupled channels

The pair bilinears of non-relativistic QCD without explicit gluon field strengths or total
derivatives of the pair have the form `χ† C K ψ`, with `C` a colour matrix and `K` a
spin-matrix-valued polynomial in the relative covariant momentum. A `PairKernel` is such a `K`: a
finite linear combination of words in the momentum components with spin-matrix coefficients. Kernels
are what couples the orbital and spin indices of a pair to a definite total angular momentum, which
a single word and a single spin matrix cannot do.

A channel is given by a family `K : κ → PairKernel` over any finite index type `κ`. The production
operator `kernelProduction c P K K'` sums `(χ† C K_k ψ) P (χ† C K'_k ψ)†` over the colour matrices
`C` of the colour channel `c` and over the indices `k`. It is linear in the insertion `P` and in
`K`, and conjugate-linear in `K'`. The type `κ` carries no angular momentum label. The operator is
the interference of two channels of equal total angular momentum only if `K` and `K'` are matching
bases of two multiplets with that angular momentum, and it is for the caller to supply such
families. That the `³P_J` kernels below transform under rotations with angular momentum `J` is not
proved here.

## Main results

* `kernelProduction_monomialKernel`: for a single momentum word and the spin matrices of a spin
  channel this is the operator `fourFermionProduction`.
* `kernelProduction_self_nonneg`: a nonnegative insertion gives a nonnegative operator.
* `sum_kernelProduction_tripletP`: the `³P₀`, `³P₁` and `³P₂` operators add up to the operator
  in which the momentum and spin indices are not coupled.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, arXiv:hep-ph/9407339. The kernels
`tripletP0Kernel`, `tripletP1Kernel` and `tripletP2Kernel` carry the factors `1/√3`,
`1/√2` and `1` that reproduce the factors `1/3`, `1/2` and `1` of the `³P_J` operators there.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Quarkonium

open Matrix

/-- The spin and orbital part of a pair bilinear: a finite linear combination of words in the
components of the relative covariant momentum, with spin matrices as coefficients. -/
abbrev PairKernel := List (Fin 3) →₀ Matrix (Fin 2) (Fin 2) ℂ

/-- The kernels with a single momentum word `w` and the spin matrices of a spin channel. The empty
word gives the S-wave channels `¹S₀` and `³S₁`. -/
def monomialKernel (s : SpinChannel) (w : List (Fin 3)) : s.BilinearIndex → PairKernel :=
  fun i ↦ Finsupp.single w (s.bilinearMatrix i)

@[simp]
theorem monomialKernel_apply (s : SpinChannel) (w : List (Fin 3)) (i : s.BilinearIndex) :
    monomialKernel s w i = Finsupp.single w (s.bilinearMatrix i) := (rfl)

/-- The kernel `pᵢ σⱼ` with uncoupled momentum and spin indices. -/
def momentumSpinKernel (ij : Fin 3 × Fin 3) : PairKernel :=
  monomialKernel .triplet [ij.1] ij.2

theorem momentumSpinKernel_apply (i j : Fin 3) :
    momentumSpinKernel (i, j) = monomialKernel .triplet [i] j := (rfl)

/-- The `³P₀` kernel `(p · σ) / √3`. -/
def tripletP0Kernel (_ : Fin 1) : PairKernel :=
  ((√3 : ℝ) : ℂ)⁻¹ • ∑ i, momentumSpinKernel (i, i)

theorem tripletP0Kernel_apply (k : Fin 1) :
    tripletP0Kernel k = ((√3 : ℝ) : ℂ)⁻¹ • ∑ i, momentumSpinKernel (i, i) := (rfl)

/-- The `³P₁` kernels `(p × σ)ₖ / √2`, with the indices `k`, `k + 1`, `k + 2` read cyclically. -/
def tripletP1Kernel (k : Fin 3) : PairKernel :=
  ((√2 : ℝ) : ℂ)⁻¹ • (momentumSpinKernel (k + 1, k + 2) - momentumSpinKernel (k + 2, k + 1))

theorem tripletP1Kernel_apply (k : Fin 3) :
    tripletP1Kernel k = ((√2 : ℝ) : ℂ)⁻¹ •
      (momentumSpinKernel (k + 1, k + 2) - momentumSpinKernel (k + 2, k + 1)) := (rfl)

/-- The `³P₂` kernels `(pᵢ σⱼ + pⱼ σᵢ) / 2 - δᵢⱼ (p · σ) / 3`, the symmetric traceless part of
`pᵢ σⱼ`. The nine components span the five states of the multiplet. -/
def tripletP2Kernel (ij : Fin 3 × Fin 3) : PairKernel :=
  (2 : ℂ)⁻¹ • (momentumSpinKernel ij + momentumSpinKernel ij.swap) -
    if ij.1 = ij.2 then (3 : ℂ)⁻¹ • ∑ k, momentumSpinKernel (k, k) else 0

theorem tripletP2Kernel_apply (i j : Fin 3) :
    tripletP2Kernel (i, j) =
      (2 : ℂ)⁻¹ • (momentumSpinKernel (i, j) + momentumSpinKernel (j, i)) -
        if i = j then (3 : ℂ)⁻¹ • ∑ k, momentumSpinKernel (k, k) else 0 := (rfl)

/-- The `³P₂` kernels are symmetric in their two indices. -/
@[simp]
theorem tripletP2Kernel_swap (ij : Fin 3 × Fin 3) :
    tripletP2Kernel ij.swap = tripletP2Kernel ij := by
  simp [tripletP2Kernel, add_comm, eq_comm]

/-- The `³P₂` kernels are traceless. -/
@[simp]
theorem sum_tripletP2Kernel_diag : ∑ i, tripletP2Kernel (i, i) = 0 := by
  simp only [tripletP2Kernel_apply, ite_true, Fin.sum_univ_three]
  module

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)

/-- The pair-annihilating bilinear `χ† C K ψ` with colour matrix `C` and spin-orbital kernel
`K`, linear in the kernel. -/
def kernelBilinear (C : Matrix (Fin N) (Fin N) ℂ) : PairKernel →ₗ[ℂ] A :=
  Finsupp.lsum ℂ fun w ↦ pairAnnihilationBilinear DL DR χdag ψ w C

/-- On a single momentum word the bilinear is `pairAnnihilationBilinear`. -/
@[simp]
theorem kernelBilinear_single (C : Matrix (Fin N) (Fin N) ℂ) (w : List (Fin 3))
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    kernelBilinear DL DR χdag ψ C (Finsupp.single w S) =
      pairAnnihilationBilinear DL DR χdag ψ w C S := by
  simp [kernelBilinear]

/-- Expand the bilinear as a sum over the momentum words supported by its kernel. -/
theorem kernelBilinear_apply (C : Matrix (Fin N) (Fin N) ℂ) (K : PairKernel) :
    kernelBilinear DL DR χdag ψ C K =
      K.sum (fun w S ↦ pairAnnihilationBilinear DL DR χdag ψ w C S) :=
  Finsupp.lsum_apply ℂ _ _

variable [StarRing A] [StarModule ℂ A] {κ : Type*} [Fintype κ]

/-- The production operator `∑ (χ† C K_k ψ) P (χ† C K'_k ψ)†` of two kernel families with the same
index `k` in the colour channel `c`, summed over the colour matrices `C` and over `k` without an
average. `P` is the insertion for the observed out states. The operator is linear in the insertion
and in the first kernel family, and conjugate-linear in the second. -/
def kernelProduction (c : ColorChannel) :
    A →ₗ[ℂ] (κ → PairKernel) →ₗ[ℂ] (κ → PairKernel) →ₗ⋆[ℂ] A where
  toFun P := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun K K' ↦ ∑ a : c.BilinearIndex N, ∑ k,
      kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K k) * P *
        star (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' k)))
    (fun K₁ K₂ K' ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun z K K' ↦ by simp [Finset.smul_sum])
    (fun K K₁ K₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun z K K' ↦ by simp [Finset.smul_sum])
  map_add' P Q := LinearMap.ext₂ fun K K' ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z P := LinearMap.ext₂ fun K K' ↦ by simp [Finset.smul_sum]

/-- The production operator contracts matching colour and kernel indices with the insertion between
them. -/
theorem kernelProduction_apply (c : ColorChannel) (P : A) (K K' : κ → PairKernel) :
    kernelProduction DL DR χdag ψ c P K K' =
      ∑ a : c.BilinearIndex N, ∑ k,
        kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K k) * P *
          star (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' k)) := (rfl)

/-- Two maps agree on a production operator if they agree on the insertion and the images
of the respective bilinear families differ by the same coisometry of component spaces. -/
theorem map_kernelProduction_eq_of_mul_conjTranspose_eq_one
    {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (f g : A →⋆ₐ[ℂ] B) (c : ColorChannel) (P : A) (K K' : κ → PairKernel)
    (L L' : κ' → PairKernel) (U : Matrix κ' κ ℂ) (hU : U * Uᴴ = 1)
    (hK : ∀ a m, f (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K m)) =
      ∑ n, U n m • g (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (L n)))
    (hK' : ∀ a m, f (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' m)) =
      ∑ n, U n m • g (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (L' n)))
    (hP : f P = g P) :
    f (kernelProduction DL DR χdag ψ c P K K') =
      g (kernelProduction DL DR χdag ψ c P L L') := by
  simp only [kernelProduction_apply, map_sum, map_mul, map_star, hK, hK', hP]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let M := Uᴴ.map (algebraMap ℂ B)
  let left : κ' → B := fun n ↦ g (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (L n))
  let right : κ' → B := fun n ↦ g (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (L' n))
  let ξ : κ' → B := fun n ↦ star (left n * g P)
  let η : κ' → B := fun n ↦ star (right n)
  have hStar (z : ℂ) : star (algebraMap ℂ B z) = algebraMap ℂ B (star z) :=
    (map_star (StarAlgHom.ofId ℂ B) z).symm
  have hξ (m : κ) : star ((M *ᵥ ξ) m) = (∑ n, U n m • left n) * g P := by
    simp only [M, ξ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul, star_star, hStar, Algebra.smul_def, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← mul_assoc, Algebra.commutes (R := ℂ) (A := B)]
  have hη (m : κ) : (M *ᵥ η) m = star (∑ n, U n m • right n) := by
    simp only [M, η, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul, hStar, Algebra.smul_def]
    exact Finset.sum_congr rfl fun n _ ↦ Algebra.commutes _ _
  have hAdj : Mᴴ = U.map (algebraMap ℂ B) := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, Matrix.map_apply, hStar, star_star]
  have hM : Mᴴ * M = 1 := by
    rw [hAdj, show M = Uᴴ.map (algebraMap ℂ B) from rfl, ← Matrix.map_mul, hU]
    exact Matrix.map_one (algebraMap ℂ B) (map_zero _) (map_one _)
  simpa only [hM, Matrix.one_mulVec, dotProduct, Pi.star_apply, hξ, hη, ξ, η,
    star_star, left, right] using
    (Matrix.star_dotProduct_conjTranspose_mul_mulVec M M ξ η).symm

/-- For single momentum words and the spin matrices of a spin channel, the production operator is
`fourFermionProduction`. -/
@[simp]
theorem kernelProduction_monomialKernel (c : ColorChannel) (P : A) (s : SpinChannel)
    (u v : List (Fin 3)) :
    kernelProduction DL DR χdag ψ c P (monomialKernel s u) (monomialKernel s v) =
      fourFermionProduction DL DR χdag ψ c s u v P := by
  simp [kernelProduction_apply, fourFermionProduction_apply]

/-- Taking the adjoint exchanges the two kernel families and adjoints the insertion. -/
@[simp]
theorem star_kernelProduction (c : ColorChannel) (P : A) (K K' : κ → PairKernel) :
    star (kernelProduction DL DR χdag ψ c P K K') =
      kernelProduction DL DR χdag ψ c (star P) K' K := by
  simp [kernelProduction_apply, star_sum, star_mul, mul_assoc]

/-- A nonnegative insertion yields a nonnegative production operator in every channel. -/
theorem kernelProduction_self_nonneg [PartialOrder A] [StarOrderedRing A] {P : A} (hP : 0 ≤ P)
    (c : ColorChannel) (K : κ → PairKernel) :
    0 ≤ kernelProduction DL DR χdag ψ c P K K := by
  rw [kernelProduction_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    star_right_conjugate_nonneg hP _

/-- Without coupling of the indices, the momentum-spin kernels give the sum over the momentum
direction of the spin-triplet operators with one momentum on each bilinear. -/
theorem kernelProduction_momentumSpinKernel (c : ColorChannel) (P : A) :
    kernelProduction DL DR χdag ψ c P momentumSpinKernel momentumSpinKernel =
      ∑ i, fourFermionProduction DL DR χdag ψ c .triplet [i] [i] P := by
  simp_rw [← kernelProduction_monomialKernel, kernelProduction_apply, Fintype.sum_prod_type,
    momentumSpinKernel_apply]
  exact Finset.sum_comm

/-- **Completeness of the spin-triplet P-wave channels.** The `³P₀`, `³P₁` and `³P₂` production
operators add up to the spin-triplet operators with one momentum on each bilinear, summed over
the momentum direction. This fixes the relative normalization of the three channels. -/
theorem sum_kernelProduction_tripletP (c : ColorChannel) (P : A) :
    kernelProduction DL DR χdag ψ c P tripletP0Kernel tripletP0Kernel +
        kernelProduction DL DR χdag ψ c P tripletP1Kernel tripletP1Kernel +
        kernelProduction DL DR χdag ψ c P tripletP2Kernel tripletP2Kernel =
      ∑ i, fourFermionProduction DL DR χdag ψ c .triplet [i] [i] P := by
  rw [← kernelProduction_momentumSpinKernel]
  simp only [kernelProduction_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- For a fixed colour matrix this is an identity between sesquilinear forms in the nine
  -- bilinears with momentum index `i` and spin index `j`.
  generalize kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) = B
  simp only [tripletP0Kernel_apply, tripletP1Kernel_apply, tripletP2Kernel_apply,
    Fintype.sum_prod_type, map_smul, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal,
    Complex.inv_ofReal_sqrt_mul_self zero_le_two, Complex.inv_ofReal_sqrt_mul_self zero_le_three,
    Complex.ofReal_ofNat, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three]
  generalize momentumSpinKernel = K
  simp [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_smul]
  module

end EpsilonEridani.QFT.Quarkonium
