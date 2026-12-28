/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.FourFermion

/-!
# Pair kernels and production operators in coupled channels

The pair bilinears of non-relativistic QCD without explicit gluon field strengths have the form
`χ† C K ψ`, with `C` a colour matrix and `K` a spin-matrix-valued polynomial in the relative
covariant momentum. A
`PairKernel` is such a `K`: a finite linear combination of words in the momentum components with
spin-matrix coefficients. Kernels are what couples the orbital and spin indices of a pair to a
definite total angular momentum, which a single word and a single spin matrix cannot do.

A channel is a family `K : κ → PairKernel`, with `κ` labelling the components of a multiplet of
total angular momentum. The production operator `kernelProduction P c K K'` sums
`(χ† C K_k ψ) P (χ† C K'_k ψ)†` over the colour matrices `C` of the colour channel `c` and over
the components `k`. It is linear in `K` and conjugate-linear in `K'`. Two different families over
the same `κ` describe the interference of two channels with the same total angular momentum.

## Main results

* `kernelProduction_monomialKernel`: for a single momentum word and the spin matrices of a spin
  channel this is the operator `fourFermionProduction`.
* `kernelProduction_self_nonneg`: a nonnegative insertion gives a nonnegative operator.
* `sum_kernelProduction_tripletP`: the `³P₀`, `³P₁` and `³P₂` operators add up to the operator
  in which the momentum and spin indices are not coupled.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, arXiv:hep-ph/9407339. The kernels
`tripletPZeroKernel`, `tripletPOneKernel` and `tripletPTwoKernel` carry the factors `1/√3`,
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
def tripletPZeroKernel (_ : Fin 1) : PairKernel :=
  ((√3 : ℝ) : ℂ)⁻¹ • ∑ i, momentumSpinKernel (i, i)

theorem tripletPZeroKernel_apply (k : Fin 1) :
    tripletPZeroKernel k = ((√3 : ℝ) : ℂ)⁻¹ • ∑ i, momentumSpinKernel (i, i) := (rfl)

/-- The `³P₁` kernels `(p × σ)ₖ / √2`, with the indices `k`, `k + 1`, `k + 2` read cyclically. -/
def tripletPOneKernel (k : Fin 3) : PairKernel :=
  ((√2 : ℝ) : ℂ)⁻¹ • (momentumSpinKernel (k + 1, k + 2) - momentumSpinKernel (k + 2, k + 1))

theorem tripletPOneKernel_apply (k : Fin 3) :
    tripletPOneKernel k = ((√2 : ℝ) : ℂ)⁻¹ •
      (momentumSpinKernel (k + 1, k + 2) - momentumSpinKernel (k + 2, k + 1)) := (rfl)

/-- The `³P₂` kernels `(pᵢ σⱼ + pⱼ σᵢ) / 2 - δᵢⱼ (p · σ) / 3`, the symmetric traceless part of
`pᵢ σⱼ`. The nine components span the five states of the multiplet. -/
def tripletPTwoKernel (ij : Fin 3 × Fin 3) : PairKernel :=
  (2 : ℂ)⁻¹ • (momentumSpinKernel ij + momentumSpinKernel ij.swap) -
    if ij.1 = ij.2 then (3 : ℂ)⁻¹ • ∑ k, momentumSpinKernel (k, k) else 0

theorem tripletPTwoKernel_apply (i j : Fin 3) :
    tripletPTwoKernel (i, j) =
      (2 : ℂ)⁻¹ • (momentumSpinKernel (i, j) + momentumSpinKernel (j, i)) -
        if i = j then (3 : ℂ)⁻¹ • ∑ k, momentumSpinKernel (k, k) else 0 := (rfl)

/-- The `³P₂` kernels are symmetric in their two indices. -/
theorem tripletPTwoKernel_swap (ij : Fin 3 × Fin 3) :
    tripletPTwoKernel ij.swap = tripletPTwoKernel ij := by
  simp [tripletPTwoKernel, add_comm, eq_comm]

/-- The `³P₂` kernels are traceless. -/
theorem sum_tripletPTwoKernel_diag : ∑ i, tripletPTwoKernel (i, i) = 0 := by
  simp only [tripletPTwoKernel_apply, ite_true, Fin.sum_univ_three]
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

variable [StarRing A] [StarModule ℂ A] {κ : Type*} [Fintype κ]

/-- The production operator `∑ (χ† C K_k ψ) P (χ† C K'_k ψ)†` of two channels with the same
multiplet index `k` in the colour channel `c`, summed over the colour matrices `C` and over `k`
without an average. `P` is the insertion for the observed out states. The operator is linear in
the first kernel family and conjugate-linear in the second. -/
def kernelProduction (P : A) (c : ColorChannel) :
    (κ → PairKernel) →ₗ[ℂ] (κ → PairKernel) →ₗ⋆[ℂ] A :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun K K' ↦ ∑ a : c.BilinearIndex N, ∑ k,
      kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K k) * P *
        star (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' k)))
    (fun K₁ K₂ K' ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun z K K' ↦ by simp [Finset.smul_sum])
    (fun K K₁ K₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun z K K' ↦ by simp [Finset.smul_sum])

/-- The production operator contracts matching colour and multiplet components with the insertion
between them. -/
theorem kernelProduction_apply (P : A) (c : ColorChannel) (K K' : κ → PairKernel) :
    kernelProduction DL DR χdag ψ P c K K' =
      ∑ a : c.BilinearIndex N, ∑ k,
        kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K k) * P *
          star (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' k)) := (rfl)

/-- For single momentum words and the spin matrices of a spin channel, the production operator is
`fourFermionProduction`. -/
@[simp]
theorem kernelProduction_monomialKernel (P : A) (c : ColorChannel) (s : SpinChannel)
    (u v : List (Fin 3)) :
    kernelProduction DL DR χdag ψ P c (monomialKernel s u) (monomialKernel s v) =
      fourFermionProduction DL DR χdag ψ c s u v P := by
  simp [kernelProduction_apply, fourFermionProduction_apply]

/-- Taking the adjoint exchanges the two kernel families and adjoints the insertion. -/
@[simp]
theorem star_kernelProduction (P : A) (c : ColorChannel) (K K' : κ → PairKernel) :
    star (kernelProduction DL DR χdag ψ P c K K') =
      kernelProduction DL DR χdag ψ (star P) c K' K := by
  simp [kernelProduction_apply, star_sum, star_mul, mul_assoc]

/-- A nonnegative insertion yields a nonnegative production operator in every channel. -/
theorem kernelProduction_self_nonneg [PartialOrder A] [StarOrderedRing A] {P : A} (hP : 0 ≤ P)
    (c : ColorChannel) (K : κ → PairKernel) :
    0 ≤ kernelProduction DL DR χdag ψ P c K K := by
  rw [kernelProduction_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    star_right_conjugate_nonneg hP _

/-- Without coupling of the indices, the momentum-spin kernels give the sum over the momentum
direction of the spin-triplet operators with one momentum on each bilinear. -/
theorem kernelProduction_momentumSpinKernel (P : A) (c : ColorChannel) :
    kernelProduction DL DR χdag ψ P c momentumSpinKernel momentumSpinKernel =
      ∑ i, fourFermionProduction DL DR χdag ψ c .triplet [i] [i] P := by
  simp_rw [← kernelProduction_monomialKernel, kernelProduction_apply, Fintype.sum_prod_type,
    momentumSpinKernel_apply]
  exact Finset.sum_comm

/-- **Completeness of the spin-triplet P-wave channels.** The `³P₀`, `³P₁` and `³P₂` production
operators add up to the spin-triplet operators with one momentum on each bilinear, summed over
the momentum direction. This fixes the relative normalization of the three channels. -/
theorem sum_kernelProduction_tripletP (P : A) (c : ColorChannel) :
    kernelProduction DL DR χdag ψ P c tripletPZeroKernel tripletPZeroKernel +
        kernelProduction DL DR χdag ψ P c tripletPOneKernel tripletPOneKernel +
        kernelProduction DL DR χdag ψ P c tripletPTwoKernel tripletPTwoKernel =
      ∑ i, fourFermionProduction DL DR χdag ψ c .triplet [i] [i] P := by
  have h3 : ((√3 : ℝ) : ℂ)⁻¹ * ((√3 : ℝ) : ℂ)⁻¹ = 3⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← kernelProduction_momentumSpinKernel]
  simp only [kernelProduction_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- For a fixed colour matrix this is an identity between sesquilinear forms in the nine
  -- bilinears with momentum index `i` and spin index `j`.
  generalize kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) = B
  simp only [tripletPZeroKernel_apply, tripletPOneKernel_apply, tripletPTwoKernel_apply,
    Fintype.sum_prod_type, map_smul, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, h2, h3, Finset.univ_unique,
    Finset.sum_singleton, Fin.sum_univ_three]
  generalize momentumSpinKernel = K
  simp [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_smul]
  module

end EpsilonEridani.QFT.Quarkonium
