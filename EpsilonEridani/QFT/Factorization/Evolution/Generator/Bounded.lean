/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.DensitySpace
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.NormalForm

/-!
# The bounded part of the DGLAP generator

Let `Q = (Q_ij)` be a matrix of splitting kernels in normal form, `r_ij(z) + p_ij [1 / (1 - z)]₊ +
d_ij δ(1 - z)`. Without the plus distributions, the map `f ↦ Q ⊗ f` is a bounded operator between
vectors of densities in `DensitySpace σ`, the space of densities integrable against `x ^ (σ - 1)` on
`(0, 1]`, as soon as the Mellin transforms of the regular parts `r_ij` converge at `σ`. This file
defines that operator and computes its action on Mellin transforms. The matrix may be rectangular,
as for the generator `dglapGenerator` of `Evolution/Generator/Basic.lean`.

## Main definitions

* `kernelMatrixBoundedPart hreg`: the bounded operator `f ↦ (∑_j (r_ij ⊗ f_j + d_ij f_j))_i`.

## Main results

* `kernelMatrixBoundedPart_apply`: its components.
* `kernelMatrixBoundedPart_zero`: it vanishes for the zero matrix.
* `mellinDisL_kernelMatrixBoundedPart`: it acts on the Mellin transforms at an index `N` with
  `σ ≤ Re N` by the matrix `M[r_ij](N) + d_ij`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Factorization.Evolution

open EpsilonEridani.QFT.Factorization.Convolution

variable {ι : Type*} [Fintype ι] {σ : ℝ} {N : ℂ}

/-- The bounded part of `f ↦ Q ⊗ f`: convolution with the regular parts and multiplication by the
delta coefficients, for a matrix `Q` of kernels whose row index `ρ` and column index `ι` may
differ, so that a block of channels between two different sets of parton species acts without
padding. Only the convergence of the Mellin transforms of the regular parts at the weight `σ`
enters; the plus distributions play no role. -/
def kernelMatrixBoundedPart {ρ : Type*} {Q : Matrix ρ ι KernelForm}
    (hreg : ∀ i j, MellinDisConvergent (Q i j).regular σ) :
    (ι → DensitySpace σ) →L[ℝ] (ρ → DensitySpace σ) :=
  ContinuousLinearMap.pi fun i => ∑ j,
    (mellinConvL (hreg i j) + (Q i j).deltaCoeff • 1).comp
      (ContinuousLinearMap.proj j)

/-- The bounded part of `f ↦ Q ⊗ f` in components, `∑_j (r_ij ⊗ f_j + d_ij f_j)` for the regular
parts `r_ij` and the delta coefficients `d_ij` of the kernels. -/
@[simp]
theorem kernelMatrixBoundedPart_apply {ρ : Type*} {Q : Matrix ρ ι KernelForm}
    (hreg : ∀ i j, MellinDisConvergent (Q i j).regular σ)
    (f : ι → DensitySpace σ) (i : ρ) :
    kernelMatrixBoundedPart hreg f i =
      ∑ j, (mellinConvL (hreg i j) (f j) + (Q i j).deltaCoeff • f j) := by
  simp [kernelMatrixBoundedPart]

/-- The bounded part of the zero kernel matrix is the zero operator. -/
@[simp]
theorem kernelMatrixBoundedPart_zero {ρ : Type*}
    (h0 : ∀ i j, MellinDisConvergent ((0 : Matrix ρ ι KernelForm) i j).regular σ) :
    kernelMatrixBoundedPart h0 = 0 := by
  ext1 f
  funext i
  simp

/-- **The Mellin multiplier of the bounded part.** At every index with `σ ≤ Re N` the bounded part
acts on Mellin transforms by the matrix `M[r_ij](N) + d_ij` of the transforms of the regular parts
plus the delta coefficients. -/
-- `simp↓` rewrites the transform before `kernelMatrixBoundedPart_apply` expands its argument.
@[simp↓]
theorem mellinDisL_kernelMatrixBoundedPart {ρ : Type*} {Q : Matrix ρ ι KernelForm}
    (hreg : ∀ i j, MellinDisConvergent (Q i j).regular σ)
    (hN : σ ≤ N.re) (f : ι → DensitySpace σ) (i : ρ) :
    mellinDisL hN (kernelMatrixBoundedPart hreg f i) =
      ∑ j, (mellinDis (Q i j).regular N + (Q i j).deltaCoeff) * mellinDisL hN (f j) := by
  simp [kernelMatrixBoundedPart_apply, add_mul, Complex.real_smul]

end EpsilonEridani.QFT.Factorization.Evolution
