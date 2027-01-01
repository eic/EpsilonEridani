/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional

/-!
# Convolution of a matrix of coefficient functionals with a vector of densities

A matrix `C = (C_st)` of coefficient functionals acts on a vector `f = (f_t)` of densities by

  `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`,

each entry acting by the collinear convolution `CoefficientFunctional.convolve`. The matrix may be
rectangular. The square matrix of the splitting kernels gives the right-hand side of the DGLAP
system (`EpsilonEridani.QFT.Factorization.Evolution.Generator`), and the matching kernels at a
flavour threshold take the densities of the flavours below it to those of the flavours above it
(`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.HeavyQuarkMatching`).

## Main definitions

* `convolveKernelMatrix C f`: the convolution `(C ⊗ f)_s = ∑_t C_st ⊗ f_t`.

## Main results

* `convolveKernelMatrix_zero`, `convolveKernelMatrix_add`, `convolveKernelMatrix_smul`,
  `convolveKernelMatrix_neg`, `convolveKernelMatrix_sub`: linearity in the matrix.
* `convolveKernelMatrix_map_deltaAtOne`: a matrix of multiples of `δ(1 - z)` acts on the values of
  the densities at each `x ≤ 1` as the matrix of its coefficients, and gives zero above `x = 1`
  (`convolveKernelMatrix_map_deltaAtOne_of_one_lt`).
* `mellinDis_convolveKernelMatrix`, `mellinDisConvergent_convolveKernelMatrix`: entrywise
  convolution theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization

open Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The convolution of a matrix `C = (C_st)` of coefficient functionals with a vector `f = (f_t)` of
densities: `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`, with each entry acting by the collinear
convolution `CoefficientFunctional.convolve`. For the square matrix of splitting kernels this is the
right-hand side of the DGLAP system, without the coupling. The matrix need not be square: the
matching kernels at a flavour threshold take the densities of the flavours below it to those of the
flavours above it. -/
noncomputable def convolveKernelMatrix (C : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ)
    (s : κ) (x : ℝ) : ℝ :=
  ∑ t, CoefficientFunctional.convolve (C s t) (f t) x

/-- Unfolding lemma for `convolveKernelMatrix`, whose body is not exposed. -/
theorem convolveKernelMatrix_apply (C : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : κ)
    (x : ℝ) :
    convolveKernelMatrix C f s x = ∑ t, CoefficientFunctional.convolve (C s t) (f t) x :=
  (rfl)

/-- Convolution with the zero matrix gives the zero vector. -/
@[simp]
theorem convolveKernelMatrix_zero (f : ι → ℝ → ℝ) :
    convolveKernelMatrix (0 : Matrix κ ι _) f = 0 := by
  funext s x
  simp only [convolveKernelMatrix_apply, Matrix.zero_apply, CoefficientFunctional.convolve_zero,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The convolution is additive in the matrix of coefficient functionals. -/
@[simp]
theorem convolveKernelMatrix_add (C D : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    convolveKernelMatrix (C + D) f = convolveKernelMatrix C f + convolveKernelMatrix D f := by
  funext s x
  simp only [convolveKernelMatrix_apply, Matrix.add_apply, CoefficientFunctional.convolve_add,
    Finset.sum_add_distrib, Pi.add_apply]

/-- The convolution is homogeneous in the matrix of coefficient functionals. -/
@[simp]
theorem convolveKernelMatrix_smul (a : ℝ) (C : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    convolveKernelMatrix (a • C) f = a • convolveKernelMatrix C f := by
  funext s x
  simp only [convolveKernelMatrix_apply, Matrix.smul_apply, CoefficientFunctional.convolve_smul,
    ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

/-- The convolution commutes with negation of the matrix of coefficient functionals. -/
@[simp]
theorem convolveKernelMatrix_neg (C : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    convolveKernelMatrix (-C) f = -convolveKernelMatrix C f := by
  funext s x
  simp only [convolveKernelMatrix_apply, Matrix.neg_apply, CoefficientFunctional.convolve_neg,
    Finset.sum_neg_distrib, Pi.neg_apply]

/-- The convolution is subtractive in the matrix of coefficient functionals. -/
@[simp]
theorem convolveKernelMatrix_sub (C D : Matrix κ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    convolveKernelMatrix (C - D) f = convolveKernelMatrix C f - convolveKernelMatrix D f := by
  funext s x
  simp only [convolveKernelMatrix_apply, Matrix.sub_apply, CoefficientFunctional.convolve_sub,
    Finset.sum_sub_distrib, Pi.sub_apply]

/-- **A matrix of multiples of `δ(1 - z)` acts as a matrix of numbers.** For `x ≤ 1`, the
convolution of the matrix `W_st δ(1 - z)` with the densities `f` is `W` applied to the vector of the
values of `f` at `x`. -/
@[simp]
theorem convolveKernelMatrix_map_deltaAtOne (W : Matrix κ ι ℝ) (f : ι → ℝ → ℝ) (s : κ) {x : ℝ}
    (hx : x ≤ 1) :
    convolveKernelMatrix (W.map CoefficientFunctional.deltaAtOne) f s x =
      (W *ᵥ fun t => f t x) s := by
  simp only [convolveKernelMatrix_apply, Matrix.map_apply,
    CoefficientFunctional.convolve_deltaAtOne _ _ hx, mulVec_apply_eq_sum]

/-- Above `x = 1` the convolution of a matrix of multiples of `δ(1 - z)` with the densities
vanishes. -/
@[simp]
theorem convolveKernelMatrix_map_deltaAtOne_of_one_lt (W : Matrix κ ι ℝ) (f : ι → ℝ → ℝ) (s : κ)
    {x : ℝ} (hx : 1 < x) :
    convolveKernelMatrix (W.map CoefficientFunctional.deltaAtOne) f s x = 0 := by
  simp only [convolveKernelMatrix_apply, Matrix.map_apply,
    CoefficientFunctional.convolve_deltaAtOne_of_one_lt _ _ hx, Finset.sum_const_zero]

/-- If every entry `C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N`, so does
the component `(C ⊗ f)_s`. -/
theorem mellinDisConvergent_convolveKernelMatrix {C : Matrix κ ι CoefficientFunctional}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : κ)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N) :
    Convolution.MellinDisConvergent (convolveKernelMatrix C f s) N := by
  rw [funext (convolveKernelMatrix_apply C f s)]
  exact Convolution.mellinDisConvergent_finsetSum Finset.univ fun t _ => hconv t

/-- **The Mellin transform intertwines the convolution with a matrix of moments.** If every entry
`C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N` equal to `m_st M[f_t](N)`,
then `M[(C ⊗ f)_s](N) = (m *ᵥ M[f](N))_s`. -/
theorem mellinDis_convolveKernelMatrix {C : Matrix κ ι CoefficientFunctional} {f : ι → ℝ → ℝ}
    {N : ℂ} {m : Matrix κ ι ℂ} (s : κ)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N)
    (hmul : ∀ t, Convolution.mellinDis (CoefficientFunctional.convolve (C s t) (f t)) N =
      m s t * Convolution.mellinDis (f t) N) :
    Convolution.mellinDis (convolveKernelMatrix C f s) N =
      (m *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  have h := Convolution.mellinDis_finsetSum Finset.univ
    (fun t => CoefficientFunctional.convolve (C s t) (f t)) N fun t _ => hconv t
  rw [funext (convolveKernelMatrix_apply C f s)]
  simp only [mulVec_apply_eq_sum, ← hmul]
  exact h

end Factorization
end QFT
end EpsilonEridani
