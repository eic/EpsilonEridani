/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.CommutesWithIntegral
public import EpsilonEridani.QFT.Factorization.Evolution.Basic

/-!
# The DGLAP generator and its moment-space form

The right-hand side of the DGLAP system is the operator `A : f ↦ C ⊗ f`, acting on a vector of
densities `f = (f_t)` through a matrix `C = (C_st)` of coefficient functionals,

  `(A f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`,

with each entry acting on a density by the collinear convolution
`CoefficientFunctional.convolve`. The matrix may be rectangular: `ρ` indexes the rows and `ι` the
columns, so a block of channels between two different sets of parton species acts without
padding. For integrable kernels this is the `dglapOperator` of
`EpsilonEridani.QFT.Factorization.Evolution.Basic` (`dglapGenerator_ofRegular_eq_dglapOperator`);
for kernels in normal form, which are distributions, it is the operator that the function-valued
`dglapOperator` cannot express.

The Mellin transform intertwines `A` with multiplication by the matrix of kernel moments:

  `M[A f](N) = γ(N) M[f](N)`.

This holds whenever each entry `C_st ⊗ f_t` has a convergent Mellin transform at `N` that is a
multiple of that of `f_t`. For kernels in normal form, a regular part, a plus distribution and a
delta term, the conditions on the kernels and the densities are in
`Evolution/Generator/NormalForm.lean`.

## Main definitions

* `dglapGenerator C f`: the action `(C ⊗ f)_s = ∑_t C_st ⊗ f_t` of a matrix of coefficient
  functionals on a vector of densities.

## Main results

* `dglapGenerator_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_dglapGenerator`, `mellinDisConvergent_dglapGenerator`: entrywise convolution
  theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
* `dglapGenerator_zero`, `dglapGenerator_add`, `dglapGenerator_smul`, `dglapGenerator_neg`,
  `dglapGenerator_sub`: linearity in the matrix.
* `dglapGenerator_const_mul`, `dglapGenerator_eq_zero_of_forall_mem_Icc`: homogeneity in the
  densities, and vanishing at `x > 0` on densities that vanish on `[x, 1]`.
* `integral_dglapGenerator`: the generator commutes with the integral of a family of density
  vectors, when the entries of its row do.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix

/-! ### The generator of a matrix of coefficient functionals -/

section General

variable {ρ : Type*} {ι : Type*} [Fintype ι]

/-- The action of a matrix `C = (C_st)` of coefficient functionals on a vector `f = (f_t)` of
densities: `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`, with each entry acting by the collinear
convolution `CoefficientFunctional.convolve`. The row index `ρ` and the column index `ι` may
differ, so a block of channels between two different sets of parton species acts without
padding. For the matrix of splitting kernels this is the right-hand side of the DGLAP system,
without the coupling. -/
noncomputable def dglapGenerator (C : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ρ)
    (x : ℝ) : ℝ :=
  ∑ t, CoefficientFunctional.convolve (C s t) (f t) x

/-- Unfolding lemma for `dglapGenerator`, whose body is not exposed. -/
theorem dglapGenerator_apply (C : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ρ)
    (x : ℝ) : dglapGenerator C f s x = ∑ t, CoefficientFunctional.convolve (C s t) (f t) x :=
  (rfl)

/-- The zero matrix generates the zero vector. -/
@[simp]
theorem dglapGenerator_zero (f : ι → ℝ → ℝ) : dglapGenerator (0 : Matrix ρ ι _) f = 0 := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.zero_apply, CoefficientFunctional.convolve_zero,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The generator is additive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_add (C D : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C + D) f = dglapGenerator C f + dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.add_apply, CoefficientFunctional.convolve_add,
    Finset.sum_add_distrib, Pi.add_apply]

/-- The generator is homogeneous in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_smul (a : ℝ) (C : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (a • C) f = a • dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.smul_apply, CoefficientFunctional.convolve_smul,
    ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

/-- The generator commutes with negation of the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_neg (C : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (-C) f = -dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.neg_apply, CoefficientFunctional.convolve_neg,
    Finset.sum_neg_distrib, Pi.neg_apply]

/-- The generator is subtractive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_sub (C D : Matrix ρ ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C - D) f = dglapGenerator C f - dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.sub_apply, CoefficientFunctional.convolve_sub,
    Finset.sum_sub_distrib, Pi.sub_apply]

/-- The generator is homogeneous in the densities, when the entries of the matrix are homogeneous in
the test function. -/
theorem dglapGenerator_const_mul {C : Matrix ρ ι CoefficientFunctional} {s : ρ} {a : ℝ}
    (hC : ∀ t φ, C s t (a • φ) = a * C s t φ) (f : ι → ℝ → ℝ) (x : ℝ) :
    dglapGenerator C (fun t y => a * f t y) s x = a * dglapGenerator C f s x := by
  simp only [dglapGenerator_apply, Finset.mul_sum,
    CoefficientFunctional.convolve_const_mul_right (hC _)]

section Integral

variable {κ : Type*} [MeasurableSpace κ] {ν : Measure κ} {C : Matrix ρ ι CoefficientFunctional}
  {g : κ → ι → ℝ → ℝ} {i : ρ} {x : ℝ} (h : ∀ j, CoefficientFunctional.CommutesWithIntegral (C i j) ν
    fun a => Convolution.mellinTestFunction (g a j) x)

include h

/-- The component `i` of the generator of a family `gₐ` of density vectors is integrable in `a`,
when the entries of its row commute with the integral of the test functions. -/
theorem integrable_dglapGenerator : Integrable (fun a => dglapGenerator C (g a) i x) ν := by
  simp only [dglapGenerator_apply]
  exact integrable_finsetSum _ fun j _ => (h j).integrable_convolve

/-- The generator commutes with the integral of a family of density vectors, when the entries of its
row commute with the integral of the test functions. -/
theorem integral_dglapGenerator : ∫ a, dglapGenerator C (g a) i x ∂ν =
    dglapGenerator C (fun j y => ∫ a, g a j y ∂ν) i x := by
  simp only [dglapGenerator_apply]
  rw [integral_finsetSum _ fun j _ => (h j).integrable_convolve]
  exact Finset.sum_congr rfl fun j _ => (h j).convolve_integral_right.symm

end Integral

/-- At `0 < x` the generator vanishes on densities that vanish on `[x, 1]`, when the entries of its
row depend only on the test function on `(0, 1]` and send the zero test function to zero. -/
theorem dglapGenerator_eq_zero_of_forall_mem_Icc {C : Matrix ρ ι CoefficientFunctional} {s : ρ}
    (hC : ∀ t, DependsOn (C s t) (Ioc 0 1)) (hC0 : ∀ t, C s t 0 = 0) {f : ι → ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ∀ t, ∀ y ∈ Icc x 1, f t y = 0) : dglapGenerator C f s x = 0 := by
  rw [dglapGenerator_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [CoefficientFunctional.convolve_congr_of_eqOn_Icc (g := fun _ => 0) (hC t) hx (hf t),
    CoefficientFunctional.convolve_def]
  refine (congrArg (C s t) (funext fun z => ?_)).trans (hC0 t)
  simp [Convolution.mellinTestFunction_eq_ite]

/-- If every entry `C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N`, so does
the component `(C ⊗ f)_s`. -/
theorem mellinDisConvergent_dglapGenerator {C : Matrix ρ ι CoefficientFunctional}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ρ)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N) :
    Convolution.MellinDisConvergent (dglapGenerator C f s) N := by
  rw [funext (dglapGenerator_apply C f s)]
  exact Convolution.mellinDisConvergent_finsetSum Finset.univ fun t _ => hconv t

/-- **The moment transform intertwines the generator with a moment matrix.** If every entry
`C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N` equal to `m_st M[f_t](N)`,
then `M[(C ⊗ f)_s](N) = (m *ᵥ M[f](N))_s`. -/
theorem mellinDis_dglapGenerator {C : Matrix ρ ι CoefficientFunctional} {f : ι → ℝ → ℝ} {N : ℂ}
    {m : Matrix ρ ι ℂ} (s : ρ)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N)
    (hmul : ∀ t, Convolution.mellinDis (CoefficientFunctional.convolve (C s t) (f t)) N =
      m s t * Convolution.mellinDis (f t) N) :
    Convolution.mellinDis (dglapGenerator C f s) N =
      (m *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  have h := Convolution.mellinDis_finsetSum Finset.univ
    (fun t => CoefficientFunctional.convolve (C s t) (f t)) N fun t _ => hconv t
  rw [funext (dglapGenerator_apply C f s)]
  simp only [mulVec, dotProduct, ← hmul]
  exact h

end General

/-- **Integrable kernels.** For a matrix of integrable splitting functions `P_st` at the scale
`Q2`, acting through `CoefficientFunctional.ofRegular`, the generator is the DGLAP operator
`dglapOperator P f` of `EpsilonEridani.QFT.Factorization.Evolution.Basic` at every positive
momentum fraction. -/
theorem dglapGenerator_ofRegular_eq_dglapOperator {Flavor : Type} [Fintype Flavor]
    (P : SplittingKernel Flavor) (f : Particles.Parton.PDF.Pdf Flavor) (Q2 : ℝ) (s : Flavor)
    {x : ℝ} (hx : 0 < x) :
    dglapGenerator (Matrix.of fun s t => CoefficientFunctional.ofRegular fun y => P s t y Q2)
        (fun t z => f t z Q2) s x =
      dglapOperator P f s x Q2 := by
  rw [dglapGenerator_apply, dglapOperator]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.of_apply]
  exact ((Convolution.isCollinearKernel_collinearKernel _).convolveAt_eq_convolve_ofRegular _
    hx).symm

end Evolution
end Factorization
end QFT
end EpsilonEridani
