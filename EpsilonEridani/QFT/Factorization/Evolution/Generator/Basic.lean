/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.NormalForm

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

This is the convolution theorem of `KernelForm.mellinDis_convolve_pairing` applied entry by
entry. The Mellin transforms of the regular parts of the kernels and of the densities must converge
at the index `N`, and entries carrying a plus part require absolute convergence of the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ f_t` over the unit square.

## Main definitions

* `dglapGenerator C f`: the action `(C ⊗ f)_s = ∑_t C_st ⊗ f_t` of a matrix of coefficient
  functionals on a vector of densities.

## Main results

* `dglapGenerator_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_dglapGenerator`, `mellinDisConvergent_dglapGenerator`: entrywise convolution
  theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
  `mellinDis_dglapGenerator_map_pairing` and `mellinDisConvergent_dglapGenerator_map_pairing` are
  the case of a matrix of kernels in normal form, with `m` the matrix of their complex moments.
* `dglapGenerator_zero`, `dglapGenerator_add`, `dglapGenerator_smul`, `dglapGenerator_neg`,
  `dglapGenerator_sub`: linearity in the matrix.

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

/-- Let the Mellin transforms of the regular parts of the row `s` of a matrix `P` of kernels in
normal form and of the densities converge at `N`, and for every entry `P_st` with a plus part let
the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` be absolutely integrable on the unit square. Then the
component `(P ⊗ f)_s` has a convergent Mellin transform at `N`. -/
theorem mellinDisConvergent_dglapGenerator_map_pairing {P : Matrix ρ ι KernelForm}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ρ)
    (hreg : ∀ t, Convolution.MellinDisConvergent (P s t).regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ t, (P s t).plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (dglapGenerator (P.map KernelForm.pairing) f s) N :=
  mellinDisConvergent_dglapGenerator s fun t => by
    simpa only [Matrix.map_apply] using
      (P s t).mellinDisConvergent_convolve_pairing (hreg t) (hf t) (hint t)

/-- **The convolution theorem for a matrix of kernels in normal form.** Under the hypotheses of
`mellinDisConvergent_dglapGenerator_map_pairing`, `M[(P ⊗ f)_s](N) = (γ(N) *ᵥ M[f](N))_s`, where
`γ_st(N)` is the complex moment of `P_st`. -/
theorem mellinDis_dglapGenerator_map_pairing {P : Matrix ρ ι KernelForm}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ρ)
    (hreg : ∀ t, Convolution.MellinDisConvergent (P s t).regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ t, (P s t).plusCoeff = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (dglapGenerator (P.map KernelForm.pairing) f s) N =
      (P.map (·.complexMoment N) *ᵥ fun t => Convolution.mellinDis (f t) N) s :=
  mellinDis_dglapGenerator s
    (fun t => by
      simpa only [Matrix.map_apply] using
        (P s t).mellinDisConvergent_convolve_pairing (hreg t) (hf t) (hint t))
    fun t => by
      simpa only [Matrix.map_apply] using
        (P s t).mellinDis_convolve_pairing (hreg t) (hf t) (hint t)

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
