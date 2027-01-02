/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.NormalForm

/-!
# The generator of a matrix of kernels in normal form

Let `P = (P_st)` be a matrix of splitting kernels in normal form, each a regular part plus multiples
of `[1 / (1 - z)]₊` and `δ(1 - z)`. They act on test functions by `KernelForm.pairing`, and this
file states the convolution theorem for the generator `dglapGenerator (P.map KernelForm.pairing)`
(`Evolution/Generator/Basic.lean`): the Mellin transform turns it into multiplication by the matrix
of the complex moments of the kernels. It is `KernelForm.mellinDis_convolve_pairing` applied entry
by entry. The matrix may be rectangular.

The Mellin transforms of the regular parts of the kernels and of the densities must converge at the
index `N`, and entries carrying a plus part require absolute convergence of the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` over the unit square. The conditions for one component of the generator
involve the kernels of the corresponding row only.

## Main results

* `mellinDisConvergent_dglapGenerator_map_pairing`: the Mellin transform of a component of the
  generator converges.
* `mellinDis_dglapGenerator_map_pairing`: it is the same component of `γ(N) *ᵥ M[f](N)`, with `γ(N)`
  the matrix of the complex moments of the kernels.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix

variable {ρ : Type*} {ι : Type*} [Fintype ι]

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

end EpsilonEridani.QFT.Factorization.Evolution
