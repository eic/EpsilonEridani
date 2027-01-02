/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.FlavorBlind
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension

/-!
# The leading-order DGLAP generator

This file specialises the generator `dglapGenerator C f = C ⊗ f` of a flavour-blind matrix of
coefficient functionals (`Evolution/Generator/FlavorBlind.lean`) to the matrix `loKernelMatrix c`
of the leading-order splitting kernels of QCD (`Evolution/Kernel/LeadingOrder.lean`).

The leading-order kernels are distributions, not functions: `P_qq` and `P_gg` carry a plus
distribution `[1 / (1 - z)]₊` and a `δ(1 - z)` term. So they act on test functions by
`KernelForm.pairing`, as coefficient functionals
(`EpsilonEridani.QFT.Factorization.CoefficientFunctional`), and the leading-order generator is the
operator that the function-valued `dglapOperator` of
`EpsilonEridani.QFT.Factorization.Evolution.Basic` cannot express.

The Mellin transform intertwines the generator `A` with multiplication by the matrix of kernel
moments, `M[A f](N) = γ(N) M[f](N)`. On `1 < Re N` the Mellin transform of `loKernelMatrix` is the
flavour-blind matrix of the four anomalous dimensions. When `n_f` is the number of quark flavours,
the quark singlet and gluon moments are governed by `γ^S(N)` (`gammaS`), and each non-singlet
combination is governed by `γ_qq(N)`.

The Mellin transforms of the regular parts of the four kernels converge for `1 < Re N`, and those of
`P_qq` and `P_qg`, the two in the quark and antiquark rows, already for `0 < Re N`. The transforms
of the densities must converge at the index, and entries carrying a plus part require absolute
convergence of the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` over the unit square. The last
condition holds for densities `x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`, `0 < Re N` and
`α < Re N`, by the theorem
`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`
in `CoefficientFunctional`.

## Main results

* `mellinDis_dglapGenerator_loKernelMatrix`: `M[A f](N) = γ(N) M[f](N)` for the leading-order
  anomalous-dimension matrix, for the quark and antiquark components at a complex index with
  `0 < Re N` and for the gluon component with `1 < Re N`.
  `mellinDisConvergent_dglapGenerator_loKernelMatrix` gives convergence.
* `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`: when `n_f` is the number of quark
  flavours, the singlet sector evolves by `γ^S(N)`.
* `dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector`: each non-singlet
  combination evolves by `γ_qq(N)` on `0 < Re N`.
* `dglapGenerator_loKernelMatrix_quark`, `dglapGenerator_loKernelMatrix_antiquark`,
  `dglapGenerator_loKernelMatrix_gluon`: the rows of the leading-order generator, as convolutions
  with the four kernels.
* `dglapGenerator_loKernelMatrix_const_mul`: homogeneity in the densities.
* `dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc`: vanishing at `x > 0` on densities that
  vanish on `[x, 1]`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Parton.Species

/-! ### The leading-order generator -/

section LeadingOrder

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

section Rows

variable [Fintype Flavor]

/-- The quark row of the leading-order generator: a quark is found in the same quark through
`P_qq` and in the gluon through `P_qg`. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_quark (f : Species Flavor → ℝ → ℝ) (q : Flavor) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f (quark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (quark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_eq_flavorBlindMatrix, dglapGenerator_flavorBlindMatrix_quark]

/-- The antiquark row of the leading-order generator, with the same kernels as the quark row. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_antiquark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f (antiquark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_eq_flavorBlindMatrix, dglapGenerator_flavorBlindMatrix_antiquark]

/-- The gluon row of the leading-order generator: a gluon is found in every quark and antiquark
through `P_gq` and in the gluon through `P_gg`. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_gluon (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f gluon x =
      ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (quark q)) x +
        ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pgg c).pairing (f gluon) x := by
  rw [loKernelMatrix_eq_flavorBlindMatrix, dglapGenerator_flavorBlindMatrix_gluon]

end Rows

variable [Fintype Flavor]

/-- The leading-order generator is homogeneous in the densities. -/
theorem dglapGenerator_loKernelMatrix_const_mul (a : ℝ)
    (g : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) (fun j y => a * g j y) i x =
      a * dglapGenerator (loKernelMatrix c) g i x :=
  dglapGenerator_const_mul (fun j => loKernelMatrix_apply_smul c i j a) g x

/-- At `0 < x` the leading-order generator vanishes on densities that vanish on `[x, 1]`; at `x = 1`
this needs only that the densities vanish there. -/
theorem dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc
    {g : Species Flavor → ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hg : ∀ j, ∀ y ∈ Icc x 1, g j y = 0)
    (i : Species Flavor) : dglapGenerator (loKernelMatrix c) g i x = 0 :=
  dglapGenerator_eq_zero_of_forall_mem_Icc (dependsOn_loKernelMatrix c i)
    (fun j => CoefficientFunctional.apply_zero_of_smul fun a _ => loKernelMatrix_apply_smul c i j a)
    hx hg

/-- At an index `N` with `0 < Re N`, and `1 < Re N` for the gluon row, at which the transforms of
the densities converge and the Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t` converge absolutely for
entries with a plus part in the row `s`, the component `(A f)_s` of the leading-order generator has
a convergent Mellin transform. The gluon row needs the stronger bound because `P_gq` and `P_gg`
behave as `1 / z` at small `z`. -/
theorem mellinDisConvergent_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (s : Species Flavor) (hN : 0 < N.re) (hgluon : s = gluon → 1 < N.re)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (dglapGenerator (loKernelMatrix c) f s) N := by
  rw [loKernelMatrix_eq_flavorBlindMatrix]
  exact mellinDisConvergent_dglapGenerator_flavorBlindMatrix s
    (fun _ => mellinDisConvergent_pqq_regular c hN) (fun _ => mellinDisConvergent_pqg_regular c hN)
    (fun hs => mellinDisConvergent_pgq_regular c (hgluon hs))
    (fun hs => mellinDisConvergent_pgg_regular c (hgluon hs)) hf hint

/-- The moment transform intertwines the leading-order generator with the anomalous-dimension
matrix, row by row. The component `s` of the generator requires `0 < Re N`, and `1 < Re N` for the
gluon row, the convergence of the density transforms at `N` and, for each entry of that row with a
nonzero plus coefficient, the absolute integrability of the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` on the unit square. -/
theorem mellinDis_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (s : Species Flavor) (hN : 0 < N.re) (hgluon : s = gluon → 1 < N.re)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) N =
      (flavorBlindMatrix (gammaQQ c N) (gammaQG c N) (gammaGQ c N) (gammaGG c N) *ᵥ
        fun t => Convolution.mellinDis (f t) N) s := by
  rw [loKernelMatrix_eq_flavorBlindMatrix, mellinDis_dglapGenerator_flavorBlindMatrix s
    (fun _ => mellinDisConvergent_pqq_regular c hN) (fun _ => mellinDisConvergent_pqg_regular c hN)
    (fun hs => mellinDisConvergent_pgq_regular c (hgluon hs))
    (fun hs => mellinDisConvergent_pgg_regular c (hgluon hs)) hf hint,
    ← gammaQQ_eq_complexMoment c hN, ← gammaQG_eq_complexMoment c hN]
  rcases eq_or_ne s gluon with hs | hs
  · rw [← gammaGQ_eq_complexMoment c (hgluon hs), ← gammaGG_eq_complexMoment c (hgluon hs)]
  · -- The quark and antiquark rows do not contain the kernels `P_gq` and `P_gg`.
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by
      rw [flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ (gammaGQ c N) (gammaGG c N) hs t]

/-- When `n_f` matches the number of quark flavours, the quark singlet and gluon moments of
`A f` are the action of `γ^S(N)` on those of `f`, for `1 < Re N` under the density convergence
and plus-part integrability hypotheses of `mellinDis_dglapGenerator_loKernelMatrix`. -/
theorem singletGluon_mellinDis_dglapGenerator_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {f : Species Flavor → ℝ → ℝ} {N : ℂ} (hN : 1 < N.re)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    singletGluon (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) N) =
      gammaS c N *ᵥ singletGluon fun t => Convolution.mellinDis (f t) N := by
  rw [funext fun s => mellinDis_dglapGenerator_loKernelMatrix c s (by linarith) (fun _ => hN) hf
    (hint s), singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf]

/-- For `0 < Re N`, non-singlet combinations of the leading-order generator moments are the
corresponding combinations of the density moments times `γ_qq(N)`. The density transforms must
converge, and the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` must be absolutely integrable for
entries with a nonzero plus coefficient in the quark and antiquark rows. -/
theorem dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector
    {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector) {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 0 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s, s ≠ gluon → ∀ t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (w ⬝ᵥ fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) N) =
      gammaQQ c N * (w ⬝ᵥ fun t => Convolution.mellinDis (f t) N) := by
  rw [loKernelMatrix_eq_flavorBlindMatrix, gammaQQ_eq_complexMoment c hN]
  exact dotProduct_mellinDis_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector hw
    (mellinDisConvergent_pqq_regular c hN) (mellinDisConvergent_pqg_regular c hN) hf hint

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani
