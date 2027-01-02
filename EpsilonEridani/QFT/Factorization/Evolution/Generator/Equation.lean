/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.MeasurableExtensions
public import EpsilonEridani.QFT.Factorization.Evolution.Generator.FlavorBlind
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The evolution equation of a DGLAP generator, and the leading-order generator

This file states the evolution equation `∂_τ f = (α_s / 2π) C ⊗ f` in the logarithmic scale
`τ = log Q²`, for the generator `dglapGenerator C` of a matrix of coefficient functionals
(`Evolution/Generator/Basic.lean`), and derives the equations of the non-singlet combinations and of
the moments of its solutions, in general and for the leading-order kernels `loKernelMatrix`
(`Evolution/Kernel/LeadingOrder.lean`). It first computes the generator of the leading-order kernels
and its Mellin transform, from which the leading-order equations follow.

At an index where the Mellin transforms of the regular parts of the kernels and of the densities
converge, and where the Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t` of the entries with a plus part
are absolutely integrable on the unit square, the Mellin transform intertwines the generator with
multiplication by the matrix of kernel moments.

This identity alone does not give the evolution of the moments, which are differentiated under the
integral sign. That needs the *differentiation hypotheses* at the scale `τ`: the moment integrands
are almost everywhere strongly measurable at every scale near `τ` and integrable at `τ`, and the
moment integrand of the right-hand side is dominated by an integrable function of `x`, uniformly for
the scales in a ball around `τ`. Under both sets of hypotheses the moments of a solution of the
integro-differential DGLAP system at all scales solve the linear ordinary differential
equations of `Evolution/MomentSpace.lean`. That module indexes moments by the power of `z`, so
its index is `N - 1` in the convention of `mellinDis` used here.

## The leading-order generator

The matrix `loKernelMatrix c` is flavour-blind, so its generator is an instance of
`Evolution/Generator/FlavorBlind.lean`.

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

## Main definitions

* `dglapGeneratorRhsLogScale C αs f i x τ`: the right-hand side
  `(α_s(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)` of the evolution equation of the generator of `C`.
* `IsDGLAPGeneratorLogScaleEquation C αs T f`: the family `f` solves the evolution equation of the
  generator of `C` on `0 < x ≤ 1` and on the set `T` of log scales. It is direction-free: the
  spacelike and the timelike evolution differ only in the kernel matrix `C`.

## Main results

The results on moments, from `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis` on, assume the
differentiation hypotheses above at every scale at which a moment is differentiated.

* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector`: a non-singlet combination
  of a solution of a flavour-blind equation solves the scalar equation of the quark-quark entry.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pairing` is the case of
  a quark-quark kernel in normal form, in which only the convergence of its integrals is required.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pqq` is the case of
  `P_qq`, in which only the integral of the plus distribution has to converge.
* `IsDGLAPGeneratorLogScaleEquation.sub`: the difference of two solutions with the same kernels
  and coupling is a solution, where the kernels act linearly;
  `IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix` is the case of the leading-order
  kernels, in which only the integrals of the plus distribution are required to converge.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis`: under a domination of the right-hand
  side, almost everywhere in `x` and locally uniformly in the scale, the Mellin transform of a
  solution at a complex index is differentiable in the log scale, with derivative `αs / 2π` times
  the Mellin transform of the generator.
  The moment integrand must also be measurable at nearby scales and integrable at the scale itself.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` is the case of the integer
  moments.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`: the moments of a
  solution of the scalar equation of one kernel evolve by the complex moment of that kernel.
  This needs the differentiation hypotheses and the convergence hypotheses of the Mellin identity.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing` is the
  same for the moments of a family of densities, a combination of which solves that equation.
  These statements hold at every log scale of which `T` is a neighbourhood.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector`: when the Mellin transform intertwines
  the generator with a matrix at a log scale of which `T` is a neighbourhood, the vector of moments
  of a solution has as its derivative there `αs / 2π` times that matrix applied to itself.
  This needs the differentiation hypotheses at that scale.
  `IsMomentRegular.hasDerivAt_momentVector` is the case `n ≥ 1`, under `IsMomentRegular`.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`: when the Mellin transform
  intertwines the generator with the matrix of a moment-space system, the moments of a solution
  at all log scales (`T = Set.univ`) solve that system.
  This needs the differentiation hypotheses at every scale.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix`: for the
  flavour-blind matrix of four kernels in normal form that intertwining holds with the
  flavour-blind matrix of their complex moments at `n + 1`, provided that the Mellin transforms of
  the four regular parts and of the densities converge at `n + 1` and the plus-part integrands are
  absolutely integrable there. Under the differentiation hypotheses at every scale, the `n`-th
  moments of a solution then solve the system with that matrix.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`: the `n`-th
  moments, `n ≥ 1`, of a solution of the generator equation of `loKernelMatrix` solve the
  leading-order moment-space system.
  This needs, at every scale, the differentiation hypotheses, the convergence of the Mellin
  transforms of the densities and the absolute integrability of the plus-part integrands.

For the leading-order generator:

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
open EpsilonEridani.QFT.Factorization.Convolution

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

/-! ### The evolution equation of a generator -/

section Equation

variable {ι : Type} [Fintype ι]

/-- The right-hand side of the DGLAP equation in the log scale `τ = log Q²` for the generator of
a matrix `C` of coefficient functionals, acting on a family `f i x Q²`:

`dglapGeneratorRhsLogScale C αs f i x τ = (αs(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)`.

The prefactor follows `dglapRhsLogScale`. -/
noncomputable def dglapGeneratorRhsLogScale (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) (i : ι) (x τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator C (fun j w => f j w (Real.exp τ)) i x

/-- Unfolding lemma for `dglapGeneratorRhsLogScale`, whose body is not exposed. -/
theorem dglapGeneratorRhsLogScale_def (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) (i : ι) (x τ : ℝ) :
    dglapGeneratorRhsLogScale C αs f i x τ =
      αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator C (fun j w => f j w (Real.exp τ)) i x :=
  (rfl)

/-- The DGLAP evolution equation on a set `T` of log scales `τ = log Q²` for the generator of a
matrix `C` of coefficient functionals: for every index `i` and momentum fraction `0 < x ≤ 1`, the
function `s ↦ f i x (exp s)` has derivative `dglapGeneratorRhsLogScale C αs f i x τ` within `T` at
every `τ ∈ T`.

The set is needed because a perturbative coupling need not exist at every scale. The one-loop
coupling of an asymptotically free theory diverges at a finite log scale, the Landau pole, and
evolution with it is evolution on the open half-line above the pole; see
`isOneLoopRGSolution_oneLoopA4LogScale_Ioi`. Evolution at all scales is the case `T = Set.univ`. As
in `IsOneLoopRGSolution`, the derivative is taken within `T`: at an endpoint of an interval, such as
the initial scale, it is one-sided, and where `T` is a neighbourhood of `τ` it is the ordinary
derivative (`IsDGLAPGeneratorLogScaleEquation.hasDerivAt`).

The equation does not depend on the direction of the evolution: that is carried by `C`. At
leading order, for example, the matrix of spacelike kernels evolves densities and its
transpose evolves the fragmentation functions of the partons into one hadron. The equation is
imposed for `0 < x ≤ 1`, the interval on which `CoefficientFunctional.convolve` is the
collinear convolution. -/
def IsDGLAPGeneratorLogScaleEquation (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (T : Set ℝ) (f : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T,
    HasDerivWithinAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) T τ

/-- Characterisation of `IsDGLAPGeneratorLogScaleEquation`, whose body is not exposed. -/
theorem isDGLAPGeneratorLogScaleEquation_iff {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} :
    IsDGLAPGeneratorLogScaleEquation C αs T f ↔ ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T,
      HasDerivWithinAt (fun s => f i x (Real.exp s))
        (dglapGeneratorRhsLogScale C αs f i x τ) T τ :=
  Iff.rfl

/-- A solution of the generator equation on a set of log scales is a solution on every subset. -/
theorem IsDGLAPGeneratorLogScaleEquation.mono {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T T' : Set ℝ} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) (h : T' ⊆ T) :
    IsDGLAPGeneratorLogScaleEquation C αs T' f :=
  fun i x hx τ hτ => (hf i x hx τ (h hτ)).mono h

/-- A solution of the generator equation on a set `T` of log scales has, at every `0 < x ≤ 1` and
every `τ ∈ T`, the right-hand side of the equation as its derivative in the log scale within
`T`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (i : ι) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ T) :
    HasDerivWithinAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) T τ :=
  isDGLAPGeneratorLogScaleEquation_iff.mp hf i x hx τ hτ

/-- A solution of the generator equation on a set of log scales has, at every `0 < x ≤ 1` and every
log scale `τ` of which that set is a neighbourhood, the right-hand side of the equation as its
derivative in the log scale. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (i : ι) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {τ : ℝ} (hT : T ∈ nhds τ) :
    HasDerivAt (fun s => f i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs f i x τ) τ :=
  (hf.hasDerivWithinAt i hx (mem_of_mem_nhds hT)).hasDerivAt hT

/-- The `deriv` form of the generator equation at `0 < x ≤ 1`, at a log scale of which the set of
log scales is a neighbourhood. -/
theorem IsDGLAPGeneratorLogScaleEquation.deriv_eq {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (i : ι) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {τ : ℝ} (hT : T ∈ nhds τ) :
    deriv (fun s => f i x (Real.exp s)) τ = dglapGeneratorRhsLogScale C αs f i x τ :=
  (hf.hasDerivAt i hx hT).deriv

/-- **The difference of two solutions is a solution.** If `f` and `g` solve the generator equation
of the same matrix `C` with the same coupling on a set `T` of log scales, then so does `f - g`,
provided that every entry of `C` is subtractive on the test functions of `f` and `g`, at every
`0 < x ≤ 1` and every log scale in `T`.
Coefficient functionals are not linear on all test functions, because the integrals defining them
need not converge; for the leading-order kernels the condition is supplied by
`loKernelMatrix_apply_mellinTestFunction_sub`. -/
theorem IsDGLAPGeneratorLogScaleEquation.sub {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f g : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs T g)
    (hC : ∀ i j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T,
      C i j (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x -
          Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x) =
        C i j (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x) -
          C i j (Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x)) :
    IsDGLAPGeneratorLogScaleEquation C αs T (f - g) := by
  intro i x hx τ hτ
  convert (hf.hasDerivWithinAt i hx hτ).sub (hg.hasDerivWithinAt i hx hτ) using 1
  simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply,
    CoefficientFunctional.convolve_def, Pi.sub_apply, Convolution.mellinTestFunction_sub]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => hC i j x hx τ hτ)

/-- **The difference of two leading-order solutions is a solution.** If `f` and `g` solve the
generator equation of the leading-order kernels with the same coupling on a set `T` of log scales,
then so does `f - g`, provided that the integral of the plus distribution `[1 / (1 - z)]₊` in the
convolution converges for both families, at every `0 < x ≤ 1` and every log scale in `T`; the
remaining integrals then converge as well. -/
theorem IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix {Flavor : Type} [Fintype Flavor]
    [DecidableEq Flavor] (c : ColorFactors) {αs : RunningCoupling} {T : Set ℝ}
    {f g : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hg : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T g)
    (hfi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (Convolution.mellinTestFunction (fun w => f j w (Real.exp τ)) x z - f j x (Real.exp τ)))
      volume 0 1)
    (hgi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (Convolution.mellinTestFunction (fun w => g j w (Real.exp τ)) x z - g j x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T (f - g) :=
  hf.sub hg fun i j x hx τ hτ =>
    loKernelMatrix_apply_mellinTestFunction_sub c i j hx (hfi j x hx τ hτ) (hgi j x hx τ hτ)

/-- **Non-singlet combinations evolve without gluon mixing, at every momentum fraction.** Let `f`
solve the generator equation of the flavour-blind matrix of four coefficient functionals on a set
`T` of log scales. For a non-singlet `w`, the combination `w ⬝ᵥ f` solves the scalar equation of the
quark-quark entry `qq` alone on `T`, provided that the convolution with `qq` commutes with the
combination, at every `0 < x ≤ 1` and every log scale in `T`. For a kernel in normal form the
condition is supplied by `KernelForm.convolve_pairing_dotProduct`. Nothing is required of the gluon
density or of the other three channels. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector {Flavor : Type}
    [Fintype Flavor] [DecidableEq Flavor] {qq qg gq gg : CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (flavorBlindMatrix qq qg gq gg) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hqq : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T,
      CoefficientFunctional.convolve qq (fun y => w ⬝ᵥ fun s => f s y (Real.exp τ)) x =
        w ⬝ᵥ fun s => CoefficientFunctional.convolve qq (fun y => f s y (Real.exp τ)) x) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => qq) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2 := by
  intro _ x hx τ hτ
  have h := HasDerivWithinAt.fun_sum fun s (_ : s ∈ Finset.univ) =>
    (hf.hasDerivWithinAt s hx hτ).const_mul (w s)
  have hgen := dotProduct_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector qq qg gq gg hw
    (fun s y => f s y (Real.exp τ)) x
  refine h.congr_deriv (Eq.symm ?_)
  rw [dglapGeneratorRhsLogScale_def, dglapGenerator_apply, Finset.univ_unique,
    Finset.sum_singleton, Matrix.of_apply, hqq x hx τ hτ, ← hgen, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [dglapGeneratorRhsLogScale_def]; ring

/-- **Non-singlet combinations evolve with the quark-quark kernel alone.** This is
`IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector` for a quark-quark kernel `P`
in normal form: the combination `w ⬝ᵥ f` solves the scalar equation of `P` on the set `T` of log
scales, provided that at every `0 < x < 1` and every log scale in `T`, for every density with a
non-zero weight, the regular part of `P` is integrable against the test function of the
convolution, and `P` has no plus part or the integral of `[1 / (1 - z)]₊` converges. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pairing
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {P : KernelForm}
    {qg gq gg : CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (flavorBlindMatrix P.pairing qg gq gg) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hreg : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => P.regular z *
      Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z) volume 0 1)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, P.plusCoeff = 0 ∨ IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => P.pairing) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2 :=
  hf.dotProduct_of_mem_nonSingletSector hw fun x hx τ hτ =>
    P.convolve_pairing_dotProduct w _ hx.2 (fun s hs hx1 => hreg s hs x ⟨hx.1, hx1⟩ τ hτ)
      fun s hs hx1 => hplus s hs x ⟨hx.1, hx1⟩ τ hτ

/-- **Non-singlet combinations evolve with `P_qq` alone.** This is
`IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pairing` for the
leading-order quark-quark kernel and arbitrary other channels. The regular part of `P_qq` is
bounded, so the only convergence required is that of the integral of `[1 / (1 - z)]₊`, at every
`0 < x < 1` and every log scale in `T`, for every density with a non-zero weight. The spacelike and
the timelike leading-order kernel matrices are both of this form.

At `x = 1` that integral diverges unless the density vanishes there. Both the equation of `f` and
that of the combination then take it to be zero, the value of a divergent integral in Mathlib, so
at this endpoint the theorem relates two equations with the same convention and does not assert
that the convolution converges. The moments do not depend on the value at the endpoint. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pqq
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {qg gq gg : CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (flavorBlindMatrix (pqq c).pairing qg gq gg) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2 :=
  hf.dotProduct_of_mem_nonSingletSector_of_pairing hw
    (fun s hs x hx τ hτ => intervalIntegrable_pqq_regular_mul c
      (Convolution.intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2.le
        fun _ => hplus s hs x hx τ hτ))
    fun s hs x hx τ hτ => Or.inr (hplus s hs x hx τ hτ)

/-- **Differentiation of the Mellin transform under the integral sign.** Let `f` solve the
generator equation of `C` on a neighbourhood `T` of the log scale `τ`, and let `N` be a complex
index. If the Mellin integrands `x ^ (N - 1) f_i(x, e^s)` are almost everywhere strongly
measurable on `(0, 1]` at every scale `s` near `τ` and integrable at `τ`, and for almost every
`x ∈ (0, 1]` the right-hand side with the weight `x ^ (Re N - 1)` is dominated by an integrable
`bound x`, uniformly for `s` in a ball around `τ`, then the Mellin transform of `f_i` at `N` is
differentiable in the log scale at `τ` with derivative `αs(e^τ) / 2π` times the Mellin transform of
the generator. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ} {i : ι} {τ : ℝ}
    (hT : T ∈ nhds τ)
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) N) τ := by
  -- The equation holds on the part of the ball around `τ` that lies in the interior of `T`.
  have hU : Metric.ball τ ε ∩ interior T ∈ nhds τ :=
    Filter.inter_mem (Metric.ball_mem_nhds τ hε) (interior_mem_nhds.2 hT)
  have hdiff : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ Metric.ball τ ε ∩ interior T,
      HasDerivAt (fun s => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ))
        ((x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)) s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs =>
      (hf.hasDerivAt i hx (mem_interior_iff_mem_nhds.1 hs.2)).ofReal_comp.const_mul _
  have hnorm : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ Metric.ball τ ε ∩ interior T,
      ‖(x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)‖ ≤ bound x := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    exact hx s hs.1
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmeas
    (Convolution.mellinDisConvergent_def.1 hint) (aestronglyMeasurable_of_hasDerivAt hmeas
      (hdiff.mono fun x hx => hx τ (mem_of_mem_nhds hU))) hnorm hb hdiff).2
  rw [← Convolution.mellinDis_const_mul]
  simpa only [Convolution.mellinDis_def, dglapGeneratorRhsLogScale_def] using key

/-- **The moments of a solution are driven by the Mellin transform of the generator.** Let `f` solve
the generator equation of `C` on a neighbourhood `T` of the log scale `τ`. If the moment integrands
`x ^ n f_i(x, e^s)` are almost everywhere strongly measurable on `(0, 1]` at every scale `s` near
`τ` and integrable at `τ`, and for almost every `x ∈ (0, 1]` the moment integrand `x ^ n` times the
right-hand side is dominated by an integrable `bound x`, uniformly for `s` in a ball around `τ`,
then the `n`-th moment `mellinMoment f n i`, as a complex number, has derivative `αs(e^τ) / 2π`
times the Mellin transform of the generator at the index `n + 1`. This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis` at `N = n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ} {i : ι} {τ : ℝ}
    (hT : T ∈ nhds τ)
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => ((PDF.mellinMoment f n i (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) τ := by
  have hre : ((n : ℂ) + 1).re - 1 = n := by simp
  have key := hf.hasDerivAt_mellinDis (N := (n : ℂ) + 1) hT
    (hmeas.mono fun s h => (Complex.continuous_ofReal.comp_aestronglyMeasurable h).congr
      (.of_forall fun x => by simp))
    (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hε hb (by
      filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
      rw [hre, Real.rpow_natCast]
      simpa only [abs_mul, abs_pow, abs_of_pos hx0.1] using hx s hs)
  simpa only [Convolution.mellinDis_eq_mellinMoment] using key

/-- **The moments of a solution of a scalar equation evolve by the moment of its kernel.** Let `f`
solve the scalar generator equation of a kernel `P` in normal form on a neighbourhood of the log
scale `τ`. At an index `n + 1` at which the regular part of `P` converges, and under the domination
of `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` and the absolute convergence of
the plus part at the scale `τ`, the `n`-th moment of `f` has derivative `αs(e^τ) / 2π` times
`P.complexMoment (n + 1)` times the moment itself. The measurability of the moment integrand near
`τ` and its integrability at `τ` are assumed as in that theorem. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing
    {P : KernelForm} {αs : RunningCoupling} {T : Set ℝ} {f : Unit → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => P.pairing) αs T f) {n : ℕ}
    {τ : ℝ} (hT : T ∈ nhds τ) (hP : Convolution.MellinDisConvergent P.regular ((n : ℂ) + 1))
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f () x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f () x (Real.exp τ)) (Ioc 0 1))
    (hplus : P.plusCoeff = 0 ∨ IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f () x (Real.exp τ)) ((n : ℂ) + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => P.pairing) αs f () x s| ≤
        bound x) :
    HasDerivAt (fun s => ((PDF.mellinMoment f n () (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * P.complexMoment ((n : ℂ) + 1) *
        ((PDF.mellinMoment f n () (Real.exp τ) : ℝ) : ℂ)) τ := by
  have h := hf.hasDerivAt_ofReal_mellinMoment hT hmeas hint hε hb hbound
  have hgen : dglapGenerator (Matrix.of fun _ _ : Unit => P.pairing)
      (fun j w => f j w (Real.exp τ)) () =
        CoefficientFunctional.convolve P.pairing fun w => f () w (Real.exp τ) := by
    funext x
    simp [dglapGenerator_apply]
  rwa [hgen, P.mellinDis_convolve_pairing hP
    (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hplus,
    Convolution.mellinDis_eq_mellinMoment, ← mul_assoc] at h

/-- **The moments of a combination that solves a scalar equation evolve by the moment of its
kernel.** Let the combination `w ⬝ᵥ f` of a family of densities solve the scalar generator equation
of a kernel `P` in normal form on a neighbourhood of the log scale `τ`. Under the hypotheses of
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`, and if for every
density with a non-zero weight the moment integrand is integrable at every scale near `τ`, the
combination of the `n`-th moments of `f` has derivative `αs(e^τ) / 2π` times
`P.complexMoment (n + 1)` times itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing
    {P : KernelForm} {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} {w : ι → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => P.pairing) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) {n : ℕ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hP : Convolution.MellinDisConvergent P.regular ((n : ℂ) + 1))
    (hint : ∀ s, w s ≠ 0 → ∀ᶠ σ in nhds τ,
      IntegrableOn (fun x => x ^ n * f s x (Real.exp σ)) (Ioc 0 1))
    (hplus : P.plusCoeff = 0 ∨ IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) ((n : ℂ) + 1))
      (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => P.pairing) αs
        (fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) () x s| ≤ bound x) :
    HasDerivAt (fun σ => ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp σ) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * P.complexMoment ((n : ℂ) + 1) *
        ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp τ) : ℝ) : ℂ)) τ := by
  have hterm : ∀ᶠ σ in nhds τ, ∀ s,
      IntegrableOn (fun x => w s * (x ^ n * f s x (Real.exp σ))) (Ioc 0 1) :=
    Filter.eventually_all.2 fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · exact (hint s hs).mono fun σ h => h.const_mul (w s)
  have hpow (σ x : ℝ) : x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp σ)) =
      ∑ s, w s * (x ^ n * f s x (Real.exp σ)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  have hsum : ∀ᶠ σ in nhds τ,
      IntegrableOn (fun x => x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp σ))) (Ioc 0 1) :=
    hterm.mono fun σ h => by simp only [hpow]; exact integrable_finsetSum _ fun s _ => h s
  -- Near `τ` the combination of the moments is the moment of the combination.
  have hmom : ∀ᶠ σ in nhds τ, (w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp σ)) =
      PDF.mellinMoment (fun _ : Unit => fun x Q2 => w ⬝ᵥ fun s => f s x Q2) n () (Real.exp σ) :=
    hterm.mono fun σ h => by
      simp only [PDF.mellinMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        hpow]
      rw [integral_finsetSum _ fun s _ => h s]
      simp only [integral_const_mul, dotProduct]
  rw [hmom.self_of_nhds]
  exact (hf.hasDerivAt_ofReal_mellinMoment_of_pairing hT hP
    (hsum.mono fun σ h => h.aestronglyMeasurable) hsum.self_of_nhds hplus hε hb hbound
    ).congr_of_eventuallyEq (hmom.mono fun σ h => congrArg Complex.ofReal h)

/-- **The vector of moments of a solution evolves by the matrix of the generator.** Let `f` solve
the generator equation of `C` on a neighbourhood `T` of the log scale `τ`, and let the Mellin
transform at `n + 1` intertwine the generator of `C` with the matrix `γ` at `τ`. Suppose that the
moment integrands `x ^ n f_i(x, e^s)` are almost everywhere strongly measurable on `(0, 1]` at every
scale `s` near `τ` and integrable at `τ`, and that the moment integrand of the right-hand side is
dominated, at almost every `x ∈ (0, 1]`, by an integrable bound uniformly near `τ`. Then the `n`-th
moment vector `momentVector f n` has at `τ` the derivative `αs(e^τ) / 2π` times `γ` applied to
itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hmeas : ∀ i, ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i
  have hA := hf.hasDerivAt_ofReal_mellinMoment hT (hmeas i) (hint i) hε hb hbd
  -- The Mellin transform of the generator is the matrix applied to the moments.
  have hgen := congrFun hC i
  simp only [Convolution.mellinDis_eq_mellinMoment] at hgen
  simpa only [momentVector_apply, Pi.smul_apply, smul_eq_mul, hgen, Matrix.mulVec, dotProduct]
    using hA

/-- The regularity under which the first and higher moments of a family `f` of densities can be
differentiated in the scale under the integral, on the set `T` of log scales, when `f` solves the
evolution equation with the matrix `C` of coefficient functionals. -/
structure IsMomentRegular (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling) (T : Set ℝ)
    (f : ι → ℝ → ℝ → ℝ) : Prop where
  /-- The first-moment integrands are integrable on `(0, 1]`. -/
  integrableOn : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1)
  /-- The first-moment integrand of the right-hand side is dominated by an integrable function,
  locally uniformly in the scales of `T`. -/
  dominated : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε ∩ T,
      |x * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x

/-- For a moment-regular family all the moment integrands with `n ≥ 1` are integrable. -/
theorem IsMomentRegular.integrableOn_pow_mul {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hreg : IsMomentRegular C αs T f) {n : ℕ}
    (hn : 1 ≤ n) (j : ι) {τ : ℝ} (hτ : τ ∈ T) :
    IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := hreg.integrableOn j τ hτ
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at h ⊢
  simpa only [pow_succ, mul_assoc] using h.continuousOn_mul (continuousOn_pow m) isCompact_Icc

/-- **The moments `n ≥ 1` of a moment-regular solution follow the moment equation** at a log scale
`τ` of which `T` is a neighbourhood, with a matrix `γ` with which the Mellin transform at `n + 1`
intertwines the generator at `τ`. -/
theorem IsMomentRegular.hasDerivAt_momentVector {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hreg : IsMomentRegular C αs T f)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ} (hn : 1 ≤ n)
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hγ : (fun i => mellinDis (dglapGenerator C (fun j y => f j y (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => mellinDis (fun y => f j y (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) τ := by
  have hτ := mem_of_mem_nhds hT
  refine hf.hasDerivAt_momentVector hT
    (fun j => Filter.eventually_of_mem hT fun s hs =>
      (hreg.integrableOn_pow_mul hn j hs).aestronglyMeasurable)
    (fun j => hreg.integrableOn_pow_mul hn j hτ) (fun j => ?_) hγ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated j τ hτ
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨min ε δ, lt_min hε hδ, bound, hb, ?_⟩
  filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx01 s hs
  refine le_trans ?_ (hx s ⟨Metric.ball_subset_ball (min_le_left _ _) hs,
    hδT (Metric.ball_subset_ball (min_le_right _ _) hs)⟩)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx01.1.le n), abs_of_pos hx01.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx01.1.le hx01.2 (by lia)) (abs_nonneg _)

/-- **The moments of a solution of the generator equation solve the moment-space system.** Let
`f` solve the generator equation of `C` with running coupling `αs` at all log scales, and let `S` be
a moment-space system with log-scale coupling `τ ↦ αs(e^τ)`. The whole line is needed because
`DglapMomentSystem` and `IsMomentSolution` concern all log scales; on a smaller set of log scales
use `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector`. Suppose that at every log scale
the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the moment integrand of the
right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly
in the scale, and the Mellin transform at `n + 1` intertwines the generator of `C` with `S.gamma n`.
Then the `n`-th moment vector `momentVector f n`, `τ ↦ (mellinMoment f n j (e^τ))_j`, solves `S` at
index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs univ f) {n : ℕ} {S : DglapMomentSystem ι}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      S.gamma n *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolution S n (momentVector f n) := by
  refine isMomentSolution_iff.2 fun i τ => ?_
  rw [momentRhs_eq_smul_mulVec, hα]
  exact hasDerivAt_pi.1 (hf.hasDerivAt_momentVector Filter.univ_mem
    (fun j => .of_forall fun s => (hint j s).aestronglyMeasurable) (fun j => hint j τ)
    (fun j => hbound j τ) (hC τ)) i

/-- **The moments of a solution of a flavour-blind evolution equation solve the moment-space
system of the kernel moments.** Let `f` solve the generator equation of the flavour-blind matrix
of four kernels in normal form with running coupling `αs` at all log scales, and let `S` be a
moment-space system with log-scale coupling `τ ↦ αs(e^τ)` whose matrix at the index `n` is the
flavour-blind matrix of the complex moments of the four kernels at the Mellin index `n + 1`. Suppose
that the Mellin transforms of the four regular parts converge at `n + 1`, and that at every log
scale the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `n + 1` for every entry with a plus part, and the
moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable
bound locally uniformly in the scale. Then the `n`-th moment vector `momentVector f n` solves `S` at
index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs univ f) {n : ℕ}
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (Pqq.complexMoment (n + 1)) (Pqg.complexMoment (n + 1))
      (Pgq.complexMoment (n + 1)) (Pgg.complexMoment (n + 1)))
    (hqq : Convolution.MellinDisConvergent Pqq.regular (n + 1))
    (hqg : Convolution.MellinDisConvergent Pqg.regular (n + 1))
    (hgq : Convolution.MellinDisConvergent Pgq.regular (n + 1))
    (hgg : Convolution.MellinDisConvergent Pgg.regular (n + 1))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolution S n (momentVector f n) := by
  refine hf.isMomentSolution_momentVector hα hint hbound fun τ => ?_
  rw [hS]
  exact funext fun s => mellinDis_dglapGenerator_flavorBlindMatrix s (fun _ => hqq) (fun _ => hqg)
    (fun _ => hgq) (fun _ => hgg)
    (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t τ))
    (fun t => (hplus s t).imp_right fun h => h τ)

/-- **The moments of a solution of the leading-order evolution equation solve the leading-order
moment-space system.** Let `f` solve the generator equation of `loKernelMatrix c` with running
coupling `αs` at all log scales, and let `S` be a moment-space system with log-scale coupling
`τ ↦ αs(e^τ)` whose matrix at the index `n ≥ 1` is `flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)`
at the Mellin index `n + 1`. Under the integrability and domination hypotheses of
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix`, the `n`-th
moment vector `momentVector f n` solves `S` at index `n`. The index `n = 0` is excluded because the
regular parts of `P_gq` and `P_gg` behave as `1 / z` at small `z`, so that their Mellin transforms
diverge at the index one. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs univ f) {n : ℕ} (hn : 1 ≤ n)
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaQG c (n + 1))
      (gammaGQ c (n + 1)) (gammaGG c (n + 1)))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolution S n (momentVector f n) := by
  refine hf.isMomentSolution_momentVector hα hint hbound fun τ => ?_
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN : 1 < ((n : ℂ) + 1).re := by
    simpa using hnReal
  rw [hS]
  exact funext fun s => mellinDis_dglapGenerator_loKernelMatrix c s (by linarith) (fun _ => hN)
    (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t τ))
    (fun t => (hplus s t).imp_right fun h => h τ)

end Equation

end Evolution
end Factorization
end QFT
end EpsilonEridani
