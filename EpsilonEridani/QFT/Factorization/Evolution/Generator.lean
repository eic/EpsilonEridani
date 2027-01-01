/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Matrix
public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricIntegralExtensions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The DGLAP generator and its moment-space form

The right-hand side of the DGLAP system is the operator `A : f ↦ P ⊗ f`, acting on a vector of
densities `f = (f_t)` indexed by the parton species through a matrix `P = (P_st)` of kernels,

  `(A f)_s (x) = ∑_t (P_st ⊗ f_t) (x)`.

The leading-order kernels are distributions, not functions: `P_qq` and `P_gg` carry a plus
distribution `[1 / (1 - z)]₊` and a `δ(1 - z)` term. So the entries of `P` are coefficient
functionals (`EpsilonEridani.QFT.Factorization.CoefficientFunctional`), each acting on a density
by the collinear convolution `CoefficientFunctional.convolve`, and `A f` is the convolution
`convolveKernelMatrix P f` of `EpsilonEridani.QFT.Factorization.Convolution.Matrix`. For integrable
kernels this is the `dglapOperator` of `EpsilonEridani.QFT.Factorization.Evolution.Basic`
(`convolveKernelMatrix_ofRegular_eq_dglapOperator`); for the leading-order kernels it is the
operator that the function-valued `dglapOperator` cannot express.

The Mellin transform intertwines `A` with multiplication by the matrix of kernel moments:

  `M[A f](N) = γ(N) M[f](N)`.

This is the convolution theorem of `KernelForm.mellinDis_convolve_pairing` applied entry by
entry. It turns the integro-differential DGLAP system into the linear ordinary differential
equations of `Evolution/MomentSpace.lean`. That module indexes moments by the power of `z`, so
its index is `N - 1` in the convention of `mellinDis` used here. On `1 < Re N` the Mellin
transform of `loKernelMatrix` is the flavour-blind matrix of the four anomalous dimensions.
When `n_f` is the number of quark flavours, the quark singlet and gluon moments are governed
by `γ^S(N)` (`gammaS`), and each non-singlet combination is governed by `γ_qq(N)`.

The transforms of the densities must converge at the index, and entries carrying a plus part
require absolute convergence of the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` over the unit
square. The latter holds for densities `x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`,
`0 < Re N` and `α < Re N`, by the theorem
`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`
in `CoefficientFunctional`.

## Main definitions

* `loKernelMatrix c`: the leading-order kernel matrix on the parton species, with the per-flavour
  kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind channels.
* `dglapGeneratorRhsLogScale C αs f i x τ`: the right-hand side
  `(α_s(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)` of the evolution equation of the generator of `C`.
* `IsDGLAPGeneratorLogScaleEquation C αs T f`: the family `f` solves the evolution equation of the
  generator of `C` on `0 < x ≤ 1` and on the set `T` of log scales. It is direction-free: the
  spacelike and the timelike evolution differ only in the kernel matrix `C`.

## Main results

* `convolveKernelMatrix_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_convolveKernelMatrix_flavorBlindMatrix`: the flavour-blind matrix of four kernels in
  normal form acts in moment space by the flavour-blind matrix of their complex moments.
  `mellinDisConvergent_convolveKernelMatrix_flavorBlindMatrix` gives convergence.
  `dotProduct_mellinDis_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector`
  gives non-singlet intertwining using only the two channels in the quark and antiquark rows.
* `dotProduct_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector`: at every `x`, a
  non-singlet combination of a flavour-blind generator involves the quark-quark channel alone.
* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector`: a non-singlet combination
  of a solution of a flavour-blind equation solves the scalar equation of the quark-quark entry.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pairing` is the case of
  a quark-quark kernel in normal form, in which only the convergence of its integrals is required.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pqq` is the case of
  `P_qq`, in which only the integral of the plus distribution has to converge.
* `mellinDis_convolveKernelMatrix_loKernelMatrix`: at a complex index with `1 < Re N`,
  `M[A f](N) = γ(N) M[f](N)` for the leading-order anomalous-dimension matrix.
  `mellinDisConvergent_convolveKernelMatrix_loKernelMatrix` gives convergence.
* `singletGluon_mellinDis_convolveKernelMatrix_loKernelMatrix`: when `n_f` is the number of quark
  flavours, the singlet sector evolves by `γ^S(N)`.
* `dotProduct_mellinDis_convolveKernelMatrix_loKernelMatrix_of_mem_nonSingletSector`: each
  non-singlet combination evolves by `γ_qq(N)` on `0 < Re N`.
* `dependsOn_flavorBlindMatrix_pairing`, `flavorBlindMatrix_pairing_apply_smul`,
  `flavorBlindMatrix_pairing_apply_sub`: the entries of the flavour-blind matrix of any four
  kernels in normal form depend only on the test function on `(0, 1]`, are homogeneous, and are
  subtractive where the defining integrals converge.
* `convolveKernelMatrix_flavorBlindMatrix_quark`,
  `convolveKernelMatrix_flavorBlindMatrix_antiquark`,
  `convolveKernelMatrix_flavorBlindMatrix_gluon`: the rows of the generator of any flavour-blind
  matrix.
  `convolveKernelMatrix_loKernelMatrix_quark`, `convolveKernelMatrix_loKernelMatrix_antiquark`,
  `convolveKernelMatrix_loKernelMatrix_gluon`: the rows of the leading-order generator, as
  convolutions with the four kernels.
* `IsDGLAPGeneratorLogScaleEquation.sub`: the difference of two solutions with the same kernels
  and coupling is a solution, where the kernels act linearly; `loKernelMatrix_apply_sub` is that
  linearity for the leading-order kernels, `loKernelMatrix_apply_mellinTestFunction_sub` its form
  for the test functions of two densities, and
  `IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix` the resulting statement for them, in
  which only the integrals of the plus distribution are required to converge.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis`: under a domination of the
  right-hand side, almost everywhere in `x` and locally uniformly in the scale, the Mellin transform
  of a solution on a set `T` of log scales is differentiable within `T`, at a complex index, at
  every scale near which `T` is an interval, with derivative `αs / 2π` times the Mellin transform of
  the generator. At an endpoint of `T` the derivative is one-sided. An interval satisfies this
  condition (`exists_ordConnected_inter_ball`), and so does a union of separated ones.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_ofReal_mellinMoment` is the case of the integer
  moments, and `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis` and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` are the two-sided forms.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`: the moments of a
  solution of the scalar equation of one kernel evolve by the complex moment of that kernel.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing` is the
  same for the moments of a family of densities, a combination of which solves that equation.
  These statements hold at every log scale of which `T` is a neighbourhood.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_mulVec` at a complex index, and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_momentVector` and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector` for the integer moments: when the
  Mellin transform intertwines the generator with a matrix at a log scale, the vector of moments of
  a solution has as its derivative there `αs / 2π` times that matrix applied to itself.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis`: when the Mellin transform at a
  complex index intertwines the generator with a matrix at every log scale of a set `T` that is an
  interval near each of its points, the transforms of a solution on `T` solve on `T` the
  moment-space system of that matrix, endpoints included.
  `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix` and
  `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_loKernelMatrix` are the cases of
  four kernels in normal form and of the leading-order kernels. The same three names with
  `momentVector` in place of `mellinDis` are the cases of the integer moments.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`: when the Mellin transform
  intertwines the generator with the matrix of a moment-space system, the moments of a solution
  at all log scales (`T = Set.univ`) solve that system.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix`: for the
  flavour-blind matrix of four kernels in normal form that intertwining holds with the
  flavour-blind matrix of their complex moments at `n + 1`, so the `n`-th moments of a solution
  solve the system with that matrix.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`: the `n`-th
  moments, `n ≥ 1`, of a solution of the generator equation of `loKernelMatrix` solve the
  leading-order moment-space system.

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

/-- **Integrable kernels.** For a matrix of integrable splitting functions `P_st` at the scale
`Q2`, acting through `CoefficientFunctional.ofRegular`, the generator is the DGLAP operator
`dglapOperator P f` of `EpsilonEridani.QFT.Factorization.Evolution.Basic` at every positive
momentum fraction. -/
theorem convolveKernelMatrix_ofRegular_eq_dglapOperator {Flavor : Type} [Fintype Flavor]
    (P : SplittingKernel Flavor) (f : Particles.Parton.PDF.Pdf Flavor) (Q2 : ℝ) (s : Flavor)
    {x : ℝ} (hx : 0 < x) :
    convolveKernelMatrix (Matrix.of fun s t => CoefficientFunctional.ofRegular fun y => P s t y Q2)
        (fun t z => f t z Q2) s x =
      dglapOperator P f s x Q2 := by
  rw [convolveKernelMatrix_apply, dglapOperator]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.of_apply]
  exact ((Convolution.isCollinearKernel_collinearKernel _).convolveAt_eq_convolve_ofRegular _
    hx).symm

/-! ### The leading-order generator -/

section LeadingOrder

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order splitting-kernel matrix on the parton species: `P_qq` between a quark (or
antiquark) and itself, the per-flavour `P_qg` from the gluon to each quark and antiquark, `P_gq`
from each quark and antiquark to the gluon, `P_gg` from the gluon to itself, and zero between
different quark species. The entry in row `s` and column `t` is the kernel for finding `s` inside
`t`, acting on test functions by `KernelForm.pairing`. -/
noncomputable def loKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing

/-- Unfolding lemma for `loKernelMatrix`, whose body is not exposed. -/
theorem loKernelMatrix_def :
    loKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing :=
  (rfl)

/-- Every entry of the flavour-blind matrix of four kernels in normal form depends only on the
values of the test function on `(0, 1]`. -/
theorem dependsOn_flavorBlindMatrix_pairing (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    DependsOn (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t)
      (Ioc 0 1) :=
  flavorBlindMatrix_induction (p := fun C : CoefficientFunctional => DependsOn C (Ioc 0 1))
    (fun _ _ _ => rfl)
    Pqq.dependsOn_pairing Pqg.dependsOn_pairing Pgq.dependsOn_pairing Pgg.dependsOn_pairing s t

/-- Every entry of the flavour-blind matrix of four kernels in normal form is homogeneous on
arbitrary test functions. -/
@[simp]
theorem flavorBlindMatrix_pairing_apply_smul (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor)
    (a : ℝ) (φ : ℝ → ℝ) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (a • φ) =
      a * flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ :=
  flavorBlindMatrix_induction (p := fun C : CoefficientFunctional => C (a • φ) = a * C φ)
    (mul_zero a).symm
    (Pqq.pairing_apply_smul a φ) (Pqg.pairing_apply_smul a φ)
    (Pgq.pairing_apply_smul a φ) (Pgg.pairing_apply_smul a φ) s t

/-- An entry of the flavour-blind matrix of four kernels in normal form is subtractive on test
functions against which the regular part of that entry is integrable, provided that the entry has no
plus part or the integrands of both test functions against `[1 / (1 - z)]₊` converge. Nothing is
required of the kernels in the other channels. -/
theorem flavorBlindMatrix_pairing_apply_sub {Pqq Pqg Pgq Pgg : KernelForm} (s t : Species Flavor)
    {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z * φ z) volume 0 1)
    (hψ : IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z * ψ z) volume 0 1)
    (hplus : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (φ - ψ) =
      flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ -
        flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t ψ :=
  flavorBlindMatrix_induction₃
    (p := fun (C : CoefficientFunctional) (r : ℝ → ℝ) (a : ℝ) =>
      IntervalIntegrable (fun z => r z * φ z) volume 0 1 →
      IntervalIntegrable (fun z => r z * ψ z) volume 0 1 →
      (a = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) →
      C (φ - ψ) = C φ - C ψ)
    (fun _ _ _ => (sub_zero 0).symm)
    Pqq.pairing_apply_sub Pqg.pairing_apply_sub Pgq.pairing_apply_sub Pgg.pairing_apply_sub s t
    hφ hψ hplus

/-- Every entry of the leading-order kernel matrix depends only on the values of the test function
on `(0, 1]`. -/
theorem dependsOn_loKernelMatrix (s t : Species Flavor) :
    DependsOn (loKernelMatrix c s t) (Ioc 0 1) := by
  rw [loKernelMatrix_def]
  exact dependsOn_flavorBlindMatrix_pairing _ _ _ _ s t

/-- Every entry of the leading-order kernel matrix is homogeneous on arbitrary test functions. -/
@[simp]
theorem loKernelMatrix_apply_smul (s t : Species Flavor) (a : ℝ) (φ : ℝ → ℝ) :
    loKernelMatrix c s t (a • φ) = a * loKernelMatrix c s t φ := by
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_pairing_apply_smul _ _ _ _ s t a φ

/-- An entry of the leading-order kernel matrix is subtractive on test functions `φ` for which
`φ z / z` is integrable on `[0, 1]`, provided that the entry has no plus part, as for `P_qg` and
`P_gq`, or the integrands of both test functions against `[1 / (1 - z)]₊` converge. -/
theorem loKernelMatrix_apply_sub (s t : Species Flavor) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hψ : IntervalIntegrable (fun z => ψ z / z) volume 0 1)
    (hplus : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    loKernelMatrix c s t (φ - ψ) = loKernelMatrix c s t φ - loKernelMatrix c s t ψ := by
  -- The regular part of every channel is integrable against `χ` when `χ z / z` is integrable.
  have hreg {χ : ℝ → ℝ} (hχ : IntervalIntegrable (fun z => χ z / z) volume 0 1) :
      IntervalIntegrable (fun z => flavorBlindMatrix (pqq c).regular (pqg c).regular
        (pgq c).regular (pgg c).regular s t z * χ z) volume 0 1 :=
    flavorBlindMatrix_induction
      (p := fun r : ℝ → ℝ => IntervalIntegrable (fun z => r z * χ z) volume 0 1)
      (by simp) (intervalIntegrable_pqq_regular_mul c hχ.of_div_id)
      (intervalIntegrable_pqg_regular_mul c hχ.of_div_id) (intervalIntegrable_pgq_regular_mul c hχ)
      (intervalIntegrable_pgg_regular_mul c hχ) s t
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_pairing_apply_sub s t (hreg hφ) (hreg hψ) hplus

/-- Every entry of the leading-order kernel matrix is subtractive on the test functions at
`0 < x ≤ 1` of two densities for which the integral of the plus distribution `[1 / (1 - z)]₊` in
the convolution converges; the remaining integrals then converge as well. -/
theorem loKernelMatrix_apply_mellinTestFunction_sub (s t : Species Flavor) {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction f x z - f x)) volume 0 1)
    (hg : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction g x z - g x)) volume 0 1) :
    loKernelMatrix c s t
        (Convolution.mellinTestFunction f x - Convolution.mellinTestFunction g x) =
      loKernelMatrix c s t (Convolution.mellinTestFunction f x) -
        loKernelMatrix c s t (Convolution.mellinTestFunction g x) := by
  rw [← Convolution.mellinTestFunction_one f hx.2] at hf
  rw [← Convolution.mellinTestFunction_one g hx.2] at hg
  exact loKernelMatrix_apply_sub c s t
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hf))
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hg)) (Or.inr ⟨hf, hg⟩)

section Rows

variable [Fintype Flavor] (Cqq Cqg Cgq Cgg : CoefficientFunctional)

/-- The quark row of the generator of a flavour-blind matrix: a quark is found in the same quark
through the first functional and in the gluon through the second. -/
@[simp]
theorem convolveKernelMatrix_flavorBlindMatrix_quark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    convolveKernelMatrix (flavorBlindMatrix Cqq Cqg Cgq Cgg) f (quark q) x =
      CoefficientFunctional.convolve Cqq (f (quark q)) x +
        CoefficientFunctional.convolve Cqg (f gluon) x := by
  rw [convolveKernelMatrix_apply, Species.sum_univ, Finset.sum_eq_single q] <;>
    simp +contextual [eq_comm]

/-- The antiquark row of the generator of a flavour-blind matrix, with the same functionals as the
quark row. -/
@[simp]
theorem convolveKernelMatrix_flavorBlindMatrix_antiquark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    convolveKernelMatrix (flavorBlindMatrix Cqq Cqg Cgq Cgg) f (antiquark q) x =
      CoefficientFunctional.convolve Cqq (f (antiquark q)) x +
        CoefficientFunctional.convolve Cqg (f gluon) x := by
  rw [convolveKernelMatrix_apply, Species.sum_univ, Finset.sum_eq_zero fun p _ => by simp, zero_add,
    Finset.sum_eq_single q] <;>
    simp +contextual [eq_comm]

/-- The gluon row of the generator of a flavour-blind matrix: a gluon is found in every quark and
antiquark through the third functional and in the gluon through the fourth. -/
@[simp]
theorem convolveKernelMatrix_flavorBlindMatrix_gluon (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    convolveKernelMatrix (flavorBlindMatrix Cqq Cqg Cgq Cgg) f gluon x =
      ∑ q, CoefficientFunctional.convolve Cgq (f (quark q)) x +
        ∑ q, CoefficientFunctional.convolve Cgq (f (antiquark q)) x +
        CoefficientFunctional.convolve Cgg (f gluon) x := by
  simp [convolveKernelMatrix_apply, Species.sum_univ]

/-- The quark row of the leading-order generator: a quark is found in the same quark through
`P_qq` and in the gluon through `P_qg`. -/
@[simp]
theorem convolveKernelMatrix_loKernelMatrix_quark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    convolveKernelMatrix (loKernelMatrix c) f (quark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (quark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, convolveKernelMatrix_flavorBlindMatrix_quark]

/-- The antiquark row of the leading-order generator, with the same kernels as the quark row. -/
@[simp]
theorem convolveKernelMatrix_loKernelMatrix_antiquark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    convolveKernelMatrix (loKernelMatrix c) f (antiquark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, convolveKernelMatrix_flavorBlindMatrix_antiquark]

/-- The gluon row of the leading-order generator: a gluon is found in every quark and antiquark
through `P_gq` and in the gluon through `P_gg`. -/
@[simp]
theorem convolveKernelMatrix_loKernelMatrix_gluon (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    convolveKernelMatrix (loKernelMatrix c) f gluon x =
      ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (quark q)) x +
        ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pgg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, convolveKernelMatrix_flavorBlindMatrix_gluon]

end Rows

/-- Every entry of the flavour-blind matrix of four kernels in normal form convolves with a
density into one with a convergent Mellin transform at an index `N` at which the regular parts and
the density converge, provided that the entry has no plus part or the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`. -/
private theorem mellinDisConvergent_convolve_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) (s t : Species Flavor)
    (hint : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) (f t)) N :=
  flavorBlindMatrix_induction₂
    (p := fun (C : CoefficientFunctional) (a : ℝ) => a = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1) →
        Convolution.MellinDisConvergent (CoefficientFunctional.convolve C (f t)) N)
    (fun _ => CoefficientFunctional.mellinDisConvergent_convolve_zero (f t) N)
    (Pqq.mellinDisConvergent_convolve_pairing hqq (hf t))
    (Pqg.mellinDisConvergent_convolve_pairing hqg (hf t))
    (Pgq.mellinDisConvergent_convolve_pairing hgq (hf t))
    (Pgg.mellinDisConvergent_convolve_pairing hgg (hf t)) s t hint

/-- The convolution theorem for every entry of the flavour-blind matrix of four kernels in normal
form, at a complex index `N` at which the regular parts and the density converge, provided that the
entry has no plus part or the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at
`N`: the moment matrix is the flavour-blind matrix of the kernel moments. -/
private theorem mellinDis_convolve_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) (s t : Species Flavor)
    (hint : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis (CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) (f t)) N =
      flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
        (Pgq.complexMoment N) (Pgg.complexMoment N) s t *
        Convolution.mellinDis (f t) N :=
  flavorBlindMatrix_induction₃
    (p := fun (C : CoefficientFunctional) (a : ℝ) (m : ℂ) => a = 0 ∨ IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
      (Ioc 0 1 ×ˢ Ioc 0 1) →
        Convolution.mellinDis (CoefficientFunctional.convolve C (f t)) N =
          m * Convolution.mellinDis (f t) N)
    (fun _ => by rw [CoefficientFunctional.mellinDis_convolve_zero, zero_mul])
    (Pqq.mellinDis_convolve_pairing hqq (hf t))
    (Pqg.mellinDis_convolve_pairing hqg (hf t))
    (Pgq.mellinDis_convolve_pairing hgq (hf t))
    (Pgg.mellinDis_convolve_pairing hgg (hf t)) s t hint

variable [Fintype Flavor]

/-- **Non-singlet combinations of a flavour-blind generator see the quark-quark channel alone.**
For a non-singlet `w` and any four coefficient functionals, the combination `w ⬝ᵥ (A f)(x)` of the
generator is the same combination of the convolutions `qq ⊗ f_s`: the gluon density drops out
before any integral is evaluated, so no convergence is needed. -/
theorem dotProduct_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector
    (qq qg gq gg : CoefficientFunctional) {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    (w ⬝ᵥ fun s => convolveKernelMatrix (flavorBlindMatrix qq qg gq gg) f s x) =
      w ⬝ᵥ fun s => CoefficientFunctional.convolve qq (f s) x := by
  obtain ⟨hs, hg⟩ := mem_nonSingletSector.1 hw
  -- Each quark and antiquark row is the diagonal term plus the common gluon term `qg ⊗ f_g`.
  have hrow (s : Species Flavor) :
      w s * convolveKernelMatrix (flavorBlindMatrix qq qg gq gg) f s x =
        w s * CoefficientFunctional.convolve qq (f s) x +
          singletVector s * w s * CoefficientFunctional.convolve qg (f gluon) x := by
    cases s <;> simp [hg, mul_add]
  have hsum : ∑ s, singletVector s * w s = 0 := (singletVector_dotProduct w).trans hs
  simp only [dotProduct, hrow, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]

/-- For four kernels in normal form whose regular parts converge at an index `N`, if the
transforms of the densities converge at `N` and, for every entry with a plus part, the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`, then every component of the
generator of their flavour-blind matrix has a convergent Mellin transform at `N`. -/
theorem mellinDisConvergent_convolveKernelMatrix_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent
      (convolveKernelMatrix
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s) N :=
  mellinDisConvergent_convolveKernelMatrix s
    fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t)

/-- The Mellin transform of a flavour-blind generator acts by the matrix of complex kernel
moments. The regular parts and density transforms must converge at `N`, and the Mellin integrand
of `[1 / (1 - z)]₊ ⊗ f_t` must converge absolutely for every entry with a plus part. -/
theorem mellinDis_convolveKernelMatrix_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis
        (convolveKernelMatrix
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
        N) =
      flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
        (Pgq.complexMoment N) (Pgg.complexMoment N) *ᵥ
        fun t => Convolution.mellinDis (f t) N :=
  funext fun s => mellinDis_convolveKernelMatrix s
    (fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))
    (fun t => mellinDis_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))

/-- The generator on a quark or antiquark row is intertwined by the complex kernel moments
when the regular parts of the two channels in that row converge and the plus-part integrability
condition holds on that row. -/
private theorem mellinDis_convolveKernelMatrix_flavorBlindMatrix_apply_of_ne_gluon
    {Pqq Pqg Pgq Pgg : KernelForm} {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) {s : Species Flavor} (hs : s ≠ gluon)
    (hint : ∀ t, flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis
        (convolveKernelMatrix
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s) N =
      (flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
        (Pgq.complexMoment N) (Pgg.complexMoment N) *ᵥ
        fun t => Convolution.mellinDis (f t) N) s := by
  have hint' (t : Species Flavor) := hint t
  simp only [flavorBlindMatrix_apply_of_ne_gluon _ _ Pgq.plusCoeff Pgg.plusCoeff
    Pqq.plusCoeff Pqq.plusCoeff hs] at hint'
  apply mellinDis_convolveKernelMatrix s
  · intro t
    rw [flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ Pqq.pairing Pqq.pairing hs t]
    exact mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hqq hqq hf s t (hint' t)
  · intro t
    rw [flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ Pqq.pairing Pqq.pairing hs t,
      flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ (Pqq.complexMoment N) (Pqq.complexMoment N) hs t]
    exact mellinDis_convolve_flavorBlindMatrix hqq hqg hqq hqq hf s t (hint' t)

/-- Non-singlet combinations of the generator moments for flavour-blind kernels are the
corresponding density moments multiplied by the complex moment of `Pqq`. The regular parts of
`Pqq` and `Pqg` and the density transforms must converge at `N`. The Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` must converge absolutely for entries with a plus part in the quark and
antiquark rows. -/
theorem dotProduct_mellinDis_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector
    {Pqq Pqg Pgq Pgg : KernelForm} {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector)
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s, s ≠ gluon → ∀ t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (w ⬝ᵥ fun s => Convolution.mellinDis
        (convolveKernelMatrix
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
        N) =
      Pqq.complexMoment N * (w ⬝ᵥ fun t => Convolution.mellinDis (f t) N) := by
  let m : Matrix (Species Flavor) (Species Flavor) ℂ :=
    flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
      (Pgq.complexMoment N) (Pgg.complexMoment N)
  calc
    _ = w ⬝ᵥ (m *ᵥ fun t => Convolution.mellinDis (f t) N) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s = gluon
      · subst s
        simp [(mem_nonSingletSector.1 hw).2]
      · exact congrArg (w s * ·)
          (mellinDis_convolveKernelMatrix_flavorBlindMatrix_apply_of_ne_gluon hqq hqg hf hs
            (hint s hs))
    _ = _ := dotProduct_flavorBlindMatrix_mulVec_of_mem_nonSingletSector _ _ _ _ hw _

/-- At an index `N` with `1 < Re N`, at which the transforms of the densities converge and the
Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t` converge absolutely for entries with a plus part,
every component of the leading-order generator `A f` has a convergent Mellin transform. -/
theorem mellinDisConvergent_convolveKernelMatrix_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent (convolveKernelMatrix (loKernelMatrix c) f s) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loKernelMatrix_def]
  exact mellinDisConvergent_convolveKernelMatrix_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pqg_regular c hN0)
    (mellinDisConvergent_pgq_regular c hN) (mellinDisConvergent_pgg_regular c hN) hf hint s

/-- The moment transform intertwines the leading-order generator with the anomalous-dimension
matrix at every index with `1 < Re N` where the density transforms converge and, for each entry
with a nonzero plus coefficient, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` is absolutely
integrable on the unit square. -/
theorem mellinDis_convolveKernelMatrix_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (convolveKernelMatrix (loKernelMatrix c) f s) N) =
      flavorBlindMatrix (gammaQQ c N) (gammaQG c N) (gammaGQ c N) (gammaGG c N) *ᵥ
        fun t => Convolution.mellinDis (f t) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loKernelMatrix_def, gammaQQ_eq_complexMoment c hN0, gammaQG_eq_complexMoment c hN0,
    gammaGQ_eq_complexMoment c hN, gammaGG_eq_complexMoment c hN]
  exact mellinDis_convolveKernelMatrix_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pqg_regular c hN0)
    (mellinDisConvergent_pgq_regular c hN) (mellinDisConvergent_pgg_regular c hN) hf hint

/-- When `n_f` matches the number of quark flavours, the quark singlet and gluon moments of
`A f` are the action of `γ^S(N)` on those of `f`, for `1 < Re N` under the density convergence
and plus-part integrability hypotheses of `mellinDis_convolveKernelMatrix_loKernelMatrix`. -/
theorem singletGluon_mellinDis_convolveKernelMatrix_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {f : Species Flavor → ℝ → ℝ} {N : ℂ} (hN : 1 < N.re)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    singletGluon (fun s => Convolution.mellinDis (convolveKernelMatrix (loKernelMatrix c) f s) N) =
      gammaS c N *ᵥ singletGluon fun t => Convolution.mellinDis (f t) N := by
  rw [mellinDis_convolveKernelMatrix_loKernelMatrix c hN hf hint,
    singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf]

/-- For `0 < Re N`, non-singlet combinations of the leading-order generator moments are the
corresponding combinations of the density moments times `γ_qq(N)`. The density transforms must
converge, and the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` must be absolutely integrable for
entries with a nonzero plus coefficient in the quark and antiquark rows. -/
theorem dotProduct_mellinDis_convolveKernelMatrix_loKernelMatrix_of_mem_nonSingletSector
    {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector) {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 0 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s, s ≠ gluon → ∀ t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (w ⬝ᵥ fun s => Convolution.mellinDis (convolveKernelMatrix (loKernelMatrix c) f s) N) =
      gammaQQ c N * (w ⬝ᵥ fun t => Convolution.mellinDis (f t) N) := by
  rw [loKernelMatrix_def, gammaQQ_eq_complexMoment c hN]
  exact dotProduct_mellinDis_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector hw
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
  αs (Real.exp τ) / (2 * Real.pi) * convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i x

/-- Unfolding lemma for `dglapGeneratorRhsLogScale`, whose body is not exposed. -/
theorem dglapGeneratorRhsLogScale_def (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (f : ι → ℝ → ℝ → ℝ) (i : ι) (x τ : ℝ) :
    dglapGeneratorRhsLogScale C αs f i x τ =
      αs (Real.exp τ) / (2 * Real.pi) *
        convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i x :=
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
  simp only [dglapGeneratorRhsLogScale_def, convolveKernelMatrix_apply,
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
  have hgen := dotProduct_convolveKernelMatrix_flavorBlindMatrix_of_mem_nonSingletSector
    qq qg gq gg hw (fun s y => f s y (Real.exp τ)) x
  refine h.congr_deriv (Eq.symm ?_)
  rw [dglapGeneratorRhsLogScale_def, convolveKernelMatrix_apply, Finset.univ_unique,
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
    (fun s hs x hx τ hτ => intervalIntegrable_pqq_regular_mul c <|
      intervalIntegrable_of_plusOneMinus_integrand <| by
        simpa only [Convolution.mellinTestFunction_one _ hx.2.le] using hplus s hs x hx τ hτ)
    fun s hs x hx τ hτ => Or.inr (hplus s hs x hx τ hτ)

/-- An interval of log scales, stated as an order-connected set, is an interval near each of its
points, as the moment reductions below require. -/
theorem exists_ordConnected_inter_ball {T : Set ℝ} (hT : T.OrdConnected) (τ : ℝ) :
    ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected :=
  ⟨1, one_pos, hT.inter (convex_ball τ 1).ordConnected⟩

/-- **Differentiation of the Mellin transform under the integral sign, within a set.** Let `f` solve
the generator equation of `C` on a set `T` of log scales, let `τ ∈ T` be a scale near which `T` is
an interval, stated as order-connectedness of its intersection with a ball, and let `N` be a complex
index. If the Mellin integrands `x ^ (N - 1) f_i(x, e^s)` are almost everywhere strongly measurable
on `(0, 1]` at every scale `s ∈ T` near `τ` and integrable at `τ`, and for almost every `x ∈ (0, 1]`
the right-hand side with the weight `x ^ (Re N - 1)` is dominated by an integrable `bound x`,
uniformly for `s ∈ T` in a ball around `τ`, then the Mellin transform of `f_i` at `N` has within `T`
the derivative `αs(e^τ) / 2π` times the Mellin transform of the generator at `τ`. At an endpoint of
`T`, such as the matching scale of a flavour threshold, the derivative is one-sided and nothing is
assumed on the other side. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ} {i : ι} {τ : ℝ}
    (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
      x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivWithinAt (fun s => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) N) T τ := by
  -- On the smaller of the two balls `T` is an interval and the right-hand side is dominated.
  obtain ⟨δ, hδ, hTδ⟩ := hT
  have hconv : Convex ℝ (T ∩ Metric.ball τ (min δ ε)) := by
    have h : T ∩ Metric.ball τ (min δ ε) = T ∩ Metric.ball τ δ ∩ Metric.ball τ ε := by
      ext s
      simp only [mem_inter_iff, Metric.mem_ball, lt_min_iff, and_assoc]
    exact h ▸ (hTδ.inter (convex_ball τ ε).ordConnected).convex
  have hdiff : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ T ∩ Metric.ball τ (min δ ε),
      HasDerivWithinAt (fun s => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ))
        ((x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)) T s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs =>
      ((hf.hasDerivWithinAt i hx hs.1).ofReal_comp).const_mul _
  have hnorm : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ T ∩ Metric.ball τ (min δ ε),
      ‖(x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)‖ ≤ bound x := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    exact hx s ⟨hs.1, Metric.ball_subset_ball (min_le_right δ ε) hs.2⟩
  rw [← Convolution.mellinDis_const_mul]
  simpa only [Convolution.mellinDis_def, dglapGeneratorRhsLogScale_def] using
    hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le (lt_min hδ hε) hconv hτ hmeas
      (Convolution.mellinDisConvergent_def.1 hint) hnorm hb hdiff

/-- **Differentiation of the Mellin transform under the integral sign.** This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` at a log scale `τ` of which the set
`T` is a neighbourhood: the Mellin transform of `f_i` at `N` is differentiable in the log scale at
`τ` with derivative `αs(e^τ) / 2π` times the Mellin transform of the generator. -/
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
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) N) τ := by
  -- `T` contains a ball around `τ`, which is an interval.
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
  exact (hf.hasDerivWithinAt_mellinDis
    ⟨δ, hδ, by rw [inter_eq_right.2 hball]; exact (convex_ball τ δ).ordConnected⟩
    (mem_of_mem_nhds hT) (hmeas.filter_mono nhdsWithin_le_nhds) hint hε hb
    (hbound.mono fun x hx s hs => hx s hs.2)).hasDerivAt hT

/-- **The moments of a solution are driven by the Mellin transform of the generator, within a
set.** Let `f` solve the generator equation of `C` on a set `T` of log scales, and let `τ ∈ T` be a
scale near which `T` is an interval. If the moment integrands `x ^ n f_i(x, e^s)` are almost
everywhere strongly measurable on `(0, 1]` at every scale `s ∈ T` near `τ` and integrable at `τ`,
and for almost every `x ∈ (0, 1]` the moment integrand `x ^ n` times the right-hand side is
dominated by an integrable `bound x`, uniformly for `s ∈ T` in a ball around `τ`, then the `n`-th
moment `mellinMoment f n i`, as a complex number, has within `T` the derivative `αs(e^τ) / 2π` times
the Mellin transform of the generator at the index `n + 1`. This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` at `N = n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_ofReal_mellinMoment
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ} {i : ι} {τ : ℝ}
    (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivWithinAt (fun s => ((PDF.mellinMoment f n i (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) T τ := by
  simpa only [Convolution.mellinDis_eq_mellinMoment] using
    hf.hasDerivWithinAt_mellinDis (N := (n : ℂ) + 1) hT hτ
      (hmeas.mono fun _ => Convolution.aestronglyMeasurable_cpow_natCast_add_one_mul_iff.mpr)
      (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hε hb
      (Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff.mpr hbound)

/-- **The moments of a solution are driven by the Mellin transform of the generator.** This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis` at `N = n + 1`, for a log scale `τ` of which
the set `T` is a neighbourhood: the `n`-th moment `mellinMoment f n i`, as a complex number, has at
`τ` the derivative `αs(e^τ) / 2π` times the Mellin transform of the generator at the index
`n + 1`. -/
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
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) τ := by
  simpa only [Convolution.mellinDis_eq_mellinMoment] using
    hf.hasDerivAt_mellinDis (N := (n : ℂ) + 1) hT
      (hmeas.mono fun _ => Convolution.aestronglyMeasurable_cpow_natCast_add_one_mul_iff.mpr)
      (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hε hb
      (Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff.mpr hbound)

/-- **The moments of a solution of a scalar equation evolve by the moment of its kernel.** Let `f`
solve the scalar generator equation of a kernel `P` in normal form on a neighbourhood of the log
scale `τ`. At an index `n + 1` at which the regular part of `P` converges, and under the domination
of `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` and the absolute convergence of
the plus part at the scale `τ`, the `n`-th moment of `f` has derivative `αs(e^τ) / 2π` times
`P.complexMoment (n + 1)` times the moment itself. -/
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
  have hgen : convolveKernelMatrix (Matrix.of fun _ _ : Unit => P.pairing)
      (fun j w => f j w (Real.exp τ)) () =
        CoefficientFunctional.convolve P.pairing fun w => f () w (Real.exp τ) := by
    funext x
    simp [convolveKernelMatrix_apply]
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

/-- **The vector of Mellin transforms of a solution evolves by the matrix of the generator, within
a set.** Let `f` solve the generator equation of `C` on a set `T` of log scales that is an interval
near `τ ∈ T`, and let the Mellin transform at the complex index `N` intertwine the
generator of `C` with the matrix `γ` at `τ`. Under the measurability, convergence and domination
hypotheses of `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` for every component, the
vector of the Mellin transforms at `N` has at `τ` within `T` the derivative `αs(e^τ) / 2π` times `γ`
applied to itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_mulVec
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ i, ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N)
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) N) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) N) :
    HasDerivWithinAt (fun s i => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) •
        (γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N)) T τ := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i
  simpa only [← hC, Pi.smul_apply, smul_eq_mul] using
    hf.hasDerivWithinAt_mellinDis hT hτ (hmeas i) (hint i) hε hb hbd

/-- **The vector of moments of a solution evolves by the matrix of the generator, within a
set.** Let `f` solve the generator equation of `C` on a set `T` of log scales that is an interval
near `τ ∈ T`, and let the Mellin transform at `n + 1` intertwine the generator of `C` with the
matrix `γ` at `τ`. Suppose that the moment integrands `x ^ n f_i(x, e^s)` are almost
everywhere strongly measurable on `(0, 1]` at every scale `s ∈ T` near `τ` and integrable at `τ`,
and that the moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by
an integrable bound uniformly for `s ∈ T` near `τ`. Then the `n`-th moment vector `momentVector f n`
has at `τ` within `T` the derivative `αs(e^τ) / 2π` times `γ` applied to itself. This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_mulVec` at `N = n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ i, ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x => x ^ n * f i x (Real.exp s)) (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivWithinAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) T τ := by
  simpa only [momentVector_eq_mellinDis] using
    hf.hasDerivWithinAt_mellinDis_mulVec hT hτ
      (fun i => (hmeas i).mono fun _ =>
        Convolution.aestronglyMeasurable_cpow_natCast_add_one_mul_iff.mpr)
      (fun i => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint i))
      (fun i => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i) hC

/-- **The vector of moments of a solution evolves by the matrix of the generator.** This assembles
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` over the components, at a log
scale `τ` of which the set `T` is a neighbourhood: the `n`-th moment vector `momentVector f n` has
at `τ` the derivative `αs(e^τ) / 2π` times `γ` applied to itself. -/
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
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) τ := by
  simp only [momentVector_eq_mellinDis, ← hC]
  refine hasDerivAt_pi.2 fun i => ?_
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i
  simpa only [Pi.smul_apply, smul_eq_mul, Convolution.mellinDis_eq_mellinMoment] using
    hf.hasDerivAt_ofReal_mellinMoment hT (hmeas i) (hint i) hε hb hbd

/-- **The Mellin transforms of a solution of the generator equation on a set of log scales solve the
moment-space system there.** Let `f` solve the generator equation of `C` with running coupling `αs`
on a set `T` of log scales that is an interval near each of its points, as an interval is
(`exists_ordConnected_inter_ball`), and let `N` be a complex index. Suppose that at every log scale
in `T` the Mellin transforms of the densities converge at `N`, the right-hand side with the weight
`x ^ (Re N - 1)` is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally
uniformly in the scale within `T`, and the Mellin transform at `N` intertwines the generator of `C`
with the matrix `γ`. Then the vector of the transforms at `N` solves on `T` the linear system with
matrix `γ` and log-scale coupling `τ ↦ αs(e^τ)`. This is the form needed along a contour of complex
indices, as for the inverse Mellin transform. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ} {γ : Matrix ι ι ℂ}
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ ∈ T, (fun i => Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) N) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) N) :
    IsMomentSolutionOn γ (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  isMomentSolutionOn_iff.2 fun τ hτ => hf.hasDerivWithinAt_mellinDis_mulVec (hT τ hτ) hτ
    (fun j => eventually_mem_nhdsWithin.mono fun s hs =>
      (Convolution.mellinDisConvergent_def.1 (hint j s hs)).aestronglyMeasurable)
    (fun j => hint j τ hτ) (fun i => hbound i τ hτ) (hC τ hτ)

/-- **The moments of a solution of the generator equation on a set of log scales solve the
moment-space system there.** Let `f` solve the generator equation of `C` with running coupling `αs`
on a set `T` of log scales that is an interval near each of its points. Suppose that at every log
scale in `T` the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the moment integrand
of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally
uniformly in the scale within `T`, and the Mellin transform at `n + 1` intertwines the generator of
`C` with the matrix `γ`. Then the `n`-th moment vector `momentVector f n` solves on `T` the linear
system with matrix `γ` and log-scale coupling `τ ↦ αs(e^τ)`. An endpoint of `T` is included: for
densities that evolve on one side of a flavour threshold this gives the one-sided equation at the
matching scale that the results on evolution across the threshold assume. This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis` at `N = n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected)
    {n : ℕ} {γ : Matrix ι ι ℂ}
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ ∈ T, (fun i => Convolution.mellinDis
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolutionOn γ (fun τ => αs (Real.exp τ)) T (momentVector f n) := by
  simpa only [momentVector_eq_mellinDis] using hf.isMomentSolutionOn_mellinDis hT
    (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ))
    (fun i τ hτ => by
      simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ) hC

/-- **The moments of a solution of the generator equation solve the moment-space system.** Let
`f` solve the generator equation of `C` with running coupling `αs` at all log scales, and let `S` be
a moment-space system with log-scale coupling `τ ↦ αs(e^τ)`. The whole line is needed because
`DglapMomentSystem` and `IsMomentSolution` concern all log scales; on a smaller set of log scales
use `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector`. Suppose that at every log
scale the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the moment integrand of the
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
        (convolveKernelMatrix C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      S.gamma n *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolution S n (momentVector f n) := by
  rw [isMomentSolution_iff_isMomentSolutionOn, hα]
  exact hf.isMomentSolutionOn_momentVector
    (fun τ _ => exists_ordConnected_inter_ball ordConnected_univ τ) (fun j τ _ => hint j τ)
    (fun i τ _ => by simpa only [univ_inter] using hbound i τ) fun τ _ => hC τ

/-- **The Mellin transforms of a solution of a flavour-blind evolution equation on a set of log
scales solve there the moment-space system of the kernel moments.** Let `f` solve the generator
equation of the flavour-blind matrix of four kernels in normal form with running coupling `αs` on a
set `T` of log scales that is an interval near each of its points, and let `N` be a complex index.
Suppose that the Mellin transforms of the four regular parts converge at `N`, and that at every log
scale in `T` the transforms of the densities converge at `N`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N` for every entry with a plus part, and the
right-hand side with the weight `x ^ (Re N - 1)` is dominated, at almost every `x ∈ (0, 1]`, by an
integrable bound locally uniformly in the scale within `T`. Then the vector of the transforms at `N`
solves on `T` the linear system whose matrix is the flavour-blind matrix of the complex moments of
the four kernels at `N`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) N) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
      (Pgq.complexMoment N) (Pgg.complexMoment N)) (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  hf.isMomentSolutionOn_mellinDis hT hint hbound fun τ hτ =>
    mellinDis_convolveKernelMatrix_flavorBlindMatrix hqq hqg hgq hgg (fun t => hint t τ hτ)
      (fun s t => (hplus s t).imp_right fun h => h τ hτ)

/-- **The moments of a solution of a flavour-blind evolution equation on a set of log scales solve
there the moment-space system of the kernel moments.** This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix` at `N = n + 1`,
with the convergence and domination hypotheses stated for the moment integrands `x ^ n f_j(x)`: the
`n`-th moment vector `momentVector f n` solves on `T` the linear system whose matrix is the
flavour-blind matrix of the complex moments of the four kernels at the Mellin index `n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {n : ℕ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular (n + 1))
    (hqg : Convolution.MellinDisConvergent Pqg.regular (n + 1))
    (hgq : Convolution.MellinDisConvergent Pgq.regular (n + 1))
    (hgg : Convolution.MellinDisConvergent Pgg.regular (n + 1))
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (Pqq.complexMoment (n + 1)) (Pqg.complexMoment (n + 1))
      (Pgq.complexMoment (n + 1)) (Pgg.complexMoment (n + 1))) (fun τ => αs (Real.exp τ)) T
      (momentVector f n) := by
  simpa only [momentVector_eq_mellinDis] using
    hf.isMomentSolutionOn_mellinDis_flavorBlindMatrix hT hqq hqg hgq hgg
      (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ)) hplus
      fun i τ hτ => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ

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
  rw [isMomentSolution_iff_isMomentSolutionOn, hS, hα]
  exact hf.isMomentSolutionOn_momentVector_flavorBlindMatrix
    (fun τ _ => exists_ordConnected_inter_ball ordConnected_univ τ) hqq hqg hgq hgg
    (fun j τ _ => hint j τ) (fun s t => (hplus s t).imp_right fun h τ _ => h τ)
    fun i τ _ => by simpa only [univ_inter] using hbound i τ

/-- **The Mellin transforms of a solution of the leading-order evolution equation on a set of log
scales solve there the leading-order moment-space system.** Let `f` solve the generator equation of
`loKernelMatrix c` with running coupling `αs` on a set `T` of log scales that is an interval near
each of its points, and let `1 < Re N`. Under the convergence and domination hypotheses of
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix`, the vector of the
transforms at `N` solves on `T` the linear system with matrix
`flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)` at `N`. The coupling need not exist outside `T`, so
this covers evolution above a Landau pole and on one side of a flavour threshold, the matching scale
included. At small `z` the regular parts of `P_gq` and `P_gg` behave as `2 C_F / z` and `2 C_A / z`,
so for `Re N ≤ 1` the Mellin transform of the first diverges if `C_F ≠ 0` and that of the second if
`C_A ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ}
    (hN : 1 < N.re)
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) N) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (gammaQQ c N) (gammaQG c N) (gammaGQ c N) (gammaGG c N))
      (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  hf.isMomentSolutionOn_mellinDis hT hint hbound fun τ hτ =>
    mellinDis_convolveKernelMatrix_loKernelMatrix c hN (fun t => hint t τ hτ)
      (fun s t => (hplus s t).imp_right fun h => h τ hτ)

/-- **The moments of a solution of the leading-order evolution equation on a set of log scales solve
there the leading-order moment-space system.** This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_loKernelMatrix` at `N = n + 1` with
`n ≥ 1`: the `n`-th moment vector `momentVector f n` solves on `T` the linear system with matrix
`flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)` at the Mellin index `n + 1`. The index `n = 0` is
excluded because the Mellin transform of the regular part of `P_gq` diverges at the index one if
`C_F ≠ 0`, and that of `P_gg` if `C_A ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {n : ℕ}
    (hn : 1 ≤ n)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (gammaQQ c (n + 1)) (gammaQG c (n + 1))
      (gammaGQ c (n + 1)) (gammaGG c (n + 1))) (fun τ => αs (Real.exp τ)) T (momentVector f n) := by
  have hN : 1 < ((n : ℂ) + 1).re := by
    simpa using Nat.succ_le_iff.1 hn
  simpa only [momentVector_eq_mellinDis] using
    hf.isMomentSolutionOn_mellinDis_loKernelMatrix hT hN
      (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ)) hplus
      fun i τ hτ => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ

/-- **The moments of a solution of the leading-order evolution equation solve the leading-order
moment-space system.** Let `f` solve the generator equation of `loKernelMatrix c` with running
coupling `αs` at all log scales, and let `S` be a moment-space system with log-scale coupling
`τ ↦ αs(e^τ)` whose matrix at the index `n ≥ 1` is `flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)`
at the Mellin index `n + 1`. Under the integrability and domination hypotheses of
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix`, the `n`-th
moment vector `momentVector f n` solves `S` at index `n`. The index `n = 0` is excluded because the
Mellin transform of the regular part of `P_gq` diverges at the index one if `C_F ≠ 0`, and that of
`P_gg` if `C_A ≠ 0`. -/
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
  rw [isMomentSolution_iff_isMomentSolutionOn, hS, hα]
  exact hf.isMomentSolutionOn_momentVector_loKernelMatrix
    (fun τ _ => exists_ordConnected_inter_ball ordConnected_univ τ) hn
    (fun j τ _ => hint j τ) (fun s t => (hplus s t).imp_right fun h τ _ => h τ)
    fun i τ _ => by simpa only [univ_inter] using hbound i τ

end Equation

end Evolution
end Factorization
end QFT
end EpsilonEridani
