/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.RealEmission
public import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.MeasurableExtensions
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The DGLAP generator and its moment-space form

The right-hand side of the DGLAP system is the operator `A : f ↦ P ⊗ f`, acting on a vector of
densities `f = (f_t)` indexed by the parton species through a matrix `P = (P_st)` of kernels,

  `(A f)_s (x) = ∑_t (P_st ⊗ f_t) (x)`.

The leading-order kernels are distributions, not functions: `P_qq` and `P_gg` carry a plus
distribution `[1 / (1 - z)]₊` and a `δ(1 - z)` term. So the entries of `P` are coefficient
functionals (`EpsilonEridani.QFT.Factorization.CoefficientFunctional`), each acting on a density
by the collinear convolution `CoefficientFunctional.convolve`. For integrable kernels this is the
`dglapOperator` of `EpsilonEridani.QFT.Factorization.Evolution.Basic`
(`dglapGenerator_ofRegular_eq_dglapOperator`); for the leading-order kernels it is the operator
that the function-valued `dglapOperator` cannot express.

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

* `dglapGenerator C f`: the action `(C ⊗ f)_s = ∑_t C_st ⊗ f_t` of a matrix of coefficient
  functionals on a vector of densities.
* `loKernelMatrix c`: the leading-order kernel matrix on the parton species, with the per-flavour
  kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind channels.
* `dglapGeneratorRhsLogScale C αs f i x τ`: the right-hand side
  `(α_s(e^τ) / 2π) ∑_j (C_ij ⊗ f_j)(x, e^τ)` of the evolution equation of the generator of `C`.
* `IsDGLAPGeneratorLogScaleEquation C αs T f`: the family `f` solves the evolution equation of the
  generator of `C` on `0 < x ≤ 1` and on the set `T` of log scales. It is direction-free: the
  spacelike and the timelike evolution differ only in the kernel matrix `C`.

## Main results

* `dglapGenerator_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_dglapGenerator`, `mellinDisConvergent_dglapGenerator`: entrywise convolution
  theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
* `mellinDis_dglapGenerator_flavorBlindMatrix`: the flavour-blind matrix of four kernels in
  normal form acts in moment space by the flavour-blind matrix of their complex moments.
  `mellinDisConvergent_dglapGenerator_flavorBlindMatrix` gives convergence.
  `dotProduct_mellinDis_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`
  gives non-singlet intertwining using only the two channels in the quark and antiquark rows.
* `dotProduct_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`: at every `x`, a
  non-singlet combination of a flavour-blind generator involves the quark-quark channel alone.
* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector`: a non-singlet combination
  of a solution of a flavour-blind equation solves the scalar equation of the quark-quark entry.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pairing` is the case of
  a quark-quark kernel in normal form, in which only the convergence of its integrals is required.
  `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_mem_nonSingletSector_of_pqq` is the case of
  `P_qq`, in which only the integral of the plus distribution has to converge.
* `dglapGenerator_zero`, `dglapGenerator_add`, `dglapGenerator_smul`, `dglapGenerator_neg`,
  `dglapGenerator_sub`: linearity in the matrix.
* `mellinDis_dglapGenerator_loKernelMatrix`: at a complex index with `1 < Re N`,
  `M[A f](N) = γ(N) M[f](N)` for the leading-order anomalous-dimension matrix.
  `mellinDisConvergent_dglapGenerator_loKernelMatrix` gives convergence.
* `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`: when `n_f` is the number of quark
  flavours, the singlet sector evolves by `γ^S(N)`.
* `dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector`: each non-singlet
  combination evolves by `γ_qq(N)` on `0 < Re N`.
* `dependsOn_flavorBlindMatrix_pairing`, `flavorBlindMatrix_pairing_apply_smul`,
  `flavorBlindMatrix_pairing_apply_sub`: the entries of the flavour-blind matrix of any four
  kernels in normal form depend only on the test function on `(0, 1]`, are homogeneous, and are
  subtractive where the defining integrals converge.
* `dglapGenerator_flavorBlindMatrix_quark`, `dglapGenerator_flavorBlindMatrix_antiquark`,
  `dglapGenerator_flavorBlindMatrix_gluon`: the rows of the generator of any flavour-blind matrix.
  `dglapGenerator_loKernelMatrix_quark`, `dglapGenerator_loKernelMatrix_antiquark`,
  `dglapGenerator_loKernelMatrix_gluon`: the rows of the leading-order generator, as convolutions
  with the four kernels.
* `dglapGenerator_const_mul`: the generator is homogeneous when the entries of its row are.
  `dglapGenerator_eq_zero_of_forall_mem_Icc`: it vanishes at `x > 0` on densities that vanish on
  `[x, 1]`, when the entries of its row depend only on the test function on `(0, 1]` and send the
  zero test function to zero. Both also in the leading-order case.
* `convolve_loKernelMatrix_dotProduct`, `commutesWithIntegral_loKernelMatrix`: the convolution with
  a leading-order kernel commutes with finite linear combinations and with integrals of densities,
  where the integrals converge; that of `[1 / (1 - z)]₊` only matters for an entry with a plus part.
  `integral_dglapGenerator_loKernelMatrix` is the exchange for the generator.
* `loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero`: the real-emission form of the kernels on
  test functions that vanish at `z = 1`; `one_sub_mul_convolve_loKernelMatrix_sub` follows from it.
* `IsDGLAPGeneratorLogScaleEquation.sub`: the difference of two solutions with the same kernels
  and coupling is a solution, where the kernels act linearly; `loKernelMatrix_apply_sub` is that
  linearity for the leading-order kernels, `loKernelMatrix_apply_mellinTestFunction_sub` its form
  for the test functions of two densities, and
  `IsDGLAPGeneratorLogScaleEquation.sub_of_loKernelMatrix` the resulting statement for them, in
  which only the integrals of the plus distribution are required to converge.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis`: under a domination of the right-hand
  side, almost everywhere in `x` and locally uniformly in the scale, the Mellin transform of a
  solution at a complex index is differentiable in the log scale, with derivative `αs / 2π` times
  the Mellin transform of the generator.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` is the case of the integer
  moments.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`: the moments of a
  solution of the scalar equation of one kernel evolve by the complex moment of that kernel.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing` is the
  same for the moments of a family of densities, a combination of which solves that equation.
  These statements hold at every log scale of which `T` is a neighbourhood.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector`: when the Mellin transform intertwines
  the generator with a matrix at a log scale of which `T` is a neighbourhood, the vector of moments
  of a solution has as its derivative there `αs / 2π` times that matrix applied to itself.
  `IsMomentRegular.hasDerivAt_momentVector` is the case `n ≥ 1` of a solution that satisfies the
  regularity hypotheses `IsMomentRegular`.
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
open EpsilonEridani.QFT.Factorization.Convolution

/-! ### The generator of a matrix of coefficient functionals -/

section General

variable {ι : Type*} [Fintype ι]

/-- The action of a matrix `C = (C_st)` of coefficient functionals on a vector `f = (f_t)` of
densities: `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`, with each entry acting by the collinear
convolution `CoefficientFunctional.convolve`. For the matrix of splitting kernels this is the
right-hand side of the DGLAP system, without the coupling. -/
noncomputable def dglapGenerator (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : ℝ :=
  ∑ t, CoefficientFunctional.convolve (C s t) (f t) x

/-- Unfolding lemma for `dglapGenerator`, whose body is not exposed. -/
theorem dglapGenerator_apply (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : dglapGenerator C f s x = ∑ t, CoefficientFunctional.convolve (C s t) (f t) x :=
  (rfl)

/-- The zero matrix generates the zero vector. -/
@[simp]
theorem dglapGenerator_zero (f : ι → ℝ → ℝ) : dglapGenerator (0 : Matrix ι ι _) f = 0 := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.zero_apply, CoefficientFunctional.convolve_zero,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The generator is additive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_add (C D : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C + D) f = dglapGenerator C f + dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.add_apply, CoefficientFunctional.convolve_add,
    Finset.sum_add_distrib, Pi.add_apply]

/-- The generator is homogeneous in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_smul (a : ℝ) (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (a • C) f = a • dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.smul_apply, CoefficientFunctional.convolve_smul,
    ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

/-- The generator commutes with negation of the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_neg (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (-C) f = -dglapGenerator C f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.neg_apply, CoefficientFunctional.convolve_neg,
    Finset.sum_neg_distrib, Pi.neg_apply]

/-- The generator is subtractive in the matrix of coefficient functionals. -/
@[simp]
theorem dglapGenerator_sub (C D : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) :
    dglapGenerator (C - D) f = dglapGenerator C f - dglapGenerator D f := by
  funext s x
  simp only [dglapGenerator_apply, Matrix.sub_apply, CoefficientFunctional.convolve_sub,
    Finset.sum_sub_distrib, Pi.sub_apply]

/-- The generator is homogeneous in the densities, when the entries of the matrix are homogeneous in
the test function. -/
theorem dglapGenerator_const_mul {C : Matrix ι ι CoefficientFunctional} {s : ι} {a : ℝ}
    (hC : ∀ t φ, C s t (a • φ) = a * C s t φ) (f : ι → ℝ → ℝ) (x : ℝ) :
    dglapGenerator C (fun t y => a * f t y) s x = a * dglapGenerator C f s x := by
  simp only [dglapGenerator_apply, Finset.mul_sum,
    CoefficientFunctional.convolve_const_mul_right (hC _)]

/-- At `0 < x` the generator vanishes on densities that vanish on `[x, 1]`, when the entries of the
matrix depend only on the values of the test function on `(0, 1]` and vanish on the zero test
function. -/
theorem dglapGenerator_eq_zero_of_forall_mem_Icc {C : Matrix ι ι CoefficientFunctional} {s : ι}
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
theorem mellinDisConvergent_dglapGenerator {C : Matrix ι ι CoefficientFunctional}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ι)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N) :
    Convolution.MellinDisConvergent (dglapGenerator C f s) N := by
  rw [funext (dglapGenerator_apply C f s)]
  exact Convolution.mellinDisConvergent_finsetSum Finset.univ fun t _ => hconv t

/-- **The moment transform intertwines the generator with a moment matrix.** If every entry
`C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N` equal to `m_st M[f_t](N)`,
then `M[(C ⊗ f)_s](N) = (m *ᵥ M[f](N))_s`. -/
theorem mellinDis_dglapGenerator {C : Matrix ι ι CoefficientFunctional} {f : ι → ℝ → ℝ} {N : ℂ}
    {m : Matrix ι ι ℂ} (s : ι)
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
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_pairing_apply_sub s t
    (intervalIntegrable_flavorBlindMatrix_regular_mul c s t hφ)
    (intervalIntegrable_flavorBlindMatrix_regular_mul c s t hψ) hplus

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

/-- On a test function `φ` with `φ 1 = 0`, every entry of the leading-order kernel matrix acts as
the integral against the unregularised kernel, when `φ z / z` is integrable on `[0, 1]`, as well as
`φ z / (1 - z)` for an entry with a plus part. -/
theorem loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero (s t : Species Flavor)
    {φ : ℝ → ℝ} (h1 : φ 1 = 0) (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    loKernelMatrix c s t φ =
      ∫ z in (0 : ℝ)..1, loSpacelikeUnregularizedKernelMatrix c s t z * φ z := by
  simp only [loKernelMatrix_def, loSpacelikeUnregularizedKernelMatrix_apply]
  exact flavorBlindMatrix_induction₃ (p := fun (C : CoefficientFunctional) (r : ℝ → ℝ) (a : ℝ) =>
      IntervalIntegrable (fun z => r z * φ z) volume 0 1 →
      (a = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) →
      C φ = ∫ z in (0 : ℝ)..1, (r z + a * (1 - z)⁻¹) * φ z) (fun _ _ => by simp)
    ((pqq c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pqg c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pgq c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pgg c).pairing_eq_integral_of_apply_one_eq_zero h1) s t
    (intervalIntegrable_flavorBlindMatrix_regular_mul c s t hφ) hφ₁

/-- **The momentum balance of the leading-order kernels.** At `0 < x ≤ 1` let the test function of
`f` be integrable and, if `x < 1` and the entry has a plus part, let the integral of
`[1 / (1 - z)]₊` in the convolution with `f` converge. Then
`(1 - x) (P_st ⊗ f)(x) - (P_st ⊗ (1 - y) f)(x)` is the integral of the unregularised kernel weighted
by the momentum `y - x` of the emitted parton, with `y = x / z`. The weight vanishes at `z = 1`,
which removes the plus subtraction and the `δ(1 - z)` term and keeps the pole. Integrated over `z`
at fixed `y` and summed over the emitted species, this is eq. (29) of Camici et al. -/
theorem one_sub_mul_convolve_loKernelMatrix_sub (s t : Species Flavor) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1)
    (hplus : x < 1 → flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - f x)) volume 0 1) :
    (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      ∫ z in (0 : ℝ)..1, loSpacelikeUnregularizedKernelMatrix c s t z *
        mellinTestFunction (fun y => (y - x) * f y) x z := by
  have hψ := intervalIntegrable_mellinTestFunction_sub_mul_div hx.1 hf
  have hψ₁ := intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx.1 hf
  have h1 : mellinTestFunction (fun y => (y - x) * f y) x 1 = 0 := by
    rw [mellinTestFunction_one _ hx.2, sub_self, zero_mul]
  have hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
      (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ *
        (((1 - x) • mellinTestFunction f x) z - ((1 - x) • mellinTestFunction f x) 1))
          volume 0 1 := by
    rcases hx.2.eq_or_lt with rfl | hx1
    · exact .inr (by simp)
    refine (hplus hx1).imp_right fun h => (h.const_mul (1 - x)).congr fun z _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mellinTestFunction_one f hx.2]
    ring
  have hcancel : CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (y - x) * f y) x := by
    simp only [CoefficientFunctional.convolve_def, mellinTestFunction_one_sub_mul,
      mellinTestFunction_const_mul]
    rw [loKernelMatrix_apply_sub c s t
      (((intervalIntegrable_mellinTestFunction_div hx.1 hf).const_mul (1 - x)).congr fun z _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]) hψ
      (hφ₁.imp_right fun h => ⟨h, by simpa only [h1, sub_zero] using hψ₁⟩),
      loKernelMatrix_apply_smul]
  rw [hcancel, sub_sub_cancel, CoefficientFunctional.convolve_def,
    loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero c s t h1 hψ (.inr hψ₁)]

/-- The convolution with an entry of the leading-order kernel matrix commutes with a finite linear
combination of densities at `0 < x ≤ 1`, provided that at `x < 1`, for every density of non-zero
weight, the test function is integrable and the entry has no plus part or the integral of
`[1 / (1 - z)]₊` in the convolution converges. -/
theorem convolve_loKernelMatrix_dotProduct {ι : Type*} [Fintype ι] (s t : Species Flavor)
    (w : ι → ℝ) (f : ι → ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ r, w r ≠ 0 → x < 1 → IntervalIntegrable (mellinTestFunction (f r) x) volume 0 1)
    (hplus : ∀ r, w r ≠ 0 → x < 1 → flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff
        (pgq c).plusCoeff (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (f r) x z - f r x)) volume 0 1) :
    CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => w ⬝ᵥ fun r => f r y) x =
      w ⬝ᵥ fun r => CoefficientFunctional.convolve (loKernelMatrix c s t) (f r) x := by
  rw [loKernelMatrix_def]
  exact flavorBlindMatrix_induction₃ (p := fun (C : CoefficientFunctional) (k : ℝ → ℝ) (a : ℝ) =>
      (∀ r, w r ≠ 0 → x < 1 → IntervalIntegrable
        (fun z => k z * mellinTestFunction (f r) x z) volume 0 1) →
      (∀ r, w r ≠ 0 → x < 1 → a = 0 ∨ IntervalIntegrable
        (fun z => (1 - z)⁻¹ * (mellinTestFunction (f r) x z - f r x)) volume 0 1) →
      CoefficientFunctional.convolve C (fun y => w ⬝ᵥ fun r => f r y) x =
        w ⬝ᵥ fun r => CoefficientFunctional.convolve C (f r) x)
    (fun _ _ => by simp [dotProduct]) ((pqq c).convolve_pairing_dotProduct w f hx.2)
    ((pqg c).convolve_pairing_dotProduct w f hx.2) ((pgq c).convolve_pairing_dotProduct w f hx.2)
    ((pgg c).convolve_pairing_dotProduct w f hx.2) s t
    (fun r hr hx1 => intervalIntegrable_flavorBlindMatrix_regular_mul c s t
      (intervalIntegrable_mellinTestFunction_div hx.1 (hf r hr hx1))) hplus

/-- Every entry of the leading-order kernel matrix commutes with the integral of a family `gₐ` of
densities at `0 < x ≤ 1`, when `gₐ x` is integrable in `a` and, for `x < 1`, the test functions are
integrable in `(a, z)`, as is the integrand of `[1 / (1 - z)]₊` for an entry with a plus part. -/
theorem commutesWithIntegral_loKernelMatrix {κ : Type*} [MeasurableSpace κ] {ν : Measure κ}
    [SFinite ν] (s t : Species Flavor) {g : κ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (h1 : Integrable (fun a => g a x) ν)
    (hg : x < 1 → Integrable (fun p : κ × ℝ => mellinTestFunction (g p.1) x p.2)
      (ν.prod (volume.restrict (Ioc 0 1))))
    (hplus : x < 1 → flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ *
      (mellinTestFunction (g p.1) x p.2 - g p.1 x)) (ν.prod (volume.restrict (Ioc 0 1)))) :
    CoefficientFunctional.CommutesWithIntegral (loKernelMatrix c s t) ν
      fun a => mellinTestFunction (g a) x := by
  have hne : ∀ z ∈ Icc x 1, z ≠ 0 := fun z hz => (hx.1.trans_le hz.1).ne'
  have key (P : KernelForm) (hP : ContinuousOn P.regular (Icc x 1)) :=
    P.commutesWithIntegral_pairing hx.2 h1
      fun hx1 => integrable_mul_mellinTestFunction_of_continuousOn hx.2 hP (hg hx1)
  rw [loKernelMatrix_def]
  refine flavorBlindMatrix_induction₂ (p := fun (C : CoefficientFunctional) (a : ℝ) =>
      (x < 1 → a = 0 ∨ Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ *
        (mellinTestFunction (g p.1) x p.2 - g p.1 x)) (ν.prod (volume.restrict (Ioc 0 1)))) →
      CoefficientFunctional.CommutesWithIntegral C ν fun a => mellinTestFunction (g a) x)
    (fun _ => CoefficientFunctional.commutesWithIntegral_zero) (key _ ?_)
    (key _ (continuous_pqg_regular c).continuousOn) (key _ ?_) (key _ ?_) s t hplus
  · rw [pqq_regular]; fun_prop
  · rw [pgq_regular]; fun_prop (disch := assumption)
  · rw [pgg_regular]; fun_prop (disch := assumption)

section Integral

variable [Fintype Flavor] {κ : Type*} [MeasurableSpace κ] {ν : Measure κ} [SFinite ν]
  {g : κ → Species Flavor → ℝ → ℝ} {i : Species Flavor} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
  (h1 : ∀ j, Integrable (fun a => g a j x) ν)
  (hg : ∀ j ≠ i, x < 1 → Integrable (fun p : κ × ℝ => mellinTestFunction (g p.1 j) x p.2)
    (ν.prod (volume.restrict (Ioc 0 1))))
  (hplus : x < 1 → Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ *
    (mellinTestFunction (g p.1 i) x p.2 - g p.1 i x)) (ν.prod (volume.restrict (Ioc 0 1))))

include hx h1 hg hplus

omit [Fintype Flavor] in
private theorem commutesWithIntegral_loKernelMatrix_row (j : Species Flavor) :
    CoefficientFunctional.CommutesWithIntegral (loKernelMatrix c i j) ν
      fun a => mellinTestFunction (g a j) x := by
  rcases eq_or_ne j i with rfl | h
  · refine commutesWithIntegral_loKernelMatrix c j j hx (h1 j) (fun hx1 => ?_) fun hx1 =>
      .inr (hplus hx1)
    exact integrable_of_integrable_plusOneMinus_integrand
      (φ := fun a => mellinTestFunction (g a j) x)
      (by simpa only [mellinTestFunction_one _ hx.2] using h1 j)
      (by simpa only [mellinTestFunction_one _ hx.2] using hplus hx1)
  · exact commutesWithIntegral_loKernelMatrix c i j hx (h1 j) (hg j h)
      fun _ => .inl (flavorBlindMatrix_plusCoeff_eq_zero_of_ne c h.symm)

/-- The component `i` of the leading-order generator of a family `gₐ` of density vectors is
integrable in `a` at `0 < x ≤ 1`, when each `gₐ x` is and, for `x < 1`, the test functions of the
other components and the integrand of `[1 / (1 - z)]₊` for the component `i` are integrable in
`(a, z)`. -/
theorem integrable_dglapGenerator_loKernelMatrix :
    Integrable (fun a => dglapGenerator (loKernelMatrix c) (g a) i x) ν := by
  simp only [dglapGenerator_apply]
  exact integrable_finsetSum _ fun j _ =>
    (commutesWithIntegral_loKernelMatrix_row c hx h1 hg hplus j).integrable_convolve

/-- **The leading-order generator commutes with the integral of a family of density vectors**, under
the hypotheses of `integrable_dglapGenerator_loKernelMatrix`. -/
theorem integral_dglapGenerator_loKernelMatrix :
    ∫ a, dglapGenerator (loKernelMatrix c) (g a) i x ∂ν =
      dglapGenerator (loKernelMatrix c) (fun j y => ∫ a, g a j y ∂ν) i x := by
  have h := commutesWithIntegral_loKernelMatrix_row c hx h1 hg hplus
  simp only [dglapGenerator_apply]
  rw [integral_finsetSum _ fun j _ => (h j).integrable_convolve]
  exact Finset.sum_congr rfl fun j _ => (h j).convolve_integral_right.symm

end Integral

/-- The leading-order generator is homogeneous in the densities. -/
theorem dglapGenerator_loKernelMatrix_const_mul [Fintype Flavor] (a : ℝ)
    (g : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) (fun j y => a * g j y) i x =
      a * dglapGenerator (loKernelMatrix c) g i x :=
  dglapGenerator_const_mul (fun j => loKernelMatrix_apply_smul c i j a) g x

/-- At `0 < x` the leading-order generator vanishes on densities that vanish on `[x, 1]`; at `x = 1`
this needs only that the densities vanish there. -/
theorem dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc [Fintype Flavor]
    {g : Species Flavor → ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hg : ∀ j, ∀ y ∈ Icc x 1, g j y = 0)
    (i : Species Flavor) : dglapGenerator (loKernelMatrix c) g i x = 0 :=
  dglapGenerator_eq_zero_of_forall_mem_Icc (dependsOn_loKernelMatrix c i)
    (fun j => CoefficientFunctional.apply_zero_of_smul fun a _ => loKernelMatrix_apply_smul c i j a)
    hx hg

section Rows

variable [Fintype Flavor] (Cqq Cqg Cgq Cgg : CoefficientFunctional)

/-- The quark row of the generator of a flavour-blind matrix: a quark is found in the same quark
through the first functional and in the gluon through the second. -/
@[simp]
theorem dglapGenerator_flavorBlindMatrix_quark (f : Species Flavor → ℝ → ℝ) (q : Flavor) (x : ℝ) :
    dglapGenerator (flavorBlindMatrix Cqq Cqg Cgq Cgg) f (quark q) x =
      CoefficientFunctional.convolve Cqq (f (quark q)) x +
        CoefficientFunctional.convolve Cqg (f gluon) x := by
  rw [dglapGenerator_apply, Species.sum_univ, Finset.sum_eq_single q] <;>
    simp +contextual [eq_comm]

/-- The antiquark row of the generator of a flavour-blind matrix, with the same functionals as the
quark row. -/
@[simp]
theorem dglapGenerator_flavorBlindMatrix_antiquark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    dglapGenerator (flavorBlindMatrix Cqq Cqg Cgq Cgg) f (antiquark q) x =
      CoefficientFunctional.convolve Cqq (f (antiquark q)) x +
        CoefficientFunctional.convolve Cqg (f gluon) x := by
  rw [dglapGenerator_apply, Species.sum_univ, Finset.sum_eq_zero fun p _ => by simp, zero_add,
    Finset.sum_eq_single q] <;>
    simp +contextual [eq_comm]

/-- The gluon row of the generator of a flavour-blind matrix: a gluon is found in every quark and
antiquark through the third functional and in the gluon through the fourth. -/
@[simp]
theorem dglapGenerator_flavorBlindMatrix_gluon (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    dglapGenerator (flavorBlindMatrix Cqq Cqg Cgq Cgg) f gluon x =
      ∑ q, CoefficientFunctional.convolve Cgq (f (quark q)) x +
        ∑ q, CoefficientFunctional.convolve Cgq (f (antiquark q)) x +
        CoefficientFunctional.convolve Cgg (f gluon) x := by
  simp [dglapGenerator_apply, Species.sum_univ]

/-- The quark row of the leading-order generator: a quark is found in the same quark through
`P_qq` and in the gluon through `P_qg`. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_quark (f : Species Flavor → ℝ → ℝ) (q : Flavor) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f (quark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (quark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, dglapGenerator_flavorBlindMatrix_quark]

/-- The antiquark row of the leading-order generator, with the same kernels as the quark row. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_antiquark (f : Species Flavor → ℝ → ℝ) (q : Flavor)
    (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f (antiquark q) x =
      CoefficientFunctional.convolve (pqq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pqg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, dglapGenerator_flavorBlindMatrix_antiquark]

/-- The gluon row of the leading-order generator: a gluon is found in every quark and antiquark
through `P_gq` and in the gluon through `P_gg`. -/
@[simp]
theorem dglapGenerator_loKernelMatrix_gluon (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    dglapGenerator (loKernelMatrix c) f gluon x =
      ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (quark q)) x +
        ∑ q, CoefficientFunctional.convolve (pgq c).pairing (f (antiquark q)) x +
        CoefficientFunctional.convolve (pgg c).pairing (f gluon) x := by
  rw [loKernelMatrix_def, dglapGenerator_flavorBlindMatrix_gluon]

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
theorem dotProduct_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector
    (qq qg gq gg : CoefficientFunctional) {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (f : Species Flavor → ℝ → ℝ) (x : ℝ) :
    (w ⬝ᵥ fun s => dglapGenerator (flavorBlindMatrix qq qg gq gg) f s x) =
      w ⬝ᵥ fun s => CoefficientFunctional.convolve qq (f s) x := by
  obtain ⟨hs, hg⟩ := mem_nonSingletSector.1 hw
  -- Each quark and antiquark row is the diagonal term plus the common gluon term `qg ⊗ f_g`.
  have hrow (s : Species Flavor) :
      w s * dglapGenerator (flavorBlindMatrix qq qg gq gg) f s x =
        w s * CoefficientFunctional.convolve qq (f s) x +
          singletVector s * w s * CoefficientFunctional.convolve qg (f gluon) x := by
    cases s <;> simp [hg, mul_add]
  have hsum : ∑ s, singletVector s * w s = 0 := (singletVector_dotProduct w).trans hs
  simp only [dotProduct, hrow, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]

/-- For four kernels in normal form whose regular parts converge at an index `N`, if the
transforms of the densities converge at `N` and, for every entry with a plus part, the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`, then every component of the
generator of their flavour-blind matrix has a convergent Mellin transform at `N`. -/
theorem mellinDisConvergent_dglapGenerator_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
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
      (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s) N :=
  mellinDisConvergent_dglapGenerator s
    fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t)

/-- The Mellin transform of a flavour-blind generator acts by the matrix of complex kernel
moments. The regular parts and density transforms must converge at `N`, and the Mellin integrand
of `[1 / (1 - z)]₊ ⊗ f_t` must converge absolutely for every entry with a plus part. -/
theorem mellinDis_dglapGenerator_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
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
        (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
        N) =
      flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
        (Pgq.complexMoment N) (Pgg.complexMoment N) *ᵥ
        fun t => Convolution.mellinDis (f t) N :=
  funext fun s => mellinDis_dglapGenerator s
    (fun t => mellinDisConvergent_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))
    (fun t => mellinDis_convolve_flavorBlindMatrix hqq hqg hgq hgg hf s t (hint s t))

/-- The generator on a quark or antiquark row is intertwined by the complex kernel moments
when the regular parts of the two channels in that row converge and the plus-part integrability
condition holds on that row. -/
private theorem mellinDis_dglapGenerator_flavorBlindMatrix_apply_of_ne_gluon
    {Pqq Pqg Pgq Pgg : KernelForm} {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) {s : Species Flavor} (hs : s ≠ gluon)
    (hint : ∀ t, flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.mellinDis
        (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s) N =
      (flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
        (Pgq.complexMoment N) (Pgg.complexMoment N) *ᵥ
        fun t => Convolution.mellinDis (f t) N) s := by
  have hint' (t : Species Flavor) := hint t
  simp only [flavorBlindMatrix_apply_of_ne_gluon _ _ Pgq.plusCoeff Pgg.plusCoeff
    Pqq.plusCoeff Pqq.plusCoeff hs] at hint'
  apply mellinDis_dglapGenerator s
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
theorem dotProduct_mellinDis_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector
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
        (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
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
          (mellinDis_dglapGenerator_flavorBlindMatrix_apply_of_ne_gluon hqq hqg hf hs (hint s hs))
    _ = _ := dotProduct_flavorBlindMatrix_mulVec_of_mem_nonSingletSector _ _ _ _ hw _

/-- At an index `N` with `1 < Re N`, at which the transforms of the densities converge and the
Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t` converge absolutely for entries with a plus part,
every component of the leading-order generator `A f` has a convergent Mellin transform. -/
theorem mellinDisConvergent_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent (dglapGenerator (loKernelMatrix c) f s) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loKernelMatrix_def]
  exact mellinDisConvergent_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pqg_regular c hN0)
    (mellinDisConvergent_pgq_regular c hN) (mellinDisConvergent_pgg_regular c hN) hf hint s

/-- The moment transform intertwines the leading-order generator with the anomalous-dimension
matrix at every index with `1 < Re N` where the density transforms converge and, for each entry
with a nonzero plus coefficient, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` is absolutely
integrable on the unit square. -/
theorem mellinDis_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) N) =
      flavorBlindMatrix (gammaQQ c N) (gammaQG c N) (gammaGQ c N) (gammaGG c N) *ᵥ
        fun t => Convolution.mellinDis (f t) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loKernelMatrix_def, gammaQQ_eq_complexMoment c hN0, gammaQG_eq_complexMoment c hN0,
    gammaGQ_eq_complexMoment c hN, gammaGG_eq_complexMoment c hN]
  exact mellinDis_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pqg_regular c hN0)
    (mellinDisConvergent_pgq_regular c hN) (mellinDisConvergent_pgg_regular c hN) hf hint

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
  rw [mellinDis_dglapGenerator_loKernelMatrix c hN hf hint,
    singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf]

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
  rw [loKernelMatrix_def, gammaQQ_eq_complexMoment c hN]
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
  intro i τ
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
  exact mellinDis_dglapGenerator_flavorBlindMatrix hqq hqg hgq hgg
    (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t τ))
    (fun s t => (hplus s t).imp_right fun h => h τ)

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
  exact mellinDis_dglapGenerator_loKernelMatrix c hN
    (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t τ))
    (fun s t => (hplus s t).imp_right fun h => h τ)

end Equation

end Evolution
end Factorization
end QFT
end EpsilonEridani
