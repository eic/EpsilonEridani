/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.FlavorBlind

/-!
# The leading-order DGLAP generator

This file specialises the generator `dglapGenerator C f = C ⊗ f` of a matrix of coefficient
functionals (`Evolution/Generator/Basic.lean`) to the flavour-blind matrices on the parton species,
and to the leading-order splitting kernels of QCD.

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

The transforms of the densities must converge at the index, and entries carrying a plus part
require absolute convergence of the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` over the unit
square. The latter holds for densities `x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`,
`0 < Re N` and `α < Re N`, by the theorem
`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`
in `CoefficientFunctional`.

## Main definitions

* `loKernelMatrix c`: the leading-order kernel matrix on the parton species, with the per-flavour
  kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind channels.

## Main results

* `mellinDis_dglapGenerator_flavorBlindMatrix`: the flavour-blind matrix of four kernels in
  normal form acts in moment space by the flavour-blind matrix of their complex moments.
  `mellinDisConvergent_dglapGenerator_flavorBlindMatrix` gives convergence.
  `dotProduct_mellinDis_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`
  gives non-singlet intertwining using only the two channels in the quark and antiquark rows.
* `dotProduct_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`: at every `x`, a
  non-singlet combination of a flavour-blind generator involves the quark-quark channel alone.
* `mellinDis_dglapGenerator_loKernelMatrix`: at a complex index with `1 < Re N`,
  `M[A f](N) = γ(N) M[f](N)` for the leading-order anomalous-dimension matrix.
  `mellinDisConvergent_dglapGenerator_loKernelMatrix` gives convergence.
* `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`: when `n_f` is the number of quark
  flavours, the singlet sector evolves by `γ^S(N)`.
* `dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector`: each non-singlet
  combination evolves by `γ_qq(N)` on `0 < Re N`.
* `dglapGenerator_flavorBlindMatrix_quark`, `dglapGenerator_flavorBlindMatrix_antiquark`,
  `dglapGenerator_flavorBlindMatrix_gluon`: the rows of the generator of any flavour-blind matrix.
  `dglapGenerator_loKernelMatrix_quark`, `dglapGenerator_loKernelMatrix_antiquark`,
  `dglapGenerator_loKernelMatrix_gluon`: the rows of the leading-order generator, as convolutions
  with the four kernels.
* `loKernelMatrix_apply_sub`: the leading-order kernels are subtractive on test functions for which
  the integrals of the plus distribution converge; `loKernelMatrix_apply_mellinTestFunction_sub` is
  its form for the test functions of two densities.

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
      (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
      N := by
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero]
  exact mellinDisConvergent_dglapGenerator_map_pairing s
    (mellinDisConvergent_flavorBlindMatrix_regular hqq hqg hgq hgg s) hf
    fun t => by simpa only [flavorBlindMatrix_plusCoeff] using hint s t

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
        fun t => Convolution.mellinDis (f t) N := by
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero,
    ← map_flavorBlindMatrix (f := (KernelForm.complexMoment · N)) _ _ _ _
      (KernelForm.complexMoment_zero N)]
  exact funext fun s => mellinDis_dglapGenerator_map_pairing s
    (mellinDisConvergent_flavorBlindMatrix_regular hqq hqg hgq hgg s) hf
    fun t => by simpa only [flavorBlindMatrix_plusCoeff] using hint s t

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
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero,
    ← map_flavorBlindMatrix (f := (KernelForm.complexMoment · N)) _ _ _ _
      (KernelForm.complexMoment_zero N)]
  refine mellinDis_dglapGenerator_map_pairing s (fun t => ?_) hf
    fun t => by simpa only [flavorBlindMatrix_plusCoeff] using hint t
  rw [flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ Pqq Pqq hs t]
  exact mellinDisConvergent_flavorBlindMatrix_regular hqq hqg hqq hqq s t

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

end Evolution
end Factorization
end QFT
end EpsilonEridani
