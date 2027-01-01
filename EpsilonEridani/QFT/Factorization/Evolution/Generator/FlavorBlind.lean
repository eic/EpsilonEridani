/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.FlavorBlind

/-!
# The generator of a flavour-blind matrix

This file specialises the generator `dglapGenerator C f = C ⊗ f` of a matrix of coefficient
functionals (`Evolution/Generator/Basic.lean`) to the flavour-blind matrix `flavorBlindMatrix` of
four of them on the parton species. Its rows, its non-singlet combinations and, for four kernels in
normal form, its Mellin transform reduce to the four channels. Nothing here refers to a particular
order of perturbation theory; the leading-order kernels are in
`Evolution/Generator/LeadingOrder.lean`.

The Mellin transforms of the regular parts of the kernels and of the densities must converge at the
index `N`, and entries carrying a plus part require absolute convergence of the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` over the unit square. The last condition holds for densities
`x ^ (-α) g x` with `g` Lipschitz on `(0, 1]`, `0 < Re N` and `α < Re N`, by the theorem
`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith`
in `CoefficientFunctional`.

## Main results

* `mellinDis_dglapGenerator_flavorBlindMatrix`: the flavour-blind matrix of four kernels in
  normal form acts in moment space by the flavour-blind matrix of their complex moments.
  `mellinDisConvergent_dglapGenerator_flavorBlindMatrix` gives convergence.
  `dotProduct_mellinDis_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`
  gives non-singlet intertwining using only the two channels in the quark and antiquark rows.
* `dotProduct_dglapGenerator_flavorBlindMatrix_of_mem_nonSingletSector`: at every `x`, a
  non-singlet combination of a flavour-blind generator involves the quark-quark channel alone.
* `dglapGenerator_flavorBlindMatrix_quark`, `dglapGenerator_flavorBlindMatrix_antiquark`,
  `dglapGenerator_flavorBlindMatrix_gluon`: the rows of the generator of any flavour-blind matrix.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix Particles.Parton Particles.Parton.Species

variable {Flavor : Type} [DecidableEq Flavor]

/-! ### The rows of the generator -/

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

end Rows

/-! ### Non-singlet combinations and moments -/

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
transforms of the densities converge at `N` and, for every entry with a plus part in the row `s`,
the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N`, then the component `s`
of the generator of their flavour-blind matrix has a convergent Mellin transform at `N`. -/
theorem mellinDisConvergent_dglapGenerator_flavorBlindMatrix {Pqq Pqg Pgq Pgg : KernelForm}
    {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) N) (s : Species Flavor)
    (hint : ∀ t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntegrableOn
        (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent
      (dglapGenerator (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) f s)
      N := by
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero]
  exact mellinDisConvergent_dglapGenerator_map_pairing s
    (mellinDisConvergent_flavorBlindMatrix_regular hqq hqg hgq hgg s) hf
    fun t => by simpa only [flavorBlindMatrix_plusCoeff] using hint t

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

end Evolution
end Factorization
end QFT
end EpsilonEridani
