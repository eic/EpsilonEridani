/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Evolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import EpsilonEridani.Mathematics.Analysis.Sobolev.WeakDeriv.BasicExtensions
import EpsilonEridani.QFT.Factorization.Evolution.ConstantDensity

/-!
# The scale dependence of the nuclear modification ratio

The densities of a nucleus and of the free nucleon solve a linear evolution equation. Their
quotient `R_i^A = f_i^A / f_i^N` in general does not: this file computes its derivative in `log Q²`
and gives a ratio that violates the evolution equation. Applying the evolution kernels to a
modification ratio therefore does not in general give its evolution, and the derivative found here
involves the underlying densities as well as the ratio.

The densities evolve on a set `T` of log scales, such as the half-line above the Landau pole of the
coupling. The pointwise derivatives are taken within `T` at every log scale in `T`, so at the
initial scale of an interval they are one-sided.

* **The exact derivative.** Write `(C ⊗ f)_i(x) = ∑_j ⟨C_ij, z ↦ f_j(x / z, Q²) / z⟩`. If the two
  densities evolve with the same positively homogeneous kernels and the same coupling, then, where
  `f_i^N` does not vanish,
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ f^A)_i - R_i^A (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivWithinAt_modificationRatio`). The reference may be another nucleus, such as the
  deuteron. If moreover the nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same equation,
  which is the conclusion of the difference theorem of `Nuclear.Evolution`, then
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ δf^A)_i - (R_i^A - 1) (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivWithinAt_modificationRatio_of_sub_ofFreeNucleon`). The same expression is the derivative
  for any reference nucleus, where the kernels of row `i` are subtractive on the two densities
  (`hasDerivWithinAt_modificationRatio_of_apply_sub`). For the flavour-blind matrix of four kernels
  in normal form, such as the leading-order one, it is enough that the integrals in row `i` of the
  convolution converge for both families, at the same momentum fraction and scale
  (`hasDerivWithinAt_modificationRatio_flavorBlindMatrix_pairing`). The kernels act on the
  densities; the right-hand side involves the reference densities at all momentum fractions `y ≥ x`,
  not the ratios alone.
* **The weak scale derivative.** On an open set of log scales where the reference density does not
  vanish, the same expressions are the weak derivative of `log Q² ↦ R_i^A(x, Q²)`, in the sense of
  `TauCeti.HasWeakLineDerivOn` (`hasWeakLineDerivOn_modificationRatio`,
  `hasWeakLineDerivOn_modificationRatio_of_sub_ofFreeNucleon`,
  `hasWeakLineDerivOn_modificationRatio_of_apply_sub`,
  `hasWeakLineDerivOn_modificationRatio_flavorBlindMatrix_pairing`). Beyond the hypotheses of the
  corresponding pointwise theorem, the only one is that the expression is locally integrable in
  `log Q²`, which is part of being a weak derivative.
* **A common constant ratio is stationary.** Let the kernels also depend only on the values of the
  test function on `(-∞, 1]`. If at one scale `f_j^A(y) = r f_j^N(y)` at every `y ≥ x`, for every
  flavour `j` whose kernel `C_ij` is not zero and for `j = i` at `y = x`, with one constant `r > 0`,
  and `f_i^N(x)` is not zero, the derivative of the ratio at `x` is zero at that scale
  (`hasDerivWithinAt_zero_modificationRatio_of_eq_mul`).
* **The ratio is not a solution.** Let `f^N` solve the leading-order evolution equation, and let one
  quark density and the gluon density not vanish on `1 / 2 ≤ x < 1` at one scale at which the
  coupling is not zero and at which derivatives within the set of log scales are unique; let
  `C_F > 0` and `T_F ≥ 0`. A nucleus made of unmodified free nucleons solves the equation as well,
  and has `R_i^A = 1` wherever `f_i^N` does not vanish. Its ratios do not solve the equation
  (`not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon`): evolved
  as if it were a density, the ratio one would acquire a nuclear effect that is not there. So the
  ratio of two solutions is not in general a solution
  (`not_forall_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio`). The solution
  `f^N` is a hypothesis; its existence is not proved here.

The derivatives are taken in `log Q²` at a fixed momentum fraction, and exist because the evolution
equation gives the derivatives of the densities. No differentiability of the densities in the
momentum fraction is assumed. That the two targets share their kernels is a hypothesis, as in
`Nuclear.Evolution`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set
open QFT.Factorization QFT.Factorization.Evolution QFT.Factorization.Convolution
open TauCeti (HasWeakLineDerivOn)
open TopologicalSpace (Opens)
open Species (flavorBlindMatrix)

variable {Flavor : Type} {nuc : Nucleus}

section Equation

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}
  {T : Set ℝ} {nuc' : Nucleus} {f : NuclearPdf nuc Flavor} {g : NuclearPdf nuc' Flavor}

/-- **The scale derivative of the modification ratio.** Let the densities of two nuclei evolve with
the same positively homogeneous kernels `C` and the same coupling on a set `T` of log scales. At
every momentum fraction `x ∈ (0, A]` and log scale in `T` at which the reference density `g_i` does
not vanish, the ratio `R_i = f_i / g_i` has within `T` the derivative

`∂R_i(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) (∑_j ⟨C_ij, z ↦ f_j(x / z, Q²) / z⟩`
`  - R_i(x, Q²) ∑_j ⟨C_ij, z ↦ g_j(x / z, Q²) / z⟩) / g_i(x, Q²)`.

The free nucleon as reference is `g = ofFreeNucleon Nucleus.proton fN hfN`. -/
theorem hasDerivWithinAt_modificationRatio
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs T g.perNucleus) (i : Flavor) {x τ : ℝ}
    (hτ : τ ∈ T) (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) :
    HasDerivWithinAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
          f.modificationRatio g.perNucleon i x (Real.exp τ) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) T τ := by
  have hF := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff f hsmul).1 hf i x hx τ hτ
  have hG := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff g hsmul).1 hg i x
    (g.mem_Ioc_of_perNucleon_ne_zero h0) τ hτ
  simp only [modificationRatio_def]
  convert hF.fun_div hG h0 using 1
  field_simp

/-- **The weak scale derivative of the modification ratio.** Let the densities of two nuclei evolve
with the same positively homogeneous kernels `C` and the same coupling on an open set `Ω` of log
scales on which the reference density `g_i(x, ·)` does not vanish. If the expression of
`hasDerivWithinAt_modificationRatio` is locally integrable on `Ω`, it is the weak derivative of
`log Q² ↦ f_i(x, Q²) / g_i(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio
    {Ω : Opens ℝ} (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs Ω f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs Ω g.perNucleus) (i : Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (h0 : ∀ τ ∈ Ω, g.perNucleon i x (Real.exp τ) ≠ 0)
    (hR : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
          f.modificationRatio g.perNucleon i x (Real.exp τ) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio g.perNucleon i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
          f.modificationRatio g.perNucleon i x (Real.exp τ) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) 1 :=
  hasWeakLineDerivOn_of_hasDerivAt hR fun τ hτ =>
    (hasDerivWithinAt_modificationRatio hsmul hf hg i hτ hx (h0 τ hτ)
      ).hasDerivAt (Ω.isOpen.mem_nhds hτ)

/-- **The scale derivative of the modification ratio from the difference of the densities.** Let the
densities of two nuclei evolve with the same positively homogeneous kernels `C` and the same
coupling on a set `T` of log scales. Where at a log scale in `T` the reference density `g_i` does
not vanish and the kernels of row `i` are subtractive on the test functions of the two densities,
the derivative of `hasDerivWithinAt_modificationRatio` is

`∂R_i(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) (∑_j ⟨C_ij, z ↦ (f_j - g_j)(x / z, Q²) / z⟩`
`  - (R_i(x, Q²) - 1) ∑_j ⟨C_ij, z ↦ g_j(x / z, Q²) / z⟩) / g_i(x, Q²)`.

Coefficient functionals are not linear on all test functions, because the integrals defining them
need not converge; for kernels in normal form the condition is supplied by
`flavorBlindMatrix_pairing_apply_sub`. -/
theorem hasDerivWithinAt_modificationRatio_of_apply_sub
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs T g.perNucleus) (i : Flavor) {x τ : ℝ}
    (hτ : τ ∈ T) (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (hsub : ∀ j, (C i j fun z =>
        (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) =
      (C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
        C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z)
    (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) :
    HasDerivWithinAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) T τ := by
  convert hasDerivWithinAt_modificationRatio hsmul hf hg i hτ hx h0 using 1
  simp only [hsub, Finset.sum_sub_distrib]
  ring

/-- **The weak scale derivative of the modification ratio from the difference of the densities.**
Under the hypotheses of `hasDerivWithinAt_modificationRatio_of_apply_sub` at every log scale of an
open set `Ω`, if the expression of that theorem is locally integrable on `Ω`, it is the weak
derivative of `log Q² ↦ f_i(x, Q²) / g_i(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio_of_apply_sub
    {Ω : Opens ℝ} (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs Ω f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs Ω g.perNucleus) (i : Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (hsub : ∀ τ ∈ Ω, ∀ j, (C i j fun z =>
        (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) =
      (C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
        C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z)
    (h0 : ∀ τ ∈ Ω, g.perNucleon i x (Real.exp τ) ≠ 0)
    (hR : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio g.perNucleon i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) 1 :=
  hasWeakLineDerivOn_of_hasDerivAt hR fun τ hτ =>
    (hasDerivWithinAt_modificationRatio_of_apply_sub hsmul hf hg i hτ hx (hsub τ hτ) (h0 τ hτ)
      ).hasDerivAt (Ω.isOpen.mem_nhds hτ)

/-- **A common constant ratio is stationary.** Let the densities of two nuclei evolve with the same
kernels `C` and the same coupling on a set `T` of log scales. The kernels depend only on the
values of the test function on `(-∞, 1]` and are positively homogeneous. Let `g_i(x)` not vanish at
one log scale in `T`, and let `r > 0` be a constant with `f_i(x) = r g_i(x)` at that scale. If there
also `f_j(y) = r g_j(y)` at all momentum fractions `y ≥ x`, for every flavour `j` whose kernel
`C_ij` is not zero, then the ratio `f_i / g_i` at `x` has derivative zero within `T` at that scale.
-/
theorem hasDerivWithinAt_zero_modificationRatio_of_eq_mul (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs T g.perNucleus) {i : Flavor} {x τ r : ℝ}
    (hτ : τ ∈ T)
    (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) (hr : 0 < r)
    (hi : f.perNucleon i x (Real.exp τ) = r * g.perNucleon i x (Real.exp τ))
    (hfg : ∀ j, C i j ≠ 0 → ∀ y ≥ x,
      f.perNucleon j y (Real.exp τ) = r * g.perNucleon j y (Real.exp τ)) :
    HasDerivWithinAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s)) 0 T τ := by
  have hx : x ∈ Ioc (0 : ℝ) nuc.massNumber :=
    f.mem_Ioc_of_perNucleon_ne_zero (hi ▸ mul_ne_zero hr.ne' h0)
  have hconv (j : Flavor) : (C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) =
      r * C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z := by
    by_cases hCij : C i j = 0
    · simp only [hCij, Pi.zero_apply, mul_zero]
    rw [← hsmul i j r hr]
    refine hC i j fun z hz => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc]
    rcases le_or_gt z 0 with hz0 | hz0
    · -- For `z ≤ 0` the parent momentum fraction `x / z` is not positive.
      have hxz : ¬ 0 < x / z := (div_nonpos_of_nonneg_of_nonpos hx.1.le hz0).not_gt
      rw [f.perNucleon_eq_zero_of_notMem _ _ _ fun h => hxz h.1,
        g.perNucleon_eq_zero_of_notMem _ _ _ fun h => hxz h.1, mul_zero]
    · rw [hfg j hCij _ (le_div_self hx.1.le hz0 hz)]
  convert hasDerivWithinAt_modificationRatio hsmul hf hg i hτ hx h0 using 1
  rw [(modificationRatio_eq_iff h0).2 hi]
  simp only [hconv, ← Finset.mul_sum, sub_self, zero_div, mul_zero]

/-- **The scale derivative of the modification ratio from the nuclear modification.** Let the
nuclear modification `δf_i^A = f_i^A - f_i^N` and the free-nucleon densities solve the evolution
equation of the same positively homogeneous kernels `C` and the same coupling on a set `T` of log
scales; the first is the conclusion of the difference theorem
`isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon`. At `log Q² ∈ T` with
`f_i^N(x, Q²) ≠ 0`, the derivative within `T` is

`∂R_i^A(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) (∑_j ⟨C_ij, z ↦ δf_j^A(x / z, Q²) / z⟩`
`  - (R_i^A(x, Q²) - 1) ∑_j ⟨C_ij, z ↦ f_j^N(x / z, Q²) / z⟩) / f_i^N(x, Q²)`. -/
theorem hasDerivWithinAt_modificationRatio_of_sub_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hδ : IsDGLAPGeneratorLogScaleEquation C αs T (f - ofFreeNucleon nuc fN hfN).perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs T fN) (i : Flavor) {x τ : ℝ}
    (hτ : τ ∈ T) (h0 : fN i x (Real.exp τ) ≠ 0) :
    HasDerivWithinAt (fun s => f.modificationRatio fN i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) / fN i x (Real.exp τ))) T τ := by
  have hx : x ∈ Ioc (0 : ℝ) 1 := not_imp_comm.1 (hfN i x _) h0
  -- The free nucleon is the nucleus with `A = 1`, and `R - 1` is the ratio of `δf` to `f^N`.
  have key := hasDerivWithinAt_modificationRatio (g := ofFreeNucleon Nucleus.proton fN hfN) hsmul hδ
    (by rwa [perNucleus_ofFreeNucleon_proton]) i hτ ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩
    (by rwa [ofFreeNucleon_perNucleon])
  simp only [ofFreeNucleon_perNucleon, perNucleon_sub, Pi.sub_apply] at key
  rw [modificationRatio_eq_one_add hfN h0, add_sub_cancel_left]
  -- The reference density does not vanish at nearby scales either.
  have hne := (hN.hasDerivWithinAt i hx hτ).continuousWithinAt.eventually_ne h0
  exact (key.const_add 1).congr_of_eventuallyEq_of_mem
    (hne.mono fun s hs => modificationRatio_eq_one_add hfN hs) hτ

/-- **The weak scale derivative of the modification ratio from the nuclear modification.** Let the
evolution hypotheses of `hasDerivWithinAt_modificationRatio_of_sub_ofFreeNucleon` hold on an open
set `Ω` of log scales, and let `f_i^N(x, ·)` not vanish on `Ω`. If the expression of that theorem is
locally integrable on `Ω`, it is the weak derivative of `log Q² ↦ R_i^A(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio_of_sub_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    {Ω : Opens ℝ} (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hδ : IsDGLAPGeneratorLogScaleEquation C αs Ω (f - ofFreeNucleon nuc fN hfN).perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs Ω fN) (i : Flavor) {x : ℝ}
    (h0 : ∀ τ ∈ Ω, fN i x (Real.exp τ) ≠ 0)
    (hR : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) / fN i x (Real.exp τ))) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio fN i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) / fN i x (Real.exp τ))) 1 :=
  hasWeakLineDerivOn_of_hasDerivAt hR fun τ hτ =>
    (hasDerivWithinAt_modificationRatio_of_sub_ofFreeNucleon hfN hsmul hδ hN i hτ (h0 τ hτ)
      ).hasDerivAt (Ω.isOpen.mem_nhds hτ)

end Equation

section NormalForm

variable [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm} {αs : RunningCoupling}
  {T : Set ℝ} {nuc' : Nucleus} {f : NuclearPdf nuc (Species Flavor)}
  {g : NuclearPdf nuc' (Species Flavor)}

/-- **The scale derivative of the modification ratio for kernels in normal form.** Let the densities
of two nuclei evolve with the flavour-blind matrix `C` of the same four kernels in normal form and
the same coupling on a set `T` of log scales. At every momentum fraction `x ∈ (0, A]` and log scale
in `T` at which the reference density `g_i` does not vanish and the integrals in the convolution
converge for both families, the derivative of the ratio is that of
`hasDerivWithinAt_modificationRatio_of_apply_sub`. Convergence is asked channel by channel in row
`i`: of the integral of the regular part of each kernel, and of that of the plus distribution
`[1 / (1 - z)]₊` in the channels that have a plus part. The leading-order kernels are the case
`loKernelMatrix_eq_flavorBlindMatrix`, and the free nucleon as reference is
`g = ofFreeNucleon Nucleus.proton fN hfN`. -/
theorem hasDerivWithinAt_modificationRatio_flavorBlindMatrix_pairing
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T g.perNucleus)
    (i : Species Flavor) {x τ : ℝ} (hτ : τ ∈ T) (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (hfi : ∀ j, IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular i j z *
        (f.perNucleon j (x / z) (Real.exp τ) / z)) volume 0 1)
    (hgi : ∀ j, IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular i j z *
        (g.perNucleon j (x / z) (Real.exp τ) / z)) volume 0 1)
    (hplus : ∀ j,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff i j = 0 ∨
        IntervalIntegrable (fun z => (1 - z)⁻¹ *
            (f.perNucleon j (x / z) (Real.exp τ) / z - f.perNucleon j x (Real.exp τ))) volume 0 1 ∧
          IntervalIntegrable (fun z => (1 - z)⁻¹ *
            (g.perNucleon j (x / z) (Real.exp τ) / z - g.perNucleon j x (Real.exp τ))) volume 0 1)
    (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) :
    HasDerivWithinAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
              g.perNucleon j (x / z) (Real.exp τ) / z) / g.perNucleon i x (Real.exp τ))) T τ :=
  hasDerivWithinAt_modificationRatio_of_apply_sub
    (fun i j a _ => flavorBlindMatrix_pairing_apply_smul Pqq Pqg Pgq Pgg i j a) hf hg i hτ hx
    (fun j => by
      simp only [sub_div]
      exact flavorBlindMatrix_pairing_apply_sub i j (hfi j) (hgi j)
        (by simpa only [div_one] using hplus j)) h0

/-- **The weak scale derivative of the modification ratio for kernels in normal form.** Let the
densities of two nuclei evolve as in `hasDerivWithinAt_modificationRatio_flavorBlindMatrix_pairing`
on an open set `Ω` of log scales on which the reference density `g_i(x, ·)` does not vanish and the
integrals in the convolution converge at `x` as in that theorem. If the expression of that theorem
is locally integrable on `Ω`, it is the weak derivative of `log Q² ↦ f_i(x, Q²) / g_i(x, Q²)` on
`Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio_flavorBlindMatrix_pairing
    {Ω : Opens ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs Ω f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs Ω g.perNucleus)
    (i : Species Flavor) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber)
    (hfi : ∀ τ ∈ Ω, ∀ j, IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular i j z *
        (f.perNucleon j (x / z) (Real.exp τ) / z)) volume 0 1)
    (hgi : ∀ τ ∈ Ω, ∀ j, IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular i j z *
        (g.perNucleon j (x / z) (Real.exp τ) / z)) volume 0 1)
    (hplus : ∀ τ ∈ Ω, ∀ j,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff i j = 0 ∨
        IntervalIntegrable (fun z => (1 - z)⁻¹ *
            (f.perNucleon j (x / z) (Real.exp τ) / z - f.perNucleon j x (Real.exp τ))) volume 0 1 ∧
          IntervalIntegrable (fun z => (1 - z)⁻¹ *
            (g.perNucleon j (x / z) (Real.exp τ) / z - g.perNucleon j x (Real.exp τ))) volume 0 1)
    (h0 : ∀ τ ∈ Ω, g.perNucleon i x (Real.exp τ) ≠ 0)
    (hR : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
              g.perNucleon j (x / z) (Real.exp τ) / z) / g.perNucleon i x (Real.exp τ))) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio g.perNucleon i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - g.perNucleon j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio g.perNucleon i x (Real.exp τ) - 1) *
            ∑ j, flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing i j fun z =>
              g.perNucleon j (x / z) (Real.exp τ) / z) / g.perNucleon i x (Real.exp τ))) 1 :=
  hasWeakLineDerivOn_of_hasDerivAt hR fun τ hτ =>
    (hasDerivWithinAt_modificationRatio_flavorBlindMatrix_pairing hf hg i hτ hx
      (hfi τ hτ) (hgi τ hτ) (hplus τ hτ) (h0 τ hτ)
      ).hasDerivAt (Ω.isOpen.mem_nhds hτ)

end NormalForm

section LeadingOrder

variable [Fintype Flavor] [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
  {T : Set ℝ} {fN : Pdf (Species Flavor)}

/-- **The modification ratio of unmodified nucleons does not evolve like a density.** Let `f^N`
solve the leading-order evolution equation on a set `T` of log scales, and let the density of one
quark and the gluon density not vanish on `1 / 2 ≤ x < 1` at one log scale in `T` at which the
coupling is not zero and derivatives within `T` are unique, as they are in an interval of positive
length. The nucleus made of
unmodified free nucleons has modification ratio one for these two partons there, and its
modification ratios do not solve the equation on `T`, for `C_F > 0` and `T_F ≥ 0`. The kernels
applied to the ratios would produce a nuclear effect where there is none. -/
theorem not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon
    (hF : 0 < c.cF) (hTF : 0 ≤ c.tF) {τ : ℝ} (hτ : τ ∈ T)
    (hT : UniqueDiffWithinAt ℝ T τ) (hα : αs (Real.exp τ) ≠ 0)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T fN) {q : Flavor}
    (hq : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN (.quark q) x (Real.exp τ) ≠ 0)
    (hg : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN .gluon x (Real.exp τ) ≠ 0) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T
      ((ofFreeNucleon nuc fN hfN).modificationRatio fN) := by
  have hx : (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := by norm_num
  -- The quark density is continuous in the scale, so its ratio is one at nearby scales as well.
  exact not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const hF hTF hτ
    hT hα one_ne_zero
    (((hN.hasDerivWithinAt (.quark q) ⟨one_half_pos, hx.2.le⟩ hτ).continuousWithinAt.eventually_ne
      (hq _ hx)).mono fun _ ht => modificationRatio_ofFreeNucleon hfN ht)
    (fun x hx => modificationRatio_ofFreeNucleon hfN (hq x hx))
    fun x hx => modificationRatio_ofFreeNucleon hfN (hg x hx)

/-- **The ratio of two solutions is not in general a solution.** Under the hypotheses of
`not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon` on the
solution `f^N`, it is false that the modification ratios of every nuclear solution `f^A` solve the
leading-order evolution equation on the same set of log scales. The nucleus made of unmodified free
nucleons is a solution whose ratios do not. -/
theorem not_forall_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio
    (nuc : Nucleus) (hF : 0 < c.cF) (hTF : 0 ≤ c.tF) {τ : ℝ} (hτ : τ ∈ T)
    (hT : UniqueDiffWithinAt ℝ T τ) (hα : αs (Real.exp τ) ≠ 0)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T fN) {q : Flavor}
    (hq : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN (.quark q) x (Real.exp τ) ≠ 0)
    (hg : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN .gluon x (Real.exp τ) ≠ 0) :
    ¬ ∀ f : NuclearPdf nuc (Species Flavor),
      IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f.perNucleus →
        IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T (f.modificationRatio fN) :=
  fun h => not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon
    hF hTF hτ hT hα hfN hN hq hg
    (h _ ((isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff hfN
      (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
      (fun i j a _ => loKernelMatrix_apply_smul c i j a)).2 hN))

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
