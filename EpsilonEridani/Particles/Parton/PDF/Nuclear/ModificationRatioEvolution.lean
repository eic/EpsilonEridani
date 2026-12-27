/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Evolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
import EpsilonEridani.QFT.Factorization.Evolution.ConstantDensity

/-!
# The scale dependence of the nuclear modification ratio

The densities of a nucleus and of the free nucleon solve a linear evolution equation. Their
quotient `R_i^A = f_i^A / f_i^N` in general does not: this file computes its derivative in `log Q²`
and gives a ratio that violates the evolution equation. A modification ratio quoted without a hard
scale is therefore incomplete, and it cannot be evolved by applying the evolution kernels to it.

* **The exact derivative.** Write `(C ⊗ f)_i(x) = ∑_j ⟨C_ij, z ↦ f_j(x / z, Q²) / z⟩`. If the two
  densities evolve with the same kernels and coupling, then
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ f^A)_i - R_i^A (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivAt_modificationRatio`). The reference may be another nucleus, such as the deuteron. In
  terms of the nuclear modification `δf_i^A = f_i^A - f_i^N`,
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ δf^A)_i - (R_i^A - 1) (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivAt_modificationRatio_of_sub_ofFreeNucleon`, and for the leading-order kernels
  `hasDerivAt_modificationRatio_loKernelMatrix`). The kernels act on the densities; the right-hand
  side involves the reference densities at all momentum fractions `y ≥ x`, not the ratios alone.
* **A common constant ratio is stationary.** If at one scale `f_j^A(y) = r f_j^N(y)` for every
  flavour `j` and every `y ≥ x`, with one constant `r > 0`, the derivative of the ratio at `x` is
  zero at that scale (`hasDerivAt_modificationRatio_zero_of_eq_mul`).
* **The ratio is not a solution.** A nucleus made of unmodified free nucleons has `R_i^A = 1` at
  every scale, wherever the reference does not vanish. This family of ratios does not solve the
  leading-order evolution equation
  (`not_isDGLAPGeneratorLogScaleEquation_modificationRatio_ofFreeNucleon`): evolved as if it were a
  density, the ratio one would acquire a nuclear effect that is not there.

The derivatives are taken at a fixed momentum fraction and exist because the evolution equation
gives the derivatives of the densities. No differentiability of the densities in the momentum
fraction is assumed. That the two targets share their kernels is a hypothesis, as in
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

variable {Flavor : Type} {nuc : Nucleus}

section Equation

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}
  {nuc' : Nucleus} {f : NuclearPdf nuc Flavor} {g : NuclearPdf nuc' Flavor}

/-- **The scale derivative of the modification ratio.** Let the densities of two nuclei evolve with
the same positively homogeneous kernels `C` and the same coupling. At every momentum fraction
`x ∈ (0, A]` and scale at which the reference density `g_i` does not vanish, the ratio
`R_i = f_i / g_i` has the derivative

`∂R_i(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) (∑_j ⟨C_ij, z ↦ f_j(x / z, Q²) / z⟩`
`  - R_i(x, Q²) ∑_j ⟨C_ij, z ↦ g_j(x / z, Q²) / z⟩) / g_i(x, Q²)`.

The free nucleon as reference is `g = ofFreeNucleon Nucleus.proton fN hfN`. -/
theorem hasDerivAt_modificationRatio
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs g.perNucleus) (i : Flavor) {x τ : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) :
    HasDerivAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
          f.modificationRatio g.perNucleon i x (Real.exp τ) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) τ := by
  have hx' : x ∈ Ioc (0 : ℝ) nuc'.massNumber := by
    by_contra h
    exact h0 (g.perNucleon_eq_zero_of_notMem i x _ h)
  have hF := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff f hsmul).1 hf i x hx τ
  have hG := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff g hsmul).1 hg i x hx' τ
  simp only [modificationRatio_def]
  convert hF.fun_div hG h0 using 1
  field_simp

/-- **A common constant ratio is stationary.** Let the densities of two nuclei evolve with the same
kernels and coupling. If at one scale the densities of every flavour `j` satisfy `f_j = r g_j` at
all momentum fractions `y ≥ x`, with one constant `r > 0`, then the ratio `f_i / g_i` at `x` has
derivative zero at that scale. The constant has to be common to all flavours that feed `i`. -/
theorem hasDerivAt_modificationRatio_zero_of_eq_mul (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs g.perNucleus) (i : Flavor) {x τ r : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) (hr : 0 < r)
    (hfg : ∀ j, ∀ y ≥ x, f.perNucleon j y (Real.exp τ) = r * g.perNucleon j y (Real.exp τ)) :
    HasDerivAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s)) 0 τ := by
  have hconv (j : Flavor) : (C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) =
      r * C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z := by
    rw [← hsmul i j r hr]
    refine hC i j fun z hz => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc]
    rcases le_or_gt z 0 with hz0 | hz0
    · -- For `z ≤ 0` the parent momentum fraction `x / z` is not positive.
      have hxz : ¬ 0 < x / z := (div_nonpos_of_nonneg_of_nonpos hx.1.le hz0).not_gt
      rw [f.perNucleon_eq_zero_of_notMem _ _ _ fun h => hxz h.1,
        g.perNucleon_eq_zero_of_notMem _ _ _ fun h => hxz h.1, mul_zero]
    · rw [hfg j _ (le_div_self hx.1.le hz0 hz)]
  convert hasDerivAt_modificationRatio hsmul hf hg i hx h0 using 1
  rw [(modificationRatio_eq_iff h0).2 (hfg i x le_rfl)]
  simp only [hconv, ← Finset.mul_sum, sub_self, zero_div, mul_zero]

/-- **The scale derivative of the modification ratio from the nuclear modification.** Let the
nuclear modification `δf_i^A = f_i^A - f_i^N` and the free-nucleon densities solve the evolution
equation of the same positively homogeneous kernels `C` and the same coupling; the first is the
conclusion of the difference theorem
`isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon`. Where `f_i^N(x, Q²) ≠ 0`,

`∂R_i^A(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) (∑_j ⟨C_ij, z ↦ δf_j^A(x / z, Q²) / z⟩`
`  - (R_i^A(x, Q²) - 1) ∑_j ⟨C_ij, z ↦ f_j^N(x / z, Q²) / z⟩) / f_i^N(x, Q²)`. -/
theorem hasDerivAt_modificationRatio_of_sub_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hδ : IsDGLAPGeneratorLogScaleEquation C αs (f - ofFreeNucleon nuc fN hfN).perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs fN) (i : Flavor) {x τ : ℝ}
    (h0 : fN i x (Real.exp τ) ≠ 0) :
    HasDerivAt (fun s => f.modificationRatio fN i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) / fN i x (Real.exp τ))) τ := by
  have hx : x ∈ Ioc (0 : ℝ) 1 := by
    by_contra h
    exact h0 (hfN i x _ h)
  -- The free nucleon is the nucleus with `A = 1`, and `R - 1` is the ratio of `δf` to `f^N`.
  have key := hasDerivAt_modificationRatio (g := ofFreeNucleon Nucleus.proton fN hfN) hsmul hδ
    (by rwa [perNucleus_ofFreeNucleon_proton]) i ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩
    (by rwa [ofFreeNucleon_perNucleon])
  simp only [ofFreeNucleon_perNucleon, perNucleon_sub, Pi.sub_apply] at key
  rw [modificationRatio_eq_one_add hfN h0, add_sub_cancel_left]
  -- The reference density does not vanish at nearby scales either.
  have hne := (hN.hasDerivAt i hx τ).continuousAt.eventually_ne h0
  exact (key.const_add 1).congr_of_eventuallyEq
    (hne.mono fun s hs => modificationRatio_eq_one_add hfN hs)

end Equation

section LeadingOrder

variable [Fintype Flavor] [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
  {fN : Pdf (Species Flavor)}

/-- **The scale derivative of the modification ratio at leading order.** If the densities of a
nucleus and of the free nucleon evolve with the leading-order kernels and the same coupling, the
derivative of `R_i^A` is that of `hasDerivAt_modificationRatio_of_sub_ofFreeNucleon`, wherever
`f_i^N(x, Q²) ≠ 0`. The convergence hypotheses are those of the difference theorem
`isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon`. -/
theorem hasDerivAt_modificationRatio_loKernelMatrix {f : NuclearPdf nuc (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN)
    (hfi : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, nuc.massNumber * xA ≤ 1 → ∀ τ,
      IntervalIntegrable (fun z => (1 - z)⁻¹ *
        (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA z -
          f.perNucleus j xA (Real.exp τ))) volume 0 1)
    (hNi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => fN j w (Real.exp τ)) x z - fN j x (Real.exp τ))) volume 0 1)
    (i : Species Flavor) {x τ : ℝ} (h0 : fN i x (Real.exp τ) ≠ 0) :
    HasDerivAt (fun s => f.modificationRatio fN i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, loKernelMatrix c i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, loKernelMatrix c i j fun z => fN j (x / z) (Real.exp τ) / z) /
          fN i x (Real.exp τ))) τ :=
  hasDerivAt_modificationRatio_of_sub_ofFreeNucleon hfN
    (fun i j a _ => loKernelMatrix_apply_smul c i j a)
    (isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon c hfN hf hN
      hfi hNi) hN i h0

/-- **The modification ratio does not evolve like a density.** Take a nucleus made of unmodified
free nucleons, whose densities do not vanish on `0 < x < 1`. Its modification ratios are one there
at every scale, and they do not solve the leading-order evolution equation, for `C_F > 0`,
`T_F ≥ 0`, at least one quark flavour and a coupling that is not zero at some scale. The kernels
applied to the ratios would produce a nuclear effect where there is none. -/
theorem not_isDGLAPGeneratorLogScaleEquation_modificationRatio_ofFreeNucleon [Nonempty Flavor]
    (hF : 0 < c.cF) (hT : 0 ≤ c.tF) {τ : ℝ} (hα : αs (Real.exp τ) ≠ 0)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (h0 : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t, fN i x (Real.exp t) ≠ 0) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs
      ((ofFreeNucleon nuc fN hfN).modificationRatio fN) :=
  not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eqOn_const hF hT hα one_ne_zero
    fun i t x hx => modificationRatio_ofFreeNucleon hfN (h0 i x hx t)

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
