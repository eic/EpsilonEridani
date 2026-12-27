/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Evolution
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import EpsilonEridani.QFT.Factorization.Evolution.ConstantDensity

/-!
# The scale dependence of the nuclear modification ratio

The densities of a nucleus and of the free nucleon solve a linear evolution equation. Their
quotient `R_i^A = f_i^A / f_i^N` in general does not: this file computes its derivative in `log Q²`
and gives a ratio that violates the evolution equation. A modification ratio quoted without a hard
scale is therefore incomplete, and it cannot be evolved by applying the evolution kernels to it.

* **The exact derivative.** Write `(C ⊗ f)_i(x) = ∑_j ⟨C_ij, z ↦ f_j(x / z, Q²) / z⟩`. If the two
  densities evolve with the same positively homogeneous kernels and the same coupling, then, where
  `f_i^N` does not vanish,
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ f^A)_i - R_i^A (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivAt_modificationRatio`). The reference may be another nucleus, such as the deuteron. If
  moreover the nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same equation, which is the
  conclusion of the difference theorem of `Nuclear.Evolution`, then
  `∂R_i^A / ∂ log Q² = (αs / 2π) ((C ⊗ δf^A)_i - (R_i^A - 1) (C ⊗ f^N)_i) / f_i^N`
  (`hasDerivAt_modificationRatio_of_sub_ofFreeNucleon`). For the leading-order kernels this holds
  where the integrals of the plus distribution converge for both families, at the same momentum
  fraction and scale (`hasDerivAt_modificationRatio_loKernelMatrix`). The kernels act on the
  densities; the right-hand side involves the reference densities at all momentum fractions `y ≥ x`,
  not the ratios alone.
* **The weak scale derivative.** On an open set of log scales where the reference density does not
  vanish, the same expressions are the weak derivative of `log Q² ↦ R_i^A(x, Q²)`, in the sense of
  `TauCeti.HasWeakLineDerivOn` (`hasWeakLineDerivOn_modificationRatio`,
  `hasWeakLineDerivOn_modificationRatio_of_sub_ofFreeNucleon`,
  `hasWeakLineDerivOn_modificationRatio_loKernelMatrix`). Beyond the hypotheses of the corresponding
  pointwise theorem, the only one is that the scale derivatives of the two densities in the
  statement are locally integrable in `log Q²`.
* **A common constant ratio is stationary.** Let the kernels also depend only on the values of the
  test function on `(-∞, 1]`. If at one scale `f_j^A(y) = r f_j^N(y)` at every `y ≥ x`, for every
  flavour `j` whose kernel `C_ij` is not zero and for `j = i` at `y = x`, with one constant `r > 0`,
  and `f_i^N(x)` is not zero, the derivative of the ratio at `x` is zero at that scale
  (`hasDerivAt_zero_modificationRatio_of_eq_mul`).
* **The ratio is not a solution.** Let `f^N` solve the leading-order evolution equation, and let one
  quark density and the gluon density not vanish on `1 / 2 ≤ x < 1` at one scale at which the
  coupling is not zero; let `C_F > 0` and `T_F ≥ 0`. A nucleus made of unmodified free nucleons
  solves the equation as well, and has `R_i^A = 1` wherever `f_i^N` does not vanish. Its ratios do
  not solve the equation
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
open scoped Topology

variable {Flavor : Type} {nuc : Nucleus}

/-- On an open set without points every function is a weak derivative of every other. -/
private theorem hasWeakLineDerivOn_of_forall_notMem {Ω : Opens ℝ} {u u' : ℝ → ℝ}
    (h : ∀ τ, τ ∉ Ω) : HasWeakLineDerivOn volume Ω u u' 1 :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (fun τ hτ => (h τ hτ).elim)
    (fun τ hτ => (h τ hτ).elim) fun τ hτ => (h τ hτ).elim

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
  have hF := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff f hsmul).1 hf i x hx τ
  have hG := (isDGLAPGeneratorLogScaleEquation_perNucleus_iff g hsmul).1 hg i x
    (g.mem_Ioc_of_perNucleon_ne_zero h0) τ
  simp only [modificationRatio_def]
  convert hF.fun_div hG h0 using 1
  field_simp

/-- **The weak scale derivative of the modification ratio.** Let the densities of two nuclei evolve
with the same positively homogeneous kernels `C` and the same coupling, and let `Ω` be an open set
of log scales on which the reference density `g_i(x, ·)` does not vanish. If the scale derivatives
of `f_i(x, ·)` and `g_i(x, ·)` given by the evolution equation are locally integrable on `Ω`, the
expression of `hasDerivAt_modificationRatio` is the weak derivative of
`log Q² ↦ f_i(x, Q²) / g_i(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs g.perNucleus) (i : Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) {Ω : Opens ℝ}
    (h0 : ∀ τ ∈ Ω, g.perNucleon i x (Real.exp τ) ≠ 0)
    (hfi : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) Ω)
    (hgi : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio g.perNucleon i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) -
          f.modificationRatio g.perNucleon i x (Real.exp τ) *
            ∑ j, C i j fun z => g.perNucleon j (x / z) (Real.exp τ) / z) /
          g.perNucleon i x (Real.exp τ))) 1 := by
  have hR (τ : ℝ) (hτ : τ ∈ Ω) := hasDerivAt_modificationRatio hsmul hf hg i hx (h0 τ hτ)
  have hRc : ContinuousOn (fun τ => f.modificationRatio g.perNucleon i x (Real.exp τ)) Ω :=
    fun τ hτ => (hR τ hτ).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun τ => (g.perNucleon i x (Real.exp τ))⁻¹) Ω := fun τ hτ =>
    (((isDGLAPGeneratorLogScaleEquation_perNucleus_iff g hsmul).1 hg i x
      (g.mem_Ioc_of_perNucleon_ne_zero (h0 τ hτ)) τ).continuousAt.inv₀ (h0 τ hτ)).continuousWithinAt
  have hΩ : IsLocallyClosed (Ω : Set ℝ) := Ω.isOpen.isLocallyClosed
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hRc.locallyIntegrableOn Ω.isOpen.measurableSet) ?_
    fun τ hτ => by simpa using (hR τ hτ).hasFDerivAt.hasLineDerivAt 1
  -- The coefficients `1 / g_i` and `R_i` of the two rates are continuous on `Ω`.
  convert (hfi.sub (hgi.continuousOn_mul hRc hΩ)).mul_continuousOn hgc hΩ using 2 with τ
  simp only [Pi.sub_apply]
  ring

/-- **A common constant ratio is stationary.** Let the densities of two nuclei evolve with the same
kernels `C` and the same coupling. The kernels depend only on the values of the test function on
`(-∞, 1]` and are positively homogeneous. Let `g_i(x)` not vanish at one scale, and let `r > 0` be a
constant with `f_i(x) = r g_i(x)` at that scale. If there also `f_j(y) = r g_j(y)` at all momentum
fractions `y ≥ x`, for every flavour `j` whose kernel `C_ij` is not zero, then the ratio `f_i / g_i`
at `x` has derivative zero at that scale. -/
theorem hasDerivAt_zero_modificationRatio_of_eq_mul (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation C αs g.perNucleus) {i : Flavor} {x τ r : ℝ}
    (h0 : g.perNucleon i x (Real.exp τ) ≠ 0) (hr : 0 < r)
    (hi : f.perNucleon i x (Real.exp τ) = r * g.perNucleon i x (Real.exp τ))
    (hfg : ∀ j, C i j ≠ 0 → ∀ y ≥ x,
      f.perNucleon j y (Real.exp τ) = r * g.perNucleon j y (Real.exp τ)) :
    HasDerivAt (fun s => f.modificationRatio g.perNucleon i x (Real.exp s)) 0 τ := by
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
  convert hasDerivAt_modificationRatio hsmul hf hg i hx h0 using 1
  rw [(modificationRatio_eq_iff h0).2 hi]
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
  have hx : x ∈ Ioc (0 : ℝ) 1 := not_imp_comm.1 (hfN i x _) h0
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

/-- **The weak scale derivative of the modification ratio from the nuclear modification.** Under the
hypotheses of `hasDerivAt_modificationRatio_of_sub_ofFreeNucleon`, let `Ω` be an open set of log
scales on which `f_i^N(x, ·)` does not vanish. If the scale derivatives of `δf_i^A(x, ·)` and
`f_i^N(x, ·)` given by the evolution equation are locally integrable on `Ω`, the expression of that
theorem is the weak derivative of `log Q² ↦ R_i^A(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio_of_sub_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hδ : IsDGLAPGeneratorLogScaleEquation C αs (f - ofFreeNucleon nuc fN hfN).perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs fN) (i : Flavor) {x : ℝ}
    {Ω : Opens ℝ} (h0 : ∀ τ ∈ Ω, fN i x (Real.exp τ) ≠ 0)
    (hδi : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, C i j fun z =>
        (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) Ω)
    (hNi : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio fN i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, C i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, C i j fun z => fN j (x / z) (Real.exp τ) / z) / fN i x (Real.exp τ))) 1 := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  swap
  · -- Outside `(0, 1]` the reference density vanishes, so `Ω` is empty.
    exact hasWeakLineDerivOn_of_forall_notMem fun τ hτ => h0 τ hτ (hfN i x _ hx)
  -- As for the pointwise derivative, `R - 1` is the ratio of `δf` to `f^N`.
  have key := hasWeakLineDerivOn_modificationRatio (Ω := Ω)
    (g := ofFreeNucleon Nucleus.proton fN hfN) hsmul hδ (by rwa [perNucleus_ofFreeNucleon_proton])
    i ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩ (by simpa only [ofFreeNucleon_perNucleon])
    (by simpa only [ofFreeNucleon_perNucleon, perNucleon_sub, Pi.sub_apply])
    (by simpa only [ofFreeNucleon_perNucleon])
  simp only [ofFreeNucleon_perNucleon, perNucleon_sub, Pi.sub_apply] at key
  have hΩ := Ω.isOpen.measurableSet
  refine (((TauCeti.hasWeakLineDerivOn_const 1).add key).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem hΩ] with τ hτ
    exact (modificationRatio_eq_one_add hfN (h0 τ hτ)).symm
  · filter_upwards [ae_restrict_mem hΩ] with τ hτ
    rw [modificationRatio_eq_one_add hfN (h0 τ hτ), add_sub_cancel_left, Pi.add_apply, zero_add]

end Equation

section LeadingOrder

variable [Fintype Flavor] [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
  {fN : Pdf (Species Flavor)}

/-- The bracket in the scale derivative of the modification ratio, written with the nuclear
modification `δf = f^A - f^N` and with `R - 1`, where the plus-distribution integrals converge. -/
private theorem sum_loKernelMatrix_sub_sub_one_mul {f : NuclearPdf nuc (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (i : Species Flavor) {x Q2 : ℝ} (R : ℝ)
    (hx : 0 < x)
    (hfi : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon j (x / z) Q2 / z - f.perNucleon j x Q2)) volume 0 1)
    (hNi : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (fN j (x / z) Q2 / z - fN j x Q2)) volume 0 1) :
    (∑ j, loKernelMatrix c i j fun z => (f.perNucleon j (x / z) Q2 - fN j (x / z) Q2) / z) -
        (R - 1) * (∑ j, loKernelMatrix c i j fun z => fN j (x / z) Q2 / z) =
      (∑ j, loKernelMatrix c i j fun z => f.perNucleon j (x / z) Q2 / z) -
        R * ∑ j, loKernelMatrix c i j fun z => fN j (x / z) Q2 / z := by
  have h (j : Species Flavor) := loKernelMatrix_apply_perNucleon_sub c i j
    (g := ofFreeNucleon nuc fN hfN) hx (hfi j)
    (by simpa only [ofFreeNucleon_perNucleon] using hNi j)
  simp only [ofFreeNucleon_perNucleon] at h
  simp only [h, Finset.sum_sub_distrib]
  ring

/-- **The scale derivative of the modification ratio at leading order.** If the densities of a
nucleus and of the free nucleon evolve with the leading-order kernels and the same coupling, the
derivative of `R_i^A` is that of `hasDerivAt_modificationRatio_of_sub_ofFreeNucleon`, wherever
`f_i^N(x, Q²) ≠ 0` and the integral of the plus distribution `[1 / (1 - z)]₊` in the convolution
converges for both families, at that momentum fraction and scale. -/
theorem hasDerivAt_modificationRatio_loKernelMatrix {f : NuclearPdf nuc (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) (i : Species Flavor) {x τ : ℝ}
    (hfi : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon j (x / z) (Real.exp τ) / z - f.perNucleon j x (Real.exp τ))) volume 0 1)
    (hNi : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (fN j (x / z) (Real.exp τ) / z - fN j x (Real.exp τ))) volume 0 1)
    (h0 : fN i x (Real.exp τ) ≠ 0) :
    HasDerivAt (fun s => f.modificationRatio fN i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, loKernelMatrix c i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, loKernelMatrix c i j fun z => fN j (x / z) (Real.exp τ) / z) /
          fN i x (Real.exp τ))) τ := by
  have hx : x ∈ Ioc (0 : ℝ) 1 := not_imp_comm.1 (hfN i x _) h0
  rw [sum_loKernelMatrix_sub_sub_one_mul hfN i _ hx.1 hfi hNi]
  simpa only [ofFreeNucleon_perNucleon] using
    hasDerivAt_modificationRatio (g := ofFreeNucleon Nucleus.proton fN hfN)
      (fun i j a _ => loKernelMatrix_apply_smul c i j a) hf
      (by rwa [perNucleus_ofFreeNucleon_proton]) i ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩
      (by rwa [ofFreeNucleon_perNucleon])

/-- **The weak scale derivative of the modification ratio at leading order.** Let the densities of a
nucleus and of the free nucleon evolve with the leading-order kernels and the same coupling, and let
`Ω` be an open set of log scales on which `f_i^N(x, ·)` does not vanish and the integral of the plus
distribution `[1 / (1 - z)]₊` in the convolution converges at `x` for both families. If the scale
derivatives of `f_i^A(x, ·)` and `f_i^N(x, ·)` given by the evolution equation are locally
integrable on `Ω`, the expression of `hasDerivAt_modificationRatio_loKernelMatrix` is the weak
derivative of `log Q² ↦ R_i^A(x, Q²)` on `Ω`. -/
theorem hasWeakLineDerivOn_modificationRatio_loKernelMatrix {f : NuclearPdf nuc (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) (i : Species Flavor) {x : ℝ}
    {Ω : Opens ℝ}
    (hfi : ∀ τ ∈ Ω, ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon j (x / z) (Real.exp τ) / z - f.perNucleon j x (Real.exp τ))) volume 0 1)
    (hNi : ∀ τ ∈ Ω, ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (fN j (x / z) (Real.exp τ) / z - fN j x (Real.exp τ))) volume 0 1)
    (h0 : ∀ τ ∈ Ω, fN i x (Real.exp τ) ≠ 0)
    (hfτ : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, loKernelMatrix c i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) Ω)
    (hNτ : LocallyIntegrableOn (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
      ∑ j, loKernelMatrix c i j fun z => fN j (x / z) (Real.exp τ) / z) Ω) :
    HasWeakLineDerivOn volume Ω (fun τ => f.modificationRatio fN i x (Real.exp τ))
      (fun τ => αs (Real.exp τ) / (2 * Real.pi) *
        (((∑ j, loKernelMatrix c i j fun z =>
            (f.perNucleon j (x / z) (Real.exp τ) - fN j (x / z) (Real.exp τ)) / z) -
          (f.modificationRatio fN i x (Real.exp τ) - 1) *
            ∑ j, loKernelMatrix c i j fun z => fN j (x / z) (Real.exp τ) / z) /
          fN i x (Real.exp τ))) 1 := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  swap
  · exact hasWeakLineDerivOn_of_forall_notMem fun τ hτ => h0 τ hτ (hfN i x _ hx)
  have key := hasWeakLineDerivOn_modificationRatio (Ω := Ω)
    (g := ofFreeNucleon Nucleus.proton fN hfN) (fun i j a _ => loKernelMatrix_apply_smul c i j a) hf
    (by rwa [perNucleus_ofFreeNucleon_proton]) i
    ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩ (by simpa only [ofFreeNucleon_perNucleon]) hfτ
    (by simpa only [ofFreeNucleon_perNucleon])
  simp only [ofFreeNucleon_perNucleon] at key
  refine key.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with τ hτ
  rw [sum_loKernelMatrix_sub_sub_one_mul hfN i _ hx.1 (hfi τ hτ) (hNi τ hτ)]

/-- **The modification ratio of unmodified nucleons does not evolve like a density.** Let `f^N`
solve the leading-order evolution equation, and let the density of one quark and the gluon density
not vanish on `1 / 2 ≤ x < 1` at one scale at which the coupling is not zero. The nucleus made of
unmodified free nucleons has modification ratio one for these two partons there, and its
modification ratios do not solve the equation, for `C_F > 0` and `T_F ≥ 0`. The kernels applied to
the ratios would produce a nuclear effect where there is none. -/
theorem not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon
    (hF : 0 < c.cF) (hT : 0 ≤ c.tF) {τ : ℝ} (hα : αs (Real.exp τ) ≠ 0)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) {q : Flavor}
    (hq : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN (.quark q) x (Real.exp τ) ≠ 0)
    (hg : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN .gluon x (Real.exp τ) ≠ 0) :
    ¬ IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs
      ((ofFreeNucleon nuc fN hfN).modificationRatio fN) := by
  -- The densities are continuous in the scale, so the ratios are one at nearby scales as well.
  have h1 {i : Species Flavor} (hi : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN i x (Real.exp τ) ≠ 0) :
      ∀ x ∈ Ico (1 / 2 : ℝ) 1, ∀ᶠ t in 𝓝 τ,
        (ofFreeNucleon nuc fN hfN).modificationRatio fN i x (Real.exp t) = 1 := fun x hx =>
    ((hN.hasDerivAt i ⟨one_half_pos.trans_le hx.1, hx.2.le⟩ τ).continuousAt.eventually_ne
      (hi x hx)).mono fun _ ht => modificationRatio_ofFreeNucleon hfN ht
  exact not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_of_eventually_eq_const hF hT hα
    one_ne_zero (h1 hq) (h1 hg)

/-- **The ratio of two solutions is not in general a solution.** Under the hypotheses of
`not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon` on the
solution `f^N`, it is false that the modification ratios of every nuclear solution `f^A` solve the
leading-order evolution equation. The nucleus made of unmodified free nucleons is a solution whose
ratios do not. -/
theorem not_forall_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio
    (nuc : Nucleus) (hF : 0 < c.cF) (hT : 0 ≤ c.tF) {τ : ℝ} (hα : αs (Real.exp τ) ≠ 0)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) {q : Flavor}
    (hq : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN (.quark q) x (Real.exp τ) ≠ 0)
    (hg : ∀ x ∈ Ico (1 / 2 : ℝ) 1, fN .gluon x (Real.exp τ) ≠ 0) :
    ¬ ∀ f : NuclearPdf nuc (Species Flavor),
      IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus →
        IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs (f.modificationRatio fN) :=
  fun h => not_isDGLAPGeneratorLogScaleEquation_loKernelMatrix_modificationRatio_ofFreeNucleon
    hF hT hα hfN hN hq hg (h _ ((isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff hfN
      (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
      (fun i j a _ => loKernelMatrix_apply_smul c i j a)).2 hN))

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
