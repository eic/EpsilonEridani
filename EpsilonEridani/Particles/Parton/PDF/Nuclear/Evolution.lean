/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# Evolution of nuclear parton densities with target-independent kernels

The collinear evolution kernels are determined by the splitting of partons, not by the target in
which the partons are found, so the densities of every nucleus and of the free nucleon solve the
same evolution equation. This file proves what follows for the per-nucleon densities `f_i^A` of
`NuclearPdf`. The kernels are a matrix `C` of coefficient functionals, and the equation is
`IsDGLAPGeneratorLogScaleEquation C αs`, imposed on momentum fractions in `(0, 1]`. A nucleus
satisfies it in its per-nucleus variable `x_A = x / A`, through `NuclearPdf.perNucleus`.

* **The nucleus drops out of the equation.** In the per-nucleon momentum fraction `x ∈ (0, A]` it
  reads `∂f_i^A(x, Q²) / ∂ log Q² = (αs / 2π) ∑_j ⟨C_ij, z ↦ f_j^A(x / z, Q²) / z⟩`
  (`isDGLAPGeneratorLogScaleEquation_perNucleus_iff`). The mass number enters only through the
  support of the density. The reason is that a kernel only sees the ratio `z` of momentum
  fractions, so it does not see the rescaling `x ↦ x / A`. Accordingly the free-nucleon densities,
  extended by zero to `(0, A]` (`ofFreeNucleon`), solve the equation of the nucleus exactly when
  they solve their own (`isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff`).
* **The difference theorem.** The nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same
  equation (`isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon`, and for the
  leading-order kernels
  `isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon`). This is the
  sense in which nuclear effects evolve: the kernels act on densities, and the ratio
  `f_i^A / f_i^N` is a quotient of solutions rather than a solution.
* **One evolution operator serves every nucleus.** The per-nucleon moments
  `∫_0^A x ^ n f_i^A(x, Q²) dx` at two scales are related by `momentEvolution S n`, in which the
  nucleus does not appear (`integral_pow_mul_perNucleon_eq_momentEvolution_mulVec`).
* **No modification at one scale means none at any scale.** Densities of two nuclei that agree
  almost everywhere at one scale agree almost everywhere at every scale
  (`perNucleon_ae_eq_of_isMomentSolution`). In particular, if the nuclear densities coincide with
  the free-nucleon ones at one scale, they do so at every scale
  (`perNucleon_ae_eq_freeNucleon_of_isMomentSolution`), and every modification ratio is one
  (`modificationRatio_ae_eq_one_of_isMomentSolution`).

## Scope of the statements

That one matrix `C` and one coupling serve every target is the hypothesis of these theorems, not a
conclusion: it is the content of leading-twist collinear factorisation. Corrections suppressed by
powers of `1 / Q²` do depend on the target and are not described by this equation.

The difference theorem needs the kernels to act linearly on the densities, which for kernels with
plus distributions holds where the defining integrals converge; this is an explicit hypothesis.
The statements on moments assume that the moments solve the moment-space system from some order
`k` on. `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector` derives this from the
equation in the momentum fraction. The order `k` is left free because low moments of the gluon and
sea densities diverge at small momentum fraction: the momentum moment is `k = 1`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413, §2.
* R. Abdul Khalek, J. J. Ethier, E. R. Nocera and J. Rojo, *nNNPDF3.0: evidence for a modified
  partonic structure in heavy nuclei*, Eur. Phys. J. C **82** (2022) 507.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set Matrix
open QFT.Factorization QFT.Factorization.Evolution QFT.Factorization.Convolution

variable {Flavor : Type} {nuc : Nucleus}

/-! ### The free nucleon in the variables of a nucleus, and differences of densities -/

/-- The free-nucleon densities `fN`, vanishing outside `(0, 1]`, read as per-nucleon densities of
the nucleus `nuc`, zero for `1 < x ≤ A`. This is the reference against which the modification of
the densities of `nuc` is measured. -/
def ofFreeNucleon (nuc : Nucleus) (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) : NuclearPdf nuc Flavor where
  perNucleon := fN
  perNucleon_eq_zero_of_notMem i x Q2 hx :=
    hfN i x Q2 fun h => hx ⟨h.1, h.2.trans nuc.one_le_cast_massNumber⟩

@[simp]
lemma ofFreeNucleon_perNucleon (fN : Pdf Flavor)
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) :
    (ofFreeNucleon nuc fN hfN).perNucleon = fN :=
  (rfl)

/-- The difference of two families of densities of the same nucleus. With the free nucleon as
subtrahend, `f - ofFreeNucleon nuc fN hfN` is the nuclear modification `δf_i^A = f_i^A - f_i^N`. -/
instance : Sub (NuclearPdf nuc Flavor) where
  sub f g :=
    { perNucleon := f.perNucleon - g.perNucleon
      perNucleon_eq_zero_of_notMem := fun i x Q2 hx => by
        simp [f.perNucleon_eq_zero_of_notMem i x Q2 hx, g.perNucleon_eq_zero_of_notMem i x Q2 hx] }

@[simp]
lemma sub_perNucleon (f g : NuclearPdf nuc Flavor) :
    (f - g).perNucleon = f.perNucleon - g.perNucleon :=
  (rfl)

@[simp]
lemma sub_perNucleus (f g : NuclearPdf nuc Flavor) :
    (f - g).perNucleus = f.perNucleus - g.perNucleus := by
  funext i xA Q2
  simp [mul_sub]

/-! ### The evolution equation in the per-nucleon momentum fraction -/

section Equation

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}

/-- A nonzero constant factor cancels from a derivative statement. -/
private lemma hasDerivAt_const_mul_const_mul_iff {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} {g' τ : ℝ} :
    HasDerivAt (fun s => c * g s) (c * g') τ ↔ HasDerivAt g g' τ :=
  ⟨fun h => by simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹, fun h => h.const_mul c⟩

/-- The momentum fractions `A x_A` with `x_A ∈ (0, 1]` are the `x ∈ (0, A]`. -/
private lemma forall_mem_Ioc_mul_massNumber_iff (nuc : Nucleus) {p : ℝ → Prop} :
    (∀ xA ∈ Ioc (0 : ℝ) 1, p (nuc.massNumber * xA)) ↔ ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, p x := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  refine ⟨fun h x hx => ?_, fun h xA hxA =>
    h _ ⟨mul_pos hA hxA.1, mul_le_of_le_one_right hA.le hxA.2⟩⟩
  simpa only [mul_div_cancel₀ x hA.ne'] using
    h (x / nuc.massNumber) ⟨div_pos hx.1 hA, (div_le_one hA).mpr hx.2⟩

/-- **The nucleus does not enter the evolution equation.** For kernels that depend only on the
values of the test function on `(0, 1]` and are positively homogeneous, as all kernels in normal
form are, the per-nucleus densities solve the evolution equation on `x_A ∈ (0, 1]` exactly when
the per-nucleon densities satisfy, at every `x ∈ (0, A]`,

`∂f_i^A(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) ∑_j ⟨C_ij, z ↦ f_j^A(x / z, Q²) / z⟩`.

The right-hand side does not mention the nucleus: the mass number is only the end of the support
of `f^A`. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_iff (f : NuclearPdf nuc Flavor)
    (hC : ∀ i j, DependsOn (C i j) (Ioc 0 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) :
    IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus ↔
      ∀ i, ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, ∀ τ,
        HasDerivAt (fun s => f.perNucleon i x (Real.exp s))
          (αs (Real.exp τ) / (2 * Real.pi) *
            ∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) τ := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hA2 : (0 : ℝ) < (nuc.massNumber : ℝ) ^ 2 := by positivity
  -- The convolution at `x_A` in the per-nucleus variable, written in the per-nucleon one.
  have hconv (i j : Flavor) (xA Q2 : ℝ) :
      CoefficientFunctional.convolve (C i j) (fun w => f.perNucleus j w Q2) xA =
        (nuc.massNumber : ℝ) ^ 2 *
          C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) Q2 / z := by
    rw [CoefficientFunctional.convolve_def, ← hsmul i j _ hA2]
    refine hC i j fun z hz => ?_
    simp only [mellinTestFunction_eq_ite, perNucleus_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [mul_div_assoc, mul_div_assoc]
    · -- For `z < x_A` the parent momentum fraction `A x_A / z` is beyond the support.
      have hz1 : (nuc.massNumber : ℝ) < nuc.massNumber * xA / z := by
        rw [lt_div_iff₀ hz.1]
        exact mul_lt_mul_of_pos_left (not_le.mp h) hA
      rw [f.perNucleon_eq_zero_of_notMem j _ Q2 fun h' => hz1.not_ge h'.2, zero_div, mul_zero]
  have hrhs (i : Flavor) (xA τ : ℝ) :
      dglapGeneratorRhsLogScale C αs f.perNucleus i xA τ =
        (nuc.massNumber : ℝ) ^ 2 * (αs (Real.exp τ) / (2 * Real.pi) *
          ∑ j, C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) (Real.exp τ) / z) := by
    simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply, hconv, ← Finset.mul_sum]
    ring
  simp only [isDGLAPGeneratorLogScaleEquation_iff, hrhs, perNucleus_apply,
    hasDerivAt_const_mul_const_mul_iff hA2.ne', ← forall_mem_Ioc_mul_massNumber_iff nuc]

/-- **The free nucleon evolves in the variables of a nucleus as it does in its own.** For kernels
that depend only on the values of the test function on `(-∞, 1]` and are positively homogeneous,
the free-nucleon densities, read as densities of the nucleus `nuc`, solve the evolution equation
exactly when the free-nucleon densities themselves do. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) :
    IsDGLAPGeneratorLogScaleEquation C αs (ofFreeNucleon nuc fN hfN).perNucleus ↔
      IsDGLAPGeneratorLogScaleEquation C αs fN := by
  have hA2 : (0 : ℝ) < (nuc.massNumber : ℝ) ^ 2 := by
    have := nuc.cast_massNumber_pos (α := ℝ)
    positivity
  have hrhs (i : Flavor) {xA : ℝ} (hxA : xA ∈ Ioc (0 : ℝ) 1) (τ : ℝ) :
      dglapGeneratorRhsLogScale C αs (ofFreeNucleon nuc fN hfN).perNucleus i xA τ =
        (nuc.massNumber : ℝ) ^ 2 *
          dglapGeneratorRhsLogScale C αs fN i (nuc.massNumber * xA) τ := by
    have hconv (j : Flavor) := CoefficientFunctional.convolve_const_mul_comp_mul (hsmul i j)
      (fun y hy => hfN j y (Real.exp τ) fun h => hy.not_ge h.2) nuc.one_le_cast_massNumber hA2
      hxA.1
    simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply, perNucleus_apply,
      ofFreeNucleon_perNucleon, hconv, ← Finset.mul_sum]
    ring
  simp only [isDGLAPGeneratorLogScaleEquation_iff]
  refine forall_congr' fun i => Iff.trans (forall₃_congr fun xA hxA τ => ?_)
    ((forall_mem_Ioc_mul_massNumber_iff nuc (p := fun x => ∀ τ, HasDerivAt
      (fun s => fN i x (Real.exp s)) (dglapGeneratorRhsLogScale C αs fN i x τ) τ)).trans
      ⟨fun h x hx => h x ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩, fun h x hx τ => ?_⟩)
  · simp only [hrhs i hxA, perNucleus_apply, ofFreeNucleon_perNucleon,
      hasDerivAt_const_mul_const_mul_iff hA2.ne']
  · rcases le_or_gt x 1 with h1 | h1
    · exact h x ⟨hx.1, h1⟩ τ
    · -- Beyond `x = 1` both sides of the equation vanish.
      have h0 : dglapGeneratorRhsLogScale C αs fN i x τ = 0 := by
        simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply,
          CoefficientFunctional.convolve_of_one_lt (hC i _)
            (CoefficientFunctional.apply_zero_of_smul (hsmul i _)) _ h1,
          Finset.sum_const_zero, mul_zero]
      simp only [h0, hfN i x _ fun h => h1.not_ge h.2]
      exact hasDerivAt_const τ 0

/-- **The difference theorem.** If the densities of a nucleus and of the free nucleon evolve with
the same kernels `C` and coupling, then so does the nuclear modification `δf_i^A = f_i^A - f_i^N`,
with `f_i^N` extended by zero above `x = 1`. The kernels depend only on the values of the test
function on `(-∞, 1]`, are positively homogeneous, and are subtractive on a set `S` of test
functions containing those of the two families. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs fN) {S : Set (ℝ → ℝ)}
    (hsub : ∀ i j, ∀ φ ∈ S, ∀ ψ ∈ S, C i j (φ - ψ) = C i j φ - C i j ψ)
    (hfS : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, ∀ τ,
      mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA ∈ S)
    (hNS : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, ∀ τ, mellinTestFunction
      (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA ∈ S) :
    IsDGLAPGeneratorLogScaleEquation C αs (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  rw [sub_perNucleus]
  exact hf.sub ((isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff hfN hC hsmul).mpr hN)
    hsub hfS hNS

end Equation

/-! ### The difference theorem for the leading-order kernels -/

/-- If the integrand of `[1 / (1 - z)]₊` against the test function of a density at `0 < x`
converges, then the test function divided by `z` is integrable: it vanishes below `x`. -/
private lemma intervalIntegrable_mellinTestFunction_div {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - mellinTestFunction f x 1)) volume 0 1) :
    IntervalIntegrable (fun z => mellinTestFunction f x z / z) volume 0 1 := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand h
  -- On the support `x ≤ z` of the test function, `1 / z` is the continuous `1 / max x z`.
  have hc : ContinuousOn (fun z : ℝ => (max x z)⁻¹) (uIcc 0 1) :=
    (Continuous.inv₀ (by fun_prop) fun z => (lt_max_of_lt_left hx).ne').continuousOn
  refine (hφ.continuousOn_mul hc).congr fun z _ => ?_
  rcases le_or_gt x z with hxz | hzx
  · simp only [max_eq_right hxz, div_eq_inv_mul]
  · simp only [mellinTestFunction_of_lt f hzx, mul_zero, zero_div]

/-- **The difference theorem at leading order.** If the densities of a nucleus and of the free
nucleon evolve with the leading-order kernels and the same coupling, then so does the nuclear
modification `δf_i^A = f_i^A - f_i^N`. The hypotheses are that the integral of the plus distribution
`[1 / (1 - z)]₊` in the convolution converges for both families, at every momentum fraction in
`(0, 1]` and every scale; the remaining integrals then converge as well. -/
theorem isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon
    [Fintype Flavor] [DecidableEq Flavor] (c : QFT.QCD.ColorFactors) {αs : RunningCoupling}
    {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN)
    (hfi : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA z -
        f.perNucleus j xA (Real.exp τ))) volume 0 1)
    (hNi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => fN j w (Real.exp τ)) x z - fN j x (Real.exp τ))) volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs
      (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  -- The test functions on which the leading-order kernels are subtractive.
  let S : Set (ℝ → ℝ) := {φ | IntervalIntegrable (fun z => φ z / z) volume 0 1 ∧
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1}
  have hS {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (h : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction g x z - g x)) volume 0 1) :
      mellinTestFunction g x ∈ S := by
    rw [← mellinTestFunction_one g hx.2] at h
    exact ⟨intervalIntegrable_mellinTestFunction_div hx.1 h, h⟩
  refine isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon hfN
    (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
    (fun i j a _ => loKernelMatrix_apply_smul c i j a) hf hN (S := S)
    (fun i j φ hφ ψ hψ => loKernelMatrix_apply_sub c i j hφ.1 hψ.1 hφ.2 hψ.2)
    (fun j xA hxA τ => hS hxA (hfi j xA hxA τ)) fun j xA hxA τ => hS hxA ?_
  -- The test function of the rescaled free density at `x_A` is that of the free one at `A x_A`.
  simp only [perNucleus_apply, ofFreeNucleon_perNucleon, mellinTestFunction_const_mul_comp_mul
    (fun y hy => hfN j y (Real.exp τ) fun h => hy.not_ge h.2) nuc.one_le_cast_massNumber _ hxA.1,
    Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt (nuc.massNumber * xA) 1 with h1 | h1
  · refine ((hNi j _ ⟨mul_pos nuc.cast_massNumber_pos hxA.1, h1⟩ τ).const_mul
      ((nuc.massNumber : ℝ) ^ 2)).congr fun z _ => ?_
    ring
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun z hz => ?_
    rw [uIoc_of_le zero_le_one] at hz
    simp [hfN j _ _ fun h => h1.not_ge h.2, mellinTestFunction_of_lt _ (hz.2.trans_lt h1)]

/-! ### One evolution operator for every nucleus -/

/-- The moment integrals over `(0, A]` as integrals over any `[0, B]` containing the support. -/
private lemma setIntegral_Icc_pow_mul_perNucleon (f : NuclearPdf nuc Flavor) {B : ℝ}
    (hB : (nuc.massNumber : ℝ) ≤ B) (n : ℕ) (i : Flavor) (Q : ℝ) :
    ∫ x in Icc 0 B, x ^ n * f.perNucleon i x Q =
      ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q := by
  rw [intervalIntegral.integral_of_le nuc.cast_massNumber_pos.le]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (fun x hx => ⟨hx.1.le, hx.2.trans hB⟩) fun x hx => ?_
  rw [f.perNucleon_eq_zero_of_notMem i x Q hx.2, mul_zero]

/-- Integrability of a moment integrand over `(0, A]` gives it over any `[0, B]`. -/
private lemma integrableOn_Icc_pow_mul_perNucleon (f : NuclearPdf nuc Flavor) {k : ℕ} {i : Flavor}
    {Q : ℝ}
    (h : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber)
    (B : ℝ) : IntegrableOn (fun x => x ^ k * f.perNucleon i x Q) (Icc 0 B) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le nuc.cast_massNumber_pos.le] at h
  refine (h.integrable_of_forall_notMem_eq_zero fun x hx => ?_).integrableOn
  rw [f.perNucleon_eq_zero_of_notMem i x Q hx, mul_zero]

section Moments

variable [Fintype Flavor] {S : DglapMomentSystem Flavor}

/-- **One evolution operator serves every nucleus.** If the `n`-th moments of the per-nucleus
densities solve the moment-space system `S`, the per-nucleon moments `∫_0^A x ^ n f_i^A(x, Q²) dx`
at the scale `Q` are the evolution operator `momentEvolution S n` applied to those at `Q0`. The
operator depends on the kernels, the coupling and the two scales; the nucleus enters only through
the moments at `Q0`. -/
theorem integral_pow_mul_perNucleon_eq_momentEvolution_mulVec [DecidableEq Flavor]
    (f : NuclearPdf nuc Flavor) {n : ℕ} (hf : IsMomentSolution S n (momentVector f.perNucleus n))
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q) :
    (fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q : ℝ) : ℂ)) =
      momentEvolution S n (Real.log Q0) (Real.log Q) *ᵥ
        fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q0 : ℝ) : ℂ) := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by simp
  -- The per-nucleon moments are the per-nucleus ones up to a factor depending only on `A`, `n`.
  have hmom {Q' : ℝ} (hQ' : 0 < Q') :
      (fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q' : ℝ) : ℂ)) =
        ((nuc.massNumber : ℂ)⁻¹ * (nuc.massNumber : ℂ) ^ n) •
          momentVector f.perNucleus n (Real.log Q') := by
    funext i
    have h := congrArg Complex.ofReal (f.pow_mul_mellinMoment_perNucleus n i Q')
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] at h
    rw [Pi.smul_apply, momentVector_apply, Real.exp_log hQ', smul_eq_mul, mul_assoc, h,
      inv_mul_cancel_left₀ hA]
  rw [hmom hQ, hmom hQ0, mulVec_smul, ← hf.eq_momentEvolution_mulVec]

/-- **The nucleus enters only through the initial condition.** Let the moments of order `n ≥ k` of
the densities of two nuclei solve the same moment-space system. If the per-nucleon densities agree
almost everywhere at the scale `Q0`, for every flavour, then they agree almost everywhere at every
scale `Q` at which their `k`-th moments converge. -/
theorem perNucleon_ae_eq_of_isMomentSolution {nuc' : Nucleus} {f : NuclearPdf nuc Flavor}
    {g : NuclearPdf nuc' Flavor} {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hg : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector g.perNucleus n))
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (g.perNucleon i · Q0)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber)
    (hgi : IntervalIntegrable (fun x => x ^ k * g.perNucleon i x Q) volume 0 nuc'.massNumber) :
    (f.perNucleon i · Q) =ᵐ[volume] (g.perNucleon i · Q) := by
  classical
  set B : ℝ := max nuc.massNumber nuc'.massNumber with hB
  have hfB : (nuc.massNumber : ℝ) ≤ B := le_max_left _ _
  have hgB : (nuc'.massNumber : ℝ) ≤ B := le_max_right _ _
  -- The moments agree at `Q0`, hence at `Q`, since one evolution operator carries both.
  have hmom0 (n : ℕ) (j : Flavor) :
      ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon j x Q0 =
        ∫ x in (0 : ℝ)..nuc'.massNumber, x ^ n * g.perNucleon j x Q0 := by
    rw [← f.setIntegral_Icc_pow_mul_perNucleon hfB, ← g.setIntegral_Icc_pow_mul_perNucleon hgB]
    exact integral_congr_ae (ae_restrict_of_ae ((h0 j).mono fun x hx => congrArg (x ^ n * ·) hx))
  have hmom (n : ℕ) (hn : k ≤ n) :
      ∫ x in Icc 0 B, x ^ n * f.perNucleon i x Q = ∫ x in Icc 0 B, x ^ n * g.perNucleon i x Q := by
    rw [f.setIntegral_Icc_pow_mul_perNucleon hfB, g.setIntegral_Icc_pow_mul_perNucleon hgB]
    have hF := f.integral_pow_mul_perNucleon_eq_momentEvolution_mulVec (hf n hn) hQ0 hQ
    have hG := g.integral_pow_mul_perNucleon_eq_momentEvolution_mulVec (hg n hn) hQ0 hQ
    simp only [hmom0] at hF
    exact Complex.ofReal_injective (congrFun (hF.trans hG.symm) i)
  -- A function on `[0, B]` is determined by its moments; apply this to `x ^ k f` and `x ^ k g`.
  have hae := ae_eq_of_forall_setIntegral_Icc_pow_mul_eq
    (f.integrableOn_Icc_pow_mul_perNucleon hfi B) (g.integrableOn_Icc_pow_mul_perNucleon hgi B)
    fun n => by simpa only [← mul_assoc, ← pow_add] using hmom (n + k) (Nat.le_add_left k n)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae, Measure.ae_ne volume (0 : ℝ)] with x hx hx0
  by_cases hxB : x ∈ Icc 0 B
  · exact mul_left_cancel₀ (pow_ne_zero k hx0) (hx hxB)
  · rw [f.perNucleon_eq_zero_of_notMem i x Q fun h => hxB ⟨h.1.le, h.2.trans hfB⟩,
      g.perNucleon_eq_zero_of_notMem i x Q fun h => hxB ⟨h.1.le, h.2.trans hgB⟩]

/-- **The absence of a nuclear modification is scale-independent.** Let the moments of order
`n ≥ k` of the nuclear and of the free-nucleon densities solve the same moment-space system. If
the per-nucleon nuclear densities agree with the free-nucleon ones almost everywhere at the scale
`Q0`, for every flavour, then they do at every scale `Q` at which their `k`-th moments converge.
Equivalently, a modification observed at any such scale requires one at every scale. -/
theorem perNucleon_ae_eq_freeNucleon_of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hN : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector fN n))
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (fN i · Q0)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber)
    (hNi : IntervalIntegrable (fun x => x ^ k * fN i x Q) volume 0 1) :
    (f.perNucleon i · Q) =ᵐ[volume] (fN i · Q) :=
  -- The free nucleon is a nucleus with `A = 1`, for which the two conventions coincide.
  perNucleon_ae_eq_of_isMomentSolution (g := ofFreeNucleon Nucleus.proton fN hfN) hf
    (by simpa only [perNucleus_eq_perNucleon_of_massNumber_eq_one _ Nucleus.proton_massNumber,
      ofFreeNucleon_perNucleon] using hN) hQ0 hQ h0 hfi
    (by simpa only [Nucleus.proton_massNumber, Nat.cast_one, ofFreeNucleon_perNucleon] using hNi)

/-- **A modification ratio of one is scale-independent.** Under the hypotheses of
`perNucleon_ae_eq_freeNucleon_of_isMomentSolution`, nuclear densities that agree with the
free-nucleon ones at one scale have modification ratio `R_i^A(x, Q²) = 1` at every other scale, at
almost every momentum fraction at which the free-nucleon density does not vanish. -/
theorem modificationRatio_ae_eq_one_of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hN : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector fN n))
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (fN i · Q0)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber)
    (hNi : IntervalIntegrable (fun x => x ^ k * fN i x Q) volume 0 1) :
    ∀ᵐ x, fN i x Q ≠ 0 → f.modificationRatio fN i x Q = 1 := by
  filter_upwards [perNucleon_ae_eq_freeNucleon_of_isMomentSolution hfN hf hN hQ0 hQ h0 hfi hNi]
    with x hx hx0
  rw [modificationRatio_eq_iff hx0, one_mul]
  exact hx

end Moments

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
