/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.MulExtensions
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# The difference theorem for the evolution of nuclear parton densities

If the densities of a nucleus and of the free nucleon evolve with the same collinear kernels and
coupling, then the nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same evolution
equation, and a modification that is absent at one scale is absent at every scale. That the two
targets share their kernels is a hypothesis throughout, not a result of this file (see *Scope of
the statements*).

The per-nucleon densities `f_i^A` are those of `NuclearPdf`. The kernels are a matrix `C` of
coefficient functionals, and the equation is `IsDGLAPGeneratorLogScaleEquation C αs`, imposed on
momentum fractions in `(0, 1]`. For a nucleus it is imposed in the per-nucleus variable
`x_A = x / A`, through `NuclearPdf.perNucleus`.

* **The equation in the per-nucleon variable.** In the per-nucleon momentum fraction `x ∈ (0, A]` it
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
* **Under the common equation the moments evolve by one operator.** The per-nucleon moments
  `∫_0^A x ^ n f_i^A(x, Q²) dx` at two scales are related by `momentEvolution S n`, in which the
  nucleus does not appear (`integral_pow_mul_perNucleon_eq_momentEvolution_mulVec`). For densities
  solving the leading-order equation in the momentum fraction, `S` is `loMomentSystem`, built from
  the anomalous dimensions and the coupling alone
  (`integral_pow_mul_perNucleon_eq_momentEvolution_loMomentSystem_mulVec`).
* **No modification at one scale means none at any scale.** Let the densities of a nucleus and of
  the free nucleon solve the leading-order equation in the momentum fraction. If they agree almost
  everywhere at one scale, then `f_i^A(x, Q²) = f_i^N(x, Q²)` at every scale and every `x` at which
  the convolution integrals of `[1 / (1 - z)]₊` with both converge
  (`perNucleon_eq_freeNucleon_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`), and
  the modification ratio is one at every such `x` where the free-nucleon density does not vanish
  (`modificationRatio_eq_one_of_ne_zero_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`).
  Two steps give this. The first is in moment space, where a density is seen only up to null sets:
  densities of two nuclei that agree almost everywhere at one scale agree almost everywhere at
  every scale at which their `k`-th moments converge, where `k` is the order from which on the
  moments are assumed to evolve (`perNucleon_ae_eq_of_isMomentSolution`, with the free-nucleon and
  ratio forms `perNucleon_ae_eq_freeNucleon_of_isMomentSolution` and
  `ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution`). These are about densities whose
  moments solve a common moment-space system; for the leading-order kernels that system is derived
  from the common equation in the momentum fraction
  (`perNucleon_ae_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`). The second step returns
  to the momentum fraction: densities that agree almost everywhere agree wherever the integrals of
  `[1 / (1 - z)]₊` with both converge (`perNucleon_eq_of_ae_eq`). This gives the pointwise
  statement for two nuclei
  (`perNucleon_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`), of which the free nucleon,
  with `A = 1`, is a case.

## Scope of the statements

That the nucleus and the free nucleon evolve with one matrix `C` and one coupling is assumed
wherever two targets are compared. It is the content of leading-twist collinear factorisation, in
which the kernels come from the splitting of partons without reference to the target. This file
does not prove it, so it does not establish that the kernels are independent of the target.
Corrections suppressed by powers of `1 / Q²` do depend on the target; they are the remainder
neglected by the assumption, and the equation does not describe them.

The difference theorem needs the kernels to act linearly on the densities, which for kernels with
plus distributions holds where the defining integrals converge; this is an explicit hypothesis.
The statements with the suffix `_of_isMomentSolution` assume that the moments solve the
moment-space system from some order `k` on.
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector` derives this from the equation
in the momentum fraction under further hypotheses: the moment integrands are integrable, the
right-hand side is dominated locally uniformly in the scale, and the Mellin transform intertwines
the kernels with the anomalous-dimension matrix of the system. For the leading-order kernels the
intertwining is a theorem, and the statements with the suffix `_loKernelMatrix` assume only that
the coupling is continuous in the log scale, and convergence and domination at the single order
`k ≥ 1`. The order `k` is left free because low
moments of the gluon and sea densities diverge at small momentum fraction: the momentum moment is
`k = 1`.

The pointwise conclusions assume that the integral of `[1 / (1 - z)]₊` in the convolution converges
at the momentum fraction `x` in question, for both densities. The difference theorem assumes the
same: it is the convergence of the integral in the evolution equation at `x`. No continuity of the
densities is assumed. At the end of the support of a density, `x = A` or `x = 1`, the convergence
amounts to the vanishing of the density there.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413, §2.
* R. Abdul Khalek, R. Gauld, T. Giani, E. R. Nocera, T. R. Rabemananjara and J. Rojo,
  *nNNPDF3.0: evidence for a modified partonic structure in heavy nuclei*, Eur. Phys. J. C
  **82** (2022) 507.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set Matrix
open QFT.Factorization QFT.Factorization.Evolution QFT.Factorization.Convolution

variable {Flavor : Type} {nuc : Nucleus}

/-! ### The evolution equation in the per-nucleon momentum fraction -/

/-- The collinear test function of the free-nucleon densities in the variables of the nucleus `nuc`,
at `x_A`, is `A ^ 2` times that of the free-nucleon densities themselves at `x = A x_A`. -/
theorem mellinTestFunction_perNucleus_ofFreeNucleon {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (i : Flavor) (Q2 : ℝ) {xA : ℝ}
    (hxA : 0 < xA) :
    mellinTestFunction (fun w => (ofFreeNucleon nuc fN hfN).perNucleus i w Q2) xA =
      (nuc.massNumber : ℝ) ^ 2 • mellinTestFunction (fun w => fN i w Q2) (nuc.massNumber * xA) := by
  simp only [perNucleus_apply, ofFreeNucleon_perNucleon]
  exact mellinTestFunction_const_mul_comp_mul (fun y hy => hfN i y Q2 fun h => hy.not_ge h.2)
    nuc.one_le_cast_massNumber _ hxA

section Equation

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}

/-- The momentum fractions `A x_A` with `x_A ∈ (0, 1]` are the `x ∈ (0, A]`. -/
private lemma forall_mem_Ioc_mul_massNumber_iff (nuc : Nucleus) {p : ℝ → Prop} :
    (∀ xA ∈ Ioc (0 : ℝ) 1, p (nuc.massNumber * xA)) ↔ ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, p x := by
  simpa only [image_mul_left_Ioc (nuc.cast_massNumber_pos (α := ℝ)), mul_zero, mul_one] using
    (forall_mem_image (f := ((nuc.massNumber : ℝ) * ·)) (s := Ioc 0 1) (p := p)).symm

/-- **The evolution equation in the per-nucleon momentum fraction.** For positively homogeneous
kernels, as all kernels in normal form are, the per-nucleus densities solve the evolution equation
on `x_A ∈ (0, 1]` exactly when the per-nucleon densities satisfy, at every `x ∈ (0, A]`,

`∂f_i^A(x, Q²) / ∂ log Q² = (αs(Q²) / 2π) ∑_j ⟨C_ij, z ↦ f_j^A(x / z, Q²) / z⟩`.

The right-hand side does not mention the nucleus: the mass number is only the end of the support
of `f^A`. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_iff (f : NuclearPdf nuc Flavor)
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) :
    IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus ↔
      ∀ i, ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, ∀ τ,
        HasDerivAt (fun s => f.perNucleon i x (Real.exp s))
          (αs (Real.exp τ) / (2 * Real.pi) *
            ∑ j, C i j fun z => f.perNucleon j (x / z) (Real.exp τ) / z) τ := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hA2 : (0 : ℝ) < (nuc.massNumber : ℝ) ^ 2 := by positivity
  -- The convolution at `x_A` in the per-nucleus variable, written in the per-nucleon one.
  have hconv (i j : Flavor) {xA : ℝ} (hxA : 0 < xA) (Q2 : ℝ) :
      CoefficientFunctional.convolve (C i j) (fun w => f.perNucleus j w Q2) xA =
        (nuc.massNumber : ℝ) ^ 2 *
          C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) Q2 / z := by
    rw [CoefficientFunctional.convolve_def, ← hsmul i j _ hA2]
    refine congrArg (C i j) (funext fun z => ?_)
    simp only [mellinTestFunction_eq_ite, perNucleus_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [mul_div_assoc, mul_div_assoc]
    · -- For `z < x_A` the parent momentum fraction `A x_A / z` is outside the support `(0, A]`.
      have hz : (nuc.massNumber : ℝ) * z < nuc.massNumber * xA :=
        mul_lt_mul_of_pos_left (not_le.mp h) hA
      rw [f.perNucleon_eq_zero_of_notMem j _ Q2 (div_notMem_Ioc_of_mul_lt (mul_pos hA hxA) hz),
        zero_div, mul_zero]
  have hrhs (i : Flavor) {xA : ℝ} (hxA : 0 < xA) (τ : ℝ) :
      dglapGeneratorRhsLogScale C αs f.perNucleus i xA τ =
        (nuc.massNumber : ℝ) ^ 2 * (αs (Real.exp τ) / (2 * Real.pi) *
          ∑ j, C i j fun z => f.perNucleon j (nuc.massNumber * xA / z) (Real.exp τ) / z) := by
    simp only [dglapGeneratorRhsLogScale_def, dglapGenerator_apply, hconv i _ hxA,
      ← Finset.mul_sum]
    ring
  simp only [isDGLAPGeneratorLogScaleEquation_iff, ← forall_mem_Ioc_mul_massNumber_iff nuc]
  refine forall_congr' fun i => forall₃_congr fun xA hxA τ => ?_
  simp only [hrhs i hxA.1, perNucleus_apply, hasDerivAt_const_mul_const_mul_iff hA2.ne']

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
  -- The free nucleon is a nucleus with `A = 1`, so both sides are the per-nucleon equation of
  -- `fN`, on `(0, A]` and on `(0, 1]`.
  have hp := isDGLAPGeneratorLogScaleEquation_perNucleus_iff (αs := αs)
    (ofFreeNucleon Nucleus.proton fN hfN) hsmul
  simp only [perNucleus_eq_perNucleon_of_massNumber_eq_one _ Nucleus.proton_massNumber,
    ofFreeNucleon_perNucleon, Nucleus.proton_massNumber, Nat.cast_one] at hp
  rw [isDGLAPGeneratorLogScaleEquation_perNucleus_iff _ hsmul, hp]
  simp only [ofFreeNucleon_perNucleon]
  refine forall_congr' fun i => ⟨fun h x hx => h x ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩,
    fun h x hx τ => ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · exact h x ⟨hx.1, h1⟩ τ
  · -- Beyond `x = 1` both sides of the equation vanish: for `z ≤ 1` the parent momentum fraction
    -- `x / z` is outside the support `(0, 1]`.
    have h0 (j : Flavor) : C i j (fun z => fN j (x / z) (Real.exp τ) / z) = 0 := by
      refine (hC i j fun z hz => ?_).trans (CoefficientFunctional.apply_zero_of_smul (hsmul i j))
      have hzx : 1 * z < x := (one_mul z).trans_lt (lt_of_le_of_lt hz h1)
      rw [hfN j _ _ (div_notMem_Ioc_of_mul_lt hx.1 hzx), zero_div, Pi.zero_apply]
    simp only [h0, Finset.sum_const_zero, mul_zero, hfN i x _ fun h => h1.not_ge h.2]
    exact hasDerivAt_const τ 0

/-- **The difference theorem.** If the densities of a nucleus and of the free nucleon evolve with
the same kernels `C` and coupling, then so does the nuclear modification `δf_i^A = f_i^A - f_i^N`,
with `f_i^N` extended by zero above `x = 1`. The kernels depend only on the values of the test
function on `(-∞, 1]`, are positively homogeneous, and are subtractive on the test functions of
the two families at the momentum fractions `x = A x_A ≤ 1`, where the free nucleon has partons. -/
theorem isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation C αs fN)
    (hsub : ∀ i j, ∀ xA ∈ Ioc (0 : ℝ) 1, nuc.massNumber * xA ≤ 1 → ∀ τ,
      C i j (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA - mellinTestFunction
          (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA) =
        C i j (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA) -
          C i j (mellinTestFunction
            (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA)) :
    IsDGLAPGeneratorLogScaleEquation C αs (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  rw [perNucleus_sub]
  refine hf.sub ((isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff hfN hC hsmul).mpr
    hN) fun i j xA hxA τ => ?_
  rcases le_or_gt (nuc.massNumber * xA) 1 with h1 | h1
  · exact hsub i j xA hxA h1 τ
  · -- For `A x_A > 1` the test function of the free nucleon vanishes on `(-∞, 1]`.
    have h0 : ∀ z ∈ Iic (1 : ℝ), mellinTestFunction
        (fun w => (ofFreeNucleon nuc fN hfN).perNucleus j w (Real.exp τ)) xA z = 0 := fun z hz => by
      rw [mellinTestFunction_perNucleus_ofFreeNucleon hfN j _ hxA.1, Pi.smul_apply,
        mellinTestFunction_of_lt _ (lt_of_le_of_lt hz h1), smul_zero]
    rw [(hC i j h0).trans (CoefficientFunctional.apply_zero_of_smul (hsmul i j)), sub_zero]
    exact hC i j fun z hz => by rw [Pi.sub_apply, h0 z hz, sub_zero]

end Equation

/-! ### The difference theorem for the leading-order kernels -/

/-- **The difference theorem at leading order.** If the densities of a nucleus and of the free
nucleon evolve with the leading-order kernels and the same coupling, then so does the nuclear
modification `δf_i^A = f_i^A - f_i^N`. The hypotheses are that the integral of the plus distribution
`[1 / (1 - z)]₊` in the convolution converges for both families, at every per-nucleon momentum
fraction `0 < x ≤ 1`, that is `A x_A ≤ 1` for the nucleus, and every scale; the remaining integrals
then converge as well. Nothing is required of the nuclear densities on the tail `1 < x ≤ A`. -/
theorem isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon
    [Fintype Flavor] [DecidableEq Flavor] (c : QFT.QCD.ColorFactors) {αs : RunningCoupling}
    {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN)
    (hfi : ∀ j, ∀ xA ∈ Ioc (0 : ℝ) 1, nuc.massNumber * xA ≤ 1 → ∀ τ,
      IntervalIntegrable (fun z => (1 - z)⁻¹ *
        (mellinTestFunction (fun w => f.perNucleus j w (Real.exp τ)) xA z -
          f.perNucleus j xA (Real.exp τ))) volume 0 1)
    (hNi : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => fN j w (Real.exp τ)) x z - fN j x (Real.exp τ))) volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs
      (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  refine isDGLAPGeneratorLogScaleEquation_perNucleus_sub_ofFreeNucleon hfN
    (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
    (fun i j a _ => loKernelMatrix_apply_smul c i j a) hf hN fun i j xA hxA h1 τ =>
      loKernelMatrix_apply_mellinTestFunction_sub c i j hxA (hfi j xA hxA h1 τ) ?_
  rw [mellinTestFunction_perNucleus_ofFreeNucleon hfN j _ hxA.1, perNucleus_apply,
    ofFreeNucleon_perNucleon]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ((hNi j _ ⟨mul_pos nuc.cast_massNumber_pos hxA.1, h1⟩ τ).const_mul
    ((nuc.massNumber : ℝ) ^ 2)).congr fun z _ => ?_
  ring

/-! ### From almost every momentum fraction to every one -/

/-- **Densities of two nuclei that agree almost everywhere agree wherever the plus convolution
converges.** If the per-nucleon densities of the flavour `i` agree at the scale `Q` at almost every
momentum fraction, then they agree at every `x` at which the convolution integrals of
`[1 / (1 - z)]₊` with both converge. The integrand is that of the evolution equation in the form of
`isDGLAPGeneratorLogScaleEquation_perNucleus_iff`. -/
theorem perNucleon_eq_of_ae_eq {nuc' : Nucleus} {f : NuclearPdf nuc Flavor}
    {g : NuclearPdf nuc' Flavor} {i : Flavor} {Q : ℝ}
    (h : (f.perNucleon i · Q) =ᵐ[volume] (g.perNucleon i · Q)) {x : ℝ}
    (hf : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q / z - f.perNucleon i x Q)) volume 0 1)
    (hg : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (g.perNucleon i (x / z) Q / z - g.perNucleon i x Q)) volume 0 1) :
    f.perNucleon i x Q = g.perNucleon i x Q := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [f.perNucleon_eq_zero_of_notMem i 0 Q fun h0 => h0.1.false,
      g.perNucleon_eq_zero_of_notMem i 0 Q fun h0 => h0.1.false]
  · exact eq_of_ae_eq_of_intervalIntegrable_plusOneMinus h hx hf hg

/-! ### Evolution of the moments under a common moment-space system -/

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

/-- Integrability of a moment integrand of the per-nucleus densities on `(0, 1]` at every log scale
gives that of the per-nucleon densities on `[0, A]` at every scale `Q > 0`. -/
private lemma intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus
    (f : NuclearPdf nuc Flavor) {k : ℕ} {i : Flavor} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ τ, IntegrableOn (fun x => x ^ k * f.perNucleus i x (Real.exp τ)) (Ioc 0 1)) :
    IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber := by
  simpa only [mul_zero, mul_one, Real.exp_log hQ] using
    (f.intervalIntegrable_pow_mul_perNucleus_iff k i _ 0 1).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h (Real.log Q)))

section Moments

variable [Fintype Flavor] {S : DglapMomentSystem Flavor}

/-- **Under a common moment-space system the moments evolve by an operator that does not mention
the nucleus.** If the `n`-th moments of the per-nucleus densities solve the moment-space system
`S`, the per-nucleon moments `∫_0^A x ^ n f_i^A(x, Q²) dx` at the scale `Q` are the evolution
operator `momentEvolution S n` applied to those at `Q0`. The operator depends on the system, the
order and the two scales, so two nuclei whose moments solve the same system share it. -/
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

/-- **Densities whose moments solve one system and agree at one scale agree at every scale.** Let
the moments of order `n ≥ k` of the densities of two nuclei solve the same moment-space system.
If the per-nucleon densities agree almost everywhere at the scale `Q0`, for every flavour, then
they agree almost everywhere at every scale `Q` at which their `k`-th moments converge. -/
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

/-- **Under a common moment-space system, the absence of a nuclear modification is
scale-independent.** Let the moments of order `n ≥ k` of the nuclear and of the free-nucleon
densities solve the same moment-space system. If the per-nucleon nuclear densities agree with the
free-nucleon ones almost everywhere at the scale `Q0`, for every flavour, then they do at every
scale `Q` at which their `k`-th moments converge.
Equivalently, a modification observed at any such scale requires one at every scale. -/
theorem perNucleon_ae_eq_freeNucleon_of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hN : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector fN n))
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (fN i · Q0)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q) volume 0 nuc.massNumber)
    (hNi : IntervalIntegrable (fun x => x ^ k * fN i x Q) volume 0 1) :
    (f.perNucleon i · Q) =ᵐ[volume] (fN i · Q) := by
  -- The free nucleon is a nucleus with `A = 1`, for which the two conventions coincide.
  simpa only [ofFreeNucleon_perNucleon] using
    perNucleon_ae_eq_of_isMomentSolution (g := ofFreeNucleon Nucleus.proton fN hfN) hf
      (by simpa only [perNucleus_eq_perNucleon_of_massNumber_eq_one _ Nucleus.proton_massNumber,
        ofFreeNucleon_perNucleon] using hN) hQ0 hQ
      (by simpa only [ofFreeNucleon_perNucleon] using h0) hfi
      (by simpa only [Nucleus.proton_massNumber, Nat.cast_one, ofFreeNucleon_perNucleon] using hNi)

/-- **Densities unmodified at one scale have modification ratio one almost everywhere on the support
of the free-nucleon density.** Under the hypotheses of
`perNucleon_ae_eq_freeNucleon_of_isMomentSolution`, nuclear densities that agree with the
free-nucleon ones almost everywhere at one scale have modification ratio `R_i^A(x, Q²) = 1` at
every scale at which their `k`-th moments converge, at almost every momentum fraction at which the
free-nucleon density does not vanish. A ratio of one at the scale `Q0` wherever `f_i^N` does not
vanish would not be enough: it leaves `f_i^A` unconstrained where `f_i^N` vanishes, in particular
on `1 < x ≤ A`. -/
theorem ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution {f : NuclearPdf nuc Flavor}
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

/-! ### Evolution of the densities that solve the leading-order equation

The hypothesis here is the equation of `loKernelMatrix c` in the momentum fraction, for each target.
The common moment-space system `loMomentSystem c αs hα` follows from it, by
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`. -/

section LeadingOrder

variable [Fintype Flavor] [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}

/-- **The moments of a leading-order solution evolve by `loMomentSystem`.** If the per-nucleus
densities solve the evolution equation of the leading-order kernels, the per-nucleon moments
`∫_0^A x ^ n f_i^A(x, Q²) dx` of order `n ≥ k` at the scale `Q` are
`momentEvolution (loMomentSystem c αs hα) n` applied to those at `Q0`. This operator is built from
the anomalous dimensions and the coupling, so two nuclei whose densities solve this same equation
share it. The coupling is continuous in the log scale, and the analytic hypotheses, at the order
`k ≥ 1`, are those of
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`. -/
theorem integral_pow_mul_perNucleon_eq_momentEvolution_loMomentSystem_mulVec
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hfi : ∀ j τ, IntegrableOn (fun x => x ^ k * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hfp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => f.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hfb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus i x s| ≤ bound x)
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q) :
    (fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q : ℝ) : ℂ)) =
      momentEvolution (loMomentSystem c αs hα) n (Real.log Q0) (Real.log Q) *ᵥ
        fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q0 : ℝ) : ℂ) :=
  f.integral_pow_mul_perNucleon_eq_momentEvolution_mulVec
    (hf.isMomentSolution_momentVector_loKernelMatrix hα hk hkn hfi hfp hfb) hQ0 hQ

/-- **Leading-order solutions that agree at one scale agree at every scale.** Suppose that the
densities of two nuclei solve the evolution equation of the leading-order kernels with the same
coupling. If their per-nucleon densities agree almost everywhere at the scale `Q0`, for every
flavour, then they agree almost everywhere at every scale. The coupling is continuous in the log
scale; for both nuclei and at an order `k ≥ 1`, the moment integrands and the
double integrals of `[1 / (1 - z)]₊` converge, and the moment integrand of the right-hand side is
dominated locally uniformly in the scale. -/
theorem perNucleon_ae_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix {nuc' : Nucleus}
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {g : NuclearPdf nuc' (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs g.perNucleus) {k : ℕ}
    (hk : 1 ≤ k)
    (hfi : ∀ j τ, IntegrableOn (fun x => x ^ k * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hgi : ∀ j τ, IntegrableOn (fun x => x ^ k * g.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hfp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => f.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hgp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => g.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hfb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus i x s| ≤ bound x)
    (hgb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs g.perNucleus i x s| ≤ bound x)
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (g.perNucleon i · Q0)) (i : Species Flavor) :
    (f.perNucleon i · Q) =ᵐ[volume] (g.perNucleon i · Q) :=
  perNucleon_ae_eq_of_isMomentSolution
    (fun _ hn => hf.isMomentSolution_momentVector_loKernelMatrix hα hk hn hfi hfp hfb)
    (fun _ hn => hg.isMomentSolution_momentVector_loKernelMatrix hα hk hn hgi hgp hgb) hQ0 hQ h0
    (f.intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus hQ (hfi i))
    (g.intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus hQ (hgi i))

/-- **Leading-order solutions that agree at one scale agree at every scale and every momentum
fraction at which the plus convolution converges.** Under the hypotheses of
`perNucleon_ae_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`, the per-nucleon densities of
two nuclei that agree almost everywhere at one scale agree at every scale at every momentum
fraction `x`, not only at almost every one, at which the convolution integrals of
`[1 / (1 - z)]₊` with the two densities converge. -/
theorem perNucleon_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix {nuc' : Nucleus}
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {g : NuclearPdf nuc' (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hg : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs g.perNucleus) {k : ℕ}
    (hk : 1 ≤ k)
    (hfi : ∀ j τ, IntegrableOn (fun x => x ^ k * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hgi : ∀ j τ, IntegrableOn (fun x => x ^ k * g.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hfp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => f.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hgp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => g.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hfb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus i x s| ≤ bound x)
    (hgb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs g.perNucleus i x s| ≤ bound x)
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (g.perNucleon i · Q0)) {i : Species Flavor} {x : ℝ}
    (hfx : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q / z - f.perNucleon i x Q)) volume 0 1)
    (hgx : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (g.perNucleon i (x / z) Q / z - g.perNucleon i x Q)) volume 0 1) :
    f.perNucleon i x Q = g.perNucleon i x Q :=
  perNucleon_eq_of_ae_eq
    (perNucleon_ae_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix hα hf hg hk hfi hgi hfp hgp
      hfb hgb hQ0 hQ h0 i) hfx hgx

/-- **For leading-order solutions, the absence of a nuclear modification is scale-independent.** Let
the densities of a nucleus and of the free nucleon solve the evolution equation of the leading-order
kernels with the same coupling, under the analytic hypotheses of
`perNucleon_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`. If the per-nucleon nuclear
densities agree with the free-nucleon ones almost everywhere at one scale, for every flavour, then
at every scale `δf_i^A(x) = f_i^A(x) - f_i^N(x)` is zero at every momentum fraction `x`, not only
at almost every one, at which the convolution integrals of `[1 / (1 - z)]₊` with the two densities
converge. -/
theorem perNucleon_eq_freeNucleon_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {fN : Pdf (Species Flavor)} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) {k : ℕ} (hk : 1 ≤ k)
    (hfi : ∀ j τ, IntegrableOn (fun x => x ^ k * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hNi : ∀ j τ, IntegrableOn (fun x => x ^ k * fN j x (Real.exp τ)) (Ioc 0 1))
    (hfp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => f.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hNp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => fN j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hfb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus i x s| ≤ bound x)
    (hNb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs fN i x s| ≤ bound x)
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (fN i · Q0)) {i : Species Flavor} {x : ℝ}
    (hfx : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q / z - f.perNucleon i x Q)) volume 0 1)
    (hNx : IntervalIntegrable (fun z => (1 - z)⁻¹ * (fN i (x / z) Q / z - fN i x Q)) volume 0 1) :
    f.perNucleon i x Q = fN i x Q := by
  -- The free nucleon is a nucleus with `A = 1`, for which the two conventions coincide.
  have hg : (ofFreeNucleon Nucleus.proton fN hfN).perNucleus = fN := by
    rw [perNucleus_eq_perNucleon_of_massNumber_eq_one _ Nucleus.proton_massNumber,
      ofFreeNucleon_perNucleon]
  simpa only [ofFreeNucleon_perNucleon] using
    perNucleon_eq_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix
      (g := ofFreeNucleon Nucleus.proton fN hfN) hα hf (by rwa [hg]) hk hfi (by rwa [hg]) hfp
      (by rwa [hg]) hfb (by rwa [hg]) hQ0 hQ (by simpa only [ofFreeNucleon_perNucleon] using h0) hfx
      (by simpa only [ofFreeNucleon_perNucleon] using hNx)

/-- **At leading order, densities unmodified at one scale have modification ratio one wherever the
free-nucleon density does not vanish.** Under the hypotheses of
`perNucleon_eq_freeNucleon_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix`, nuclear
densities that agree with the free-nucleon ones almost everywhere at one scale have modification
ratio `R_i^A(x, Q²) = 1` at every scale, at every momentum fraction at which the convolution
integrals converge and the free-nucleon density does not vanish. As in
`ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution`, a ratio of one at the scale `Q0`
would not be enough. -/
theorem modificationRatio_eq_one_of_ne_zero_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {fN : Pdf (Species Flavor)} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f.perNucleus)
    (hN : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs fN) {k : ℕ} (hk : 1 ≤ k)
    (hfi : ∀ j τ, IntegrableOn (fun x => x ^ k * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hNi : ∀ j τ, IntegrableOn (fun x => x ^ k * fN j x (Real.exp τ)) (Ioc 0 1))
    (hfp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => f.perNucleus j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hNp : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => fN j x (Real.exp τ)) (k + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hfb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus i x s| ≤ bound x)
    (hNb : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ k * dglapGeneratorRhsLogScale (loKernelMatrix c) αs fN i x s| ≤ bound x)
    {Q0 Q : ℝ} (hQ0 : 0 < Q0) (hQ : 0 < Q)
    (h0 : ∀ i, (f.perNucleon i · Q0) =ᵐ[volume] (fN i · Q0)) {i : Species Flavor} {x : ℝ}
    (hfx : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q / z - f.perNucleon i x Q)) volume 0 1)
    (hNx : IntervalIntegrable (fun z => (1 - z)⁻¹ * (fN i (x / z) Q / z - fN i x Q)) volume 0 1)
    (hx : fN i x Q ≠ 0) : f.modificationRatio fN i x Q = 1 := by
  rw [modificationRatio_eq_iff hx, one_mul]
  exact perNucleon_eq_freeNucleon_of_isDGLAPGeneratorLogScaleEquation_loKernelMatrix
    hα hfN hf hN hk hfi hNi hfp hNp hfb hNb hQ0 hQ h0 hfx hNx

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
