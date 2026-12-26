/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.Evolution.Uniqueness
import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.MulExtensions

/-!
# The difference theorem for the evolution of nuclear parton densities

If the densities of a nucleus and of the free nucleon evolve with the same collinear kernels and
coupling, then the nuclear modification `δf_i^A = f_i^A - f_i^N` solves the same evolution
equation. At leading order a modification that is absent at one scale is absent at every scale; for
other kernels this holds when they have a moment-space system (`IsMomentSystemOf`). That the two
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
  the free nucleon be leading-order solutions (`IsDGLAPSolution`). If they agree almost everywhere
  at one scale, then `f_i^A(x, Q²) = f_i^N(x, Q²)` for every flavour, momentum fraction and scale
  (`perNucleon_eq_freeNucleon_of_isDGLAPSolution_loKernelMatrix`), and the modification ratio is one
  wherever the free-nucleon density does not vanish
  (`modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution_loKernelMatrix`). These are cases of
  `perNucleon_eq_freeNucleon_of_isDGLAPSolution` and
  `modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution`, for any kernels with a moment-space
  system, and of the statement for two nuclei, `perNucleon_eq_of_isDGLAPSolution`, in which the free
  nucleon has `A = 1`. The difference `δf^A` is itself a leading-order solution
  (`isDGLAPSolution_loKernelMatrix_perNucleus_sub_ofFreeNucleon`).

  Two steps give the fixed point. The first is in moment space, where a density is seen only up to
  null sets: densities of two nuclei whose moments of order `n ≥ k` solve a common system, and which
  agree almost everywhere at one scale, agree almost everywhere at every scale at which their `k`-th
  moments converge (`perNucleon_ae_eq_of_isMomentSolution`, with the free-nucleon and ratio forms
  `perNucleon_ae_eq_freeNucleon_of_isMomentSolution` and
  `ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution`). The second returns to the momentum
  fraction: densities that agree almost everywhere agree wherever the integrals of
  `[1 / (1 - z)]₊` with both converge (`perNucleon_eq_of_ae_eq`), and for densities in
  `MemDGLAPDomain k` these converge at every momentum fraction.

## Scope of the statements

That the nucleus and the free nucleon evolve with one matrix `C` and one coupling is assumed
wherever two targets are compared. It is the content of leading-twist collinear factorisation, in
which the kernels come from the splitting of partons without reference to the target. This file
does not prove it, so it does not establish that the kernels are independent of the target.
Corrections suppressed by powers of `1 / Q²` do depend on the target; they are the remainder
neglected by the assumption, and the equation does not describe them.

The difference theorem needs the kernels to act linearly on the densities, which for kernels with
plus distributions holds where the defining integrals converge; this is an explicit hypothesis.
The statements with the suffix `_of_isMomentSolution` assume that the moments solve the moment-space
system from some order `k` on. The statements about `IsDGLAPSolution C αs k` derive this from the
equation in the momentum fraction, when the Mellin transform intertwines the kernels with the
anomalous-dimension matrix of the system (`IsMomentSystemOf`). For the leading-order kernels that
is a theorem, which needs only a coupling continuous in the log scale and `k ≥ 1`. The order `k` is
left free because low moments of the gluon and sea densities diverge at small momentum fraction:
the momentum moment is `k = 1`.

A solution in the sense of `IsDGLAPSolution` has, besides the equation, densities in
`MemDGLAPDomain k`, and a right-hand side whose `k`-th moment integrand is dominated locally
uniformly in the scale. The domain contains the convergence of the integral of `[1 / (1 - z)]₊` in
the convolution at every momentum fraction, so that the right-hand side of the leading-order
equation is the convolution with the kernels. The difference theorem assumes the same convergence at
`x ≤ 1`. No continuity of the densities is assumed. At the end of the support, `x = A` or `x = 1`,
the convergence amounts to the vanishing of the density there. That uniqueness of solutions is not
specific to nuclei; for densities on `(0, 1]` it is proved in `Evolution/Uniqueness.lean`.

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
  simp only [perNucleus_ofFreeNucleon_proton, ofFreeNucleon_perNucleon, Nucleus.proton_massNumber,
    Nat.cast_one] at hp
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
then converge as well. Convergence is not required at the momentum fractions `1 < x ≤ A`. The
integrals at `x ≤ 1` still involve the nuclear densities there, and `hf` contains the evolution
equation there. -/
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

/-- **The free-nucleon solution in the variables of a nucleus.** For kernels as in
`isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff`, free-nucleon densities that are a
solution with densities in `MemDGLAPDomain k` are one also when read as densities of the nucleus
`nuc`. -/
theorem isDGLAPSolution_perNucleus_ofFreeNucleon [Fintype Flavor]
    {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling} {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (hC : ∀ i j, DependsOn (C i j) (Iic 1))
    (hsmul : ∀ i j, ∀ c : ℝ, 0 < c → ∀ φ, C i j (c • φ) = c * C i j φ) {k : ℕ}
    (hN : IsDGLAPSolution C αs k fN) :
    IsDGLAPSolution C αs k (ofFreeNucleon nuc fN hfN).perNucleus := by
  have h := (isDGLAPGeneratorLogScaleEquation_perNucleus_ofFreeNucleon_iff (nuc := nuc) hfN hC
    hsmul).mpr hN.isDGLAPGeneratorLogScaleEquation
  have hfun : (ofFreeNucleon nuc fN hfN).perNucleus =
      fun i xA Q2 => (nuc.massNumber : ℝ) ^ 2 * fN i (nuc.massNumber * xA) Q2 := by
    funext i xA Q2
    rw [perNucleus_apply, ofFreeNucleon_perNucleon]
  rw [hfun] at h ⊢
  exact hN.const_mul_comp_mul (fun i x Q2 hx => hfN i x Q2 fun h' => hx.not_ge h'.2)
    nuc.one_le_cast_massNumber _ h

/-- **The nuclear modification is a leading-order solution.** If the densities of a nucleus and of
the free nucleon are leading-order solutions with densities in `MemDGLAPDomain k` and the same
coupling, then so is `δf_i^A = f_i^A - f_i^N`. The convergence required of the integrals of
`[1 / (1 - z)]₊` in
`isDGLAPGeneratorLogScaleEquation_loKernelMatrix_perNucleus_sub_ofFreeNucleon` is part of the
hypotheses and of the conclusion. -/
theorem isDGLAPSolution_loKernelMatrix_perNucleus_sub_ofFreeNucleon [Fintype Flavor]
    [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
    {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf (Species Flavor)}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f.perNucleus)
    (hN : IsDGLAPSolution (loKernelMatrix c) αs k fN) :
    IsDGLAPSolution (loKernelMatrix c) αs k (f - ofFreeNucleon nuc fN hfN).perNucleus := by
  rw [perNucleus_sub]
  exact hf.sub_loKernelMatrix (isDGLAPSolution_perNucleus_ofFreeNucleon hfN
    (fun i j => (dependsOn_loKernelMatrix c i j).mono Ioc_subset_Iic_self)
    (fun i j a _ => loKernelMatrix_apply_smul c i j a) hN)

/-! ### From almost every momentum fraction to every one -/

/-- **Densities of two nuclei that agree almost everywhere agree wherever the plus convolution
converges.** If the per-nucleon densities of the flavour `i` agree at the squared scale `Q2` at
almost every momentum fraction, then they agree at every `x` at which the convolution integrals of
`[1 / (1 - z)]₊` with both converge. The integrand is that of the evolution equation in the form of
`isDGLAPGeneratorLogScaleEquation_perNucleus_iff`. -/
theorem perNucleon_eq_of_ae_eq {nuc' : Nucleus} {f : NuclearPdf nuc Flavor}
    {g : NuclearPdf nuc' Flavor} {i : Flavor} {Q2 : ℝ}
    (h : (f.perNucleon i · Q2) =ᵐ[volume] (g.perNucleon i · Q2)) {x : ℝ}
    (hf : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q2 / z - f.perNucleon i x Q2)) volume 0 1)
    (hg : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (g.perNucleon i (x / z) Q2 / z - g.perNucleon i x Q2)) volume 0 1) :
    f.perNucleon i x Q2 = g.perNucleon i x Q2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [f.perNucleon_eq_zero_of_notMem i 0 Q2 fun h0 => h0.1.false,
      g.perNucleon_eq_zero_of_notMem i 0 Q2 fun h0 => h0.1.false]
  · exact eq_of_ae_eq_of_intervalIntegrable_plusOneMinus h hx hf hg

/-- **Convergence of the plus convolution in the per-nucleon momentum fraction.** If the integral of
`[1 / (1 - z)]₊` in the convolution with the per-nucleus density of the flavour `i` converges at
every `x_A ∈ (0, 1]`, then the one with the per-nucleon density converges at every `x`. For
`x ∉ (0, A]` its integrand vanishes. -/
theorem intervalIntegrable_plusOneMinus_perNucleon (f : NuclearPdf nuc Flavor) {i : Flavor} {Q2 : ℝ}
    (h : ∀ xA ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun w => f.perNucleus i w Q2) xA z - f.perNucleus i xA Q2)) volume 0 1)
    (x : ℝ) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (f.perNucleon i (x / z) Q2 / z - f.perNucleon i x Q2)) volume 0 1 := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  by_cases hx : x ∈ Ioc (0 : ℝ) nuc.massNumber
  · have hxA : x / nuc.massNumber ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx.1 hA, (div_le_one hA).mpr hx.2⟩
    refine ((h _ hxA).const_mul ((nuc.massNumber : ℝ) ^ 2)⁻¹).congr fun z _ => ?_
    simp only [mellinTestFunction_eq_ite, perNucleus_apply, mul_div_cancel₀ x hA.ne',
      ← mul_div_assoc]
    split_ifs with hz
    · field_simp
    · -- For `z < x / A` the parent momentum fraction `x / z` is outside the support `(0, A]`.
      have hz' : (nuc.massNumber : ℝ) * z < x := by
        rwa [not_le, lt_div_iff₀' hA] at hz
      rw [f.perNucleon_eq_zero_of_notMem i _ Q2 (div_notMem_Ioc_of_mul_lt hx.1 hz'),
        zero_div, zero_sub, zero_sub]
      field_simp
  · refine (IntervalIntegrable.zero (μ := volume) (a := 0) (b := 1)).congr fun z hz => ?_
    rw [uIoc_of_le zero_le_one] at hz
    have hxz : x / z ∉ Ioc (0 : ℝ) nuc.massNumber := fun h' => by
      have hx0 : 0 < x := (div_pos_iff_of_pos_right hz.1).mp h'.1
      exact hx ⟨hx0, ((le_div_self hx0.le hz.1 hz.2).trans h'.2)⟩
    simp [f.perNucleon_eq_zero_of_notMem i _ Q2 hx, f.perNucleon_eq_zero_of_notMem i _ Q2 hxz]

/-! ### Evolution of the moments under a common moment-space system -/

/-- Integrability of a moment integrand of the per-nucleus densities on `(0, 1]` at every log scale
gives that of the per-nucleon densities on `[0, A]` at every squared scale `Q2 > 0`. -/
private lemma intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus
    (f : NuclearPdf nuc Flavor) {k : ℕ} {i : Flavor} {Q2 : ℝ} (hQ2 : 0 < Q2)
    (h : ∀ τ, IntegrableOn (fun x => x ^ k * f.perNucleus i x (Real.exp τ)) (Ioc 0 1)) :
    IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q2) volume 0 nuc.massNumber := by
  simpa only [mul_zero, mul_one, Real.exp_log hQ2] using
    (f.intervalIntegrable_pow_mul_perNucleus_iff k i _ 0 1).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h (Real.log Q2)))

section Moments

variable [Fintype Flavor] {S : DglapMomentSystem Flavor}

/-- If the `n`-th moments of the per-nucleus densities solve a moment-space system, then so do the
per-nucleon moments `∫_0^A x ^ n f_i^A(x, Q²) dx`: the two differ by a factor that depends only on
`A` and `n`. -/
theorem isMomentSolution_integral_pow_mul_perNucleon (f : NuclearPdf nuc Flavor) {n : ℕ}
    (hf : IsMomentSolution S n (momentVector f.perNucleus n)) :
    IsMomentSolution S n fun τ i =>
      ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x (Real.exp τ) : ℝ) : ℂ) := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by simp
  convert hf.const_smul ((nuc.massNumber : ℂ)⁻¹ * (nuc.massNumber : ℂ) ^ n) using 1
  funext τ i
  have h := congrArg Complex.ofReal (f.pow_mul_mellinMoment_perNucleus n i (Real.exp τ))
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] at h
  rw [Pi.smul_apply, momentVector_apply, smul_eq_mul, mul_assoc, h, inv_mul_cancel_left₀ hA]

/-- **Under a common moment-space system the moments evolve by an operator that does not mention
the nucleus.** If the `n`-th moments of the per-nucleus densities solve the moment-space system
`S`, the per-nucleon moments `∫_0^A x ^ n f_i^A(x, Q²) dx` at the squared scale `Q2` are the
evolution operator `momentEvolution S n` applied to those at `Q2₀`. The operator depends on the
system, the order and the two scales, so two nuclei whose moments solve the same system share it. -/
theorem integral_pow_mul_perNucleon_eq_momentEvolution_mulVec [DecidableEq Flavor]
    (f : NuclearPdf nuc Flavor) {n : ℕ} (hf : IsMomentSolution S n (momentVector f.perNucleus n))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) :
    (fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 : ℝ) : ℂ)) =
      momentEvolution S n (Real.log Q2₀) (Real.log Q2) *ᵥ
        fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2₀ : ℝ) : ℂ) := by
  simpa only [Real.exp_log hQ2₀, Real.exp_log hQ2] using
    (f.isMomentSolution_integral_pow_mul_perNucleon hf).eq_momentEvolution_mulVec (Real.log Q2₀)
      (Real.log Q2)

/-- **Densities whose moments solve one system and agree at one scale agree at every scale.** Let
the moments of order `n ≥ k` of the densities of two nuclei solve the same moment-space system.
If the per-nucleon densities agree almost everywhere at the squared scale `Q2₀`, for every flavour,
then they agree almost everywhere at every squared scale `Q2` at which their `k`-th moments
converge. -/
theorem perNucleon_ae_eq_of_isMomentSolution {nuc' : Nucleus} {f : NuclearPdf nuc Flavor}
    {g : NuclearPdf nuc' Flavor} {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hg : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector g.perNucleus n))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (g.perNucleon i · Q2₀)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q2) volume 0 nuc.massNumber)
    (hgi : IntervalIntegrable (fun x => x ^ k * g.perNucleon i x Q2) volume 0 nuc'.massNumber) :
    (f.perNucleon i · Q2) =ᵐ[volume] (g.perNucleon i · Q2) := by
  -- Both supports lie in `(0, B]`, where the uniqueness holds for the two families.
  set B : ℝ := max nuc.massNumber nuc'.massNumber with hB
  have hfB : (nuc.massNumber : ℝ) ≤ B := le_max_left _ _
  have hgB : (nuc'.massNumber : ℝ) ≤ B := le_max_right _ _
  have hae := ae_eq_of_isMomentSolution (B := B)
    (fun n hn => by
      simpa only [f.integral_pow_mul_perNucleon_eq_of_le hfB] using
        f.isMomentSolution_integral_pow_mul_perNucleon (hf n hn))
    (fun n hn => by
      simpa only [g.integral_pow_mul_perNucleon_eq_of_le hgB] using
        g.isMomentSolution_integral_pow_mul_perNucleon (hg n hn))
    hQ2₀ hQ2 (fun j => ae_restrict_of_ae (h0 j)) (f.integrableOn_Ioc_pow_mul_perNucleon hfi B)
    (g.integrableOn_Ioc_pow_mul_perNucleon hgi B)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with x hx
  by_cases hxB : x ∈ Ioc 0 B
  · exact hx hxB
  · rw [f.perNucleon_eq_zero_of_notMem i x Q2 fun h => hxB ⟨h.1, h.2.trans hfB⟩,
      g.perNucleon_eq_zero_of_notMem i x Q2 fun h => hxB ⟨h.1, h.2.trans hgB⟩]

/-- **Under a common moment-space system, the absence of a nuclear modification is
scale-independent.** Let the moments of order `n ≥ k` of the nuclear and of the free-nucleon
densities solve the same moment-space system. If the per-nucleon nuclear densities agree with the
free-nucleon ones almost everywhere at the squared scale `Q2₀`, for every flavour, then they do at
every squared scale `Q2` at which their `k`-th moments converge. Equivalently, a modification
observed at any such scale requires one at every scale. -/
theorem perNucleon_ae_eq_freeNucleon_of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hN : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector fN n))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q2) volume 0 nuc.massNumber)
    (hNi : IntervalIntegrable (fun x => x ^ k * fN i x Q2) volume 0 1) :
    (f.perNucleon i · Q2) =ᵐ[volume] (fN i · Q2) := by
  -- The free nucleon is a nucleus with `A = 1`, for which the two conventions coincide.
  simpa only [ofFreeNucleon_perNucleon] using
    perNucleon_ae_eq_of_isMomentSolution (g := ofFreeNucleon Nucleus.proton fN hfN) hf
      (by simpa only [perNucleus_ofFreeNucleon_proton] using hN) hQ2₀ hQ2
      (by simpa only [ofFreeNucleon_perNucleon] using h0) hfi
      (by simpa only [Nucleus.proton_massNumber, Nat.cast_one, ofFreeNucleon_perNucleon] using hNi)

/-- **Densities unmodified at one scale have modification ratio one almost everywhere on the support
of the free-nucleon density.** Under the hypotheses of
`perNucleon_ae_eq_freeNucleon_of_isMomentSolution`, nuclear densities that agree with the
free-nucleon ones almost everywhere at one scale have modification ratio `R_i^A(x, Q²) = 1` at every
scale at which their `k`-th moments converge, at almost every momentum fraction at which the
free-nucleon density does not vanish. A ratio of one at the squared scale `Q2₀` wherever `f_i^N`
does not vanish would not be enough: it leaves `f_i^A` unconstrained where `f_i^N` vanishes, in
particular on `1 < x ≤ A`. -/
theorem ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f.perNucleus n))
    (hN : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector fN n))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀)) {i : Flavor}
    (hfi : IntervalIntegrable (fun x => x ^ k * f.perNucleon i x Q2) volume 0 nuc.massNumber)
    (hNi : IntervalIntegrable (fun x => x ^ k * fN i x Q2) volume 0 1) :
    ∀ᵐ x, fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 = 1 := by
  filter_upwards [perNucleon_ae_eq_freeNucleon_of_isMomentSolution hfN hf hN hQ2₀ hQ2 h0 hfi hNi]
    with x hx hx0
  rw [modificationRatio_eq_iff hx0, one_mul]
  exact hx

end Moments

/-! ### The fixed point at every momentum fraction

Here each target solves the equation of `C`, with densities in `MemDGLAPDomain k`. When `C` has a
moment-space system, the moments of both targets solve it, by
`IsDGLAPSolution.isMomentSolution_momentVector`. -/

section Solution

variable [Fintype Flavor] {C : Matrix Flavor Flavor CoefficientFunctional} {αs : RunningCoupling}
  {S : DglapMomentSystem Flavor} {k : ℕ}

/-- **Solutions that agree at one scale agree at every scale and every momentum fraction.** Suppose
that the densities of two nuclei are solutions (`IsDGLAPSolution`) for the same kernel matrix `C`
and coupling, and that `C` has a moment-space system from the order `k` on. If their per-nucleon
densities agree almost everywhere at the squared scale `Q2₀`, for every flavour, then they are equal
for every flavour, at every momentum fraction, not only at almost every one, and at every scale. -/
theorem perNucleon_eq_of_isDGLAPSolution {nuc' : Nucleus} {f : NuclearPdf nuc Flavor}
    {g : NuclearPdf nuc' Flavor} (hS : IsMomentSystemOf S C αs k)
    (hf : IsDGLAPSolution C αs k f.perNucleus) (hg : IsDGLAPSolution C αs k g.perNucleus)
    {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (g.perNucleon i · Q2₀)) (i : Flavor) (x : ℝ)
    {Q2 : ℝ} (hQ2 : 0 < Q2) : f.perNucleon i x Q2 = g.perNucleon i x Q2 := by
  have hfx := (hf.memDGLAPDomain i (Real.log Q2)).intervalIntegrable_plusOneMinus
  have hgx := (hg.memDGLAPDomain i (Real.log Q2)).intervalIntegrable_plusOneMinus
  simp only [Real.exp_log hQ2] at hfx hgx
  exact perNucleon_eq_of_ae_eq
    (perNucleon_ae_eq_of_isMomentSolution (fun _ hn => hf.isMomentSolution_momentVector hS hn)
      (fun _ hn => hg.isMomentSolution_momentVector hS hn) hQ2₀ hQ2 h0
      (f.intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus hQ2
        fun τ => (hf.memDGLAPDomain i τ).integrableOn_pow_mul)
      (g.intervalIntegrable_pow_mul_perNucleon_of_integrableOn_perNucleus hQ2
        fun τ => (hg.memDGLAPDomain i τ).integrableOn_pow_mul))
    (f.intervalIntegrable_plusOneMinus_perNucleon hfx x)
    (g.intervalIntegrable_plusOneMinus_perNucleon hgx x)

/-- **For solutions, the absence of a nuclear modification is scale-independent.** Let the densities
of a nucleus and of the free nucleon be solutions (`IsDGLAPSolution`) for the same kernel matrix `C`
and coupling, where `C` has a moment-space system from the order `k` on. If the per-nucleon nuclear
densities agree with the free-nucleon ones almost everywhere at one scale, for every flavour, then
`δf_i^A(x, Q²) = f_i^A(x, Q²) - f_i^N(x, Q²)` is zero for every flavour, momentum fraction and
scale. -/
theorem perNucleon_eq_freeNucleon_of_isDGLAPSolution {f : NuclearPdf nuc Flavor} {fN : Pdf Flavor}
    (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (hS : IsMomentSystemOf S C αs k)
    (hf : IsDGLAPSolution C αs k f.perNucleus) (hN : IsDGLAPSolution C αs k fN)
    {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀) (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀))
    (i : Flavor) (x : ℝ) {Q2 : ℝ} (hQ2 : 0 < Q2) : f.perNucleon i x Q2 = fN i x Q2 := by
  -- The free nucleon is a nucleus with `A = 1`, for which the two conventions coincide.
  simpa only [ofFreeNucleon_perNucleon] using
    perNucleon_eq_of_isDGLAPSolution (g := ofFreeNucleon Nucleus.proton fN hfN) hS hf
      (by rwa [perNucleus_ofFreeNucleon_proton]) hQ2₀
      (by simpa only [ofFreeNucleon_perNucleon] using h0) i x hQ2

/-- **Solutions unmodified at one scale have modification ratio one wherever the free-nucleon
density does not vanish.** Under the hypotheses of `perNucleon_eq_freeNucleon_of_isDGLAPSolution`,
nuclear densities that agree with the free-nucleon ones almost everywhere at one scale have
modification ratio `R_i^A(x, Q²) = 1` at every scale and every momentum fraction at which the
free-nucleon density does not vanish. As in
`ae_modificationRatio_eq_one_of_ne_zero_of_isMomentSolution`, a ratio of one at the squared scale
`Q2₀` would not be enough. -/
theorem modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution {f : NuclearPdf nuc Flavor}
    {fN : Pdf Flavor} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (hS : IsMomentSystemOf S C αs k) (hf : IsDGLAPSolution C αs k f.perNucleus)
    (hN : IsDGLAPSolution C αs k fN) {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀)) {i : Flavor} {x Q2 : ℝ}
    (hQ2 : 0 < Q2) (hx : fN i x Q2 ≠ 0) : f.modificationRatio fN i x Q2 = 1 := by
  rw [modificationRatio_eq_iff hx, one_mul]
  exact perNucleon_eq_freeNucleon_of_isDGLAPSolution hfN hS hf hN hQ2₀ h0 i x hQ2

end Solution

/-! ### The leading-order kernels

For the leading-order kernels the moment-space system exists: it is `loMomentSystem c αs hα`, for
`k ≥ 1` and a coupling continuous in the log scale (`isMomentSystemOf_loMomentSystem`). -/

section LeadingOrder

variable [Fintype Flavor] [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
  {k : ℕ}

/-- **The moments of a leading-order solution evolve by `loMomentSystem`.** If the per-nucleus
densities are a leading-order solution (`IsDGLAPSolution`), the per-nucleon moments
`∫_0^A x ^ n f_i^A(x, Q²) dx` of order `n ≥ k ≥ 1` at the squared scale `Q2` are
`momentEvolution (loMomentSystem c αs hα) n` applied to those at `Q2₀`. This operator is built from
the anomalous dimensions and the coupling, continuous in the log scale, so two nuclei whose
densities solve this same equation share it. -/
theorem integral_pow_mul_perNucleon_eq_momentEvolution_loMomentSystem_mulVec
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f.perNucleus) (hk : 1 ≤ k) {n : ℕ} (hkn : k ≤ n)
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) :
    (fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 : ℝ) : ℂ)) =
      momentEvolution (loMomentSystem c αs hα) n (Real.log Q2₀) (Real.log Q2) *ᵥ
        fun i => ((∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2₀ : ℝ) : ℂ) :=
  f.integral_pow_mul_perNucleon_eq_momentEvolution_mulVec
    (hf.isMomentSolution_momentVector (isMomentSystemOf_loMomentSystem hα hk) hkn) hQ2₀ hQ2

/-- **At leading order, the absence of a nuclear modification is scale-independent.** The case of
`perNucleon_eq_freeNucleon_of_isDGLAPSolution` for the leading-order kernels, with `k ≥ 1` and a
coupling continuous in the log scale: if `δf_i^A` vanishes almost everywhere at one scale, for every
flavour, then it is zero for every flavour, momentum fraction and scale. -/
theorem perNucleon_eq_freeNucleon_of_isDGLAPSolution_loKernelMatrix
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {fN : Pdf (Species Flavor)} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (hk : 1 ≤ k)
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f.perNucleus)
    (hN : IsDGLAPSolution (loKernelMatrix c) αs k fN) {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀)) (i : Species Flavor) (x : ℝ)
    {Q2 : ℝ} (hQ2 : 0 < Q2) : f.perNucleon i x Q2 = fN i x Q2 :=
  perNucleon_eq_freeNucleon_of_isDGLAPSolution hfN (isMomentSystemOf_loMomentSystem hα hk) hf hN
    hQ2₀ h0 i x hQ2

/-- **At leading order, densities unmodified at one scale have modification ratio one wherever the
free-nucleon density does not vanish.** The case of
`modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution` for the leading-order kernels. -/
theorem modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution_loKernelMatrix
    (hα : Continuous fun τ => αs (Real.exp τ)) {f : NuclearPdf nuc (Species Flavor)}
    {fN : Pdf (Species Flavor)} (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0) (hk : 1 ≤ k)
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f.perNucleus)
    (hN : IsDGLAPSolution (loKernelMatrix c) αs k fN) {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f.perNucleon i · Q2₀) =ᵐ[volume] (fN i · Q2₀)) {i : Species Flavor} {x Q2 : ℝ}
    (hQ2 : 0 < Q2) (hx : fN i x Q2 ≠ 0) : f.modificationRatio fN i x Q2 = 1 :=
  modificationRatio_eq_one_of_ne_zero_of_isDGLAPSolution hfN
    (isMomentSystemOf_loMomentSystem hα hk) hf hN hQ2₀ h0 hQ2 hx

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
