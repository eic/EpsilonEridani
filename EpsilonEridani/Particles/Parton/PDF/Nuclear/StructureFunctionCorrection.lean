/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.DIS.Coefficient
public import EpsilonEridani.QFT.Factorization.DIS.NLO
import EpsilonEridani.Particles.Parton.PDF.Nuclear.Evolution

/-!
# Hard-coefficient corrections to the nuclear structure-function ratio

For a fixed factorization scheme, use the same coefficient functionals for the nucleus and
its reference nucleon. Dilation from the nuclear Bjorken variable to the per-nucleon variable
rescales the coefficient sum by `A²`, of which the Bjorken prefactor of `F₂` cancels one factor
of `A`. In the per-nucleon variable the nuclear convolution can sample densities above
`x = 1`.

The exact change in the ratio of the two structure functions includes the correction to the
reference as well as that to the nucleus. The formula applies to the order-`α_s` correction
or to a sum of higher-order coefficient terms, with the densities held fixed. The identities
use the coefficient pairings as given. Their interpretation as convolutions of physical
densities requires convergence of the defining integrals.

For the normalization of the MS-bar gluon coefficient see Lappi, Mäntysaari, Paukkunen
and Tevio, [*Next-to-leading order evolution of structure functions without PDFs*][lappi],
equations (6) and (A7), as implemented in
`QFT.Factorization.DIS.msbarF2Gluon`.

[lappi]: https://arxiv.org/abs/2412.09589
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei Set QFT.QCD QFT.Factorization QFT.Factorization.DIS QFT.Factorization.Evolution
open QFT.Scattering.DIS

variable {Flavor : Type} [Fintype Flavor] {nuc : Nucleus} {x Q2 : ℝ}

/-- The coefficient-functional flavour sum at nuclear momentum fraction `x / A` is
`A²` times the sum paired with the per-nucleon densities at momentum fraction `x`.
The argument of the nuclear density in the pairing is `x / z` on its full support `(0, A]`. -/
theorem loCoefficientStructureFunction_perNucleus_div (f : NuclearPdf nuc Flavor)
    (C : Flavor → CoefficientFunctional)
    (hC : ∀ i, ∀ b : ℝ, 0 < b → ∀ φ, C i (b • φ) = b * C i φ)
    (hx : x ∈ Ioc 0 (nuc.massNumber : ℝ)) :
    loCoefficientStructureFunction (fun i _ _ => C i) f.perNucleus (x / nuc.massNumber) Q2 =
      (nuc.massNumber : ℝ) ^ 2 *
        ∑ i, C i (fun z => f.perNucleon i (x / z) Q2 / z) := by
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  have hxA : x / (nuc.massNumber : ℝ) ∈ Ioc 0 1 :=
    ⟨div_pos hx.1 hA, (div_le_one hA).2 hx.2⟩
  rw [loCoefficientStructureFunction_of_mem _ _ hxA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CoefficientFunctional.convolve_def, mellinTestFunction_perNucleus f i Q2 hxA.1,
    mul_div_cancel₀ _ hA.ne', hC i _ (pow_pos hA 2)]

/-- The exact correction to the leading-order nuclear structure-function ratio.
For structure functions of the form `F₂ = F₂,LO + λ x (C ⊗ f)`, the change in the ratio is
`λ (Δ_A - R_LO Δ_N) / (F₂,LO^N + λ Δ_N)`. Here `Δ_A` and `Δ_N` are the coefficient terms
in the per-nucleon momentum fraction, including the factor of `x`. Both reference
structure functions must be nonzero at the evaluation point. -/
theorem structureFunctionRatio_sub_f2LO_eq_coefficientCorrection
    (f : NuclearPdf nuc Flavor) (fN : Pdf Flavor) (e : Flavor → ℝ)
    (C : Flavor → CoefficientFunctional) (coupling : ℝ)
    (hC : ∀ i, ∀ b : ℝ, 0 < b → ∀ φ, C i (b • φ) = b * C i φ)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    let F (g : Pdf Flavor) (y q : ℝ) := f2LO e g y q +
      coupling * y * loCoefficientStructureFunction (fun i _ _ => C i) g y q
    let ΔA := x * ∑ i, C i (fun z => f.perNucleon i (x / z) Q2 / z)
    let ΔN := x * loCoefficientStructureFunction (fun i _ _ => C i) fN x Q2
    let R₀ := structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2
    f2LO e fN x Q2 ≠ 0 → F fN x Q2 ≠ 0 →
      structureFunctionRatio nuc (F f.perNucleus) (F fN) x Q2 - R₀ =
        coupling * (ΔA - R₀ * ΔN) / F fN x Q2 := by
  dsimp only
  intro hN hFN
  have hxA : x ∈ Ioc (0 : ℝ) nuc.massNumber := ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  rw [structureFunctionRatio_def, f2LO_perNucleus_div,
    loCoefficientStructureFunction_perNucleus_div f C hC hxA, structureFunctionRatio_f2LO]
  field_simp
  ring

/-- Adding the MS-bar one-loop gluon coefficient to the quark and antiquark coefficient terms
changes the whole-nucleus coefficient of `F₂` by
`2 (∑ᵢ eᵢ²) A x ∫₀¹ C₂,g(z) f_g^A(x / z, Q²) dz / z`. The two counts the quark and
antiquark of each flavour. The scale argument `t` is `log (μ_F² / Q²)`. Multiply this coefficient
by `α_s / (2 π)` to obtain its one-loop contribution to the structure function. The quark and
antiquark coefficient functionals are arbitrary and are held fixed in this difference. -/
theorem loCoefficientStructureFunction_sub_eq_msbarF2Gluon
    (f : NuclearPdf nuc (Species Flavor)) (e : Flavor → ℝ) (c : ColorFactors) (t : ℝ)
    (C : Species Flavor → CoefficientFunctional) (hx : x ∈ Ioc 0 (nuc.massNumber : ℝ)) :
    let F (G : CoefficientFunctional) :=
      x / nuc.massNumber *
        loCoefficientStructureFunction
          (fun i _ _ => match i with
            | .quark j => C (.quark j)
            | .antiquark j => C (.antiquark j)
            | .gluon => G) f.perNucleus (x / nuc.massNumber) Q2
    F ((2 * ∑ i, e i ^ 2) • (msbarF2Gluon c t).pairing) - F 0 =
      (2 * ∑ i, e i ^ 2) * nuc.massNumber * x *
        ∫ z in (0 : ℝ)..1, (msbarF2Gluon c t).regular z * (f.perNucleon .gluon (x / z) Q2 / z) := by
  dsimp only
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  have hxA : x / (nuc.massNumber : ℝ) ∈ Ioc 0 1 :=
    ⟨div_pos hx.1 hA, (div_le_one hA).2 hx.2⟩
  rw [← mul_sub, loCoefficientStructureFunction_of_mem _ _ hxA,
    loCoefficientStructureFunction_of_mem _ _ hxA]
  simp only [Species.sum_univ, CoefficientFunctional.convolve_smul,
    CoefficientFunctional.convolve_zero, add_zero, add_sub_cancel_left]
  rw [CoefficientFunctional.convolve_def, mellinTestFunction_perNucleus f .gluon Q2 hxA.1,
    mul_div_cancel₀ _ hA.ne', KernelForm.pairing_apply_smul, pairing_msbarF2Gluon]
  field_simp

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
