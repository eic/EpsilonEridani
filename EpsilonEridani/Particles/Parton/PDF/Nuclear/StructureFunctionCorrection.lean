/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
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
or to a sum of higher-order coefficient terms, with the densities held fixed. The dilation and
ratio identities assume positively homogeneous coefficient functionals, as supplied by kernels
in normal form. Interpreting the pairings as convolutions of physical densities also requires
convergence of the defining integrals.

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

variable {Flavor : Type} [Fintype Flavor] {nuc : Nucleus} {x muF2 : ℝ}

/-- For positively homogeneous coefficient functionals at scale `muF2` and `x ∈ (0, A]`, the
flavour sum at nuclear momentum fraction `x / A` is `A²` times the sum paired with the per-nucleon
densities at momentum fraction `x`. The pairing samples the density at `x / z` on its full
support `(0, A]`. -/
theorem loCoefficientStructureFunction_perNucleus_div (f : NuclearPdf nuc Flavor)
    (C : Flavor → ℝ → CoefficientFunctional)
    (hC : ∀ i, ∀ b : ℝ, 0 < b → ∀ φ, C i muF2 (b • φ) = b * C i muF2 φ)
    (hx : x ∈ Ioc 0 (nuc.massNumber : ℝ)) :
    loCoefficientStructureFunction (fun i _ q => C i q) f.perNucleus (x / nuc.massNumber) muF2 =
      (nuc.massNumber : ℝ) ^ 2 *
        ∑ i, C i muF2 (fun z => f.perNucleon i (x / z) muF2 / z) := by
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  have hxA : x / (nuc.massNumber : ℝ) ∈ Ioc 0 1 :=
    ⟨div_pos hx.1 hA, (div_le_one hA).2 hx.2⟩
  rw [loCoefficientStructureFunction_of_mem _ _ hxA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.coefficientFunctional_convolve_perNucleus i muF2 (hC i) hxA.1, mul_div_cancel₀ _ hA.ne']

/-- For coefficient functionals positively homogeneous at scale `muF2` and `x ∈ (0, 1]`,
the exact difference between the ratios formed from `F₂ = F₂,LO + λ x (C ⊗ f)` and `F₂,LO` is
`λ (Δ_A - R_LO Δ_N) / (F₂,LO^N + λ Δ_N)`. Here `Δ_A` and `Δ_N` are the coefficient terms
in the per-nucleon momentum fraction, including the factor of `x`. Both reference
structure functions must be nonzero at the evaluation point. The density scale
`muF2 = μ_F²` equals the hard scale `Q²` when `μ_F = Q`. The coefficients can depend on the
density scale through `log (μ_F² / Q²)`, and the coupling can run with a common choice of scale. -/
theorem structureFunctionRatio_f2LO_add_sub_structureFunctionRatio_f2LO
    (f : NuclearPdf nuc Flavor) (fN : Pdf Flavor) (e : Flavor → ℝ)
    (C : Flavor → ℝ → CoefficientFunctional) (coupling : ℝ → ℝ)
    (hC : ∀ i, ∀ b : ℝ, 0 < b → ∀ φ, C i muF2 (b • φ) = b * C i muF2 φ)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    let F (g : Pdf Flavor) (y q : ℝ) := f2LO e g y q +
      coupling q * y * loCoefficientStructureFunction (fun i _ s => C i s) g y q
    let ΔA := x * ∑ i, C i muF2 (fun z => f.perNucleon i (x / z) muF2 / z)
    let ΔN := x * loCoefficientStructureFunction (fun i _ q => C i q) fN x muF2
    let R₀ := structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x muF2
    f2LO e fN x muF2 ≠ 0 → F fN x muF2 ≠ 0 →
      structureFunctionRatio nuc (F f.perNucleus) (F fN) x muF2 - R₀ =
        coupling muF2 * (ΔA - R₀ * ΔN) / F fN x muF2 := by
  dsimp only
  intro hN hFN
  have hxA : x ∈ Ioc (0 : ℝ) nuc.massNumber := ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩
  have hA := nuc.cast_massNumber_pos (α := ℝ)
  rw [structureFunctionRatio_def, f2LO_perNucleus_div,
    loCoefficientStructureFunction_perNucleus_div f C hC hxA, structureFunctionRatio_f2LO]
  field_simp
  ring

/-- In the per-nucleon coefficient sum, the charge-weighted one-loop MS-bar gluon term is
`2 (∑ᵢ eᵢ²) ∫₀¹ C₂,g(z) f_g^A(x / z, μ_F²) dz / z`. The two counts the quark and antiquark
of each flavour. The density scale is `muF2 = μ_F²` and `t = log (μ_F² / Q²)` for hard scale
`Q²`. This is the sum multiplied by `x` in the nuclear correction `ΔA`. -/
theorem sum_perNucleon_eq_sum_add_integral_msbarF2Gluon
    (f : NuclearPdf nuc (Species Flavor)) (e : Flavor → ℝ) (c : ColorFactors) (t : ℝ)
    (C : Species Flavor → ℝ → CoefficientFunctional)
    (hG : C .gluon muF2 = (2 * ∑ i, e i ^ 2) • (msbarF2Gluon c t).pairing) :
    (∑ i, C i muF2 (fun z => f.perNucleon i (x / z) muF2 / z)) =
      (∑ i, C (.quark i) muF2 (fun z => f.perNucleon (.quark i) (x / z) muF2 / z)) +
      (∑ i, C (.antiquark i) muF2 (fun z => f.perNucleon (.antiquark i) (x / z) muF2 / z)) +
      (2 * ∑ i, e i ^ 2) *
        ∫ z in (0 : ℝ)..1,
          (msbarF2Gluon c t).regular z * (f.perNucleon .gluon (x / z) muF2 / z) := by
  simp only [Species.sum_univ, hG, Pi.smul_apply, smul_eq_mul, pairing_msbarF2Gluon]

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
